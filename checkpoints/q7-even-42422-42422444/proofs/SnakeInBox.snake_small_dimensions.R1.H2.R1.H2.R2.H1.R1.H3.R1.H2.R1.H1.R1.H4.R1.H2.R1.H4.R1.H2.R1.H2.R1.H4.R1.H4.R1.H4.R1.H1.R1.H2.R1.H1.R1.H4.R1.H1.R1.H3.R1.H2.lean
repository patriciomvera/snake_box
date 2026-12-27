import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s41251 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457383) (lf 155653) (lf 155653)) (node (lf 97318121824393) (lf 8855247897879028072492) (lf 97318121824393) (lf 97318121824393)) (node (lf 1080987069898653840) (lf 131956831289446) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7315693613) (lf 7305586274501646270484) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940553) (lf 6641602569237720039448) (lf 14026940553) (lf 14026940553)) (node (lf 132503030849705) (lf 7896026217641687826484) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526963769369) (lf 8634058123372137234508) (lf 66526963769369) (lf 66526963769369)) (node (lf 1728691) (lf 7305703369191469744150) (lf 1728691) (lf 1728691))) (node (node (lf 119307280490633) (lf 9150611964845915668504) (lf 119307280490633) (lf 119307280490633)) (node (lf 11584834534455804051482) (lf 116560447045686) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122610245099727) (lf 8634112174264247173210) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260685) (lf 7674701306558673305632) (lf 3260685) (lf 3260685))) (node (node (lf 14966579351) (lf 8855392004271011168284) (lf 14966579351) (lf 14966579351)) (node (lf 129206509478091) (lf 8265096210403906191418) (lf 129206509478091) (lf 129206509478091)) (node (lf 128108608413863) (lf 7674755336560062316552) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473723) (lf 8191327243009885143088) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10201727113) (lf 3457393) (lf 10201727113) (lf 10201727113)) (node (lf 129205167038635) (lf 125355869110316) (lf 129205167038635) (lf 129205167038635)) (node (lf 102762974726248130400632852) (lf 123159530176596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192090799) (lf 6494019607249497178132) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136316053) (lf 100065759117336) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550840499) (lf 128654940913716) (lf 12550840499) (lf 12550840499)) (node (lf 1117015867454570648) (lf 9150639015030982262860) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130791) (lf 7453376400973216923670) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407194837147) (lf 8855211860285916020764) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341815) (lf 128655075131446) (lf 4228341815) (lf 4228341815)) (node (lf 12986944728738600452128) (lf 9150639028225121796196) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326231) (lf 7969930276531855818784) (lf 3326231) (lf 3326231))) (node (node (lf 123705863938201) (lf 9150620974244193681436) (lf 123705863938201) (lf 123705863938201)) (node (lf 100344827939107644646129676) (lf 1753174) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454243881) (lf 7453151215494289850380) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293511) (lf 8781587032269226901566) (lf 3293511) (lf 3293511)))) (node (node (node (lf 112161729937549) (lf 3187075) (lf 112161729937549) (lf 112161729937549)) (node (lf 3288719403) (lf 8265060173910305767468) (lf 3288719403) (lf 3288719403)) (node (lf 52232641372183) (lf 128657491050586) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129856716849) (lf 7674737328758622568468) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118209782161559) (lf 117657945423896) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642841255) (lf 8043735278220454035508) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410684874907) (lf 8855446078252865290324) (lf 120410684874907) (lf 120410684874907)) (node (lf 958557) (lf 6125039693076896153626) (lf 958557) (lf 958557))) (node (node (lf 33537050976269) (lf 116558702215196) (lf 33537050976269) (lf 33537050976269)) (node (lf 1728715) (lf 9150566945342316298294) (lf 1728715) (lf 1728715)) (node (lf 6778806307) (lf 5460866824533992112136) (lf 6778806307) (lf 6778806307)) (node (lf 3211559) (lf 8560289140584953397286) (lf 3211559) (lf 3211559))) (node (node (lf 15302295724) (lf 125355600674856) (lf 15302295724) (lf 15302295724)) (node (lf 6375989323) (lf 136353133035596) (lf 6375989323) (lf 6375989323)) (node (lf 132506789388457) (lf 7010456379322219577356) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424597) (lf 8781695121958818873412) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1140957193) (lf 6346382606463792283672) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 8634058105779951190060) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061571270) (lf 136355146301546) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132506789224625) (lf 7010483406417541988374) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5972893719) (lf 131951596797976) (lf 5972893719) (lf 5972893719)) (node (lf 3691323417) (lf 8634085131775761973300) (lf 3691323417) (lf 3691323417)) (node (lf 1826911) (lf 8412724221582542372950) (lf 1826911) (lf 1826911)) (node (lf 3252619) (lf 8560226083593100328986) (lf 3252619) (lf 3252619))) (node (node (lf 4228128799) (lf 128653330300956) (lf 4228128799) (lf 4228128799)) (node (lf 1468229559387799623) (lf 126456320278586) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 13134604257418382426180) (lf 8559964864919107715080) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3309873) (lf 8781623050071129653290) (lf 3309873) (lf 3309873))) (node (node (lf 126456052383911) (lf 8265060171711282511912) (lf 126456052383911) (lf 126456052383911)) (node (lf 1712209) (lf 123159932829786) (lf 1712209) (lf 1712209)) (node (lf 13355938164155175485482) (lf 7969786150348663422988) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3293535) (lf 8191327260602071187536) (lf 3293535) (lf 3293535))))) (node (node (node (node (lf 1409359877) (lf 3359083) (lf 1409359877) (lf 1409359877)) (node (lf 15637815465) (lf 8043600165833586163756) (lf 15637815465) (lf 15637815465)) (node (lf 6107619411) (lf 136355548954736) (lf 6107619411) (lf 6107619411)) (node (lf 7584211051) (lf 7010456383720266088468) (lf 7584211051) (lf 7584211051))) (node (node (lf 7674638256168252833928) (lf 94568200896536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030800529) (lf 102266661453876) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311441764505) (lf 8486511192379956658252) (lf 119311441764505) (lf 119311441764505)) (node (lf 958549) (lf 7231979443291280621590) (lf 958549) (lf 958549))) (node (node (lf 972865490711134356) (lf 9150638986443679940632) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 102816351084699) (lf 125356540198966) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008928926708973726) (lf 9150666044325327929434) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3211535) (lf 7305793446681575456800) (lf 3211535) (lf 3211535))) (node (node (lf 53328528793625) (lf 8412697168098940895260) (lf 53328528793625) (lf 53328528793625)) (node (lf 14698537163) (lf 9150539925943575281722) (lf 14698537163) (lf 14698537163)) (node (lf 131407143297191) (lf 8560289124092278980616) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244351) (lf 8781650074967428808752) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (node (lf 128655344107691) (lf 136350985551916) (lf 128655344107691) (lf 128655344107691)) (node (lf 119311307530389) (lf 131955623329876) (lf 119311307530389) (lf 119311307530389)) (node (lf 131407411994799) (lf 7010555462912068419604) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 116560313385109) (lf 7896026202248525037592) (lf 116560313385109) (lf 116560313385109)) (node (lf 3557187605) (lf 116560312827956) (lf 3557187605) (lf 3557187605)) (node (lf 52233044189211) (lf 8634040113371674230868) (lf 52233044189211) (lf 52233044189211)) (node (lf 16577781943) (lf 8781541974282720559126) (lf 16577781943) (lf 16577781943))) (node (node (lf 119857371906203) (lf 8412526031313100505116) (lf 119857371906203) (lf 119857371906203)) (node (lf 105015844192430) (lf 8043699250522946633782) (lf 105015844192430) (lf 105015844192430)) (node (lf 123710025179297) (lf 9150666050922397696102) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293467) (lf 8560262115688654241824) (lf 3293467) (lf 3293467))) (node (node (lf 1008894837821505680) (lf 98967321215016) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 114912724033677) (lf 1884262) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500738601) (lf 8559955859918876213260) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244363) (lf 8560289153779092930622) (lf 3244363) (lf 3244363)))) (node (node (node (lf 385055) (lf 3416479) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 9150503889449974857772) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881991) (lf 126458870415456) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129454063665) (lf 7969930269934786052116) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117659959230615) (lf 126454038577176) (lf 117659959230615) (lf 117659959230615)) (node (lf 135802505322663) (lf 8634031088580233429044) (lf 135802505322663) (lf 135802505322663)) (node (lf 120410617757850) (lf 8855464092651374805076) (lf 120410617757850) (lf 120410617757850)) (node (lf 761917) (lf 7969714100451206758426) (lf 761917) (lf 761917))) (node (node (lf 88521223397525) (lf 125354795368476) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042086981) (lf 9150611981338590085174) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876195) (lf 7453115184498247565320) (lf 1876195) (lf 1876195)) (node (lf 3326247) (lf 7305703380186586021930) (lf 3326247) (lf 3326247))) (node (node (lf 56628540203047) (lf 136350717116456) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449862223) (lf 125358553464916) (lf 7449862223) (lf 7449862223)) (node (lf 1080992019110461608) (lf 6493974566855176880140) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359063) (lf 7969930297422576746566) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2214731785) (lf 85772107743256) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 8855446056262632734764) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061472918) (lf 8412670172889455689804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 958547) (lf 7969714098252183502870) (lf 958547) (lf 958547))) (node (node (lf 2214797321) (lf 8412670144302153367576) (lf 2214797321) (lf 2214797321)) (node (lf 8120606761) (lf 8855464075059188760628) (lf 8120606761) (lf 8120606761)) (node (lf 6510338135) (lf 8634112172065223917654) (lf 6510338135) (lf 6510338135)) (node (lf 3482023) (lf 8560289133987883630618) (lf 3482023) (lf 3482023))) (node (node (lf 6375596059) (lf 8043699236229295472668) (lf 6375596059) (lf 6375596059)) (node (lf 15503909063) (lf 112162668904506) (lf 15503909063) (lf 15503909063)) (node (lf 15638241477) (lf 8191075019440519381000) (lf 15638241477) (lf 15638241477)) (node (lf 3424565) (lf 8191210149419573297200) (lf 3424565) (lf 3424565))) (node (node (lf 26940786663433) (lf 8043735271623384268840) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396716465226540220432) (lf 131956025983066) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 130857656139978) (lf 7674737324360576057356) (lf 130857656139978) (lf 130857656139978)) (node (lf 3440993) (lf 8781650092559614853200) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1122313) (lf 3506539) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 8412553061706957799468) (lf 1400875) (lf 1400875)) (node (lf 14698602707) (lf 123158993305676) (lf 14698602707) (lf 14698602707)) (node (lf 7449960551) (lf 7231844334202947633172) (lf 7449960551) (lf 7449960551))) (node (node (lf 1220629) (lf 8633850929201975492632) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328720) (lf 1474612) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136904298930389) (lf 8486529206778466173004) (lf 136904298930389) (lf 136904298930389)) (node (lf 8121147495) (lf 8191210135125922136086) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 8412471988117571960860) (lf 1269787) (lf 1269787)) (node (lf 102816283967642) (lf 136351656640566) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843297) (lf 8634112177562782056544) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 8560172043696106668064) (lf 3326223) (lf 3326223))) (node (node (lf 87046200935750735069642768) (lf 8486511165991677591580) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1679437) (lf 9150593969139103825978) (lf 1679437) (lf 1679437)) (node (lf 8781695141208057757862) (lf 5682263784414951669772) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3547567) (lf 7969885257028256448574) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9887797121270329483268) (lf 3252619) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941055131661) (lf 119858310889516) (lf 26941055131661) (lf 26941055131661)) (node (lf 972894631594852500) (lf 125358687682646) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1080995317913600174) (lf 7969786154746709934100) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 30238650343447) (lf 8486322012608304431128) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148162708) (lf 131953475846196) (lf 12148162708) (lf 12148162708)) (node (lf 52232909840411) (lf 8412697198885266473044) (lf 52232909840411) (lf 52232909840411)) (node (lf 8121147497) (lf 8191291199919214952470) (lf 8121147497) (lf 8121147497))) (node (node (lf 18143888236565) (lf 100066027552796) (lf 18143888236565) (lf 18143888236565)) (node (lf 860289795624386718) (lf 9150503894947532996662) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101272273) (lf 972854493178429452) (lf 15101272273) (lf 15101272273)) (node (lf 3522845) (lf 8781695102167609573408) (lf 3522845) (lf 3522845))) (node (node (lf 3422904355) (lf 102265856147496) (lf 3422904355) (lf 3422904355)) (node (lf 112713499443340) (lf 116561923440716) (lf 112713499443340) (lf 112713499443340)) (node (lf 13282196226605860044840) (lf 7231799293808627335180) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3178833) (lf 7969930296323065118788) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1302673) (lf 3539325) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 8855392013067104190508) (lf 7449468967) (lf 7449468967)) (node (lf 119311441649815) (lf 126459138850916) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175194345) (lf 8560262109091584475156) (lf 16175194345) (lf 16175194345))) (node (node (lf 18143619768341) (lf 112160387203096) (lf 18143619768341) (lf 18143619768341)) (node (lf 1107989974220161190) (lf 8265105214304626065460) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6241869901) (lf 9150621005030519259220) (lf 6241869901) (lf 6241869901)) (node (lf 210014640652350) (lf 7969849208440028119066) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 720662262378037388) (lf 136349911810076) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369609413) (lf 9150666024534118629430) (lf 15369609413) (lf 15369609413)) (node (lf 1876069) (lf 5903624711100845686792) (lf 1876069) (lf 1876069)) (node (lf 3309867) (lf 7969876238833885413418) (lf 3309867) (lf 3309867))) (node (node (lf 10847144912193109426215) (lf 119858042454056) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 16040730831) (lf 136353669906516) (lf 16040730831) (lf 16040730831)) (node (lf 1925227) (lf 7969714092754625363980) (lf 1925227) (lf 1925227)) (node (lf 3277145) (lf 8560262136579375169606) (lf 3277145) (lf 3277145)))) (node (node (node (lf 5436088337) (lf 8633778871607937433624) (lf 5436088337) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 9150611975841031946284) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426882133) (lf 9150539935839179931724) (lf 66526426882133) (lf 66526426882133)) (node (lf 811059) (lf 7969741119849947774998) (lf 811059) (lf 811059))) (node (node (lf 88520954929301) (lf 8043744270026546003992) (lf 88520954929301) (lf 88520954929301)) (node (lf 1405189058061565976) (lf 9150620987438333214772) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 6376087631) (lf 9150639020528540401750) (lf 6376087631) (lf 6376087631)) (node (lf 3211529) (lf 7010555469509138186272) (lf 3211529) (lf 3211529))) (node (node (lf 10805829787) (lf 8633995046589074866204) (lf 10805829787) (lf 10805829787)) (node (lf 58829979623499) (lf 123157785346106) (lf 58829979623499) (lf 58829979623499)) (node (lf 61029942616103) (lf 8560036922513145774088) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408183) (lf 7674737344151785357360) (lf 3408183) (lf 3408183))) (node (node (lf 57727112241161) (lf 8265105207707556298792) (lf 57727112241161) (lf 57727112241161)) (node (lf 132506252353741) (lf 128657893703776) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584194667) (lf 7969930265536739541004) (lf 7584194667) (lf 7584194667)) (node (lf 3375461) (lf 8781695132953935151192) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1188972293469052932) (lf 3342703) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 10994736874783114616866) (lf 116559775957036) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 46734814781461) (lf 131955086458956) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449927727) (lf 8191075026037589147668) (lf 7449927727) (lf 7449927727))) (node (node (lf 46732801187861) (lf 7896017195049270280216) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 119858847760436) (lf 3691421747) (lf 3691421747)) (node (lf 1117015867454570708) (lf 8634112166567665778764) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 974935) (lf 7453367393773962166294) (lf 974935) (lf 974935))) (node (node (lf 50031738740763) (lf 7822194192156302082076) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074925) (lf 119858981978166) (lf 4094074925) (lf 4094074925)) (node (lf 53332689952801) (lf 9150666047623862812768) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211543) (lf 8191246169420499304480) (lf 3211543) (lf 3211543))) (node (node (lf 88521357631641) (lf 8634103132980131954716) (lf 88521357631641) (lf 88521357631641)) (node (lf 42336231399437) (lf 9150639005135377612858) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 6493920523659648335884) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 8781560010671462629438) (lf 3162439) (lf 3162439)))) (node (node (node (lf 112711552868493) (lf 3449251) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611234445) (lf 131952938975276) (lf 11611234445) (lf 11611234445)) (node (lf 52232775721043) (lf 136353804124246) (lf 52232775721043) (lf 52232775721043)) (node (lf 62129856946281) (lf 8781505944386189901844) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10256777044239291973655) (lf 9150422813661565763608) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 4228309015) (lf 8412634130898297126964) (lf 4228309015) (lf 4228309015)) (node (lf 12765570287955624935450) (lf 9150566961834990714964) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 16712130777) (lf 8560262110191096102934) (lf 16712130777) (lf 16712130777))) (node (node (lf 15944730714125) (lf 8412553052910864777244) (lf 15944730714125) (lf 15944730714125)) (node (lf 1859781) (lf 8043744286519220420662) (lf 1859781) (lf 1859781)) (node (lf 1013431976446263456) (lf 855777395541000234) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277089) (lf 8191210143922015158310) (lf 3277089) (lf 3277089))) (node (node (lf 15369412781) (lf 116559507521576) (lf 15369412781) (lf 15369412781)) (node (lf 5436465223) (lf 125358016593996) (lf 5436465223) (lf 5436465223)) (node (lf 136905372803303) (lf 7969669056758351577100) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293521) (lf 8191327254005001420868) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1695903) (lf 3441023) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 8634040091381441675308) (lf 12819243183) (lf 12819243183)) (node (lf 135804653068487) (lf 128658296356966) (lf 135804653068487) (lf 135804653068487)) (node (lf 16175194289) (lf 7010456384819777716246) (lf 16175194289) (lf 16175194289))) (node (node (lf 2214797335) (lf 123155503644696) (lf 2214797335) (lf 2214797335)) (node (lf 9076653868811560468630) (lf 8634058110177997701172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 8412697199984778100822) (lf 6510321693) (lf 6510321693)) (node (lf 2040033) (lf 7969885237237047148570) (lf 2040033) (lf 2040033))) (node (node (lf 87971467526284) (lf 119857237147676) (lf 87971467526284) (lf 87971467526284)) (node (lf 1630279) (lf 117660227125306) (lf 1630279) (lf 1630279)) (node (lf 59930430971973) (lf 7010438362724686807048) (lf 59930430971973) (lf 59930430971973)) (node (lf 3178801) (lf 8560226092389193351210) (lf 3178801) (lf 3178801))) (node (node (lf 127005875314855) (lf 128654135607336) (lf 127005875314855) (lf 127005875314855)) (node (lf 14966972615) (lf 126458199326806) (lf 14966972615) (lf 14966972615)) (node (lf 13355938164705535475786) (lf 6494019602851450667020) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3473755) (lf 8191327257303536304202) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11879456909) (lf 92369177608216) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795094032) (lf 8855491092258906521644) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526426882073) (lf 9150548943038434689100) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023635) (lf 7969759134248457289750) (lf 2023635) (lf 2023635))) (node (node (lf 119307817394327) (lf 8412724187497681911832) (lf 119307817394327) (lf 119307817394327)) (node (lf 34638710399019) (lf 102266795671606) (lf 34638710399019) (lf 34638710399019)) (node (lf 123710025195727) (lf 8855446081551400173658) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326217) (lf 7969786161343779700768) (lf 3326217) (lf 3326217))) (node (node (lf 10671579287) (lf 8265096193911231774748) (lf 10671579287) (lf 10671579287)) (node (lf 12175328519692063703115) (lf 131953878499386) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 108203214782563847118798886) (lf 8191210127429340741640) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309881) (lf 7969903263730184568880) (lf 3309881) (lf 3309881))) (node (node (lf 7046766601) (lf 98967589650476) (lf 7046766601) (lf 7046766601)) (node (lf 1080987069898670284) (lf 128658162139236) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 7584194661) (lf 8781623033578455236620) (lf 7584194661) (lf 7584194661)) (lf 3506533))))) (node (node (node (node (node (lf 286725) (lf 3178857) (lf 286725) (lf 286725)) (node (lf 128104984289447) (lf 100067101294636) (lf 128104984289447) (lf 128104984289447)) (node (lf 1728595) (lf 136354877866086) (lf 1728595) (lf 1728595)) (node (lf 7315497005) (lf 7674521155976508391444) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879587985) (lf 6715389545532692463640) (lf 11879587985) (lf 11879587985)) (node (lf 97318390276241) (lf 8264961099116549947444) (lf 97318390276241) (lf 97318390276241)) (node (lf 12691900407449987498008) (lf 8855419052257054507084) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 135255098540210) (lf 7674638250666331865110) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 119307817394313) (lf 8634112137980363456536) (lf 119307817394313) (lf 119307817394313)) (node (lf 11584825526706189451290) (lf 117659958689846) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122610245099679) (lf 8855473103149164445786) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293453) (lf 7969849211738563002400) (lf 3293453) (lf 3293453))) (node (node (lf 14966841503) (lf 9150539909450900865052) (lf 14966841503) (lf 14966841503)) (node (lf 14698520779) (lf 8412670162993851039802) (lf 14698520779) (lf 14698520779)) (node (lf 131407143526567) (lf 8191327221019652587528) (lf 131407143526567) (lf 131407143526567)) (node (lf 3506491) (lf 8560262124484747264048) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11275468937) (lf 3482023) (lf 11275468937) (lf 11275468937)) (node (lf 129205167055019) (lf 126455380754476) (lf 129205167055019) (lf 129205167055019)) (node (lf 102762974708232082422267924) (lf 125358553464916) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192058063) (lf 7305676346494193844244) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117110136348821) (lf 100065759117336) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550856883) (lf 131953475846196) (lf 12550856883) (lf 12550856883)) (node (lf 1117015867454554264) (lf 9150666036628746534988) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 16712130775) (lf 7674737329858134196246) (lf 16712130775) (lf 16712130775))) (node (node (lf 120409073885339) (lf 98966515908636) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732412989545260630046) (lf 131953610063926) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12986944727638820388896) (lf 9150666049822886068324) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3195163) (lf 8191291205416773091360) (lf 3195163) (lf 3195163))) (node (node (lf 123705863938193) (lf 9150638988642703196188) (lf 123705863938193) (lf 123705863938193)) (node (lf 100344827939109294114897932) (lf 1785946) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66527500754985) (lf 7674512144379207122956) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342663) (lf 8191327250706466537534) (lf 3342663) (lf 3342663)))) (node (node (node (lf 112161730035853) (lf 3219847) (lf 112161730035853) (lf 112161730035853)) (node (lf 3288719399) (lf 8412634126500250615852) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151174) (lf 131956025983066) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129722695761) (lf 7969885233938512265236) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782210711) (lf 119856968712216) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841239) (lf 8265096207105371308084) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060489244874) (lf 9150593983432754987092) (lf 122060489244874) (lf 122060489244874)) (node (lf 958525) (lf 7010483408616565243930) (lf 958525) (lf 958525))) (node (node (lf 85837127663781805736280084) (lf 117658213859356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1859787) (lf 8412724203990356328502) (lf 1859787) (lf 1859787)) (node (lf 7181492323) (lf 5682227753418909384712) (lf 7181492323) (lf 7181492323)) (node (lf 3227943) (lf 8781650069469870669862) (lf 3227943) (lf 3227943))) (node (node (lf 1368103) (lf 126455112319016) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 117661971955796) (lf 7449731147) (lf 7449731147)) (node (lf 136904835899561) (lf 7969687071156861091852) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473749) (lf 7674755370644922777670) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2214731789) (lf 6715317487938654404632) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 8855419034664868462636) (lf 12819226791) (lf 12819226791)) (node (lf 8191327264458147414166) (lf 136355548954736) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16174948529) (lf 7231844335302459260950) (lf 16174948529) (lf 16174948529))) (node (node (lf 2214797333) (lf 136349643374616) (lf 2214797333) (lf 2214797333)) (node (lf 8120623145) (lf 8855446060660679245876) (lf 8120623145) (lf 8120623145)) (node (lf 53332690034775) (lf 8855446079352376918102) (lf 53332690034775) (lf 53332690034775)) (node (lf 3318163) (lf 8191327230915257237530) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 131951865233436) (lf 6375612447) (lf 6375612447)) (node (lf 1468229559387799623) (lf 128655343566906) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 13134604257418583777348) (lf 5903651732698609958920) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3326257) (lf 7305766433879904206896) (lf 3326257) (lf 3326257))) (node (node (lf 126456052433063) (lf 8486421100596199784488) (lf 126456052433063) (lf 126456052433063)) (node (lf 62128917192783) (lf 125358956118106) (lf 62128917192783) (lf 62128917192783)) (node (lf 131407411962027) (lf 8781442889593360089100) (lf 131407411962027) (lf 131407411962027)) (node (lf 3318163) (lf 8560262142076933308496) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 4630585349) (lf 3391851) (lf 4630585349) (lf 4630585349)) (node (lf 15637749897) (lf 8633895976193365557292) (lf 15637749897) (lf 15637749897)) (node (lf 14430150867) (lf 116561923440716) (lf 14430150867) (lf 14430150867)) (node (lf 7584211047) (lf 8781343814799604269076) (lf 7584211047) (lf 7584211047))) (node (node (lf 1543675923) (lf 7822194189957278826520) (lf 1543675923) (lf 1543675923)) (node (lf 797232803100295312) (lf 7822257255745224917044) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 136904298930391) (lf 8634085144969901506636) (lf 136904298930391) (lf 136904298930391)) (node (lf 958517) (lf 7305766419586253045782) (lf 958517) (lf 958517))) (node (node (lf 972861642219094152) (lf 9150666008041444212760) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 104466155454634) (lf 126456051843126) (lf 104466155454634) (lf 104466155454634)) (node (lf 1008928926708908190) (lf 8634103170363527299168) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244303) (lf 7674728328156437577760) (lf 3244303) (lf 3244303))) (node (node (lf 53328528777241) (lf 8855419025868775440412) (lf 53328528777241) (lf 53328528777241)) (node (lf 15772278987) (lf 9150548933142830039098) (lf 15772278987) (lf 15772278987)) (node (lf 135805189808295) (lf 8781650052977196253192) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277119) (lf 8781695110963702595632) (lf 3277119) (lf 3277119)))) (node (node (node (lf 42334217805837) (lf 3424627) (lf 42334217805837) (lf 42334217805837)) (node (lf 128655344124075) (lf 112161729380396) (lf 128655344124075) (lf 128655344124075)) (node (lf 119311307415701) (lf 136353669906516) (lf 119311307415701) (lf 119311307415701)) (node (lf 1080995317913796814) (lf 7231916391796985692180) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 116560313417877) (lf 8043600154838469885976) (lf 116560313417877) (lf 116560313417877)) (node (lf 4094074901) (lf 117659824472116) (lf 4094074901) (lf 4094074901)) (node (lf 51133398278219) (lf 8855401042256591503444) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577650871) (lf 7674755344256643710998) (lf 16577650871) (lf 16577650871))) (node (node (lf 119859250954395) (lf 8633886960198017777692) (lf 119859250954395) (lf 119859250954395)) (node (lf 105015844192414) (lf 8265060179407863906358) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101321425) (lf 9150666053121420951658) (lf 15101321425) (lf 15101321425)) (node (lf 3375389) (lf 8781623044573571514400) (lf 3375389) (lf 3375389))) (node (node (lf 1008894837821472912) (lf 7822230227550390878248) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114362968260804) (lf 1917034) (lf 114362968260804) (lf 114362968260804)) (node (lf 66528037642281) (lf 8781316788803793485836) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293515) (lf 8781650082664010203198) (lf 3293515) (lf 3293515)))) (node (node (node (lf 647199) (lf 3441021) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 8412670155297269645356) (lf 4228243499) (lf 4228243499)) (node (lf 135804653084887) (lf 128657893703776) (lf 135804653084887) (lf 135804653084887)) (node (lf 13577312605488510992464) (lf 8191291198819703324692) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 963870386419859607) (lf 128653061865496) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 135802505322647) (lf 8855392017465150701620) (lf 135802505322647) (lf 135802505322647)) (node (lf 999919527894007962) (lf 9150611997831264501844) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1711431637323710524) (lf 6494019610548032061466) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 88521223397517) (lf 126454307012636) (lf 88521223397517) (lf 88521223397517)) (node (lf 1459212463857246212) (lf 8634112154473037873206) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 15772475619) (lf 7674476113383164837896) (lf 15772475619) (lf 15772475619)) (node (lf 3195179) (lf 7674638261661448142890) (lf 3195179) (lf 3195179))) (node (node (lf 10846928735012546469922) (lf 112161460944936) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14027448523) (lf 126458065109076) (lf 14027448523) (lf 14027448523)) (node (lf 1117020816129425576) (lf 7010483400919983849484) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3408215) (lf 8191291226307494019142) (lf 3408215) (lf 3408215)))) (node (node (node (lf 3288473609) (lf 7822122132363240767512) (lf 3288473609) (lf 3288473609)) (node (lf 62125695688745) (lf 9150593961442522431532) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798001593970114710) (lf 8486457149184428113996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974947) (lf 8191075027137100775446) (lf 974947) (lf 974947))) (node (node (lf 48930482233353) (lf 8486457120597125791768) (lf 48930482233353) (lf 48930482233353)) (node (lf 8120606745) (lf 9150611980239078457396) (lf 8120606745) (lf 8120606745)) (node (lf 6510338127) (lf 8855473100950141190230) (lf 6510338127) (lf 6510338127)) (node (lf 3514795) (lf 8781650062872800903194) (lf 3514795) (lf 3514795))) (node (node (lf 4228112407) (lf 8265060165114212745244) (lf 4228112407) (lf 4228112407)) (node (lf 127008023109831) (lf 116560715481146) (lf 127008023109831) (lf 127008023109831)) (node (lf 127558718603460) (lf 8560009900915381501960) (lf 127558718603460) (lf 127558718603460)) (node (lf 3473717) (lf 7305793455477668479024) (lf 3473717) (lf 3473717))) (node (node (lf 57727649128487) (lf 8265096200508301541416) (lf 57727649128487) (lf 57727649128487)) (node (lf 12396716473473078771728) (lf 136354072559706) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 130857656139946) (lf 7969885229540465754124) (lf 130857656139946) (lf 130857656139946)) (node (lf 3473761) (lf 8781695128555888640080) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 9740061028098951421956) (lf 3162479) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 58827026571307) (lf 8855274919476792344620) (lf 58827026571307) (lf 58827026571307)) (node (lf 1761491) (lf 125358016593996) (lf 1761491) (lf 1761491)) (node (lf 7449960527) (lf 7305631310497920057364) (lf 7449960527) (lf 7449960527))) (node (node (lf 29139004497941) (lf 9150359763266782461976) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080961229026295952) (lf 112162266251316) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709622493337) (lf 8634103159368411021388) (lf 123709622493337) (lf 123709622493337)) (node (lf 8121147479) (lf 8560145016600784257046) (lf 8121147479) (lf 8121147479))) (node (node (lf 32437673631771) (lf 8855193845887406506012) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124085) (lf 112162400469046) (lf 4094124085) (lf 4094124085)) (node (lf 53332690051161) (lf 8855473106447699329120) (lf 53332690051161) (lf 53332690051161)) (node (lf 3227925) (lf 8781532972581023940640) (lf 3227925) (lf 3227925))) (node (node (lf 10625756950164884652048) (lf 8634085118581622439964) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535388921925) (lf 8855464078357723643962) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076843046387410583718) (lf 5903624713299868942348) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178821) (lf 8191246185913173721150) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9887797121271134814221) (lf 3375481) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 11068532865974057410602) (lf 123156845821996) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 117112082825364) (lf 126458199326806) (lf 117112082825364) (lf 117112082825364)) (node (lf 1080995317645164718) (lf 8781442893991406600212) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 47832447000599) (lf 8855256894083166552088) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 136351522422836) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 8486484175180238897236) (lf 50033349713947) (lf 50033349713947)) (node (lf 8121032793) (lf 8560226081394077073430) (lf 8121032793) (lf 8121032793))) (node (node (lf 18143888236557) (lf 8855256896282189807644) (lf 18143888236557) (lf 18143888236557)) (node (lf 1630405) (lf 8043735279319965663286) (lf 1630405) (lf 1630405)) (node (lf 123709622460577) (lf 972865488294707232) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178785) (lf 7969786164642314584102) (lf 3178785) (lf 3178785))) (node (node (lf 12148121769) (lf 7822257249148155150376) (lf 12148121769) (lf 12148121769)) (node (lf 114362968211596) (lf 117661435084876) (lf 114362968211596) (lf 114362968211596)) (node (lf 132506789404901) (lf 7305586270103599759372) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211601) (lf 8191291225207982391364) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1433745) (lf 3359103) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 9150539918246993887276) (lf 7449600047) (lf 7449600047)) (node (lf 122609976631495) (lf 128658162139236) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507192074449) (lf 8781623037976501747732) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13745439023113) (lf 116558433779736) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107989974220161174) (lf 9150548929844295155764) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6241869853) (lf 8855491114249139077204) (lf 6241869853) (lf 6241869853)) (node (lf 210014640521278) (lf 8191210137324945391642) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 87971467575444) (lf 112160655638556) (lf 87971467575444) (lf 87971467575444)) (node (lf 15369674949) (lf 1523770) (lf 15369674949) (lf 15369674949)) (node (lf 59930430972003) (lf 7674512142180183867400) (lf 59930430972003) (lf 59930430972003)) (node (lf 3391789) (lf 7674737340853250474026) (lf 3391789) (lf 3391789))) (node (node (lf 10847144912193109418018) (lf 123156577386536) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13893198023) (lf 119861129461846) (lf 13893198023) (lf 13893198023)) (node (lf 61030211084387) (lf 8191075021639542636556) (lf 61030211084387) (lf 61030211084387)) (node (lf 3359067) (lf 8781623065464292442182) (lf 3359067) (lf 3359067)))) (node (node (node (lf 5436219409) (lf 8855139800492854706200) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795126824) (lf 8634112148975479734316) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 48934106603545) (lf 8043744298613848326220) (lf 48934106603545) (lf 48934106603545)) (node (lf 679987) (lf 8191102048734865047574) (lf 679987) (lf 679987))) (node (node (lf 84122774184073) (lf 8265105198911463276568) (lf 84122774184073) (lf 84122774184073)) (node (lf 11511308763640348606488) (lf 8855491096656953032756) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 6376054863) (lf 9150666042126304673878) (lf 6376054863) (lf 6376054863)) (node (lf 3227913) (lf 7231916398394055458848) (lf 3227913) (lf 3227913))) (node (node (lf 10805829783) (lf 8855355975473992138780) (lf 10805829783) (lf 10805829783)) (node (lf 58829979639883) (lf 125356808634426) (lf 58829979639883) (lf 58829979639883)) (node (lf 57731273252903) (lf 7969786148149640167432) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178809) (lf 7969885249331675054128) (lf 3178809) (lf 3178809))) (node (node (lf 3288670217) (lf 8486529186987256873000) (lf 3288670217) (lf 3288670217)) (node (lf 123709085556881) (lf 131956428636256) (lf 123709085556881) (lf 123709085556881)) (node (lf 7315742821) (lf 8781587004781436207116) (lf 7315742821) (lf 7315742821)) (lf 3391845)))) (node (node (node (node (lf 1188972293469110281) (lf 3375473) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 10994736881380318601250) (lf 117659287601196) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 48933972254741) (lf 136353133035596) (lf 48933972254741) (lf 48933972254741)) (node (lf 110620845065368920025317422) (lf 8560009907512451268628) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 83417800140907063963435012) (lf 8043591147639215128600) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959857203) (lf 123157382692916) (lf 3959857203) (lf 3959857203)) (node (lf 1008925627905638552) (lf 8855473095452583051340) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 974903) (lf 7674728322658879438870) (lf 974903) (lf 974903))) (node (node (lf 10404224882845128286226) (lf 7895981168451274506268) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4094074909) (lf 123157516910646) (lf 4094074909) (lf 4094074909)) (node (lf 53332287299617) (lf 8855473108646722584676) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227927) (lf 8560181050895361425440) (lf 3227927) (lf 3227927))) (node (node (lf 123705863954589) (lf 8855464061865049227292) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535388872717) (lf 9150666026733141884986) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454243941) (lf 7010429357724455305228) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211591) (lf 7969930293024530235454) (lf 3211591) (lf 3211591)))) (node (node (node (lf 112711552966797) (lf 3473785) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686285) (lf 136350985551916) (lf 11879686285) (lf 11879686285)) (node (lf 52232775721031) (lf 123159932829786) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129856946257) (lf 7305793440084505690132) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10256777044239291965458) (lf 1245208) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 3691307031) (lf 8633995059783214399540) (lf 3691307031) (lf 3691307031)) (node (lf 12765561280206010400794) (lf 8412724220483030745172) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 136905775456473) (lf 8781623039076013375510) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 33537051025429) (lf 8855274910680699322396) (lf 33537051025429) (lf 33537051025429)) (node (lf 1663175) (lf 8486466144289054965814) (lf 1663175) (lf 1663175)) (node (lf 1859683) (lf 936853183950094398) (lf 1859683) (lf 1859683)) (node (lf 3293473) (lf 8560145025396877279270) (lf 3293473) (lf 3293473))) (node (node (lf 12081004712) (lf 117659019165736) (lf 12081004712) (lf 12081004712)) (node (lf 6376005711) (lf 126457528238156) (lf 6376005711) (lf 6376005711)) (node (lf 132506789404841) (lf 8191029985643268849676) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342673) (lf 8560262135479863541828) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1695919) (lf 3473791) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 8265123224305089069100) (lf 16040468655) (lf 16040468655)) (node (lf 122609976533143) (lf 131956831289446) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507191877809) (lf 7674539171474529533974) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 48930482233367) (lf 125354526933016) (lf 48930482233367) (lf 48930482233367)) (node (lf 3691421737) (lf 8855419039062914973748) (lf 3691421737) (lf 3691421737)) (node (lf 6241820749) (lf 8486484176279750525014) (lf 6241820749) (lf 6241820749)) (node (lf 1974497) (lf 8781541976481743814682) (lf 1974497) (lf 1974497))) (node (node (lf 1302559) (lf 123155772080156) (lf 1302559) (lf 1302559)) (node (lf 179226167328839) (lf 119859250413626) (lf 179226167328839) (lf 179226167328839)) (node (lf 107598678076773038304280644) (lf 7674521149379438624776) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211569) (lf 8781587021274110623786) (lf 3211569) (lf 3211569))) (node (node (lf 127005875364007) (lf 131952670539816) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040714439) (lf 128657222615126) (lf 16040714439) (lf 16040714439)) (node (lf 13355938164705535475754) (lf 8781415867995595816972) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3490139) (lf 8560262138778398425162) (lf 3490139) (lf 3490139)))) (node (node (node (lf 14026940557) (lf 7895963151853741735960) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914660876304) (lf 9150638997438796218412) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 66526963769429) (lf 8265123241897275113548) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023603) (lf 8781415873493153955862) (lf 2023603) (lf 2023603))) (node (node (lf 119307280507017) (lf 8486511163792654336024) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638576115755) (lf 102266795671606) (lf 34638576115755) (lf 34638576115755)) (node (lf 123710025195679) (lf 9150593986731289870426) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178765) (lf 8781442900588476366880) (lf 3178765) (lf 3178765))) (node (node (lf 12819095707) (lf 8412670146501176623132) (lf 12819095707) (lf 12819095707)) (node (lf 1486246157188972619) (lf 136351925076026) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 128108608643239) (lf 8781505937789120135176) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359035) (lf 7969930285327948841008) (lf 3359035) (lf 3359035))) (node (node (lf 11879653543) (lf 7527082324569524437036) (lf 11879653543) (lf 11879653543)) (node (lf 1008921229322190992) (lf 131956697071716) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7584194637) (lf 8560289126291302236172) (lf 7584194637) (lf 7584194637)) (lf 3359079))))) (node (node (node (node (node (lf 286739) (lf 3309929) (lf 286739) (lf 286739)) (node (lf 128104447402121) (lf 7527091331768779194412) (lf 128104447402121) (lf 128104447402121)) (node (lf 5839167571) (lf 131957099724906) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 8781325800401094754324) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 6862963498122637312024) (lf 14027071633) (lf 14027071633)) (node (lf 132503030833321) (lf 9150404814656219037748) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709622509781) (lf 9150566957436944203852) (lf 123709622509781) (lf 123709622509781)) (node (lf 991349) (lf 7969786155846221561878) (lf 991349) (lf 991349))) (node (node (lf 720660063086346376) (lf 9150620972045170425880) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015911276715) (lf 119858981978166) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008928926708973774) (lf 8855491117547673960538) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3326221) (lf 8191210140623480274976) (lf 3326221) (lf 3326221))) (node (node (lf 8191210140627843104918) (lf 9150548916650155622428) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15772262603) (lf 8634031091878768312378) (lf 15772262603) (lf 15772262603)) (node (lf 127008828350631) (lf 8560262102494514708488) (lf 127008828350631) (lf 127008828350631)) (node (lf 3522875) (lf 8781623053369664536624) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11275534473) (lf 3506545) (lf 11275534473) (lf 11275534473)) (node (lf 102266259734699) (lf 128654404042796) (lf 102266259734699) (lf 102266259734699)) (node (lf 102762974726246480931749908) (lf 126458065109076) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192058031) (lf 7969759133148945661972) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 98966516727957) (lf 7527091320773662916632) (lf 98966516727957) (lf 98966516727957)) (node (lf 102266796671155) (lf 136351522422836) (lf 102266796671155) (lf 102266796671155)) (node (lf 1794139) (lf 8043744303011894837332) (lf 1794139) (lf 1794139)) (node (lf 16712130743) (lf 7969885235038023893014) (lf 16712130743) (lf 16712130743))) (node (node (lf 120409073901723) (lf 7822230220953321111580) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911309487) (lf 136351656640566) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025179345) (lf 8855491124144743727206) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244315) (lf 8781587015776552484896) (lf 3244315) (lf 3244315))) (node (node (lf 123705863905425) (lf 9150666010240467468316) (lf 123705863905425) (lf 123705863905425)) (node (lf 114912724082885) (lf 1835104) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642341) (lf 7969660049559096819724) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162443) (lf 8560262132181328658494) (lf 3162443) (lf 3162443)))) (node (node (node (lf 385041) (lf 3375485) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 8633995055385167888428) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151126) (lf 136354072559706) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129722695729) (lf 8781541973183208931348) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 100066162573463) (lf 123155503644696) (lf 100066162573463) (lf 100066162573463)) (node (lf 100617327796375) (lf 8412670159695316156468) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060489244826) (lf 8486529211176512684116) (lf 122060489244826) (lf 122060489244826)) (node (lf 893021) (lf 7305631313796454940698) (lf 893021) (lf 893021))) (node (node (lf 85837127663780156267462668) (lf 119857237147676) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1017928978064261316) (lf 9150593966940080570422) (lf 1017928978064261316) (lf 1017928978064261316)) (node (lf 15504023779) (lf 5903588682303826657288) (lf 15504023779) (lf 15504023779)) (node (lf 3260711) (lf 7010555475006696325162) (lf 3260711) (lf 3260711))) (node (node (lf 56627600613411) (lf 128654135607336) (lf 56627600613411) (lf 56627600613411)) (node (lf 6375989319) (lf 119860995244116) (lf 6375989319) (lf 6375989319)) (node (lf 136905372803241) (lf 8781343810401557757964) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490133) (lf 8191264204709729747014) (lf 3490133) (lf 3490133)))) (node (node (node (lf 3288473613) (lf 6862891440528599253016) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 8412724198492798189612) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061571222) (lf 8043735291414593568844) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1085498367650955440) (lf 7305631311597431685142) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1677893641) (lf 9150503878454858579992) (lf 1677893641) (lf 1677893641)) (node (lf 8120623129) (lf 9150593965840568942644) (lf 8120623129) (lf 8120623129)) (node (lf 6510338139) (lf 9150593984532266614870) (lf 6510338139) (lf 6510338139)) (node (lf 3350935) (lf 8560262112390119358490) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 136349911810076) (lf 2080595991) (lf 2080595991)) (node (lf 14430101703) (lf 131953878499386) (lf 14430101703) (lf 14430101703)) (node (lf 15638241507) (lf 7010483398720960593928) (lf 15638241507) (lf 15638241507)) (node (lf 3375413) (lf 7674701315354766327856) (lf 3375413) (lf 3375413))) (node (node (lf 1384489) (lf 8633995053186144632872) (lf 1384489) (lf 1384489)) (node (lf 62128917192781) (lf 126458467762266) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407411765419) (lf 8191210129628363997196) (lf 131407411765419) (lf 131407411765419)) (node (lf 3375457) (lf 8781623070961850581072) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1409392645) (lf 3441003) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289417) (lf 9150404810258172526636) (lf 128104984289417) (lf 128104984289417)) (node (lf 14698586323) (lf 117661435084876) (lf 14698586323) (lf 14698586323)) (node (lf 7584211023) (lf 6125039689778361270292) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812111379) (lf 8043555118842196099096) (lf 1812111379) (lf 1812111379)) (node (lf 1080961229026328744) (lf 8412553066105004310580) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123709622509721) (lf 8855446073854818779212) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023543) (lf 7674701301061115166742) (lf 2023543) (lf 2023543))) (node (node (lf 972865490711134344) (lf 92369446043676) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 104466155454618) (lf 128655075131446) (lf 104466155454618) (lf 104466155454618)) (node (lf 1008928926440472734) (lf 8855464099248444571744) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260687) (lf 7969876233336327274528) (lf 3260687) (lf 3260687))) (node (node (lf 53328528744465) (lf 9150566931048665137180) (lf 53328528744465) (lf 53328528744465)) (node (lf 15772377291) (lf 8412724206189379584058) (lf 15772377291) (lf 15772377291)) (node (lf 9076870068535266394310) (lf 8781695088973470040072) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309887) (lf 7305793463174249873470) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9887652997286160605188) (lf 3473779) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1417261) (lf 116559775957036) (lf 1417261) (lf 1417261)) (node (lf 118761551708356) (lf 119861129461846) (lf 118761551708356) (lf 118761551708356)) (node (lf 1080995317913796782) (lf 7305703368091958116372) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 954862087519273109) (lf 8264961083723387158552) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11363716799950764785684) (lf 123157382692916) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 51133398212635) (lf 9150548947436481200212) (lf 51133398212635) (lf 51133398212635)) (node (lf 1117028512710705334) (lf 8781559988681230073878) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 119859250970779) (lf 8855247889082935050268) (lf 119859250970779) (lf 119859250970779)) (node (lf 105015844126878) (lf 8412634131997808754742) (lf 105015844126878) (lf 105015844126878)) (node (lf 123710025113761) (lf 666609718516678668) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440925) (lf 8560289137286418513952) (lf 3440925) (lf 3440925))) (node (node (lf 1008894837687255184) (lf 8043591156435308150824) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 936861435992506508) (lf 1966192) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13282196226605860044900) (lf 5903633720499123699724) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457357) (lf 8781695118660283990078) (lf 3457357) (lf 3457357)))) (node (node (node (lf 647215) (lf 3473789) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 8486457131592242069548) (lf 7449468971) (lf 7449468971)) (node (lf 122610110881943) (lf 131956428636256) (lf 122610110881943) (lf 122610110881943)) (node (lf 13577312605488510992432) (lf 8781587009179482718228) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 117659959279767) (lf 131951596797976) (lf 117659959279767) (lf 117659959279767)) (node (lf 135801968320663) (lf 9150539922645040398388) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321755) (lf 8634112170965712289876) (lf 6510321755) (lf 6510321755)) (node (lf 7449862207) (lf 7305703371390492999706) (lf 7449862207) (lf 7449862207))) (node (node (lf 86322065875085) (lf 128653330300956) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459221259950268420) (lf 8855491097756464660534) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 1892579) (lf 5534689829625983565832) (lf 1892579) (lf 1892579)) (node (lf 3244331) (lf 7969786166841337839658) (lf 3244331) (lf 3244331))) (node (node (lf 10847144907794660253730) (lf 116559507521576) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14027448519) (lf 128657088397396) (lf 14027448519) (lf 14027448519)) (node (lf 1117024664621465768) (lf 7305631306099873546252) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3424599) (lf 8781587036667273412678) (lf 3424599) (lf 3424599)))) (node (node (node (lf 5435957257) (lf 8264843990133075312664) (lf 5435957257) (lf 5435957257)) (node (lf 62125695672361) (lf 8634103141776224976940) (lf 62125695672361) (lf 62125695672361)) (node (lf 1777753) (lf 8634031101774372962380) (lf 1777753) (lf 1777753)) (node (lf 974931) (lf 8560009908611962896406) (lf 974931) (lf 974931))) (node (node (lf 5972959257) (lf 8855392002071987912728) (lf 5972959257) (lf 5972959257)) (node (lf 8120508441) (lf 8634112153373526245428) (lf 8120508441) (lf 8120508441)) (node (lf 6510338079) (lf 9150621006130030886998) (lf 6510338079) (lf 6510338079)) (node (lf 3383707) (lf 6494019613846566944800) (lf 3383707) (lf 3383707))) (node (node (lf 6375596055) (lf 8412634117704157593628) (lf 6375596055) (lf 6375596055)) (node (lf 126458200178887) (lf 117660227125306) (lf 126458200178887) (lf 126458200178887)) (node (lf 1892455) (lf 6494001586253917896712) (lf 1892455) (lf 1892455)) (node (lf 3506485) (lf 7969876242132420296752) (lf 3506485) (lf 3506485))) (node (node (lf 2751782921) (lf 8412670153098246389800) (lf 2751782921) (lf 2751782921)) (node (lf 123709085573325) (lf 125359358771296) (lf 123709085573325) (lf 123709085573325)) (node (lf 129207784521898) (lf 8781541968785162420236) (lf 129207784521898) (lf 129207784521898)) (node (lf 3490145) (lf 8560289168072744091736) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1188963496839159812) (lf 3285391) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 58827831877675) (lf 1409068) (lf 58827831877675) (lf 58827831877675)) (node (lf 1794259) (lf 126457528238156) (lf 1794259) (lf 1794259)) (node (lf 7449960495) (lf 7674566191972782178324) (lf 7449960495) (lf 7449960495))) (node (node (lf 46731190542357) (lf 98966247473176) (lf 46731190542357) (lf 46731190542357)) (node (lf 1080961228892078224) (lf 116560312827956) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 136903762026649) (lf 8855464088253328293964) (lf 136903762026649) (lf 136903762026649)) (node (lf 8121147447) (lf 8781505945485701529622) (lf 8121147447) (lf 8121147447))) (node (node (lf 32437539397651) (lf 6641602571436743295004) (lf 32437539397651) (lf 32437539397651)) (node (lf 4094124077) (lf 116560447045686) (lf 4094124077) (lf 4094124077)) (node (lf 53332690018385) (lf 9150621011627589025888) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277077) (lf 7674737335355692335136) (lf 3277077) (lf 3277077))) (node (node (lf 10625756950164884619280) (lf 9150593952646429409308) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 51132727140427) (lf 9150611983537613340730) (lf 51132727140427) (lf 51132727140427)) (node (lf 9076870068535266164902) (lf 6124985642184786214924) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195205) (lf 8560181067388035842110) (lf 3195205) (lf 3195205)))) (node (node (node (lf 95118293082253) (lf 3408249) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068532865973856059404) (lf 125355869110316) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 118761551593620) (lf 128657222615126) (lf 118761551593620) (lf 118761551593620)) (node (lf 1076488969238724782) (lf 7969849205141493235732) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10256632915856673923090) (lf 102264782405656) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 3691405335) (lf 7822338320538517733428) (lf 3691405335) (lf 3691405335)) (node (lf 12765570287955625001034) (lf 8634058127770183745620) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 13872496543863466164312) (lf 8781587010278994346006) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 33537319477275) (lf 102265050841116) (lf 33537319477275) (lf 33537319477275)) (node (lf 1663173) (lf 8265096208204882935862) (lf 1663173) (lf 1663173)) (node (lf 15101272225) (lf 1044923082332766240) (lf 15101272225) (lf 15101272225)) (node (lf 3211553) (lf 8560081975002093977638) (lf 3211553) (lf 3211553))) (node (node (lf 15369347241) (lf 1376296) (lf 15369347241) (lf 15369347241)) (node (lf 1695823) (lf 119860458373196) (lf 1695823) (lf 1695823)) (node (lf 136904835916005) (lf 7453160222693544607756) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244369) (lf 8560226106682844512324) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 8043744281021662281772) (lf 11879702699) (lf 11879702699)) (node (lf 122609976631447) (lf 131956697071716) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507192074417) (lf 8781650059574266019860) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1677910037) (lf 117657945423896) (lf 1677910037) (lf 1677910037)) (node (lf 1107986125593821334) (lf 8265123228703135580212) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321749) (lf 9150639019429028773972) (lf 6510321749) (lf 6510321749)) (node (lf 210014103650366) (lf 8781532969282489057306) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 87971467575436) (lf 116558702215196) (lf 87971467575436) (lf 87971467575436)) (node (lf 125908377247941) (lf 112162668904506) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731139264581) (lf 7969660047360073564168) (lf 57731139264581) (lf 57731139264581)) (node (lf 3457325) (lf 7969885246033140170794) (lf 3457325) (lf 3457325))) (node (node (lf 100617059377319) (lf 125355600674856) (lf 100617059377319) (lf 100617059377319)) (node (lf 14966972619) (lf 123159664394326) (lf 14966972619) (lf 14966972619)) (node (lf 61030076801099) (lf 8781370831999322030092) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391835) (lf 8781650087062056714310) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9731940489) (lf 6641584554839210524696) (lf 9731940489) (lf 9731940489)) (node (lf 91882494582086001678942224) (lf 8855473077860397006892) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526963769431) (lf 8265105227498765598796) (lf 66526963769431) (lf 66526963769431)) (node (lf 13651122103079349665842) (lf 6494019608349008805910) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 119307280507029) (lf 8265123213309972791320) (lf 119307280507029) (lf 119307280507029)) (node (lf 1405189058061467672) (lf 9150639001836842729524) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 105784551419033653416149022) (lf 8412724223781565628506) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260681) (lf 7305703374689027883040) (lf 3260681) (lf 3260681))) (node (node (lf 12819112095) (lf 9150503880653881835548) (lf 12819112095) (lf 12819112095)) (node (lf 1486237360290627659) (lf 126456320278586) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 61029808136231) (lf 8560081958509419560968) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227961) (lf 8191246178216592326704) (lf 3227961) (lf 3227961))) (node (node (lf 7046832169) (lf 8855464068462118993960) (lf 7046832169) (lf 7046832169)) (node (lf 132505178579089) (lf 136354475212896) (lf 132505178579089) (lf 132505178579089)) (node (lf 7315742797) (lf 8191327223218675843084) (lf 7315742797) (lf 7315742797)) (lf 3424613)))) (node (node (node (node (lf 92919001391241) (lf 3408241) (lf 92919001391241) (lf 92919001391241)) (node (lf 102816082665643) (lf 119858310889516) (lf 102816082665643) (lf 102816082665643)) (node (lf 51132995510293) (lf 117661971955796) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192090855) (lf 8781370836397368541204) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 99516339658901) (lf 8264952076524132401176) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959873587) (lf 125356405981236) (lf 3959873587) (lf 3959873587)) (node (lf 9150593986187843240088) (lf 9150621000632472748108) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 7986798679) (lf 8191237156723686408214) (lf 7986798679) (lf 7986798679))) (node (node (lf 10404369013426501148690) (lf 8043555121041219354652) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4094009373) (lf 125356540198966) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 9150621013826612281444) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277079) (lf 8781541979780278698016) (lf 3277079) (lf 3277079))) (node (node (lf 123705863954585) (lf 9150611967044938924060) (lf 123705863954585) (lf 123705863954585)) (node (lf 100344827939109294114947140) (lf 1671244) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500755045) (lf 7231790286609372577804) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227975) (lf 8191291221909447508030) (lf 3227975) (lf 3227975)))) (node (node (node (lf 94568470151309) (lf 3506553) (lf 94568470151309) (lf 94568470151309)) (node (lf 96768634470540) (lf 7822338316140471222316) (lf 96768634470540) (lf 96768634470540)) (node (lf 52232775720983) (lf 125358956118106) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129856913489) (lf 8191237155624174780436) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985504407) (lf 112160387203096) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307581975) (lf 8855355988668131672116) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 8486511196778003169364) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712016089) (lf 8560289131788860375062) (lf 16712016089) (lf 16712016089))) (node (node (lf 18143888187405) (lf 1277980) (lf 18143888187405) (lf 18143888187405)) (node (lf 1728711) (lf 8486484158687564480566) (lf 1728711) (lf 1728711)) (node (lf 6913040483) (lf 999903578733396030) (lf 6913040483) (lf 6913040483)) (node (lf 3326241) (lf 8191327237512327004198) (lf 3326241) (lf 3326241))) (node (node (lf 15302230184) (lf 119858042454056) (lf 15302230184) (lf 15302230184)) (node (lf 7449747535) (lf 128656551526476) (lf 7449747535) (lf 7449747535)) (node (lf 136904835915945) (lf 8781325796003048243212) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375445) (lf 8781623064364780814404) (lf 3375445) (lf 3375445)))) (node (node (node (lf 113261375897744) (lf 3506559) (lf 113261375897744) (lf 113261375897744)) (node (lf 11745452199) (lf 8412697176895033917484) (lf 11745452199) (lf 11745452199)) (node (lf 135804653068439) (lf 136354877866086) (lf 135804653068439) (lf 135804653068439)) (node (lf 16175145169) (lf 8191048005539336503318) (lf 16175145169) (lf 16175145169))) (node (node (lf 1677910025) (lf 126454038577176) (lf 1677910025) (lf 1677910025)) (node (lf 3691421721) (lf 9150566944242804670516) (lf 3691421721) (lf 3691421721)) (node (lf 6241820701) (lf 8855419057754612645974) (lf 6241820701) (lf 6241820701)) (node (lf 16644964576) (lf 8781559990880253329434) (lf 16644964576) (lf 16644964576))) (node (node (lf 2214846491) (lf 125354795368476) (lf 2214846491) (lf 2214846491)) (node (lf 179227241070663) (lf 123157785346106) (lf 179227241070663) (lf 179227241070663)) (node (lf 13134604257418583777378) (lf 7969669054559328321544) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3244337) (lf 8191327239711350259754) (lf 3244337) (lf 3244337))) (node (node (lf 100067236446375) (lf 136350717116456) (lf 100067236446375) (lf 100067236446375)) (node (lf 16040845519) (lf 131955757547606) (lf 16040845519) (lf 16040845519)) (node (lf 13355938164705535279146) (lf 7010555458514021908492) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3211615) (lf 8781623067663315697738) (lf 3211615) (lf 3211615)))) (node (node (node (lf 10805715081) (lf 8264898033328603856920) (lf 10805715081) (lf 10805715081)) (node (lf 97318524526761) (lf 9150666019036560490540) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332287332377) (lf 8412697194487219961932) (lf 53332287332377) (lf 53332287332377)) (node (lf 1859795) (lf 7010555464011580047382) (lf 1859795) (lf 1859795))) (node (node (lf 88520954912905) (lf 9150593950447406153752) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576050203) (lf 1490998) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025162959) (lf 8855464095949909688410) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195149) (lf 7231979448788838760480) (lf 3195149) (lf 3195149))) (node (node (lf 14966579355) (lf 8486457122796149047324) (lf 14966579355) (lf 14966579355)) (node (lf 13893214411) (lf 8412634134196832010298) (lf 13893214411) (lf 13893214411)) (node (lf 131407277777095) (lf 7453367386077380771848) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391803) (lf 8191291214212866113584) (lf 3391803) (lf 3391803))) (node (node (lf 11342766217) (lf 7822230229749414133804) (lf 11342766217) (lf 11342766217)) (node (lf 1080978823360118928) (lf 136354743648356) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7584194605) (lf 5903633724897170210836) (lf 7584194605) (lf 7584194605)) (lf 3408231))))) (node (node (node (node (node (lf 872488965) (lf 3342697) (lf 872488965) (lf 872488965)) (node (lf 11879653513) (lf 7822239236948668891180) (lf 11879653513) (lf 11879653513)) (node (lf 6107603027) (lf 136355146301546) (lf 6107603027) (lf 6107603027)) (node (lf 62129856929895) (lf 6125012668180596998164) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14027202705) (lf 94568200896536) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833297) (lf 102266661453876) (lf 132503030833297) (lf 132503030833297)) (node (lf 136903762043093) (lf 8412724216084984234060) (lf 136903762043093) (lf 136903762043093)) (node (lf 958565) (lf 8781442895090918227990) (lf 958565) (lf 958565))) (node (node (lf 7969714099905612644488) (lf 8855491081263790243864) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015911211163) (lf 123157516910646) (lf 105015911211163) (lf 105015911211163)) (node (lf 8265145767599913156766) (lf 9150639022727563657306) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3162383) (lf 8560145022098342395936) (lf 3162383) (lf 3162383))) (node (node (lf 1318945) (lf 8265123215508996046876) (lf 1318945) (lf 1318945)) (node (lf 129207314784459) (lf 8855392020763685584954) (lf 129207314784459) (lf 129207314784459)) (node (lf 135805726941351) (lf 8781623031379431981064) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162431) (lf 8560289146082511536176) (lf 3162431) (lf 3162431)))) (node (node (node (lf 92369178460297) (lf 3359091) (lf 92369178460297) (lf 92369178460297)) (node (lf 128654538801323) (lf 131952938975276) (lf 128654538801323) (lf 128654538801323)) (node (lf 102762974726248130400518164) (lf 128657088397396) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 131407411994831) (lf 8781415872393642328084) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 116558702772373) (lf 7822239225953552613400) (lf 116558702772373) (lf 116558702772373)) (node (lf 1482805) (lf 112162266251316) (lf 1482805) (lf 1482805)) (node (lf 52233044189259) (lf 8265105231896812109908) (lf 52233044189259) (lf 52233044189259)) (node (lf 16577781975) (lf 8191246163922941165590) (lf 16577781975) (lf 16577781975))) (node (node (lf 102265185861787) (lf 8264952078723155656732) (lf 102265185861787) (lf 102265185861787)) (node (lf 105015911309471) (lf 7822338321638029361206) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321433) (lf 9150639029324633423974) (lf 15101321433) (lf 15101321433)) (node (lf 3277083) (lf 8191327234213792120864) (lf 3277083) (lf 3277083))) (node (node (lf 1008894837821505688) (lf 94569274638376) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 114912724082829) (lf 1867876) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454227497) (lf 8191020978444014092300) (lf 62129454227497) (lf 62129454227497)) (node (lf 3195211) (lf 8781623061066245931070) (lf 3195211) (lf 3195211)))) (node (node (node (lf 647185) (lf 3391869) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 8855355984270085161004) (lf 7449485359) (lf 7449485359)) (node (lf 122610110882003) (lf 125359358771296) (lf 122610110882003) (lf 122610110882003)) (node (lf 62129722499121) (lf 7674755343157132083220) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117658348617879) (lf 125354526933016) (lf 117658348617879) (lf 117658348617879)) (node (lf 105015642742935) (lf 8486457135990288580660) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489179290) (lf 8634103163766457532500) (lf 122060489179290) (lf 122060489179290)) (node (lf 892989) (lf 7674566195271317061658) (lf 892989) (lf 892989))) (node (node (lf 85837127663781805736230924) (lf 123155772080156) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 8855464076158700388406) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 7231754255613330292744) (lf 15772459235) (lf 15772459235)) (node (lf 3309863) (lf 7231916403891613597738) (lf 3309863) (lf 3309863))) (node (node (lf 56628003282983) (lf 131952670539816) (lf 56628003282983) (lf 56628003282983)) (node (lf 7449731143) (lf 123159530176596) (lf 7449731143) (lf 7449731143)) (node (lf 1117024664621465828) (lf 6125039685380314759180) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3539285) (lf 8781560015069509140550) (lf 3539285) (lf 3539285)))) (node (node (node (lf 5435957261) (lf 85772107743256) (lf 5435957261) (lf 5435957261)) (node (lf 16040583343) (lf 8634085127377715462188) (lf 16040583343) (lf 16040583343)) (node (lf 9076770979996205891734) (lf 8265096220299510841420) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958563) (lf 7674566193072293806102) (lf 958563) (lf 958563))) (node (node (lf 5972893717) (lf 8043735262827291246616) (lf 5972893717) (lf 5972893717)) (node (lf 3557105689) (lf 8634103146174271488052) (lf 3557105689) (lf 3557105689)) (node (lf 53332690001999) (lf 9150611998930776129622) (lf 53332690001999) (lf 53332690001999)) (node (lf 3449251) (lf 8781623041275036631066) (lf 3449251) (lf 3449251))) (node (node (lf 4228112411) (lf 7822338307344378200092) (lf 4228112411) (lf 4228112411)) (node (lf 15503843527) (lf 136351925076026) (lf 15503843527) (lf 15503843527)) (node (lf 15369789637) (lf 7969714090555602108424) (lf 15369789637) (lf 15369789637)) (node (lf 3391797) (lf 7969849220534656024624) (lf 3391797) (lf 3391797))) (node (node (lf 3288670247) (lf 7896161319033439420456) (lf 3288670247) (lf 3288670247)) (node (lf 12396644407632502292496) (lf 128657491050586) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 129207851638955) (lf 8781505939988143390732) (lf 129207851638955) (lf 129207851638955)) (node (lf 3408225) (lf 8560289163674697580624) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 4630618117) (lf 3457387) (lf 4630618117) (lf 4630618117)) (node (lf 1044931881915957384) (lf 102266124582956) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1745107) (lf 119860458373196) (lf 1745107) (lf 1745107)) (node (lf 7584210991) (lf 7010483405318030360596) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812127763) (lf 8264916047727113371672) (lf 1812127763) (lf 1812127763)) (node (lf 8855234388183685070992) (lf 8633913994989921583156) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 136903762043033) (lf 9150593979034708475980) (lf 136903762043033) (lf 136903762043033)) (node (lf 991351) (lf 7969849206241004863510) (lf 991351) (lf 991351))) (node (node (lf 972865490711117960) (lf 7822176177757792567324) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 104466155389082) (lf 131953610063926) (lf 104466155389082) (lf 104466155389082)) (node (lf 1004422578034032798) (lf 9150612004428334268512) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3293455) (lf 8191237162221244547104) (lf 3293455) (lf 3293455))) (node (node (lf 10625473221738958618640) (lf 8412724189696705167388) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1053962173398221003) (lf 8855446063959214129210) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 9076870068535266394278) (lf 5534689831825006821388) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3350935) (lf 8781532989073698357310) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9887797112474236461060) (lf 3506547) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 33538393350187) (lf 117659287601196) (lf 33538393350187) (lf 33538393350187)) (node (lf 118761551708308) (lf 123159664394326) (lf 118761551708308) (lf 118761551708308)) (node (lf 8855513644349823500462) (lf 7674638249566820237332) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237015) (lf 8412535036313332006936) (lf 1237015) (lf 1237015)) (node (lf 12148170901) (lf 128654940913716) (lf 12148170901) (lf 12148170901)) (node (lf 52232909905995) (lf 8265123246295321624660) (lf 52232909905995) (lf 52232909905995)) (node (lf 2039929) (lf 7969930271034297679894) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 100066027552796) (lf 1286173) (lf 1286173)) (node (lf 105015575691422) (lf 8633995060882726027318) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101321377) (lf 720652914045222924) (lf 15101321377) (lf 15101321377)) (node (lf 3490077) (lf 8781650066171335786528) (lf 3490077) (lf 3490077))) (node (node (lf 2886000675) (lf 100066832859176) (lf 2886000675) (lf 2886000675)) (node (lf 114362968260748) (lf 2031736) (lf 114362968260748) (lf 114362968260748)) (node (lf 13282196222757368004648) (lf 6493929530858903093260) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490125) (lf 8781541999571487998020) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1216014783430770704) (lf 3506557) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 4228243495) (lf 8634031084182186917932) (lf 4228243495) (lf 4228243495)) (node (lf 135804250415303) (lf 136354475212896) (lf 135804250415303) (lf 135804250415303)) (node (lf 13577312605488510795824) (lf 8191327227616722354196) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1253401) (lf 136349643374616) (lf 1253401) (lf 1253401)) (node (lf 855784546461073558) (lf 8043744285419708792884) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6241869909) (lf 8855473099850629562452) (lf 6241869909) (lf 6241869909)) (node (lf 210014640652382) (lf 7969786158045244817434) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 88521223348365) (lf 131951865233436) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295867589) (lf 9150639002936354357302) (lf 14295867589) (lf 14295867589)) (node (lf 1925347) (lf 5682263782215928414216) (lf 1925347) (lf 1925347)) (node (lf 3260715) (lf 8781505956480817807402) (lf 3260715) (lf 3260715))) (node (node (lf 10847144912192706764834) (lf 117659019165736) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 14966989007) (lf 131955623329876) (lf 14966989007) (lf 14966989007)) (node (lf 1117024664621449384) (lf 7674566187574735667212) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3490135) (lf 8191327255104513048646) (lf 3490135) (lf 3490135)))) (node (node (node (lf 3288604689) (lf 8486204919017992585240) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672337) (lf 8855464070661142249516) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287348821) (lf 8855392030659290234956) (lf 53332287348821) (lf 53332287348821)) (node (lf 811091) (lf 8781370837496880168982) (lf 811091) (lf 811091))) (node (node (lf 5972893705) (lf 9150539907251877609496) (lf 5972893705) (lf 5972893705)) (node (lf 1405152774043533336) (lf 8855473082258443518004) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 6376087639) (lf 8855491115348650704982) (lf 6376087639) (lf 6376087639)) (node (lf 3178761) (lf 8781415878990712094752) (lf 3178761) (lf 3178761))) (node (node (lf 6375858207) (lf 8486421093999130017820) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 119859250413626) (lf 1663051) (lf 1663051)) (node (lf 61029942616135) (lf 7969741112153366380552) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522869) (lf 7453376415266868084784) (lf 3522869) (lf 3522869))) (node (node (lf 7046766631) (lf 8043744278822639026216) (lf 7046766631) (lf 7046766631)) (node (lf 132505178595533) (lf 126458870415456) (lf 132505178595533) (lf 132505178595533)) (node (lf 1071985919098699946) (lf 8191264172823892541452) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3514795) (lf 8781650096957661364312) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1188972292932182020) (lf 3309935) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 10994520702001000833058) (lf 112161729380396) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1744981) (lf 128656551526476) (lf 1744981) (lf 1744981)) (node (lf 7449927759) (lf 7969714097152671875092) (lf 7449927759) (lf 7449927759))) (node (node (lf 46732801155093) (lf 7822230218754297856024) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 117659824472116) (lf 1466419) (lf 1466419)) (node (lf 136904298930329) (lf 9150611993433217990732) (lf 136904298930329) (lf 136904298930329)) (node (lf 974951) (lf 7305793441184017317910) (lf 974951) (lf 974951))) (node (node (lf 50031738724379) (lf 94568469331996) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 117659958689846) (lf 4094124061) (lf 4094124061)) (node (lf 53332690018337) (lf 9150639026026098540640) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162391) (lf 7969885240535582031904) (lf 3162391) (lf 3162391))) (node (node (lf 10625756950164750401552) (lf 8486529180390187106332) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 44535388921869) (lf 9150620990736868098106) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870067985174806694) (lf 6272559594774731063308) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227973) (lf 8781541996272953114686) (lf 3227973) (lf 3227973)))) (node (node (node (lf 112710479126669) (lf 3424633) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686315) (lf 128654404042796) (lf 11879686315) (lf 11879686315)) (node (lf 1761367) (lf 131955757547606) (lf 1761367) (lf 1761367)) (node (lf 1974385) (lf 8191210134026410508308) (lf 1974385) (lf 1974385))) (node (node (lf 10256777031044749778962) (lf 102264782405656) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 4228309031) (lf 8043699249423435006004) (lf 4228309031) (lf 4228309031)) (node (lf 12765570287955625000986) (lf 8855419056655101018196) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 16712130793) (lf 8191327228716233981974) (lf 16712130793) (lf 16712130793))) (node (node (lf 51129505521691) (lf 102265050841116) (lf 51129505521691) (lf 51129505521691)) (node (lf 1728709) (lf 8634031089679745056822) (lf 1728709) (lf 1728709)) (node (lf 15101206689) (lf 1071944680097038368) (lf 15101206689) (lf 15101206689)) (node (lf 3244321) (lf 7969849215037097885734) (lf 3244321) (lf 3244321))) (node (node (lf 15369412777) (lf 112161460944936) (lf 15369412777) (lf 15369412777)) (node (lf 5436465227) (lf 123158993305676) (lf 5436465227) (lf 5436465227)) (node (lf 128108608659625) (lf 7674521151578461880332) (lf 128108608659625) (lf 128108608659625)) (node (lf 3260753) (lf 8781587035567761784900) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1433759) (lf 3408255) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 8265105209906579554348) (lf 11879702695) (lf 11879702695)) (node (lf 118211661586583) (lf 136354743648356) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175194321) (lf 8781695095570539806740) (lf 16175194321) (lf 16175194321))) (node (node (lf 18143619768329) (lf 119856968712216) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989974220062870) (lf 8412697181293080428596) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321741) (lf 9150666041026793046100) (lf 6510321741) (lf 6510321741)) (node (lf 2040049) (lf 7674737332057157451802) (lf 2040049) (lf 2040049))) (node (node (lf 86321998758028) (lf 117658213859356) (lf 86321998758028) (lf 86321998758028)) (node (lf 125358554316997) (lf 116560715481146) (lf 125358554316997) (lf 125358554316997)) (node (lf 59930162520133) (lf 5903633718300100444168) (lf 59930162520133) (lf 59930162520133)) (node (lf 3522861) (lf 8781541985277836836906) (lf 3522861) (lf 3522861))) (node (node (lf 127005338443943) (lf 126455112319016) (lf 127005338443943) (lf 127005338443943)) (node (lf 16040714443) (lf 125358687682646) (lf 16040714443) (lf 16040714443)) (node (lf 61030076604459) (lf 8191102043237306908684) (lf 61030076604459) (lf 61030076604459)) (node (lf 3440987) (lf 8191291228506517274698) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10805715085) (lf 92369177608216) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795126800) (lf 9150620983040286703660) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287348761) (lf 8486466156383682871372) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023651) (lf 7305676347593705472022) (lf 2023651) (lf 2023651))) (node (node (lf 88520954929289) (lf 8855419023669752184856) (lf 88520954929289) (lf 88520954929289)) (node (lf 1531963) (lf 9150666023434607001652) (lf 1531963) (lf 1531963)) (node (lf 123710025195735) (lf 8634085152666482901082) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293449) (lf 7674638256163890004000) (lf 3293449) (lf 3293449))) (node (node (lf 14966595743) (lf 8043735265026314502172) (lf 14966595743) (lf 14966595743)) (node (lf 1486246156383649867) (lf 128655343566906) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 108203214782563847118798918) (lf 7969849198544423469064) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277113) (lf 8781541988576371720240) (lf 3277113) (lf 3277113))) (node (node (lf 57727649128457) (lf 8855473075661373751336) (lf 57727649128457) (lf 57727649128457)) (node (lf 132506252353681) (lf 126459138850916) (lf 132506252353681) (lf 132506252353681)) (node (lf 7315742765) (lf 8560262104693537964044) (lf 7315742765) (lf 7315742765)) (lf 3457381)))) (node (node (node (node (lf 92369178460297) (lf 3441009) (lf 92369178460297) (lf 92369178460297)) (node (lf 129204361732267) (lf 123156845821996) (lf 129204361732267) (lf 129204361732267)) (node (lf 102762974726248130400632900) (lf 119860995244116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192090831) (lf 8781397857995132813332) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117108525703317) (lf 8855247886883911794712) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282405043) (lf 126455917625396) (lf 12282405043) (lf 12282405043)) (node (lf 1117012018962530456) (lf 8855491109851092566092) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 7986667575) (lf 8781532967083465801750) (lf 7986667575) (lf 7986667575))) (node (node (lf 102815008792731) (lf 8412490002516081475612) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 126456051843126) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517664) (lf 8855491123045232099428) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293463) (lf 8560199065293870940192) (lf 3293463) (lf 3293463))) (node (node (lf 88521223381137) (lf 8855473069064303984668) (lf 88521223381137) (lf 88521223381137)) (node (lf 100344827939109294114947084) (lf 1736788) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642343) (lf 7305577262904345001996) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260743) (lf 8560226103384309628990) (lf 3260743) (lf 3260743)))) (node (node (node (lf 112160656195725) (lf 3539321) (lf 112160656195725) (lf 112160656195725)) (node (lf 1433647) (lf 8043699245025388494892) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 126458467762266) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856913457) (lf 8781532965983954173972) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118208171548823) (lf 116558433779736) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730988573316399126) (lf 9150503893848021368884) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610245001371) (lf 8634085149367948017748) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905708339416) (lf 8781695096670051434518) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 33537319477269) (lf 112160655638556) (lf 33537319477269) (lf 33537319477269)) (node (lf 1859783) (lf 8855419040162426601526) (lf 1859783) (lf 1859783)) (node (lf 7181475939) (lf 1071978764957499486) (lf 7181475939) (lf 7181475939)) (node (lf 3162407) (lf 8560262118987189125158) (lf 3162407) (lf 3162407))) (node (node (lf 15302295720) (lf 123156577386536) (lf 15302295720) (lf 15302295720)) (node (lf 5302214727) (lf 131955086458956) (lf 5302214727) (lf 5302214727)) (node (lf 136905372803301) (lf 6125012663782550487052) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391829) (lf 8781650085962545086532) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 8486484153190006341676) (lf 12819226795) (lf 12819226795)) (node (lf 135804116066455) (lf 131957099724906) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175145137) (lf 6493974572352735019030) (lf 16175145137) (lf 16175145137))) (node (node (lf 48929945346057) (lf 128653061865496) (lf 48929945346057) (lf 48929945346057)) (node (lf 8120623157) (lf 8412724202890844700724) (lf 8120623157) (lf 8120623157)) (node (lf 6241755165) (lf 9150566962934502342742) (lf 6241755165) (lf 6241755165)) (node (lf 3187075) (lf 7969930273233320935450) (lf 3187075) (lf 3187075))) (node (node (lf 2214846487) (lf 126454307012636) (lf 2214846487) (lf 2214846487)) (node (lf 179227241136199) (lf 125356808634426) (lf 179227241136199) (lf 179227241136199)) (node (lf 13134604255219359170628) (lf 8191029983444245594120) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3260721) (lf 8560262121186212380714) (lf 3260721) (lf 3260721))) (node (node (lf 126455515512999) (lf 7822338313941447966760) (lf 126455515512999) (lf 126455515512999)) (node (lf 8781650092566125297862) (lf 136353804124246) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13355929156955920744490) (lf 7305703363693911605260) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3244383) (lf 8781650089261079969866) (lf 3244383) (lf 3244383)))) (node (node (node (lf 11879456905) (lf 9150341748868272947224) (lf 11879456905) (lf 11879456905)) (node (lf 132503030849709) (lf 100067638165556) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426865689) (lf 8486484170782192386124) (lf 66526426865689) (lf 66526426865689)) (node (lf 1859763) (lf 7231916392896497319958) (lf 1859763) (lf 1859763))) (node (node (lf 119307817394325) (lf 8855464059666025971736) (lf 119307817394325) (lf 119307817394325)) (node (lf 11584834534455804051498) (lf 112162400469046) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123710025162911) (lf 9150612001129799385178) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244301) (lf 7305766425083811184672) (lf 3244301) (lf 3244301))) (node (node (lf 12819095703) (lf 8634031075386093895708) (lf 12819095703) (lf 12819095703)) (node (lf 120410416455883) (lf 7896161328929044070458) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407277777063) (lf 7674728314962298044424) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440955) (lf 8781587024572645507120) (lf 3440955) (lf 3440955))) (node (node (lf 15637749927) (lf 7896017206044386557996) (lf 15637749927) (lf 15637749927)) (node (lf 1080987069898670224) (lf 128658296356966) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7315693645) (lf 6493929535256949604372) (lf 7315693645) (lf 7315693645)) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p41251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34604580d101691c360b9805c896712cc2569014809f1c34027518185c62d9a8bfc08722fb0f3402e5179810e437e1e7805c8e3711046394715a1be00c2106c20d00451c2e40a87148e0f013c383870b108220c4377871b002645e405a517b8c820fa28bcc1e5056607728bbc7990ddd448e8918194a18343040275175849242728b9c08722dd45c63cd87a790861e9a8b7c25500b945b60f6916b809e1c1c42086ef002e000c84f4287850e0172861c04f218602da3cec04f0e1620c43ce835aa2d30b1c198516784ae01728b1c16722c5459615e8746a2c7023c15e90f4a2c30154149515f800e00c28aec06b077e436a8adc1e904f2411c84e5159876e0d728a9d153009d455e3d883e8a2ab0fd402e51538e1645463798016a29f035c05b514d8bae0dea810c5192041452e37987b4a2931c1c0275147809e1c1c42090f2a13f427c0e6514581ba1d1a414c849105219d28a1c6610525450617e8322a12f425c00d513f81ae01a40f482430e8d44f60058014a15714641f54747a19a1f8c3a381cb000a000c85550cd8dee1c7c86650c1a18207423c5c8150f1544ee330828ea15b013c8568194a27308b41454725a18a1c923a8c7e30ea144de0c09135889a031a3cbc8310f2d1e8e3c787a2a1bf437c02747098e12013a810c04f07d6408438350f9a1f2063a898c061226144ce028828aa26300b400a912f8de61bfa896c08f016944ae17e8216a253133420484e3096d449e12c832ca24b05c40ac477d90921df2891d0c50e6d448640a874ea23f1d443f18702a23b01e411d828aa23716041b6511980f208ec01e46e58dca1eea88bc6cb106a2124423401f80a2007a375c6eb0f89445612b81dca227215c3eac8490fa94446862874c906f20e441b470f8e1e013a3e7c7cf0fde21723dfc8490f7d443e0ec82d0a21b05fc16a510b8d3213a4369510982f60cc2883c29d06420c02429c85510a64222882c3d100b9440e1ee850aa20301d401e50ff80a200f287ec5cf0b1d43ee4188742a1f31cdc379c8310de543de06b818ea1eb013c86180baa1e71d6413c477b90aa1dea878c0850a6606aa3adc33507651d2e3a5875b04e91bf642186fca1df426413a50158cea1b2c80a8826a1db439c36950eb8d0a43a684490e78d96405442950e5a0021fc2871c55d214b19d485287f0a1c3210c3a550c1a1821d0a86fc70710821bea388c7a30dcb013c37287108dc71d1c37187a106b94376385804e8dc31b843ce835ca1b7013c1ae870b21b320c43ce50d78a16118286ac7470fc61e82869c1af039943462208362a19f023c85f46df80d607cc06e804f0e0e1c2c36f86e10dde1c6c866c013000202d285ed0bd009d432e37e875b90861d6a864c3cb00b9431e861804ea17f42fc02750c590621c6a861c71b218320c438550bf8e1a40fc05a50bd8e1e42ee13b87618dc61d8238bc8410e2d425e02790970ddd429e40a87268e7f429c39f50b982ca02d285bc8410e7d1c8e42187228f3321043cc50b5848201bc85850b383ce072c0c7873f10821cca858c18f215f013c856d0970e651c7638e88150e8942ae05a801321531c5c853c8410ddd429642a8826a1471b8c3a350a190ae202e424880aa13f1d1c02786e30e1d42760d781caa13709c484cc04f0eb2425e4208706a12b098c0ee509384c6077a410c85b0c9a1ba63748820a1231a3c36886eda0061ad2373c4e50a390cae42988590dda1b9c40d87ff0c9a079c2bc43298656015c19446eb8dd620f2847c4d90316147a846c0c105a9422e08b8142a1131a3c3695087833e05623b3c8490ecd421604e9080a10702140d45081853e0ac283ac183065a016c28645218d96148483a8846a0ff102c2439078a0fb1a6c369507b813a41da83cc0a3085d41de15082b0a0eb21243f3507388161224838c09f085d41be150882b81420ac23e9c82b0ce91cb639687c190721f02395c7d310aa1caa836c7db0fde1e0a835c7bd20d321543e950678fa62154419506581060a2a831c6750fae20e441550618f7a1f2642a87c8a0bf089c187476990721da282ec0370346055282dc261044d416634f84770166111282bc25f0449415612e8226a0a70d541d55051870e0eaa827c6cf0c96214c42a881a8fd31474200c83710721fa21fcc3f900aa1002826c30d0622097c113504b80fe081c00f504984160092823c73f10821d62822c05100aa142a3c3c8410f0d410e03e80fd004141063cf903f902a1c7281ec6870ac640ee36587f51072212a81cc085035940de1ee805ca06b1a8435f5033866e0ce405582af0d0540c603e81ad820600820d3c1ad00a2069a817c52d205b0f3c1ff502b852640a602b81a8a04f173c2e486a10d05409603f82070045408e1058022a04321043d8446984b618ca231c4690cf2118a284c3cf07fe014428545058a120164282501f8102008a80ec1770a5a0f3c285501b8102008280cc4d106e217d425a90178d961f4c80ac8551089404e2fa83710bb9404641a87f390921fca807c233201b1b2c3aa88231099402e340867902f205ec169500989a20dc425d50078b123fe2802c4cd096d400e419900190aa214a7ffcfff198211c46714fff88ea11ec6554ffd929e0c5c5b24ffb863a289a7fcc25d03c53fde26684e3081212d27fac5fb09ae0e727f9cba108ea2e9235ac6850d69) (ReplayFast.packedGroup 6 0x176c95ac31f04220c2a959c7db10ba1f6440786090bb219ac367429580f20102146c29500a60a32309c2150c123d3a278c4f10c261b3a958c03b02b14abe36492a909d21ef4956d0010d9d39c615c8e70a55714f42ae52a9880a11bc21052a78af21fec3f8529f880a4a7a871c53d21c54a96364846f09d2442c951c51f25431fb442e529f88de442c210929d8f82216294dc09d05614a662d486b4a52f104426252958c121b42949c67d0ad54a46407925ca51f097c197528d881a10b2945c55b25131fd44065287a506109a942c07b00814a0e3e2884ca5031034217527f8f7e1fcc2ad866f083d49762f8925ca4fb103421952458076491293dc40d24f30d542195277908a20242ee5275818249ce355846aa4e30a7c930526f8d560b4a936c40b086149ae4259269901e177a933c67d066e15aa932c40b085d498e1c384c8a4c31aac06082d2a4bf0884188525d8c12177292dc5470bd149661c384c2a4af1cbc426525582461312929c4e5097149469178407249f1f5c926c7c10841492e12f832c873f0f942fd839ea4932024422524788f6108420f8091068e49160ac83b3030e0f842915243881a130a143c27f050d48be267922ea483068c0cd805c828b02640a2523f844217aa91ec845053648ee3bd8302a22f445c35a523984420c2a91bc2a1061548d614d8302a46720dc40643f7879e0fdc02e52318a7e177a917c4070975442612f8307221148b61e187ee9cbb01dc02e482d8af22004416475b8eb60e3a72cce5902ca48b272cce5d1cb205b47694e5d82d6059c0b78e5ca3c302148f0522d82d2059c748522b8dfa1e6a914c35d22ee005a6eec24704a63772913c3d902e2114c90784bd0346141a912c177010a437a421c4411086410405d5223801a018c91086fb81a21c5c37d5221827a00b290fc24506454876005806b03ee005a90dc54b0bd14866122870f0f1a0c8a018c0650732003c018521780160d7490ad1770029140628092138822130a908c179024d483e25e8128a277082489d520d857202d2905c2590515482601691d10321481e36c81a8a40b1a0c901c5490381480620884f7098547fe06280cd089a043a8fec067001e0e6c01851fb8d6616c23a6c249035e0bf415e874c9faf10f405d4fc59f8a0eec1e28fc29f8b3f5c1dc8fc4a3f3096414851f7867e0cf4341512d857a44b438e81caa3eb07b48ba51f3881610b28f8c17506591d363a6821aa39f05748e75143810e450a8f7c3bb0fdd47b60bf805ca3cb42dc8f251eb8df21eec1f551e9830203128f3c5470ad5479615b9174a3c714f42b051e18a5a06a28efc2fd02ce046a8eec32d23b70cbc8ecc2a30621466e8cd802ca38b060c8e251d78c6618c42a585eca3ab187c02e519182fe46428e9c191005e474637e8734a39f001c09990f8a39b0f748d751cb856607428e4c2cb05861a0a8e3c2430ae218fc30d51c584ce40da8e0c3d923811c4e016809b0e261bfa8a5d14b07cd470e1e7850ca383116c1b651bf857642e28dec6370b9146ee1cd802ea3730f341fd51b78ef621128dac7a306b546ce8d686f6a363110405d51578fde455a8d7c2670c6546b63b082788e9b42ac3a651ab8c8209e28d4c17f0189469e1ed805c8e9709043a58218a34b099c19651a3857645d438e90b8a3431c5c85c519f80ea008a8cec15d23371c0439c818ea3331bcc00d43a980f60ea4020516385660cba8adc339066e1a0a854c013215242e28a7c267065d452642687ed0a3944fe17a859f109142ce04283faa15743ec8ba502b81ae42e2393c0c70d560b4216bc08d0e4d0b3e167867b05ad3fee37181d09feb1acc17a474f8e9e1e2c191485580de42ca428c24322b51c9e1258726909f0eec8554849848a09e2423c24f22c5210e1e090d09083020c81548399fe62eba068c15f01a120c60af914e904f057c89f482387720d722afc6870abd1586343856090330f947fa42ad8d160ab2211c6890845109e3448426884b1a2421244218d12108220fc689083d205e7fd894e8ac71a1c2b1455b8d0e156a2aec6870ab91f4e41c87d28fff20e43ff47cd90721f323fac8390fe9204e42488468ea721243a9477590621dd2389c8310e251fbe42091488f4b2104409479190821e923c2c7910f091dbe3c8876e8eaf1e443ab47318f221cc23f6c7ef0fd91f6e3f787da8f8b1fbc3e247af8fde1eba397c7ef0e5d203e411880e9003208c40047ad90461eb23fbc8230fed205642a88269013215440447fb90aa1fea3c7c78f1031201e3c788068f771e3c3dd47e38fc6205a402c7e310091de63f187788fa320543e84777902a1dda39cc8150e711e5642187948d972144365484d909e1b2a423c8470d95211642286ca90972134365482f90961b2a33ac82f0ce920b64168674904f209c33a50f980d243e28cbc2fd02ce092c19150b9811e42e288dc3cd223540be042902ea32b0204811519380ea00828c8c267220943e687c8012a31f05cc07880c48eab208c3aa518d8a8e17b28c5c17301ee03128c4c24500de09c28a2c2b70e851c9e0b382fd0e4e046a896c167057a44b284ec1e921391c9e393821aa283142c286912188221322393d1210e4d1e363f1878ca13b01ac8a24743849e059c8a087432139461e0b2874785761d1a3a1c74310621e228c2c4e914a9460e15d81e7135d)) (q (ReplayFast.packedGroup 6 0x156a0e7d39b039d504e33f8592a823035c2ca540f80d64e0aa06c1d10e7e004aa05c68105a95026150830ca80f07ec88a540587ae09842f2862ea7074e6c9c1540387ba060c2855373835e4dcaa00cb57062e25029ffc31712854c4e1a492de9d933b2498985fb0bf2324a989cec91a3e17fc64f4ec98be217d42f98c949b87293c2fe8cd29aab370c9898ec89a9b37f46ae80d51aa9039e6fe80e101ce35329fed1f70d561aa495d53fb80f208ec14853f98c16182462c53f78d5215142c653f5a7ea167c2d589d6a7eb27742d08c5ca7e70b2c9f8c5490d054fbe03f8292a7db2a4417588baa7d7026494f53e998ae16ac4ea53e799a20d2464e53e58b36169462e52e598ae4b9462852d3800e4b4a9f1c075007d4f8607980a6a7bf082411b856903794f7620684c4a7b705f4093508b89a6422a376c68f0dda1b3a9ecc4d508f638229ebc39306e94b4e03092d300254f56074806900254f4e1ea84bf0a154f462a783850bd14f3e16682c526ed447e19a9379053e447a9e6d3cd178e11c45fa53cd88de11d45e8462d82fe0cba315c62b00b618b2953c53d25ce182c9535371811e13a4272937127971c9408e53c988e611dc23c8cc2a78f17fc2ad51518aea45429e2c14b007d4f0e2678407083d4eee26784072775474e00691d2a7834b4429153bf897e04a29dec13d2337018c8cd53bb8f7e107a6e1c13d0262370a9dcc16d276f110405b53b5827a018c01751d3827a474a9d9c2bd104d4ec62a2856aa75f182c2bb53ad8dd61ad29d5c67b08d5430e03581e904861fbc86186ef0002004a9d4c1af213d434e12490d2a61b1aac9864d8181b6057c0ca4d4b9b020e646a55169824645a298dc4cf26354e9e40a8832a74b14fc2f9855ca74719f433b8466a74314f42ad4595849e45922c8c5950cee16429cfcd93273b057c6c75279881649e297fc68f0d9d358e1c385e89aa30af412790c69a9f00ec1d94d4582ca4bfa6a1cd431aa235040998d4e9a87350c6a281391ac5350e09e81311a854e6e00192288f2b061c08246f1801600541a687950de14e6626690eca72f1bbc3cc835aa72b17e499a5393880a107a9c8c31f05b1355e0708d56a71f03646a6538d9aae03546a84dfd81d2039406e8dfca71715142c953898f3e0d6a2f3c5e50bce163290fc161243d4e1e0f38278a70b090c84f474781ba1d1a9c1c6e303994e06115916985460c328a8c2510399447e21680a8a16345443da50a7881e10c23cbc7970f511d462c093048e53098c8b4470180aa014c31a44bd82c242c208dc4bd025900b617e8231005a046c0008005223d00b639490a70ea21c04895800300594dfe0fa8278a23f090488f537d82ca023c05d537b82da1c3a9bcc41326ef0d0c341537581e2031a9b9c24903a54dc60b580baa6df0dfc280536d825a05529b5c11106de131a9b4c84b101e17629b3c80f0fb14d9606382d8a6c71a4435a536188164d7e3558682a6bb14fc2ad535b81821aac9acc41109860cec235535782ea4b3a9aac5f109ca4d44337866d0bb24d4e85086cea6a313942f892b3267d4d3e33784190ac14a7e26a929e87470c741d1534d870e0ec29a5c7af0ff14d2619a856aa68f151c10f85ea8747180c015884b0f5a0e8a9a2c6ab08c14d0e1c083aea6830ecc298842ca51717e4304853f2516176299fc4cd09ca12d299ec6070a86176299dc03b04794ce624992809e731fd440f4e9b89aa1a249964db19d3636dc1c98db09d370e5c1cc8e9a9baf3a4415d8f389b7736ec15d8dd6a66f0f948a45335a5a2147a98ed28326394cce80086d08c270c8430953318cea4cbe3e2841ea65b0a741908dcaa657204c994c835264f1a3c35a476b8fee1daa992c09102ad4c8e2429264a64314fc2ae531f86e212d298ec47d2637101c210506189ba1a7c0598473012a111483084208f8f1dbc3e3531990961ba43255315901e1e02984c84b0fee156a761c80f0bb5383e87386d09b970c549844dc19b824c5470781391b9537066e08ec2a36f045c8db8300a2bf139425b512f800e0054897915ea62f1bac210524da49a20ba88bd283083d382634291169b83382409e8dc0a62b04c40998d9aa62704e46e8531184ba077a987c25703f6077a986c0c1081610b41998466a61717dc308881310ae4bd2984c5f7042a21143bd82fea60f3fdc23a84e30faa1f9c28f530583fe077a981c5290a194c062ba8360a5ff023c86152fd87821fba97dc24f02de437297cd2f90a2a146c78752f99f72146478652f782f60c1c09352f58d2e1b42979c08302ea0172978c08302ee0172977c3db06d94bb633083cd07f93cd612a8237044935d6964840f014d35c66b88d7503da3cd2975c07d004d35c60fa81e703e635c2974c5a518b54b9e2fc92aaa5cb167c2ce8c54a5c7214c41944598826116419f8682a5c3104492a5079890a102c83c52df8a7e158296ec3970726367296dc64d25b31ba441d5215a42a0d6a06fcda501be363a96bd113096d4b2e04280771b45447e118911e81a7034c965511f805a447c10b52d58b12078a969d12f00594b463f6884ca59f097c02e52cd8116023c6c852cb811604e40b2811b0e4a02da964c54d258f1aa434152c580aa014c31852c3878e15bc1ae52c188a24afe0bc80cca57b112495dc3d906d9431e0af90c701714ae61839056a56f) (q (ReplayFast.packedGroup 6 0x17842729352a54b0a5c1865291903a192a830c54324d52a0e55694d915b62a0c5774aed95c22bcc5648ad915da1394a6491131c3f1a5c30586ce95872b2c9aa8ac2950753249b385e0913b418466940d3870604d410e82f7067608441b78fb306820d0c19a80ab0db2537c1d38bab252215ac2da85c30d7a1adc982919507fe11843418051010a0a8c1828309019a034c3458a830d16396470f40d3821e227454a9459254a18240695291837e536c34594e329aa4a42a71c68b0b7a4a42a70c0870525537e19a94b6a9bb0c9c16954db95362a8ca6cd3551531535e11b820ea9ab1a842c654d3863625149aa894ea52351c4948868b1c9e52849248cfd1a36266c272861101323952541d48724922a0aa68c31b129d41863058ccc9c3f2a0c30492490556387a541c9c705b62c3a493c6090c22316a44eca83113a2b444938ac315aa13bc8305371849e1d1a70fce551c3e38e47028e0b056e4dc2a67c6090c22344aa29c6090c22333a652c4e509d23292773c47d28a5034e6fc8e531d763f4c7738fef1b0e110406954498c12512209ac37d0269533623a8c1ca9972fc46038bcd20ce2f9aa64c407267d531e54c8a9515362a94833c407267e11ec8339326a983101ca60922ea98b2b645708af5080e11ec99f94c1a0d6107aa5bc239076549464a8894b0c22424209ac335068604d43adc56b027708e4a5e413587061b5c928833506820cec11c8135293e0dbc3ad8187296e0cd410e83b307ea04ec02e549fa982087402e935702e64eac186413584721b5c19a821d06de530402e813502772eac108949f064e04eaa4fc21d04224e0409dc13b293d04d636b81351541530e33d830c826b0dbc108948d0eb602ac09a54c187ea0ecaa5bca9b15322a949838a969c335194a26413b8d160c6c727945e826b2a644918a9d153652dc2728e4f026a04ec70c54bb80e6455a928c38302220cd41a1823929762eaca5f92509c2f041470b52518dae1a2c3ad821106de52149288bc928ca393a928d479127a1a2c18d80991c9e49445f14e17894220e46a688bf10ce385c46254bf8ad652f632e83b2a977044419a834304220dbc55083b3296e19742b554b9a8ca518aa5bd43f296e2a523adc3f10eb505165f68949179205145f1472b929a2fc45e68be7028b494c3958144a96f2a6454e922f24d314fc93487d8a96b26c41718af8a96711ec21354b1819a0432a57c313246952b602b81aaa91f523c2f054ab8db632fa2f0c5430c221782a4bc6090b4a1bb22e9c5d30d9d49de5738e4f292e49daa54c3e10765529e3e2883d264d52969fc8c5ea947182484854a19c9e4924664549f92a2527616f892ea9372fb44a48099253e2f5aa4ccbcd17e2253404c929f17b5525e3048ae8a8a3216c36852a5820a2b8ca28889e827f2a6c4918a97253e04fc95254958bf24caaa49c68b28e548f63458cc7247a2e12a48c299291f1f4c406548d8d0a1a24566548b8c164bd2a44c68b2491513ea439291a89e393c42592911a195216a4294878636251aa42cbed0d16393aa41c46d0d7d3c2e55185f11e155106365884b0f0a203ca205233a4664d8a4f6c9ed05d2332aa40d2890ab951fe4b285a512c551f623d8c56a8f70ba4486547988f62ebaa3bcc0728eb0ba44e254739c9e49245fd5471863624f2a37c31b129951b62b48664a8d720d435a493385c624ca924c5f1249151a60c588c6a8cf2a1c18b8922a8cb2a5418d8940a8c72b1456494618d0e393a70bc0991c2d517e5fe945d85be2c22a2dc46f174151662378aaaa8af0974115545588f611bc61c545388de235291ec5f92479514623e8d4ca89f17c42f98d0ca89b2f347278bc8a89717c42f98cc8a88f2b144928a8b15921a1c2f9853f062e49aa727c5f3288d385e70b8e490a32393aa24c61115dd511e29f926aa88b0c4c18d8934a8870b7c5864fb384c218c2785c923150e2a8c18b92489c9711b472585150a364be420d8e189c97392c7d985171e1551062ef86710a7e0c0c546543f954217cc54e543d88f611bc569543b8b4a2a8aa1cc47b15654926924925c9c97106c72585171c292b9ea1c8ae70be22ba2a1cc5f90be62bcaa1bc171035100b6122802c8747137c1d1520980c648228ffc18123fd461e0f69186a54f166c95351d380c6474a9d7c697275d4e1e12293868e8f07b43a3537f848a4dfa8d5c07323554abe34c92aea61b1224986484382da210a896c24f22594276121909c90a301ac42853138be64c4a845c31721154d5630493549faf05b47eb52b38be24aca980c3c726014ba62ce92e8a377019c8dd52ed810e4bb2979c25925e541862029060a60705dc981513b810e44ea910c00d244148360b5920ca4a71334929512b849644aa427c071109d21260378848a86b0efc8a65131800e44c2a19c1fd03754f5e1db93d6a863040c97553d382fa4f4a9dfc17d277d4ed600693b4a6eb05cc9ba52df8be64b7a394c17f0e514cf62f8933ca5cf166c97352d584ca4b52954c183229d483e26a92a8a3c305dc8f0420d80fe083208dc17d0235416e0be920e8bc7178c82d542f84ba0892a16c38f081a50ae19a8432a85315d49c154278cde12eaa12c123098d508e0919421898a1a04188541f87ba5076130805ca83719ec185541982464f72a0bc2a305a1505634c86ce904b1ebc412539b8bf2) (ReplayFast.packedGroup 6 0x2d9c5fe8ae98626393a570c03b0db60dbc570899f933e2a62570c6d71549178601d836f09172b7c5748be6826b034c1c1821106de087409a8aed17562b842458af5199e1784934c2eb117d2bd6a258bcf15ea2f22918c2df1601122e5708bab026a0874108836f0916333c2f0923115de497417588cca4630bac461448b86de122c577925d06de1a2c918448b8d16122c5f486c715ea2f8a923c2df1609491691a8be295c32eac1b78ae1179e2f445e286d926aa2f1a570cbab043a08441b7924515c22fac577925d181149165d581350d160874108836f17462bbc92e9231a8e62fec3639230a47b0bac46545e1807606842f08531231f0cd46a745e182aa178429c4ccf8dba2b8610e803b06a2353c1e5834106862b842b583090d6e1a0a654c427269e107a576c38301a604d410e833b04220dbc4998aed1952333c91e8bc9007608442f9853f0bbe204440787db10b6463c36d8bc6a31f139499f92531fee4bfc844840302222f0c308831f02ae05545e593810d4e463c235523d80760dbc5778911246a1b6c5f64ccf8dae2f441b78aef199e48d62f99230999f1b5c1b78ccf0db6343a667c40709ca53243eb87d50f821f9ca3c8ad6995324cc57b8bc506761b6c5c2c21106de2e143638be117c611ec29f85df101a53c4201840505be0bac5e98b0524ea230a5c2c68b04220dbc7278be295ef1b5c5f54aed8706034c5f38bcd0db600ec1b78adf15d324445f84adf8dae301a56bc51f0842061c04892b0826b0874108813512662a8454c8a9506de2bbc566d25d15451dfe57b94e915c917861e583f30bc104d609a86c7043a08441b7877f15422b7c56b8adb10162bbc40e8ac515962b342d28aec95b7177c29f925d15d12b5e56b8add15b62bd62d2925d15da202440d4adf86de1b645618a9915de177c29f8adf29d62ba2577c40700760dbc40688110f821f6c917811102ae024421283471a9e0f2c5704aed8c124a2c325834707c2353a570c15702aa02a40428a8d833201723bfc1350d8e08443bf8a950db61b5c01d836f153224ec4cfc911153524ee575926915c924e60ec85908eff2b643bf8ac8826b087419d821106de04d449994f3155e24e436c948d2a0924e65618689151a24e492b86dc92731a2492487d315dd199e333925715d924ce1a88929807652f41a1856a8ccf2b643338ac8922720d441e87bf0fda491a3c0c3ff010a055209ac03b04220dbca318689026a1e0472792770dae2bac48886db15bd244620394c90fae1f543e087e7248d1e0e3ed885d0d9d1e061b782110d1204d4203821d00761dfc573882f108a1f04834922f29920444570815702aa0244920842507960d1c6a7477f86de1b5c36d866795ea2b84a62847b2992493c1a387d501221f9c92245e1823e017209acad91c9e2b5a069c0d3026a04eea229466826b0e0c069866928ae0cec108836f0cce1a2c09d8135122224a454785e124921a2c4c0893b080e0a6c785899f0a8a495c2db8597134a244c35489328bc31a2c924859912722d9408b92350efe1e043c18837101e1f6c91784bb19ae100c20493270bc232ac2368ccf15171a9c2304939a4ae2de408b92350f021e0c40787db245e178466749298d16393c9248cc9133624a45c9491184220dbca448be88917393c9248cfc826b0e0c06986671222253409d868b067608441b78939151e16645b18117246a1dfc3c188370fb648bc25d84b919a6100c336840909ca32a465f848b026a1ad416f846d29dd122e24589ed8d46118249ccb77022e48d43c187db245e48f4669491187062f9a09dc68b0cd2515c19d821106de04ec5458e4f17c624445c1897b022e48d43c0880f0bc233142c885bb0b7227b2488c13b15160dbc108868b1c9e2f8c33494570676101c5c2893905363c2c4cb85910b7616e448882e913393c2e2a18697291d2e161b782110d16393c4948b5e951708441b78be715162e144bf8117246a1e0c3ed925329552a2e5f38211129a0dbc5b18929822e48bc8369234924b1f143fc466984c208aa333c0d3070608441b7892902763c2c5458ac1124a2b2456581170be2509c33386690bbe4d9c25d5427908a49ac83494269e170e0c0698929027608441b786891e162a8209dca8f066a04ea547c34326912a369248ada925308441b79447287e24a2495c6a905a124a6344884520d224ac7279441151a2b5c08b892892572a3c56c892b022e48ba069d47101a52b0e5608ac3159151c6a388a90aa23101c23d94c929e21f5aa87d4f715495346a688aa2826b492466a40d381a61a2c09a821106de2eb49248baaaa1b02644b0550b8b3e4d8aa84c47b1899541e21086730559514633e867708c11f4e34b86110bc21f4c407831f28a11f4e20385430d2e178440688110fa61f6c14b94e3245d034e1b78211026a034ca468aa12a0b492455155038c16167c848550182f204a2a7fc2df161d53f633882aca9f73fdc835920ea9f302141ff54f786362542a7ac5a50c9953ce1eb8630a9e31f041558420a9df4d1459b54eda8b2341a927d4c9080e11ec92754eba6aa2b5aa74d35515b949a693494c8a9cf1a2c727894881a70df406954e5863e538e088830ca4af16d42a294d4828f495c0a354df8a7a166c2fc9308a76316d49d8544f8d16513aa6cd2830849516680b94c8a6a7514c6678cb70d2e)))) (q (q (ReplayFast.packedGroup 6 0x34ca118145828a034c1c1833b06de1b5ca1386db21d21db4028944b02fe0d041a1833501562b142b581b50b32008c395476da75643a40a286db01a6509c36b8383107e1db41438bd1064a48c241fc6db284e1b5c70b82a3065e0334055805304fe06a441f823c9c2f04a4188483f836a467c70b476d86de4da418f833b050e04a413f82670622199434082970cf616642d98461299611b49288099055a1db43b787c5107e108433684070d6a2faa9d5d0e90db6034ca1386d707060dbca2783110546453c197827f0cca476e2cc94c6a1d3051436d80d3284e1b5c1c1833b06de0c2c18786810cfe04a45bf80ab02f22b1419a83b30ad606d42cc919f0e57385ca6342878252476a0a2c6db0dae034c1c1833b06de0a1c1a09063028a519454a868b179a2b143958caf1976330c59a8ca70a7e17cc347829908124052395c68b0e552b16562817b02fe4eac1884ac586160c3c33d817908d51cae5e28bc921d213942f9831f109a0c3c3ed811109710516069828707060cd4a1383b300520d0436b833b06de1a24562872b26d2511c0a2831f02f605fc188867b08d65122a25c17102ea0c3aa23c6d7076600a4a234145a6d20c3c0888144a88f4da40a28111061e0c4418f817f0cf611aca2385f32935511e344884d108a1f6c80094c922162f4a9b4d44d290d0516344944b028a1814983472b81a60e0c5c0872aa0c70a8c193830a8e570d0419d872b063e05ec0bf83110cf611aca4c472b866a0dbc1878111284e0ecc014872a958b0e0c143834101a60cec562831f02f605fc188867b08d6511a562c6d706de0c2c14b8aa115361a2454e853f154a2a64347840720c65322143c6d701a60e0c19d836f289e0c3c188831f0cf619fc1519427229e0cbc029827f04c606a43328597066a02ac2cc828728ca2b143459369197e4d4c65d53698d1643a45e64ac5a91a2b149a98ac8850f1a24a638287290e4da45f842879c962eac143868926a62e9aa27c383025143a65e28bc917a213942f990e8a8932f845ea8bed09de1a64a24544d86362544a888944a8971a24a15823d0cca00a42cc93530289511ea238a9aa89317cc87654478d122a6454b943f09ca1a6409f90eca8830c44185817b025150ae14281bea84f0e9c331823ca6d32fb49a9c53f0be64d4681d855ca60f14fc2f99368a4ef014409443a5874a4926207842c9a9f1a842cb4309830a00ec78583351a9e0f2c1a1840f0866027c9a0924924ee0c2425052a185d62312184c6b907fe1a0c042830902a949de36b84a0a493061401d8f0b066a103c9a084870eb61b72785c40f19551d6e01d840f043a0cec19a8d4f07960fd402e811f293e05520c2c40f030a0d543ad823926812b36a2490908eb70614566875b0db92e16342926b105e14ec33588370ad6166435a4acd881e0d54216849517090616108836f1756061436d86d91599333e27784b4830b0e0c2078185175608441b794db0d16513ca69947295071a6427790ec8d874a8428e418595060e0c36b8bab1956333c785818509410a1e18d9250830b32ac66786c3043a08441b78343066a0df421980ff01ea04041438185064e0c14341868d15220c6c4a48943125e251429f923508125242785ca830dae2eac6558ccf06de0844a308a9d043a128419a837d086603fc07a8101050e0614193945e99b351a44a4428780ba0a1c01c83f50111333e2448b85814a50aa57ac059065d100628f84010d692a0e207838315ea32ac5418355086604a4052805100b2124c1ff94b695070e0c6558b7f15ea08441b78b8515061244566d47129262b32541caf515061b72655c33508592e165c08a8315ea1b745508b8508da301c5fc868b180a2bb4a4a4b85885a0e9429c4af584221d6ca388af4970351bc5504b7f82e204a257acbab06de51845d34aef89d233623adc35506861d6a576c5a518c12a0e19a8a828cd319a45484acda4ee51843428aea950710b42198495014919a61898b528ccf016406245e1813253ea09ac0bf08c5034e1c1833b04220dbc069803b026a19a42f08acd025a055c0aa81870152068407f80f108c6199c5e68a830d162f1457a8aed17022bba57acaf50d162dfc5ab8b81862649225bfccd71982495c9a94af58d162b6ca504aef97024c1c5bf4aed99564c1c6604adb86262d5a541c36f1585199e01d8acd025a055c0aa80a90342199c5d5877f0d1219a419d821106de2b6c541840715da49249a8831316b92bb6203868916f20a6c7858c6324ae316a541c68917d22a0c9244ae98d1220bc9358ae78ed253f256dc6891746101c56d935115d12b6e56d8ae186262d9256dc68928e52b3602b822a955f05ec1964a8386262d6a333c21106de199c5508a99159a00ec1b7881115de1f6c02b922f26da04440d080a902ad199e333877f8d5e1b72333c669067608441b78aaf0cce1dfc92b8a82955f08441b78ae7155e2b6c40887db1532532454d45e1826a19a4069821106de178454a8ccf0d162d5c189944c8bc30e0c069803b026a1b6c19d821106de1a242f08ae115da2e1454785c10b664e04203891116ba2bd45f7538185d226f25c2c689007608441b78b8512222ba65f68ae916b9333e54789290cba197ca364aed8db617843448ae115ee101c108836f15da2a3c36b85b316ce300c57ac29b1e152bb6108836f0dae) (q (ReplayFast.packedGroup 6 0x545e108948585460c448318128a48b17dc5104ae98636026426e86890db651741518ae90bee2114834924504220c44088922f17c5491626e8689063621144048099025e5214927924495d329749278a6493c704fc1c7805900b62a4409782870422278c26e836f0dae2ba49b4c5f51835278e097838f07ae016402d82870156015401f8129066a0d0c36d89e29c170ba44e049e38422026426e812f06de06a4705936915d21ebc2b585c10bea184417489e2a6d30c6c26e821128c204bc9b4847b290954563518682aa2700ac6dd428782520a1c187550d901a54163fa92aaa9fb084491a543fa87e1fe2a7dc4e90d9d53c616f8a02827f04fc5cf54ef85be2cd2a59c80b28f104fe09f94eb296624f2a75c123098a53a6340904ca9cf19fc82654b38db652caa6dc2a329b31aa416a54b3a9661b5c5d754d385721112a59c13f09ba2a4418d8099142a2e9423d94b3298f17dc5d554b38d1252caa62c67f0ad5445e3449116a97b0c6448b54b989aa251aa5bc0790cc952ce41787690f82541aa55c6ab01821192a44c5f3105e1da43e09488a9434ad4368549f863e0c2aa4dc28905020172a4cd055282d525616f8b26940f0b7c503537786824ddaa49c84b101e51e2a48c5b30b2219949fb9406a91f0b7c50254898d124d4c15686730d661082a33c5f328cd51e62a186110bb151de2fb85f513f50e8601583a0a8e70c744fc546f86322862a36c6a9282d51a6a3486010bfe2912a34ca6d0c06324aa33c5f70bea290a806d00d0469518e1a1833528bf15ac2e081ba92cf259c5e3413f870604fa4b3c4d912811db63b6945f12ce135c4bc545f89b2137c633476d89b6135426e896a827f1db409f9329a4624ca29e6c98309be31c2994cbb109be2502918c4db09ba24fa09fc6d7027d1cae13f832e89832f440a0d231152904fe09f8bcd0e561db409f814128ca2a545e8868b0eda09fc260833b176217d442290010db61a2c5e393cd26560b7c58082e9054626e418581b5063e2f24885859d17864ca45e553cd88da4f345628bc2a89f16749b14ac5a68a2b1209fc6db027d51362fa8ac78be62ee209fc13f158e2a6c5fa81b528370ba44df4ab98bea17cc55c4ac5958a1184197941a827f1444563813f036a512ea3b8aa0827f1db42888ac7036a04fc4a8947b124509fe029827f289300fc11e44c18d021304188413f82822b1c395833b0eda2ebc0da868908f604fc04c831b0c5a17d442682e905d60b7c3e289af10ee483c21089bb080649d209fc1b5135204fc1718a7e827f2a4c2fa847b054651241888859098220dc09f93270b462a7aa24ca930bea1a3c15183110616130418f813f0da2184454f4ac78e561db45638bf1128e512c3448a9b17da51245db544b8bea17cc6434ac78e561db45638c07170225343448aa117f22ef404c85ff069221343e294b2958f1cac3b68ac712a241843448bfd17822a94a24c31b10964d2e3fb9312a0c317d42f98c96958f11ec0a0872b0eda0dbca1084c120c22b1c70c8949127e14fc1a494470b524d2c4865447a78e4fae80893269c3317d42f9896c958f1a2419d8099063638649f58ac70bea2134a2e87c5069252ca9f5d42106360264260847b0d120a8c185831f26524fac5eb8bb30be60d24943543f8f8a109a70cd4210636130423d868906de0d0ca1f8e190bea4caca2e82df0b3a2c2a70ccbb91c322eeaa1fc31b0d120a8c1858683063e1aac9f58bd71c322f62830d06106760dbc54e943f15260d2409f8a7f05c626a49a5c285047a00a4989934b074104fe151830b063e4ca454b813f09d243aaa11c2850cc94ca6354925188c24944235506188f62a74a1f8a93153e0d242ce927f265138663089306958f0b7c57f473185c626a20a0c72b02821b5c39882110eda1ebc5e6946506de2b1c345836f181641845e54ac7a91a2ad48308ac68e631cc470c8c06a75749cc9a292518182128a70cc1410e622a8417481b513891cc60a0872b0e622a42705ce0b1c3a04cc6d5473184221db41b787310bea24f4574c31b01322ba2398c7311781204608892968f5f15142d993488e6306d4316c2e9136d0506108876d06de05043458e1902820844395876d06de4944408841102821a2c10e82110e560cec3b6836f27565184a11846d08c2118c9a2867b0d4618b418681110db6511c1a485ff0d96213439887af073a51244d1847b1325512604c81430a362fc2a23cca108f6322aa11d461177a0d242ff950d0d164a1a9d5c81108220504108872b06761db41b7936908da118435186a70db64eaca118d2108f6342aa11c68b20c22fda9d5cc9708f6321a9b4cbb917f21a2c2fa926b109a19bc3e284210132539a408c1410d1608443b6836f102238622dcc5b929a920460a082110e561db41b7881124a32e0418d8949127e48d440687f52625204636b8810a0c317d4830481182821a2c108872b0eda0dbc408946124a24a0c4d18ca119e202641a485ff080a5362941c47118694946a30868b17b625345de8405013217fc926481182821cac3b6836f0db62fe4345821129ce02645eb8bed1772483c2fa928282831b5c36d836f0e561db41088aa529721a245498a9d1536248c550943f069248d423d8e4f101a20443e087af084e05041d050e985464b2270bc3050d0520fe27493348edb048c1a084c48e57) (ReplayFast.packedGroup 6 0xdbc3d78685108a2024a3c82e9036a270aa99c5f5173954be069840d0db6050c1b7952f15361ebc54f94cb09d22a5c655953189124fb2a97c5f5152554b636d872a82872ebc0699419127a1b6c0a184d9174954ae17588c68287050c0698a91248a2e9ca0c94890d0a103441787f5106e10b4a94c34725bd20de342882f0fea20dc3b4846d289e4b7c1a38ba90866024415682df052e2bf43549204a48b17cc92252998d0a20bc41b846d289e1a3c99592990b320b7c4da8ba9127324e457e552785ca29faa91c347012210caa43c4d912a1050e1c18142a8db0a8c192830a84ff19942cc93528287034c36d840d28320dbc548868b028641843958bfd12a20c6c41793070ed21fd43088c0325be09fc1a38b1108660a64927472b8e5625d426b89948e57137c26c8c8e84ff103487441439522034c36d941902861cbc069941928ba10342628125293a0dbc345833b06364c1ca3086050c22084413f872b061619ec33f8cf728d949cea9184d709b225b20a1c6db2832050c397c72f176e137c4a3472f89ae136449f414386de506434586db081a549c0a19487260e18448748bee828750641b7833b2a4e10340a1872f246643a44a5472f88da11d49a2894282875064a93868f289a0a8c345833b081a1314088836f063620bc4268845260e518441b872f20021814308821106160c7c875910b02864cac94c85992a5216440ec82c724e626eaa94c34326c22f620a1c46d0a2e4a040488142aa4f5134345840d06de252418d8845101251e48748bf6aa47321c26f898ea9cb1aa48ad413fa9ca4222069c0d3027e2f32659ccb309a231aa850c61128f2428497a413f8dae04faa76c2a30d4a1a0a4bcc67b0b2525de27294ca828b051426684d312f1051665784d912ed04fe069813f06de53b436d8bc5178e13342729523028a548450c8bcb2a4b17dca65552386760dbc1c78bb107960f5c2fa949129962f2aa90c5450b6654761a8856aaa2317d4a6554ed8db6034ca76813f06de54442f9853f178a2f445e384e529962f2ca8f86052a391fa63f49326aa3f176485092feaa3b034c19d82df05d22c044dc95198b7624e2a88c0d3179148ce2f994790b3a48caa76c0d31529532ea3c90a1126552f63008812a65f4cbc3fc54b3880e101466f5473a8e6248aa44c31b2979476e26e91da856b0ad4222546d85be2c2aa2cc4cf09b631f2594c2df1651511e874832f061619ec67bc58d0b2e16ec0ee40d38dae034a245c349182d034e36d80d3027e122ca318cf6a87b14ec2b54cf786de33da2aac555202933de4f18bf917ce2a845f88cf728731804512534b869240f267bc689135a29ec18c94ec891704fc069836f09160d0c19a856b0b32532a245c13f01a6278c245934a93c7133c26a8cf6891704fc1b780d313c6253401d848aa6970dbc1c783cb07ae532c2cc942b0cc9493e04882ac81a71b5c06951db899e13544c347d390ae24ca069c6db01a61f4ca314e4f899e13545f04ad79096203ca8c4ab9909a40543e282a908411f4e0698ab90fa62fd409f833b06de13540a2838f07960f5ca488c45299213943ed885d158b300c499c6110d2e1b3a3e9c9e3027e2b5c3e984cf155a24cc4c347d395ae1a2409f833b06de05141c7805b07960f5c1a0834329224d242cc8be1176e17d4727846d08e2312461787d304222b12727d327106a52cc5f74ad7827e0cec1b784d508f6174c0a2838f07960f5c1a1949126921664993883510162ed42fa947917c92ae6069813f06de0d0c8ed93489413101c88b4145926605124cfc2df141119d61a4927e8ba7101c267868f0d125324272924f135a1f6c154885d0ba619d249dc1d928d913c618c935281a7034c4f18689027e0dbc278893b099e267c5148bf5063251624cfc407099e1a24347899f0be614fc4d68a1f063252241549014935b133c34494c92a22405a4cfc4cf0d122fb451094c92a2217dc80b493b8d1228745f58be117c60c642fb868f09aa14fca44882f0fea0aa49a7901489e326b454c89f9153a2a9454d868f2992139423d924f0fb21f6c3ea880f10ba1f9c91a84f12112147c28e821301c6244603884bc81a704fc49d899f175e04fc48880d3156f133c5f040d392220514069933b050a506a488c13f06de13540a280d300764cec48882852701267e1b7838f07960f5c4cf8bf517fa2faca6487d70fea4c4c5e0499f955a2e94344847b133e5444a6487db289a21324cfcbe30a7e2ed41a494470b3216a43328285137924ee09f836f127626b40a2899f15ba2b9420394c909ca1f5c3ea87c10fce50e456b49ad899e135456a499f827e0dbc0a2803b133d24ee19d836f071e2ae402d83cb07ae0d0455689ad15d62afc56e8ae5080e24ec727821108da2b14a1e4aad899e136c26a8c7a935b2ab423d8a9d0a7e26b42038e4f152526b655b8349288e16642d48665050a26b2727c349083e4d2c3e149e3827e278c36b836f0db62a846308bf1013213749278be695d3044418749e389ba04bc4f1814528c62ba426e812f13c60514548813f0db60dbc18d809909ba1a2436b951d0be6393c417884504221da483482ad052e0c44088922f17d554763448d0f14e233fca2cc5f728b1546e03b803c95d304fc26e8a9101320c6c4f1812f028a5224a318ae8aa3351e462454898d125222574c36f15d1))) (q (ReplayFast.packedGroup 6 0x2cfe59f82df1a1133ae2fb831928320cec345836f0dba0c2491a831f064a53cc92b92b31096211440790012142442c3aa8ceaa567133419d92570bee0dbc8508be489772eac0a184ba94af295c20484ef256612d292ec2eb115912ee50f94190d160dbc18c85f7264a212c422880f200241a45f98be10c1249743aa85d904220c7c337830f022212ea667c409199d4c962fb941906760dbc36e8309264920de1518836a64b2f84a158bd506aa13bc9d894cb17dd2afe24a8abe8eab18242ec866b0da108d6345882f10961da43aa82ad046a00a4992551f891e54662de9034aa2f1a8ca7bc5990d7d52662e186bea9230c6487354859a5617f453d523585461a9441b4cb5996a48d4666508f89aa133465a4c9f89d2423a53cc53d25ce1fc43fb90010ff620ec70f93af0876542a522ca45193e180c53c544789b2135c4b854278bfa28daa11c7d70f9a41629b4c845255b1a5c30584e9255929162fd85fd148948d62728e1e8613102c1844ff78d7a15aa785cc5f0b4a314a536cf0b0bfa17e45364f0b9a3e180453c4cf782861b7261ac14902512bbe062846a95d72ef42ff8bf895cb13948764add89ae13346404ad38632289255fc09f08692a1623a8c3482872eac36b814293db0c6451149778632287a3b2c4e515dd1d6e011810c8613121c4f6418589d2532a0a1c6db02860c2419a834306820e3c1eb805b030a0cec1b7875b15ba2afc57285f509ca532c578952f21d233dc5758a850cf61a9c5698ff70fb21f6c407885d246a4ad483e475b82860614184833506860d041c783d700b60cec069836f0eb63c2c219809f12ee41845f594230ec925de9b48976a033406426884cd191d406667d84d7190925de1eb83cb06de52445f5876597ea25dc601475b830a050c184838f29ee016402d94b7066a0d04069836f086602449b4868b105e2b9c80c4309830a2a94069840f06121d948c780d3066a0e94a1384330eb649de04f84a08ecb034c0c28143081e1d9241bd49906151d96373868b06de518c5fe85f30a7e1d94417884520d22fac41b8bf48ecb2fac2668bf48dcf0c64514430981a606140a1836f296e1d942f986e7061253dca5b868b108a41a45f58bf509ca4cfc929866d02222e1487646e7881e52dca44868b0be620bc3fa88130fce511ca9494b7085a2fac5fa86e7076643fc01e805324ee5186197905e8dcf11b41f086e6a88f0dbca5b94892a2e51823b2c143030a52dc06994470612103c5fe833508665214048842d296e0dbca908343014a12243568683052e2faca8c86c7055a1d9480090692a1a24cc25a840919d95466a8694cb1805543627784e519c952dea5b8cfb09a62652a5bc4cd09b22632a23c18528c62ff2a11d0e919ee4a6635384a09253415418547af829a10ca0c2c185152109fe16f82eb1141061636d814304fe0cd41a18341071e0f5c1e5805900b6061419d80d306de24a42f994b71e1610cc236809f28564a6418c94c30f5e0ba4a238835264e0bac2cc942310ed511e40592350422511c5d454c385d6221aa5bc5f302521ebc4a590e9065e530c67b4929828609fc19a83430682061406989290866027c17482eb118e21dc2e0856aa85724e45db84d117c124e626684d7176924a61c783d707960cec1b789471292251449f949109ca17d4a65894a84ff09fc2a880d30286061449494b712720c24a15933a92731b6ca5b85f30a7e0dbc19d8ba505be1ebc5d184e52a3e18141748ba91272269ca8c8a0292730ba434284f10b3224e44da54b78db651ee5d2944d899a2e8a705d0110d6924a629f85f301a61b6c1b7892924d60c24a138947128a1ebc27282e91296547c48686050b76508a494c53f0be6034c36d868506de5224935882f108a41a44a38945081e20de99f86732a1909fe36d80d3030a050c13f944d106e0c24494933b050a382a41bc68506de518c5f18bed144249142728319108a43ac834831f24a64cfc088866f106e0c3aa26c94928c606d4a3d427f81a609fc935892917c613345f6526b928a13344a3492986aa24a213fc27f099a518c5f1427fa8c62fb20c2c68502860dbc097831b030a17cc29f827f071e016c02c952320330a1c41bc21124d509fe36d80d3030a050c29f85f306361a141b7952d24d6213498382110fb6181441b942704fe0a1417489bf137a139492990eb02222e1618f830e906f0c6c1b786852a5a4c1c30285f3105e1fd429f812f106e103c5c283470ac12e161d98685085a11b4995803d0b3252da41bc5f306360e941a08836830b050c0698185071e1b6c097805900b60a1c1089523066a0d0418d868506de2e145f68be317725134272926b0cde40625c2c2112a460c6c1b7842d08da54cc5c2552389a6137c26c86db18f5061609780d32a461b6ca9681852a625214a2e4ce189de3382a9ac67f061554c609781b505be0ba4a4289aeaa5b134c26c8be0aa47518c5d3550d8ed21fd415695230ac1527616e8b309957103465547af8b3a5434a3c414381a650640a1949d070654b455289510f5e1a2c1b7831b178217d4a498c02a90f521c5fa549da93a0e0c06994190db61cba902c677240952761c1949caa5f15142d9856aa93b050ca9780d32832103436d8947124654d419d836f0f5e252ca6584e9128654c49a2949caa6b17d449f552f828654bca9994630636) (q (ReplayFast.packedGroup 6 0x1a4c5404c75885a49dc2194b458b2616340eb8630967f0a8459ec0a305612ce627484e5159d2bdea3b8cda95bf03642224add86e22ca2542c6090dd929ae2408a0d88ea2352494c8d908f230ba481c9031f3a146c78249038a2e145478048fd9e063e6c28c8fa291cb239416e82e7135d239645082db10ed1fae34a86931605199e19d838f0cce11aa327c27f0c9e2c423d7c15302ae01dc0d5464f85ba233a284c255044d12b649482d884df21148349008830b0a9c0c2840d02461324a0c83d5066a12ec286842d209a19fca2f82a308da2b5c83984e104de12b494983830a121ebc3648319183629f450683e50c121a6c32747af8d161ebc3f588ab89ae4cda3f5d49d11c91ebe48582dd16a11426949868b1a56328453d83e509ae0c648a444ada09a0a8c13f426f830a5064206812309920f5425d850d066a2b5c839904d054609bc47e82dd1689129e30492fe84df0b7c92e418586a6061425385090a0a102c21b82f715ae10b422487af095a1fac47b88ab04de493a455c8f71156240c18c8a4914fa29161b8935491572b7418c8a2b06e22cf42a283448fd712b4253850515ae06142848c75240a413c57b44ad8f5e129c2828ad7030a14245f088ab167e12b418c8a6a8f5f129c2828ad7030a142417b8bf10f5e23dc5428d0714f60c6448147af98ea2b7a284c35520a61ebc28444a78fd60d5477584a691ef29142fa85f70be2291a361c3e51885193e36186ce89d70f9462f44a78fd60d5468284a684df303c76e84d70d162114800826f25fe1824621426f89d213b4275868b09ae2114800884b0dd21a3c16f82eb11ee18241f2864f0da228c4137921891ef23dc8398cdc95bb1394266868f0d1604bc5948845109a43b41b8837320021fb459c92ff0a3a147c175861512212a160978add150a3104347868b09ca28dc18c8845109a43b499a90010fda0b7c175816125fe147412980710646063c3c387329a0b2eac6828ba2a4f3150c30892b725e93416682901386322852682c68b16520dc45ce4b3988ea1204606907311a12a162408a8520e6237a3f5c185054e404c3f5927916724a4a530ca611a0a17dc5314a618be217f45305293a90a17dc2f88a7ca4f31b5c3d79205a40a17d42fb8a48a40b29ec3018ca08fd71fac8099204a49f2fac56b8bd2a40b2bdc15386dd167315242b589078b8606ea3f5d013094e061426684e5209e240c18c8ad30fd628e49aa8371142d1fae8298b3907c21f9c3f587e510161ba48008a270c121b3c36a864b0cd60c7c2cc85db0ad60844a9a4903a09e1394266868b10962114426880f200241a43f68b3912062ca44998371120e182436786d50cd633be336831f0bb64014574c21115d1241e65193b11935240e266868b109a1fb44229069200220bc3e684e5120e387c67783e50a42147423680ed085a10d433c809f1212240c887c5b50d7d33be65093b11931241e2728d2b15ae33bc20491292216044418f9235061a2d343409059085a12544834b39a0a60ec41f0851d08da10b459c8434a09f1394266868b2a5e1b5c3d786e7108a400456f8b2912660dc464e5013830a129c3bf8c758f5e31d4775ccdb1a0717d42fb8a16990329843018c8099b728943018bbc98eb1ebca978c7519b624e46818edd86322872681c68b108a400417588c317ca41cc4998ce389d22f4a66dc4e519b60c6450b8a2306e2532a66dc4e5099a1a2c594884506e24004667c93317751ebe82983b10cba15ac33e867f0f5e413263ad4750b8229a62a4856a94af1aa488744a797c20d4c5f88b3f1156061425384ad0d920c645348a6b14822b5c1b88a56895b2d0434584ad0c1250ac4258845101e40048348755191e2b5c63a84ef28291d56304837120261d542ec8211063e19bc187811120112e1635284950d7d12b66468d1906e2134456b884519c641a466744a78d1625dc82983b100f633ac1f08b4119b61824253814d24f22e14256869919c9129e253884b0dd2192c2cc8cf7a9ce15aa675c3d107fd12b621992790cfa54342b58599209d129e2538fdf09523b72253c4a7095a3baa66dcd1915ae4ec4671862b299e344c27794cb1266215c40984ad1dd605345c2c43508661af49494825904a192a5a0c5f10bee29a259fc8ab0efd2b5e205848708592956305859f0c9522ae5f0818511562fc450f8a5506e22eda52fcbf505be2c1a52ac3530bee0c64345952f28562b5a455c2a706aa414c455865d298922ae1aa90530cba15ac33e9204830b06141ea93d30a1612ee02b818320bd06161538184874b0c7c91a41859756050c1b79419067612ec4558cf706120e941c783d724ae2cf45318a5514be17c40c24b3d89ca4d54523951114e922ae25d941906762eac345814306de0c642fb8ceb11560c241d2838f07ae495c5948b3f09ae212c422880f200251e46818b3d19b6182434d94fa967f31cc0c28c7e874b0d541a1856b0d7a0e94216843507662ce60a694e89653133459448ab82862eac25d8ceb283217dc18c868b06de22ac42586cb101e1dbc5948b3f0c1217643388341066a493c2194b29908a41a4425880f09ca494c99f81110cde19b42ef90ed04222e12455c4d7099a2cfc4558b29203122ae59c9073264a2d0417588aa96730d0c1aa856b0b32182459c932585be311259ccb4116724ace27484750dd9) (ReplayFast.packedGroup 6 0xc7c1089236976f2b043eb438f87aa0e3a598c26d0c992b0e209868281a72e940698185173d1ade561915e81a71adc0698ba3175e2b26272840709aa0a8423d8ac10fae21648af90891587044418f940895831f0455acb31084113ae2758c168eab2ad45608ac906e22b0a35bc75515222edc1508cb50d6e0ac42b28569209a05343418341076132d65d28bb70b7e061465a8bc5179a302c1b89355179d32d60c28bb70b6a16fc14c8ccf02222e8c1508cb499ef02448404cb5996a457a667c2a1209932d647b87d90fb6203c42e8bab24f230543ed885d0fb2203c1b8927926aa316a5dbcb33176d323683484b6976f2e745d2818517462edc613837126aa319e36b8c28976f06143aa8a9105422e8c83d8549176e2eac24d8ee70a0a13941b893491fb12ede20986a327e12cc604882b08eab0a9c3aa4a678fae1f049e14a6189d2387a4cfc3e518511d5663387550246267a3aad0130ea9208636b8a268eab319c3aa89ad030a208495b8c8d0d42299c530829917461a2c47b884d0fb6204c42b8bb7165213940888371166231bc51b8b26991b4adc4108755191a1a2c47b81850532204c42b8ba3165213941b88cce991b319c5994bb79652457c1b88bb09043319c3aa89ad030a1b5c41086a114c2423c47b8bcd176e04445f38b31966233da533c9ad0a8a499ca764a618a8a5472410c6d7030a423c3458c8d104223dc409885717ce13945334821830a51dc0888821211e370c53084e522be444c5334c8d8dae1a2c151904d02221a940c2908f1042370c530915f0fae15243e0856b068e520c9e14821a11e204c42688570fb6208465a4bb78d16423c42687db10422f325a6c3e517392d2e188928f06192cde34b8c328eb705d43ad4ab7899a2f12556c123156d299e533869b294a1b3a533cb4d1c3e2d2a410d15f18811d568048a6712ee2ab434589ad17e21b5c4108b371026213442288570fb620244cf8a67191a2edc3aa8be0991b1b5c5f94b37830a0a644cfd4e7133d296e26d8c8c9043299c4d685990b8616d44108813109a211440e88570fb6202452d94eb09c224cc5f74a5ba99e33e43268b3714821d5452d4cf999f23234689837128f120860c289ad0b8616d4a678c210b32299c14c94eb09c2136c5208c8d19122cdc4108932a56f1b5c4d65009955a51dc633c90713592d061c184c8966f09b44df4ab785464132556c12302221a2c4d6818512ee2ab453382991026213442288570fb620245f88ab712ee2f84345884d0fb6101c8048bb6965f09541854ab7995e319c80483710eaa19bc2049479198217646538cbd0c0a15141b485b8955b048c4d686d7156e2ab45f88b4117e618245978b338a925472597c9770d1621343ed882f0f82204c40e811117c2101c917836f165d2cc61a3948314112cbe2cc85c30d7a192c1f083ab075e0d1c0a6814b233e1094087809711892ade0918ab7155b06145e34a3f903a206c40590010d9e1b5433592b6946f182434d86ce9417204c42b86ce935b034c4d686dc940f13548a44a0590ae1b524d6c123209a1a04a3184c8933f4d2493384c88dcf295496c950a8bab20ec40085788ba729145494299955a28fa069ca910ba6034c14c439d873a1eb43e14299830a281c5568a5f05320c6451d8319133e175418c86c7135a0dc451b45d58632523a14cca05240a31143458845200221343ed915f05321b9c63042998d1632845988b290d36139414c84b30baa1b3a502cb3305be281430185f51415281659785f714092cce16f8b0505be2c4c59083711359281e9dd8a0716660b7c65c4a07a82a2cdc18c8a0714a52cde3458b3719aa2b746384b378d16525416f8add166d5056a0a86030bea293aa0acc6d0bee28f29ddd4ef1985174e2e98a908dcf0dc4a6445d381a6174c3735019880e4012373c18527764064902868b05461b9ca0a945f209951be0a9815700ee0102a2fc84d0fb604448af8c44a82b4064902868b109a1f6c0c28c8f282a33ec68b8d0520114eee902868b1972330c66a8a5318e20c6456e4c65880e402251fca3f09ae13346324a3f98ce134465745d38d160a8c069945f068e51bc55685d327761acc8268111293a530451f93c320d6457aa60ca09174552765568a6714122f829ddcaad174a11ec993932b106a4eec51f546f8d16034c0c2946f178e2f345e28a1917620dc42fb8b28a58f15149634c819816135c61045d3863225dc5698a17143a0dc42e94a3f990217d42fb8a3ea2bf101c8af4a6794ce17d42fb8a4094cf322c3018a66a8bf1b742a4945ea90b0ba44da5477a9ce5472a3ac6e71549334e66988e29b87370c2f885f714a11cc63988a7e99a711f46274cb5996a334aa2ac4d5099e33ea069c6dd06a2034aa0accfb080e330a9e4d3ed175d4cfe5489325266f2c4416d89c8a64b0ba416f89aea5eb0ba443b52038c9e2252069c0d319ee1974a3183aa81a70614091811f01a6142c9e983cf0755034e06983ab0cba480c2b552e3a5c64c9a93bc2e9137149761ea850ca09f413ca2a94cd1855493e26794c09fc73f8c79485191fd923be827945514d623bc9e48caca09f30848278c4ea0a7133465c504f88e230ba775c03700b93b761ff83aa830b2cfc0c24aa787ca2a9a0c2c18515213416088904c99bb1a144094ab3956611d45554cdb8a86181c2ed4a818d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x216441487cd0569416682681231745405e26a8b9ea013193c55247d9967a2edc80487d88a8317cc3eb44ad818e2f7c2a0831f095940269688ac917451f663ec8bcc92ef1aac41b47d9976e25dc84287d90902234a3ecc7d90d1e1f5c2ce85a9210a2f2c4dc86a903b220dc16a832718ce031a682c31f106d33be09186810cf60a8ca3492550992140ca30805309660e0c19d946f0082055407f9482999f1aac8464cb5869250fc9894c6788264b2253dc6010be629ea5dbc189175d2ba685292aa94db53c44fc4a458b4a08ba51fd247153108be300868726a608bc3c1881c946f01cc320824721dd25de58082e5201124e62d487d690434e9c35a47d98c0217cc5274233842208ca3ebc6b5106a1e0e3f993208edf0d2460c46b786923042338d3331035177e1f083ae8ba7121c35f45418d32102427792d70da506260c48ba48a4325dc54d44eb83fe126c35f44b38356333a1d2c48724c90b5e95186d284274394990418981a6084c0c486d717f50626109818925c2034c5fc8bb9148a2f8a11ac48f0d7d084e0698189042608d434393f1074a0b5c56e8baa874b084c1d284b306322082259c6d715450f8e266884520d2204c42b8699221644a4259831f02224a921d2d07b0426062411a83a520fe2eac15082d718ce505492743a584260e9436b8c04874b08d40c484e520f60a8410980d327e214fc16b837129960f8c1d28afd0d4a48d419382b10146031c5e582d503b206f21d2c4e501a606249f882a120f64b84159869b074a028c82f811124a61f643ed880f10ba177c65a86d287c73b9c92743a59a0a4eea16bc6d7177d08d697082130dae2fa2109c0d303124b841d293f11272084c5d182d709ca1a8c31b8687046a2ef455084eb0632204c29087e70a3a11b407688cb20e653dc9a58bcc842724e43438ce304260b5c11a8baa8427084c50e4235846a0c642e942d7942e291451241898312034c5d341898dae06245d64235899a1a1c409884510ae41a440484e50a7e182436a8cef0d9d062606986d7031a062435192e10f0641ec24790730fae285427284cd091e41ec34386a30dae063409783e30d6e2a8418c86cb108a212c3b790690fee457c08894f70aba19ac338854121da0ab416b82348d6f1394343853f0c121adc18c94f7045e206c51f9001054628dc53f47d78d0e28745f38a99178a0c6426a94f726a51e0e50a83a50d0e034c36b818d03124b845d184cd07c61e0c55088cb0632025c98e478381a64b8436b818d03120e945d183e30d0e14fc30486b706322a4235bc4e5099a204c422885720d2202436a915f0bb60c7c57443e3973e0d3c56b43a5942a2eac06986d7031a062483f92e1174613945cf84cd0d0e18241d28813108a215c83486b70da90e9697080d30dae06345d184e50542182451f83a507c608be29f864d045e5204a3b43e381a61b5c0c6951703110e9697080d30dae06340c4907f174613945cf8407099a0a84236904d02222eda0c6ca6d0be217dc2f98a6e83131b5c069818917f6062406992e10dae5274088818d20f61d945108be3153a1e0c34594cc831b1d945eb818d17c50626a4e81110dae4b840c4907b0d0e0e945518bdd144e2fa418c9016874b338c1f18a1b143a0e9451243e399c61a1c3eb84d5099a2f145f383e3157e215c1a38ab58fe64b7a3ebcce304261e0c4229069225240148af8403298a2f0a3c1c319152e2a841d2c699225218243c1421387c6524454c4189a93a044436b92e10312461450d8a27031a28720c4d49d02224b84a2686d7074a338c34381891026211442b906907c606348028bdb0cda084a1f1cbd317ce1a64109c6090d9d062636b83a519c60c640c48213031a2a5a1d2cce317ba2fa4466840922521f5c3ed87cd10ba416488583a5161d084e1508ce30312063455a82b101462f0a0c6c699081244a43eb87db0f9a217488586cf063e182491a8b0d20b2232a0c4cce317a62f9c461869908ee14fc30486cf10ae21743f9880b0fda51dc2ec851f0a3a084c0c4818d07c64b7c38487a727ad405e2669017225153363b28bf917ae2fec5f186990c12133450554c989aa43b28c2c4e52309531604f94c1892a10baa4ed04d0542034c0e048f189ca13a44784ce389ca338aa4ac2a11521417e0a987af00ae05d482f548f8c22288aa3bc53f0bb5517e18c8a20a5c3048ca2f94770d464b8420885030992413419d82a105460cd4a30946f15ae014c0548041091e0554a41c0f108cd51de09194e928d1517e091945f08222d02a2fc12329d2517aa34c12324aa132425d925ca8cf40ec9ae545f8246132492a837f09761432a11c4d5099a32c255bc4d5156d505623e88ba9d87212c29f8ec2a7774eec5e252d18246413255ac40715692ede5db9004956b40143eb87c11dce101c55a501986324b42533ca672031493e1b883492786493c3e18111101e53f418853f1a8ce51a29ddcb01117e2f0c20484e3284644a296cc68726a54ade232846707b2142a667c0a902a526b660e847711a5241e617847311b1061602a850c81a7034c0918ccf135a06144839476830b333c06989ad02460614a7584bb155a2d2c340867b09920f54286946f0152123c48386be999f034c0918ccea51f1a2426a884d0f8a38243368ab4a22701641fd5009a53622fa6e1c2ed117933e617188a0996b) (q (ReplayFast.packedGroup 6 0x12b606986db147e04fc2788ab9031a12b421a8347264e20d43f98562895b28fc09f818d1a0a13c404f84ad247a04fa51fc821027d25de13f84aba0e6027c0d084ab257e054a256cab9031a04fc51f84f10d0e2cf425692d112ee12445798ad915761694268932a92ef14fc4bb843515460d1c2d28cb692ef027c4bb8ac188161aac8ad842c92ef2a8c2d29327106a1fcc9ae8347085a19e45608976895b2a8429f943b095a102c2168347196f4fac2ad4b3d947e2a8455c818d027e28fc278943b264e20d43f9935d068e10d404f905e904316945d644ad895a2a6441084ef152d2b4e51f827f20bd2ae609f86af09e2034c2498a3f27911f5e09184c8827f13c409f87d7013e2ace207842e8faf28fc55993c8895b034c0919419061a0c4482e8b3d09f24b3a255c09f021112465698aa0827f034c36d813e84df1a5c676413f89e2034c2488a3f092604fc1519008827f034c2788491027e0c342428493023e031c1859055147e0b3c804421380a60144197413f947e04fc27880d309220a8c55c413f863e13c40698491147e51d453d84850d0e149ca0c8cb7064e41340888213112204fc2568433068e4b7c96487f717d609bc3eb84ab109512b6069889128321214193904d022212442498679095909be3438beb04de306a448c40f1121084e08880d309e212442939419147e51d453d84850d0e10a482c92c9042604fe6838cf1027e3282109c4f101a6124453d8493090a12b43468c0927ca084c94a413f89a204fa82cc429085605349a04cb789e2034c2488a3f1573124c80445d98a7e176253fc021041d28fe59f84f0888b1a6422244ad97822fac26884ac93df16a42d289da8faf428462e44fb880a27ba278cc8d0fae0a84151893901a61b6c55c87d705460a8414b8c8d09e22d0427d4821a92e2a8a278ca6d0d0e28fc2678407104213c42d294fe904314fc3438aa314fe169434a8820957332343eb82a10546050249cd44315411f5e3eb880d8db6034a3ebcc8d031a1f5c96889390d0e2a8c5e7880d180a289c18c84cf080e1a3c29f8ab892734b4464687d712712f9e95a9476927316940c68687101a2f9c267905912712f9e0c6924695830c7ca51493995422b4c99547d7831a323496887d690b332dc2688c6e8faf491c3eb84cf101b2f9c5f486090b4a4244993831f106a48d418547d7a52230145f4868f080e24e456089c7101a216494d9279119a30041728b0f0d5207643eb854d23ee16642c952a388264de41a25291a0b22eaa929c407080a2f4a923d2471799493e30492db264d491e5e790598b4a341634787d699df0d2460d44fb81a60a8c340812324aa13ec297815528c2014c0204b418d02048c5a04c8d95662eba5dbc7f325212cf608f84ba965332344224ac98d321f643674ab38db2034a540c69909de102496b86ce94af015428747db90ae1b423e9c7d3099e134463847d39972136c64246678692303a1c7c59b0c0e08ba0c4c3f307da017209fc4ef0fb5034e069813f17da062409f80d317f10ad640987d283132edc09f80d3056a04fc0698a570cce2edc09f80d3031241cc1c7952b15390e3e59e81898cce2edc09f80d325a20e3c0c492450d561a145108a9d17c60c6434784e51a0a43b2333c13f01a6199c52bc4cd25a22f8a333c0d3248a4b445db8685027e034c3338b3d176e04fc06992d1248a1a141c78667953a517c5eb8be319c61f6a1c7cbc915922f8a15ac2a305420626a2e8a9c827f2a0415a813f0546062452f42b5871e04fc1518bb7056a510a1c7c13f056a0a845504373871e199a15ac13f176e0a8c54094f1150204fc15a8a57176e0a8c150868706e628fa540d495027d295e1508b2919dd0dce2668372856b2edc09f82a30542295c9239059027e0a841518bb714ae2ce4540853f052e1a1c0c48a3f15662a5c53f840910520ad43e594d320f9491e2668a3ea0b3295c5db813f05460a8451f94f10d0e0dce27882eb0d660dca25cc5d926ce12e2594d07305461a04a0c81230992140ca30805303560e0c52cc04102a9295e09f868128d109be268826e949f1a9c2a6868292ef0c2c1869055023e4d923edc409109a2a0c3ed831f29c612da222c7c92002102427784450da602bc9c8413f827e2e92448c34f08651f663e78444827f2edc82c84cd0fb204fc23a848108f625dc2728a5714b222448398a4e94af1a3c3438601063243b4417884d063e1fd43ed830d022212dc33786b30ab925de5db813f08f612043ec9059099a0f8c52b897695bb1a9c8ad4a57911241cc50c497788ea28ba3e6c673096d0f8e34387cc827f1f6482c8bb7031204fc1f184e5099a2894569860105be25dc8758b0d063e49821f1c68715a650e427284cd21d621345ed831f0fb6538c894413f8fb241645db818907c617cc17484cd09ca295c067907306e6269c50c840729e204fc355944f211a07645114373899a17cc27294970d0e04bc18c881316522b7487593350fce0dcc0b0851d00e2063c1f4873d8f761cf252bc4cd09ca491c4bbd0eb0c9e0c7c4bb43e3942a17cc29f82e909ca1334343831905be13c459490eb0b3a0f8c18f8bd91376295c58152478632530a522c609148904fe41a88330faa400409f84b6a46b08444059476927317cc49c50a580e2455a82fd52711291f663ec8a908f9b1acc27842b590ae) (ReplayFast.packedGroup 6 0x128c39380c516b62c1443ac3a905c621d2582cfa31b063b8c3768f3d1d6e094c06e91868e4f1c9c1674adda0c60a2c2a4856b15ba010402982250ca217aa56ec549070a29aa4deca29167a301ca928c0290eb2c142728b068e63140c09084c485170d4c14586db066a21d4398823901a625e630e925a8e6315142d983350db64634069803b006a08ec9339277066643a4312873103ba25e243ac33505161b6c43a80d30a8e496c31085ed262226f41508651223a0ac4048814d28120c7c8cf835122b6010410986ab1572273c4e6929f13a5274658a8b1b08f62c924dec1bb10eb0a2c36d919f007600d419b8569037208e411d9291267e413c24c82a322b60c44185814b029a4fcc164810f1a9a2ae45f388e510e90ea64df84e513790a2e36d828b045a0ea496b85b303764c843328625066e15148cf82a50a8a1a0c2c3931c854b19ec14f929c85170a2c50a835325ae16cc11d803b047215140d181b9068e0cd493383330cd20a9482791dd09860a644e88add05d22a4256ecc2b18c2306c95a8c44854b1a9c56e84670b260b14152428b86a60a2a93bc5b30cca0fec02d83cd0b224fdc0ee428ba5ae15142d984990d4e49dc11d80790516189412b858ea4ef4b5c24c86a70a8a16cc2519277037242141d486650c4a4a760ee83330b2549de0dd92d709321a9c2a285b3094611b41a3803b006a499c199858d0b261814312862303ba0174928817d033213842818153053202445d7927725fe4a7421352d78ad24b5c1169321045a0ea48cf8665247a4c72588cb1117a14c8603c835100814c7655c89b496232c445fa8b671d36301a535d2f524b524a65358928a4ef49dc54a531380a6014419652d7a5ae285297ac5ed0c420892970ca3308f628b296dd48f14494b5e19a92d68347068c2f552d7847615a411c81b9006a00ec8cf918d0db64a441a9834724ce413c8ee84c305324b6c33283fb00b6077c96b52db853248f496bcab913a319a44e689d91396274495ac5f514114a46933933f25220d4c928c6ab06664942948d2a50cca4cfc94893c8a54b0f3c1fd5291a47a47146b652838c6a1992923c14d2281490619089b0a47b09940ef5235a46a234c2408c20a46b11fc23d88d8a407338c5d251dd8a0a1324090914f8a1a0f741e78664a21b052c0a6810ea1431b3c34b8c0294db29b43d74cdf96ce0c845884ca589d2337a47acca511e9334e6698c2a961b2fc43088bee96172c343088b0a972f2e643088b969133226454d5067824206640a9447395a611ca831c1b920bb2ebc82cd48515213b9e0ac8157033204b2725c413295535c601d83ae9adb03041674d058d020b42678c4a324ea126265bcbaf195f2e7c23d8ba4994f068429c48f5994e13bc65748f191e223d427788f2935b3b9c4d64c8d8d5a1a0a5f3caa513920b9c4674b5b9622272417088ce968304842644b3d97d613945fa4af396b613bc5ac4ab99ae207e40fa81ef1ad92aa602a805903552a360bb850c9503067c5464a6d82ee054a522c1f3136903fe0aa80ff02ad24e6168910d065920969fa89db18b6168c63141a38a8e17b49a481a30ad220949d8952f0db920962a385ed07ae2094328863291cb0bac97a48258346151c2f686050c42096c1c6823d00524cec2b485470bda0dbc1a0882491370ba44e34899a8362fd2412c5990dba1af42168299174a2eb45ce83e50bf620941cf45bf96ba2d6c8338b568347151c2f693490a8e17b41eb86db01ce06d40d185bf0db216642b4889b0c661aa42be838d11ce24e41a088e5175e0ba444c82eb085a124c43b493983722a42473d24100ba00d49b648e589fe030c235489b8db606d436c86290b9922661749277137a271c4d889b71376133c238868f062617ec70441a380764cec1c3825b052601440d1936c8b7f1b64255c1b503724cfa073c547044217ac073812328420c3c133818323b9039e2a382210bd617b41eb8939066a0d042b581b5037212ac07385bf14d91b0e3618c0e81cf2aa42a382210bd617b41eb8a4506820cd42b584ab037206d419d86050e621b7433d93b10d7a18cc23491af085a0fe40298057047a0c3c14c80230a1604440a5814d08c2043c95f889b1502039c6a688e51131039e07388d49137043c4738d4d11ca226a473c0e711ea392c4734aa98a8e08842f585ed07ae0d0419a856b095606e40da89390db229b699b8aa4948b151c1108977870a17b249cc547044217ac2f683d7066a0d042b581b5037212ac1f1473186220c2c08f914e89570884151906325920c2c19291af00ba195401a823c87c74c94398427f882a49520a0c0d30db62eac0a0818d191a0a8c410868f26421fc48008809175a18245f3929483371b645d7414181a61b6c09f8c8d02822cfc069846d12ee11b4255905e828332345798a6d15e6323409f893908da034c13f81a1033605041f18a4509e3133c5d143e395620f8c621419b81a6048c0aa84f1033509fe55c827f15510f8e26783e295e70a84646813f25362b665cf847f11752b4e5698b9f08fe2352569c471173d2ae6357847f240514ae9418c268977307c2388c2c8337048c0cd8b411695066e06984bb033614e2278c52b074e5092239cc2b11c611cc5d044ad844e48da09fc4f1027e12b434082a3157210bc04f8ad29577119c8f48460947f2e8457e80b31175))) (q (ReplayFast.packedGroup 6 0x5441448939066a0ccc259904f0cc6130c2708ac88cc7141432c866307bd193e02e8a81017a0432259d1330d564eac23392d70182030c259452182a204842e0854714d615ac9a4925b0bda187c31093530c9e0a8c8ad93c91502148408682cd041d193e7fc820f0a424024327905e8a43007402083fb1949054609085c114d2054409085c123064d04251849908da499c2a4833327ee49d4152925109c20a5c0cf801d011205641f0809101a62f9c2908c71240a439c514452190ba418c290485d95ee2a6c54a89f9150e0c5450345218a424bfc58692db0a3a4e9c80c452190ae21743b387ed055a1474290518382a2034c09085c10502460c49c93f6a3070484140815101a61704933833303f6460c9fbcbaf27e72a4416f8afc82a3126425181210b82151c535934924b617b430f862126a605444de8ff882a32a04107928f003a01040a8805c9413133c5044ac9973e2e845649381975218445d549398ad607ec49c528383f60b3a561c67f0cee0b4a547d2831586014c547534180824a14380426f8d1e09ba8cdc00d02c2466a947c101041d494692892a50cca47141ee8d6d03aa18d2941cac3295a2a3a535c547269229aa905c5c10a8a07641998cf8a307128c24c8cf11ada45560c1832ca24b01748928156a267130c264850102fa0172831cc8109aa33ee26d8c1099f31aa42c94ca59502055408f805d003a0222090d0630241323e0ef82ce927319fc33b8938959310145644b5b8cc60eba583c17102592b0e0548158951f2aa48599282951b0fbc8aa4a45aa1a329467d49bd85460a924d7cf350456014c02d826107f6199243ac41306890ea61518cce854b1aac56141218242508482e428b89d24522090c12103760a94a9785450b660ccc145929b29ca2d6a152c12103761b6ca9785450b664d241998979054a0a7ca7242a581a60a2c94d8874851719ec15286250b1904865d786db196e417436d812113720bb417188bf210a2c02090c28b024215241d4487590ea26bc4d3487585da33e21d4c351297d048682e828b137a1264899887501a6291414f9081012200941d48121155205245478a8d098d0486840809101a60a7c89981550242152420a8b07151e50648ee92bb0ad20d12547c0d3151e166499388350f7e28549d38ba5241e4a3c18a8b58960f482c9878726875344cc1d44a45851641744de849910ea2c1a1d4cc8f075121d6899935310ea00941d4934121020a7c091940902aa0c44193937515524c4428682d50cf249521d4c50507523e045228d8290eb21d48c19341871a29aa8c1c2a1024650249c0815490eb4d4c899850510ea3e0406481e11d6e460c79e5133813a4214843815700464afc08549bda0ba26f42098b070a922142583c0d3160d26f682e828b0a8e4d4c9a08a6b06764d2432885eb044a015c02d89bd0826142c899885108c64fcc06253418a8e4174150907727ee4a6c209802510a24d040a49409270305d45a553418516055408f93332702496c310861f0cae4d029c0c33b27a6118a316c62d15252a669c08a98a8bb0a7c964544f8b462ea2a26cb9f08e22e82a21c4f7252d50ee26784d117615086051941b86a6461a9d3c6030bee2ef2899d3f30945439e6038bd118062d9c4998689062a439a647d133025a4e9a638cc8f1986135c6384c8f89aa136c64747018e021992a0cc12d282b105426153f7a536128a843c09d210d4fce04e8ee6a7d7142c9e993bb83060c324e2d26728c6130a4d7c9c5137e26e44d88e9b135d4e9e0aa815701064e4604e81aaa6cf0cec2c8535f88224d7a9b2c25504b617aa9a9c5470cbe19649a4925aa2270144889534b82f2031a0a8c11f02a14d06044805ca66f2bf417288baa267015c899520ba626482a8ddc00f23754cce0bc80c4a64b05ec096532196e211ec5b552d782fa04b28c6c05b04493f161e08fc48433175c10c45bf82fe104c066428b851616fc8c692b581464a7621992918d020ac293bc2d505a249060bf80c6a31b16fc44a809f0b7e0a2c8c3c40f0865068e2a381a28b7f0a2c2df86db20ba0a84534859903720ac42b280d3029a50243288cb7175e496c18f929b03724f440208213223a26f41a086830d1a1ad441990010752422288ec41310a116fe36d85be94af014452b4be78d165232137c69904dd23960608ccf212649ba44acbe711ca225417689a89a9b49742644b1188823512585c46d08c6413a535c54714d516fe831828b2a5e15242b581bb0b7e197432889bd15ba010402980512626077c5828b0b160f52d43428afd05c60c8414e89a7137227144df84d51b952c16842829f0e4d2b761c183aa937b0e3492d45bfa0c60a2c2a4856b2a5e2b7465b85be90a30a7c9af45bf845206ec2cc919f0c6e2c1401b85bf06520acc842829f0946197490583ab06de0d0434186ab0592141442883a9137916fe2cc8b05037616fc5838b0b962228a2583d3271066400443a86ed21122c2c17192408b7f16646a68b070452421484084a3029a19741d5836f06760d044de93450b7e0ea47d18f5d05fa3b8a1d4c3a905da23c2428cd831eba3e044288f3c960f2c1c2854d4d87de0df41d54b0789c2015c0c0817d02ee077c0a982cf013a2d6c99386ed10662c2c80082e3248241f2582c1bb233e0104029805100aa017c98981df025a142ca37809d055e) (q (ReplayFast.packedGroup 6 0xe4c84d4e73824a502221cc61d0871375e7398dd6aa570c440bd830a833b067429c4b378d322cda9c6c5ff145537f66fe938f2719125e24b848f0a0954a69a48356aa4f137426f8c6a94bf101452f5525880a11c42105523880e025421053078d0e4c1aa8ec67b0cfe1632a8bc1d9041d544634d8ae4aa1b1a9435f4dc78272371aa09c67b282506460998190aa1707642c9867f05a153fe2fa84df102553f620a93daa9ef1a8c36e4e0b9c164052a7ac98309aa2652a78c4d909aa25eaa77c3b3075e0d1c1b7928aa4d754b493554eb86fe13e4261407980f200faa74c31d09b2204aa73c597067617a2a72c3492029538e15d9122a9a714640b18194a99f165c2e35011a0224b9a1e5c3a700f60f2c1fe54cda2ee00623c9c7990f254c2629e9308a8cf17cca3354cb9846169461448eb997a120447548fb88f611fc47d54c3850207541075437a86e0c3284cc073213112e62fa837109a212e2a5fc69b06420c5c70750e5a52a43949d254b58a9617aaa56c2210379529e2cb909505821a0aa4ec2d105aa05fc9b080c6a92f10349edc4c927b6130aa4ad27f28d5299e1ee8a66a9230f741ea921aa77705f49dd548f80d607dc324933c9def01b40348ef6a91b1aac06084668fb3139497f46d38d321f64369510b880a1a6488584e908de1f62a44c49308691e5e1bb879706995216190829d05fd4c7e204931ea9070304085430f84420c3c185867f277e17b244bc6890d16225aa40c655280951de30e921aa8e70adca394dbf84c22b22098c13d026236faa39c24f03a151a60e890d5a1aa0d7a682c6791a0950a62b990daa7eb15cc1278ffaa76b07f41639094a3a30f1ca144e57842a2da41b88b6e9c1b0f341b64e078d12137440949f78ae615d472b49f59b2a381c0998e0c93e747449da89f713ea167c4f949f78b3a16944fb53b58b4616a42d58d1aa3a34fd4631419780c604f49da91d1032d518e0fb801aa8c3099c3184d5d81b203a40768d5ca8bf15fc0ef543d8e720652a1dc3bf06b950661b784c2a81f0a74180538f81c6061c6fe938ea7570ef41e38de8a133091c84c90e6a74f366c6c78d911b2a1d346cb512382be448a9cac15f01b2448e89180b4a67b090413c49038ad606fa47ec90311f9493e12e81dca2c3095c14947af8f5e05cc0a941ab80fa06aa234c25b22c211a257fcaff05be2a4a8d5c0c10219426e1db83e89e7315341b4859294f3101423894a70841216e14f88e4905b16943ffc5f90fc31a1c704866b26a11f7605190808e9f1a4430886ce8a2719f41a184c8895f1a0433d8464894f182c9738f3929e910e62a5858e872b167c53c432b863e070c16842fb9002216a17cc38d098509ae8d5948a842f134c0e2c317102506c62a186090d1e1a14171832b21364a54253816f04d6193440e881f10161ffc99e85db0aee15e4125843b038a06c410a832305f61e220d8c24b02de06c441484af072a204c17c8216872b10ec1e0851309ea1f7c17dd0d925e109ae34786090a860cac94a84a702de426c171868504da09ac0f385790ffa1ffc405881f267a176c52a83c10a2a06c44168439095e13d43ee87e10f1a1e9c191837505f20e5440941b185f606c410bc74f042d426e2a186090d1e493c35a81e70ba941b603983bb213512de83684b69d871a1c76153898486503a4f2c5fb13c932862ff8ca0a6db088c10e80d2a2f701cc8bd535d837641dc82b535383fa07728fac2bb23e94d061dc843f06b54c5e040818321bd4bc61df835aa36305b48d846fb8df64ed296dc0810a4a4a927d9c5e51f654b5e2a385eaa54f01ac00b52838a9648fa854c061000e42a2894c117225118be2e8862e9ce70ae415b8e72a4a31384971522189ba109a90cc6052121205614d8814a42b4aac8089362a3bb4c5c35a51db8f7e4e4a8d5c85723071fcc97351518b1248f2892d081037d447e34b92a6a1cf091c8d5509d857642727e2c4e11f8924e62dd8938a11700ec1d845d98be6176282fc5f328ed05168ed8144a0335224a3950158be64d72804c06324413d761a0911e9cb31a1c9ca4ca582c2486242ac24310a92ed6122870f0ec24dfa371c5750dc64542586c7450dea004c00181cc95ef035c9c4903f1062000490a4ac9810a4412547c493085d1cb62698407012a1084396908a94cf096c9784a5f905e1f04210911705520d1ca1e9014940f139483e412180ae0164318402d824206dc09085c1005a29a24e2c1d5155d00b61a8802c92730a04312866490bb299c5d1402d824206d409085c10a4200b203ac075008114862a483530ad512ce8188158805b0484016952f24164fda016c6db00590546a1d8bb509b62f12016c1210b82499c0a8852101a612cc9a08a8f27ee24e442e904f005924e6a319267138a477407ec6ab0182119c2a480f1866615aa016d3f70242170429084b32682034c547946304520544933885d23ba034c773864f01fa03c401640fd9dce015c0ea812d041e03f40aa464f80a2067c9b640f183fa03f407982cf155e0552016c0d31dce04bc3278059065a04b40aa80f11cb2480c6fa8f5d1f023b8c7d180650059217635594ab01824b5c95b819902a9198e52f8a9a8967048414482810082198c05484b32249198e090815105120a049fb82070c9e12ce09085c127ee0a0429080d300b20cb494180af24ce) (ReplayFast.packedGroup 6 0x563c21d8da501f2364c0b1873f019e017cac08d9b058e36540f6801b0dea1ce43f7816300be015402891731b4614640ca558182c61cfc06080cf00be560c3f78d99049e021c6ca8da32b0214646d081952b0e1cdcac69198ab230bdc0978126ab1f03045d0558d83ca07e4ac48da8ab17004404181050e7e030406780871b46017cac383331b3e45648bb87a31b521be400d81e52b1315a48925587810e368c0418d9300be01540288d9d25ba44f437786f90f221eec9eb83e7094a144428c85071b4d560e0b082450fdd45de0fc835d22ee006aac0c2c5059a4ddaabdc1610496013c25e878b025e465c1918d9105ee049aaa3c24b21b91cfe05e80cf05660ed48258d412a8e560c39f8d9f078e55ec6d58d951b7f099402e473f81820ed41b6904b2a8e043cac08da31a82011c05e80cf05661cfc6d583c3079236846d39587244a076c6ca473f8ada36fc2c48d971b2a4dcc0f6873eaa8f56148258d41008e01341da80c1017a033ca068d9f078a551c6d3540d85660ccc7068d9d0ada1aa48fb800b058a36540f6940ca09703ec8255587ab0e369caaf8011076a0f8406080bd019e0accac49547021d5626965957aab0f0f14aaf5173848609246cc91731b2d55e61e89546a09703dcac08da32af2366c16182cb23ee367c1e3904b04ce36aaac1d583021e0204ac2d5811b45560e9659581877255fe1db957daaba367aabcd5790102043aabcd579021d55ee023804d076a0f1c6d5805d04c2096c6cb8d99035e07a40e5873f8e7e006aabccd93018202f406782b300960ed46d290a71b3e0efc1e283c71b42369c6d5805d04ca098412d8d951b2e36640d781e710aa1d0c09793bf1b21429e1998e0d214e008ca269519175d55de009800b22b6367289ac0cf01de44dc6d2470982b6057c6c780fb22690dee0388187076e08346cc945f0e121ea43da90dd02c2058c0af815d1b36369c6c78d9106f654e4abacda501f644da1bdc3b70c6e19046d591c5258a17441bd84a502b25402ab9c3dd0c6155ae0c080c68e130edc86c835d0ada01c4a2f87091b4e058c3f787b1109e55ac31b864100a601543198daa8e130edc86c835d25e210dc87d870902c2057c0ae8d9b1b1e364495f82b3058e36542ba81e722ea36ac6cb91c52ae30c1c9894709a8be0edc86c835d0ada4bc421b80710fde1c2439987590f4e4124811956f00a6014402a851121de141c6ca84a503ce0dd41f28278a8bf08fc12182471b2a36ac102945eaadf033c0ca556ba5e2110421d80211b1e03ec6d251fb819a363a877c1fd03bd412e1e290ef1b4d40de00281ca8b5b01b400b448383de3694081904a83df120c6d595570ade4b0c31e8d990f4220148fd86b303ca07bc2d68d950aa21f468929406890701f41dc848306ba0d6c2b9843f087636546c78da704ca05cc81b448380fa0ee43cf87a121b240fc85187b509061f446cc956b2ad91f4603e825b14ce4bcc02e870d1b4e366c0b88d8f259a0ae48d84483a1b21ed43cf87d107720f746d3843b0a2a55b46cc86b30906033c825556d80e619241f5556b8a2a369c0bb805d047e09841328d971b2a06bc2b981eb039955360f9933caa9307e400c5039a32a36a431f95690aea0f1caa4806f1b2640e46d286b30b62200c3cc835caa9346546d4863f04a255a4aa69548aad307ac0f48da91a825594ab3d1951b4555960f3954d0eba439aaa6c575078e1b82aa5c07304a207a48e847e380de058c3f151c781024712877c3b9262e368a51bca371b2e434c3a4878f0c36175caae4a3787b2060c12f92cf060e01f46c9815f1b1e48448958224860b18fc2b881eb0486000c0d78d9704be089c115822d060e09d46c8875d21b21bcc96180171b3e350451b8da7079205a41824a3784be0f640c19317259e368c03e83bd146e05746c9509f8c7e07ac12191c7077a0f246d18da7213e000c0d78d9704be4c5caa68d40a13f18fc2b881eb0486552c0e647e38c7e15c40f583058486427c38790ef035e1f8c1168d970c364ae482b85d1060a4132ab1c16f02ce369c25f8d90aac313b41f5555f8676367a817c56d02ee0f642c4857d1b2a36a412181eb205e489402e8da300fa35049bf955d867636829bfc3b722d5427684e8d8ea05f15f46d485891b2a07ac2b6826704c218946cd8d9721a643ec3ae902f1b4619249bf51659b1e037c8b2555b830e0574aaccd9102b24efaaabd55103ea439aaaac4d721d5554e0fe81bcaaa31d7486c92c2aa9f3664123864103ca01ccaa78da9235a1e84961554f848e01cc0f291d103fe3652aa6d1b3002d552e87d95498eba09e2aa3c5250a1955163668d9aaa8718f431f8da31b3209648bf554188b654fe3668da6a3d70ef403681f30c8247ac00d512b806a0562669d23519a522f6053908085d722f454982eb1781444623f8481197543de5f6847b1791359ea9e8315150d355e584832116bd27f64fe8d6701ba39a24fec0ef1aad246603490f6922b44ac888937c911702fc08548819102222c48c80971229222e049809513f92206445886101322202a9ec3190626283a723d53d1c8e0e646d1553d87360e4c6d050b180da42c484d53e781ae02e268ed3e71a3954ee0af843f017154e61dc851b07d554de04590beaa67030424c553187921fba897c061225d54b61c9909b0bae1ecc3d38376a137)))) (q (q (ReplayFast.packedGroup 6 0x46c4ac48d4103f607fc6cc8da900d613cc377946289e756248d881ff1b5253346d38d4103f6366403582b30e2e4e9cad78d9b1b26427c6c780c3017a23042799582ab5f05cc0b88d8f217236429d3c17502fe05ec6c993a71b1d56260fe91b0aa7f16040ef5353a07e1bd400d51b18b6226d289fc051004516c60f285b11b1e46c49a9913ea363079402880cf2362009c6a051b18e0e16c60f291b10b62350406e913ea8631c843d18360a3630794a1845b1aa7e15b40f280510b6215fc2c08dab1b3e46c4975c0cf004d46c615980f71b26559c1e3807125d60d746cd879f02f6060c81f92cd2362369a2d8cda90b6255860fa8d98aa7f07949abc05703bd44fe02b953f1b524c14a9f8da90afe36ac89f8d8f02fe06049ab513faa7e36a42bf8dab0b02367c1e394312ac2369c0c18177227e364aab0cd9f088215b40ad82b301721c843d190d0aa7f07e46a054d3a08202e2a66c181030605dc6c7909f1b254d4e02b801f017a4d4aa34c17301da364a9c3c0e91b2605cc8d6c0dd1b1d1c1e6c7817301d2364a15cc1e5057205d40c18d931b4e1c1c06b91ad1a810ae60f28d9b04a651a407b82050402364c6d48d9901b218fc03782b904f21d7486290b91b221b349c354699a8203746cd94691b2605dca9f5469a13e4dee0ff8da88e0f060c6d38707235b0f2410282011b523664123863f00de46b49bd47078306369c1e4817b1b224b340ad80571a8201a48328b110e0e367aa18c05703b94fd615c8d9aa27f079489f52eb82b6094c1e390c70882369c0be92cd217d44fe84f8da91a8201a402b90f50ea24c146cf856d0afe36ac1e392172b12367284fcd4103f2366c15c909f1b563504034913f1b3e4bac00d8da70dde05f438b93a7a05636429c3c17d1b4d427e6a08069213e36440be9357aa7e366a89fd0f5056635040348187015e366c0ad858922a24c3c0f28d99020a433446487610ef244fa975c06908820f1457b428f846e0a3a84fcd9b20ca4bac6cf83c7213d4bae6cd9065213e48961e1955ca34718fc13c50f5830e02bc6cd81050572228284fc08f02b60ae485f5065849a094c1238d971b363664a0383271e691c1e3838e1780163f5a564c25103e20ed41ec83cd07a6369c6d18da100da55849bf48038ade53341b045bf847e16fc394c56d03c516fe2df94071b3116fe026835d0f461be4022824128c6365c7fc85870b0603746c787290b7e385a38ec71d1b360134022823f010e459c8bf83d11b3e36ac2b785b11a82501c3d2c2c71b1e03748bb471d848a094c6cc8dab010e0f448b3463583e215cc0e745b180fe0804011448380da03a4a694305858a456a139c201040a3664aab8da883df0ae46c7407d80fa008a0e9c52d0a1906b63668daa81ef56bc065c07d019606b46d240cb83a6120c0f28d9521ea36a403e81ef1b460f4407b8d9f0196365c9ab82611b3648943868da71b1e0f1415e93f48197365487a8da901ee367c2b981d303de368c24181e500fa09cc02b826704b6366c6cc9065060a434c6c787490f460d7c21b80cb26960acc3a18d90860b0af48ba87490f4610fc1af42739b2a06bc124821107a22b24912870d0b6107be0e9848303ca365487a8da900fa07bc6cf83db04e6365c12481af060a017438681770b6305d40b88d8f1b4e366c6c893a7087a0af438e85d10ada18d2182c1d3090607946ca90f51b52099c12d8d9b1b3201cc32482b7270e411c8ba40f780fa0c146c780f700410c1603e80211b2a074c1398d9707b6120c0f280cf20ca36648d1825b1b2205c4ac641d3a1ea36a46ca8dab0ae2094424181e525d640c46d282071b321acc2d88803216e1e94a3981cd03a6366c18285d1213d4bae87a8da9090618fc48ac2071b31120e6ca84831b5624548c5d0251b31245687a8da90ae209440f5863f2862369497580f71b1e1acc15d81d10e92201c2d844839b2a01f42418d992862369448a8d9f04e6365c0139065835e090c87a8da903d6033c07b8d8f0576072c3a287771fe9245687a8da903d650c46d282430ae64bac07b8d8f087e0aeca34448380fa120c0818026890736548c582b31b4a43d46d48a671b4e096c03e829320ca196c1168da30906367c1ed827325e656343868d971b3605c46c781af1b2210f448a518b9b4a43d46d48a671b4e096c03e918b1b1e10f414990650cb608b46d184831b3e0f6c13992f32b1a365c6cd8171035e0af448a8d90ab6315fc98755af80fa07f40114fd786663672139c3db00fa4d5c1308d9b00ba1c34127815b02ee05c46c78da7057a4b347eb871f0f1a1d8485195af1b32079c0e883230ada0bdc31982250c6e08b413955af840e08dc8324fd79fae40c46d250f580fa408a0e9c06f1b26079c0398da3008a017c86981d11b2e0adc15d8d9b1b1e4d5c8c883cd1b5640e46cf400582d60af486e90f521f600140e9537daaca365238ec1d30e3a4df2a5dc641297555f61e383c32af956b635395ab86d2119aad4c0211a81569e0af81612b4b363c1638d9aab470b1c06655a1810e5612acfc0cf01ae56760628d8ea3f710dc22091faab371e6438b959b05660b1c6c780dd0171566e8038ff91b3e56662b6836090ff36942cc86bf01de1acc43f559788b6369a810c3bb204156563a38d94ab27073cac7c56d0ae618cc32a8da8ab1b01fc02e55819b4e) (q (ReplayFast.packedGroup 6 0x1ec43d387ef2b064f5c0af815d1b3612946c78d912382116c06690e9264907bea2f80f71b2601bc95e87090afa16046d58d950c821fbc0f390f282b70cec6d083331b3a0f6407b8d93000a056c6d183ad1c8e01b41db88d103de4af4384856d040201fc8b3958d22de008c6ca823f1b2e07949d442019b4601b42cc8d990c9207d45da8c191396366c332801d238907be6d180f71b26369428d8c11204a366432486db1831056e19d83330102032c6d2815b1b1e071e22d90a682b70ccc19d80cb0102008407b80af0211032e1d892da817f001411f82472b1a3662027c1eb231500161008da3009e0edc6d080052abd013e1008da300da032c6c9804f1b3605fc6c780d90306369c28c817b259a07bca718d94809f08046d1806d017e071c6a080cb1b2607bc6ca815b00a2093c02787390906363c0c08da70a3206540678020890707bc6ca82011b4601b40ad824f057a43040f2913e838f08046d1806d017e07bc6ca815b038e36a40f8916b049e366c0bf817b1182363c6c881c980361bbc38b91be838f032c6c982011b4601b40028d9f03de36540e38dab0afa0ccc6ce81c9049e09241218d9b1b2e36640c188c12902369c89e8e470a32452a0e4c2011b4601b405f81ef1b2a056c8b641c78402368c03680051b3e07bc6ca815b270e094486e86f32345032e1008da300da07bc6ca815b019605cc0ba8d411b1e4dc46cd406d80da01c427940bf8ada071c6a080f71b2600146cf82011b4607bc6ca805900a20db419d8333067a10dc6d083ad00424b7406780bf1b1e35446cd817b030636442658da70962303a0e3c0051b3e07bc6ca815b038e0ccc6ce800b03da454a0e3c1ef1b2a093c0e481c71b3623049a993a6800b07bc6ca80051b1e05fc6cd824f0402368c0b98d9300e2120c6a083b90ebe15d43838daa8ebf07b49c147078402368c0028d8f02e6364c038815b03de36540bf8d9b049e06046d390210c6e016402b85958ada18ca241c0051b1e165407d84828b2b08046d180051b1e05cc6c981811b4e14646d285390b2a10ec46c80bf185d16566d2800528d2363a002c2011b460ee40f78d9502b616546c98071000a11046d3818302fa366c966824f057a42fc06780d71a82120e0288020800b08046d185951b2601c41dc80051b3605ec6c8848301b23512241c1ef1b2a090c6cc82011b4616546c983b900e22bdc24140058402368c2ca8d93077201c457b8d4103de3654028824f000a15cc8118da88b2b08046d183b903de3654065817102ee05d46a08d911b4e366c0368441108d120e8128d40840308046a0918b0402350407b8d9300de120c6d481ef1b2a07ac0ad805900a21c1c1ff85110ebe033c2ca8b11206e366c0ca87370eea0adca39859f05e940de067851101ee364c03781ef1b2a05fc0bd8d8f259a538a588c0cf01ee364c037815b287a1d123afc051040256a2383c6370b2b07bc6ca82011a82120c6d481eb01ee364c03781ef1b2a090c0ad80510042033c13c875d0ebe431487d8739032a16546d385171b4a03ec6c782bb206e02d22cac1832b12366a241c201232a3502100c1ef1b2a16546cd817f02f623046c78d91040240fc8df4201890636a42ca8d9b0306369c0ba8d9300d21c1c6cf820102b6013c0f78d9500ae0924121912c8e0f16546cd817b1b2205d46c980690306369c0bf8d8f1182120c6d481ef1b2a056c02b83c50882430c5888d990492196c6cb4595890636a40f78d9502b60164028824f0b2a363c0c081731b4e364c034870723623664330913b0e66065428883fea277056c89d51b18e0e16546c781731b2601a40c08da7090636a40f78d9502b6016402881e92362065428883ff03de3654127815b0c6e194c4248dab276f54c43ac51b18b2a363c0b98d9300d206046d381ef1b2a093c0ad8733227716c43f747078e0e16569c381ef1b2a0af4127815b0b2a56bc6c980690e8d16560f78d950e3e428c0f681ef1b2a0af42418da902b6015c2ca917500d644b66cb8d990cb708dc89d448383de36540f8848300d2364c0b9817102ea363c6c88d9b057a4e1cad7912d207e000c37a80188907196c0f78d9503e2056c2418d9f0ae6436c1278d9b11824d4c9db4483a70e120a460c17502fe364c06b8d8e890707bc6ca81f10906369c32d88c1234744f47eb50659e6a365a460c1ef1b2a1bbc379871725f6366c0bf817b1b1e46fc6c8465b83de36540f880470906369c2d8c3c50402367a241c1ef1b2a056c0c0818302ee363c6cd94111b250ae66d38201878255720f7c1ef0402364c07b8173235a3502100d1b1234603a40f7d1b102b656cc38b85b11b32080c1008da91a820ae4a6688c11b36369c37a86f30e7207bc6c98069032a120c2888da32b6e196c6d5906507924372adbc05900a20ffa0f7c17303de56ba2d8c5b126f701bc03584f39b2603dc6a042b9ab661c5c27991b102fe4edc6c78d9f05724b546d545b1a36216c43ae86f326f556d631b83feab1306040be8d8f259a48322d8c4f3236216c4ac48d9f03fe4b546d4909f1b555626ac48d4111821bccad987172362056c9db8d9b048a07fc6d494cd1b4e0f1486e41ad835a369a9dbc15b02fe05ec0c18d8f259a4edc6d355b3a3621bbc9bdc8c1234707f46a0509f848e468a460d1b126f646c446081fb1b312306035946289e7) (ReplayFast.packedGroup 6 0x33c06f865385660312317cda90afa36aa2f2cd9d001607a48b5914a8b63363c0b591648b2b1be43dd86ef0f220edc1998d9d25ba002c858917b06ee18dc3178daa8a4b0cfc2f441cd839a36646d4865307a20f84002852500a64b2c0408d931a821f446ca85e50cb6363c2d8859502c6369c22695788b2b0acc12181f301d24dec3028d2d0b2a367400593d521f21bd437b87390eee1d840ca82ef04e209e426c831b0bfa4c622cac24326f60acc0f983351b420ccc6cf83bf0b2a43022d8cd991b2635046ca865b1b1e090c9bd800523fe03346d3843708a216c40b1879d1b3d196e15d88268bcb0f44329852507c24b2c0408d410fa236546cc81f3000a369408785e51b2e196c8ba91f5056656722f2c52501020f443298d410fa236546cc81f300a618cc2b6857d1b3e4e241df8da10bca4b123e8c053100514966cc83d1000a14946d287d100b9200e2bf86328cb7079c9bd865a8fa34dec133826104ca366c6cb8d95056e079c8ba865ba16e1bbc8ca8d410a6703bc00d45258ca60f441ff8d9926f6001429285331b4e364c2d881630cb636540f3805d04ce09846cd8d97056e42acaa34723a13a350232dc0051b7d16bea0e8d9689e7196c6cb41cd800a0cc2023c2c72a8901160348d9300224dec6cc806d1b46011c022805f000a0064460917f22f21e946d58d9f1b4e1e842b790a3100a07c42798da503f21acc40185af000615440e68d9503f61f42279c0691b2601b46d1800509e507c600284370876031c07c8da4835b4dec6cc806d1b4600140088019035a45e46d341ada35a363c9bd8d9900da368c0028011003245fc6cf87a50f3e1e8c81f86f927720004aa440199a824dec6cc825b04ae09546d58d951b2e15c40f890d30e921e8c3918d4126f6366412b8d9503e2096c6d5857104aa365c8698749100e1d143bb82591b3601a46c9801911aa033c07c8da5056e06b435982f30b5e0a9c2a881be91ab0014aa080c68033363c9bd8d9904ae36540f8825b1b5615c412a8d9721a642dc3778745207e09646cd80dd241a000400c41ad9a8201a46c981ad1b2a0adc9bd8d9900da368c02f81e5000a23046d5857128e61d143a487770f46201c3d2827d09e6369407786b305e616bc15388318aa207023d2c00500be01b46d1937b1b3223046d5917f0e474b0c6cf41ada6f636640368da300be001412b88c122f206b238fc25703ba0b1c6c780dd0e3e367c0ef856d000a002c3918dab2186485c1ae806d0f46368c37c8019228607e46d447238ada00142bf8da90e460cc46d1472380da0ee43d2471f84ae077416081df0d5247da383c3c304c64c143cc856d0b020d746cf416787861e641ae85751b2a15b497884370f221c1c6cb9435094a059c6cc82570406077a283c12d1b21059e002937b0fde560c0b5816f02ce364c9828d8f1b4e364402d80c72a020684283470787861e641ae85751b2a15b412e930487ef001437b876100ba459c1328d991b564dec0fb909e8663021c460411d800a047412d9178823b364c6a08d9901ae011c02592bd1b2a0cc46cd8831056604742888525224606546d280010e6e1bcc383411d8566364c6a091c7015e012c1da80050a1a142c1fb8437094a4b346c893e70e321c7c391878d0ec204748cb82f71b2e089411681f3231120c66a080d721e90fde1da80050a1a142c9e98da1077e367c2c48449106218ca198cd931a824af46ca83b5000a471c05783f70a1a500c19893d31b420efc6cf8589089246bc418cda5020e4a0436b8cd2866300141da850d086e471c06b8047259a364495382f710620cc481f82c105921bd40f9957687ef364c6a080d7015e001429283f71b4a041c8e685890b0e367c1df843f11aa36841a08466a57b011c025804d0e8d4a9e02583b50a1a500c21b84a5279620c28e3c26504ce36549d98d9aa383037400d51bf87ba4c0a388c57506c71c441b151b183fa36528d1d1671b2945b60f68d94a2d718dc32091cd1b554546005914ba162557289fc3071b2d44ee89d8016962307a4588913b8006072a896c1f12181407680e8da6a1e3385c8a9458b83da35022c2c5850b161a0a820c3071b2102ee05d904125e1210e4218d8ea043058c8104ac98ae209440f881cd0e921eec56450c3877a0f1c6d1917f1b3d40e60b5806d0dde1e643f7824f048a36546cc930f0ada16244118d9e9aa305ac03680d7206e40e437786f30f3235446d591511b3e0ee441195470ada4c446cb503980da005281bc16b00da000405a8721218a4c3c3d1856d1046367c2c48dab1aa30ef412990dc982301b40f682b722ea43ec97d95471b4e05ac6c791350035196e12a865a962307a49534af780da0f846d08e47076e0f9a4fbc3db000a096cac648c184b64412423d5471b2d1c1e03480eb002913ce07c90f08907046ca534219849a0862100d02300a64c140f38d9482b702041e780cb1b3e03dc6c98005232a36a402e815b1b3201bc10091c704ca09846cd8d951b2e0584027857321a61d1487d87390eba065499e85112b690806040802303fa367c6d58d99038f40e46ca415b879e0204002805d1b3e459c12d8d9513ee16445d440cb81ee0ccc19d815b1b5207bc040901b019604240e38da483df08346cc945f01ee364c037833b1b420ccc6ce833d000a368c72383b703de369428d83e70f66))) (q (ReplayFast.packedGroup 6 0x64e0278d9f004e36ac06580f71b260014198825b1b46017403683b907ba369c1ae81630a321e7c39c92eb0329056e0138dab04ca43ba027c15b03de36a40138dab13ee366402780811b46192402990ef1b2a090c0f581930f721d84387419383de36a40138dab13ee366402780811b4619249bd8192838f565c6c7415b83de36a40138dab13ee366402780811b4619249bd815b0ec61eec0c9c3330676367484d8da082b7009c6d589f71b3207bc6d485891b2a07ac121804f0102368c324870e804f032c0f78da9004e15b42b88d9501db43bc0298022804f009c05fcda30196407a013c0271b3e07bc6d495572315009e0138055009f032c011402783de36a40139561004e07bc6d4800500fe459c0278d94804f001405f8d95004e366403f9166804f02fc6ca80f71b26064c6d381c71b3605840138da3077a03b2013c0cb0102009c067815a838f032c07b8d9304c64c5c0ee8da32b4e0ef484c419381ee364c00283c902c61b346cd826300ba0204076d0991b4502fe05f8da72a8a0f240f78da901ee364c00287e31b320964ac640bf83de36a405f80f71b260014076804b02c205746cd8d912a8628da076c1ef1b5202fc0768d9926f618fc3878759245a5572076c0bf000a01fc8b7958d1b2e09646cd82b721a61d143c587410f4e00143a183231b220bdc09684a5097e36841e1914c819724540f281ef1b5200149bd82011b4602040c983cd00ba08fc0e38dab0042033c07680cb213e4edc6d341c781ee364c1008da3010200140c983cd00ba099c6cd816104ca36541308d97035e08fc0f28021019e0adc8a281cb10aa36443a2812f0f160bf409341938402368c040937b03ca03dc6c980051b3e209c3ae81c71b560f4402e826504c2099c6ca8d971b3606bc8698161270a1d141df83c50e7236846d38193025e4efc8a28d90838f367c1008da303fa071a3aec2011b46367c9bd81e503de36a43ae884f9b56554484f475d8a22209c040937b000a0f4402e823f04ca09846ca8d9721a643ec3ae95b504f1209e04081ef1b5200142b9856f1b2a36ac1329104840346c40f78da90c92079407b8d93000a090c1008d8f100e1b846cf870f0ec61eecab6884f1b4e116c066904b018d1c3e9bd82788dc30ee42b9837baada083637087b48403090c9bd81ef1b5203dc6c9815f0402367c1dc9428840303dc6c9815f048607bc6d4864926f607948a383b72ab907be10591951b4601b407b8d93041a363c0af90251b32517c1008d9f067607bc6d080251b4e4bf428c87332add080682490251b32517c1068d8f01ee364c0af91951b4601b41dc87ef0e661c3c2208da7086e08046d5837b1b420f5c002956f0a221432387c0f71b2608346c791951b4601b48128d9928be0ee40af879c8e130ee40af843f0f3908068128d9928be46546d1806d01ee364c1068d8f02be0ef432087091b3e08046d286e52a7108066cf91951b4608046ca95690e1d1c268ca8da3077a40946cc945f00da03dc6c9820d1b1e057c06c80cb1b4e14648578272841b0834ab34273a6f60652076c0f71b26058c6d3870902b603b46d2420d84e603dc6c9820d02c6369c22d8d9f06f6556c6d04273800a031c8ca8da301ee09cc6cf8d9306f636841068d9302c60574aac8da684e703ec6d280cf01ee364c0658da702c608346d18081214d0836139820d1b3109ce403945f01ee01b41398d9f104e033c0658da7077603dc6c980cf032a1ccca2f87ee904f364c0368005018e114422d8da51b4e03b41dd90ac900f03dc6c985190a3655d46d342738772517c036800504e603ec06384370f3909ce07b8d930772517c0368da50a3603b4856420186b209cc86c90251b32208c2b682010e1d09ce139918b01ee364c07d8d8f02be0ee4036824721b909ce13980248e1f367c9be80f71b26091c1dc806d04e6439c3b0802501f6363c0af870e8ca703dc6c983b907ae0f746d08da706f61464ab68da883e3367c6ca824300da0ed402a80052aca36ac1eb83dd1b42369c0f890db0e1e1fbc86e857321461bbc86c8da906b647ec159913b204635020f8c00502c605b46c98d8f01ee07c46a092f10f421e8c85186f9003644ec06786528f1336641ec8da707b636ac1da81e303be079484c873b82da05bcad24595848e0ed4a5d84e786664b72034d30f1b3201b4199833b1b3a36841db806903ca4c4491e8d971b561904a96406986663674005833b1b420f640368017216219046d582650b2900460748069056600140088d992af6139cac2471783f256c46d444e7810e00141da91668023084407482690022079441342fd85ee487a008cd971b32139c6cd87891b32139c6cd80e92b4e061c159937b00220014413957b03b2075440388b511920bf46c88127025e063c39b873b0eea1d8469682f489cf090407495a705664dec16382c90582363c36f9577076a0acc00286ef0dea1c5c39c80b9032a10dc28884e70f1b14346d3478981d2569c159937b05ee0a8c90f87890f1a1bcc8669577059a363a696c56d26f64cf4460c59f260a36a2413cd9903e6061c159937b00220014abd8877100f1cfc0824805a3fe369a401cd9903ee200c37a877700a603bc0f182b31fe9200e02f930f1b3203bca3147d1ab4e065232dc005086e10fcad18d8e81bf07a4121937b000a1bcc87d801b1622) (q (ReplayFast.packedGroup 6 0x17bc2b789d903ae316200bc07f04c6366c1328dab047e00640138d41002e367c2c0911b06760cfc6d083c303fe078415982a5058a363c0b586de802f07fc00b80bb01ef15a489281e0802f01fc1328dab04c6366c11f801926f6009c6a08d9d001607fc07b8da102ce1bbc0f9801681ef02ec0f080271a823674005807f04ca36ac1e3825d1b2e098c6cd823f003200446c981f326f6009c6a091530e76558c80e40bb80fe09946d583c704ba00649bd80271a8215b42bd81d701ee368419a8d9d001602ec91440f79b56365c1b785d70bde276405dc02703e6350203fc019004e3504002807f1b4643246d080f71b3e07cc05d40f780fe368c002917c817701fc6d180050176437c6d340bb877e01fc6d1801926f602ec6d481cd1b56091c07b90db0ada4c1207bc0271a82001439d816f02da366c6c78707018a1bbc065c0cf003502ee00c937b000a01741e8884e80ff00649bd8269004e350400280f71b5207dc324805d076a01fc3c48d9f2aae36ac1ee83d703c6369c6d082b30e7602ec6c782c7176a366a05dc44101764bc400080ca80ff009c6a08da9003219240fb83e104d200140d68d9f0b120f641e9836b1b5619946d38da113b60764066807f0b2906b62b680271a82006432481f726f6555c6d583d70c4e36848ac87a10ec2523c13d8d97045a415207bc01904d2009c6a087511b3e4c142b6857f1b56553c1238641008a07cc036d37b004e35042d6800b104636743d085690ec206f41168274808b1bbc3cc88228033366400c8da900da01146ca8581261d01fe0b68d8e808b009c6a081ed01ee368c6cc8045004e350400281ad1b2e434c3a090b721c21bbc03f805d04b609646d58d9b077a304203fc1af00fe3664036805b07a60f6c6d08dab227208620d6c07f01ee368c6cc806d003236a40138d41000a45bc0f593df07a618dc6ce8da1001642c203fcd99003201fa07bcd99003236a410480f6832714dc6c940f7800a00646d4806d079a459c6ca916f1b2e06bc33081cd1b560114146822d01ee1d0487082192ab903de01381ad1a8101b600c8da900da198407b8d950406458207bcd9f003236a403681cd1b5605a41e386e3035e13ca036cd9f008a00646d48da300da0ee40c98da122b243643da80f71b2e07e431b83e927be4b7207bc1931b42367c6d180f7000a468c02280271a8245643d090a3035b07b486941939b46064c0d641f984aa08dc14841ad81ee00148b38d951b3e01140d68dab03f23ecc6cb41f98772009c6a0806d04921d7a0f7d54721f64dca0f5c255051d064e07b800522ce36546d18d9f003236a40138d410caa064c6d541ad804e35040c9c25103da009c6a0806d23a105a6013858a81ef006403f805b01ee36a203fc2091b51011600c8da904120112023c3e11c8e42c42d686070dde1e441bb4045808a365400c8da9008e36ac2ba8d9f067601fc6d192ed02b70ccc1d8407f803236a403f825501ef197c14940bfab3e364a03fc06d003236a40238dab008a36542ba8d9f0ada0cec6d080271a82365c7eb804f8bae0f841e1800b1c8e1e5ca9685512379011e32a825b052501162b6930e803300642b680bf003200142b885731b56367c12d91a68033009c6a081f9009e36ac2cc80271a82001403f80471b2a1644128804522de01746cb801904b2434c6cd90b70dde006c06788d51b1e05ac15e957d2259011e03f804f1b5616640029167076a0d9c6cf951d01ee368c1e7871d1b4e501c0138d410e76436c02381ac81ef009c6a094070d52456c6ce88230016032e3d186f90b5901fe05f804f1b56009c6a0800504a201148b7805d1b2e006486990b70dde01fc6cf83c7270501fe0138d411c2e005a022c251004e3504002805b076a01149c18d9f22fe0f641e98da31b4e368431e937f159205a40b781af1b22366c6cb83071e6901160138d41000a06b43d280450f42033c85191cb0189013e002833104b6368c02e806d076a0f6c1eb83dd1b3e36846d391590f424364851807f261e013c6ca40bfa61e365203fc0050662368c0138d4107ae36841ed8d9f22b21e8c37c87a1214643641ee8da7076a01b412d804f1b2a161c03f8717002d01fe0138d410002002c6ce940722b60acc1628842809f009c6a0800525f618d48b18d9a804f056c2b6807f004e064c6cc4027817e01fc0ad856d009e367c0138dab03de36a400283b90c9207ac132805d041a194a03fc1ef1b5201fc6cc81f502b608046ca81ef1b5201fc6cc80811b4619240278d9f077215b407b8d93000a032c6c788072ada1ed43dc90d90ec20d84424843705fb568c6cd40cb83de36a403f8d990102368c0278d9f0772056c2b6837b02b6009c6d582011b2a160c0408da300fe366402f8055009e367c06581ef1b5203dc6c980050a2214646d382fd048209146cb8d9b249e500c160935f0a190bf60af83b90fde19248794201809e367c0f78da90102368c1dc807f1b32017c0ad856d01ee364c12182fd0dc1056e0278d9f03de36a407b8d9302b636542b9820100be01fc0408d991b461b8412183b905fb201c9ce90da83d7365402780271b5607bc6d4800503d60bf402e83d103e2368a17ec1ef1b5207ac0278d9f0ae6009c6d580f71b2609841338d971b36434c82388488403013c6cf81ef1b52056c6ca85730196064c6cc81eb1385) (ReplayFast.packedGroup 6 0x1cfc00b8d9f003236640228d95058e0b341628d9b048a07ccabb86f50dee1ddc3b082f504f2456c6ce92170ada2302022c0191b32005c6cf8005019a031c067800300be01540138d4103d2011403f8089034a006c377850d2b01011600c8d990486009c6a081e9002e367c00280cd018e1cfc001805f2705006600b8d9f000a0334063873f019e0acc001805f004e350400c8d9b058e36540f6801b0dde42dc0e7800300aa014c2ba958f1b55006600180831b26005c6cf8005019a031c39f80cf0566017c0138d4102c200646ca80450ada15d42b98dab1b521954104804f1b3a561c89e8da10de65014423404f8ad21722022c00300be009c6a0824f0106364c0b09217225a36746d493df03de365a00cc003002e367c0138d41000a0334063873f019e017c987856d242e562c6ce83351b41005e00280cd018e1cfc0678003004e350400b80b30666006404495872ab9006600280c7019e0334001805f00aa009c6a08087281a36648b9824505fa365200bc005018e000c01380172596043a00bc005018e000c01380170032366200bc0271a8236941f08005018e033c001805f00aa09a404481a503e6006c37c87bb002e0112023c47508f62f0a022c3331b3a0cec57b40198106043a00bc5150f19000e0138d41000a00640228d9f00da368c07b800307b20f6c6d38dab02c605b46c98d8f002e011c0598da50a2a47aa023c0f7008a367c00183d91b4e05b408c8d8e802f03dc0228d9f00060f646d3816d1b1e009c6a08005019e03bc06384511b49000e0138d41002e365407b80031b1e05ac6cd8005259e365c0c986ef216e47d2001c0bb00da368c02780451b3e006400b8d950486009c6a081e9000a033415981930dde42dc8ba81cb03a2365c001833b066601746d08d9d04c2011c6d5419380da368c0228d9f004e350400c80171b2a07a40588fd6817701146cf80271a82006400b8d9503d24dec00280bb1b364b3c6cb81930ada434c85b86ef035a11440e3c5331b4906b60228d9f032603dc6c7816d1b4e114c22495ac832702ec6cd80f700da368c0228d9f004e350400c80171b2a04646c7816d1b4e0ccc2f2411980da368c02780451b3e005c6ca801926f6009c6a0845108b636946d385150676037c6d087b509ce0f9a05dc0f7008a367c0b5816f038d02c600585ac80db013c0228d9f0032005c6ca8243004e35049bd806d039a02c486e86f3243a3f5a058c06d008a367c1e6800500ba099c05d406d808a367c1e680271a82006400b8d9503d24dec00280f701764b3c6cb83331b3a002c03687a90de643ec00980b122e901b60228d9f079a04642b68e0d00da36846d5800501ee02ec9678d970bae013c1bb8391237206b46d38163032506b622d852d273d059e0af8d92823301b46d08dab008a367c1e6800501ee02ec9678d970bae005c6ca81af009e006412180271a8207a486987410e9243843d3878f0436186c17b863707fa0e441bc84a50232141a07bc019002e3654121937b004e350402780451b3e07a487840bb9b360f34002816b02de05846c78da71b26116c0e9406d808a557a027c0451b3e013c9128daa809f02ec6d38019002e3654121937b004e35040f4804f00da16c48e28d9a8177006400b8d9504864dec0138d4103d2013c03685b11b3600141dd83c90782368c6d58da104ce4322036c0451b3e0ae4abe8dab009e363c02580451b3e00649bd8027089201b46d1811d205e4bba036c0452afd013e0228d9f000a013c063845b0571013e0228d9f004e350400c80171b2a07a49bd8005019e1cfc066845b1b4e0eec1e483c11b4636ac6d081cd2192518c8c882610dde366c8f28d96808b0014022804b009e01b421b80c70e7e0332022c0171b2a01146d1807f0032090c0138d4103d24dec9c140b18566001406780b12b3902ce07c80c680ff15d403f406d81660efc0368da0816701146d18019002e3654121937b06c61c4403fc573039a36aa036c0451b46001486480451b46006400b8d950486009c6a081e926f647446d581cd04c215cc6cb90d521a5013e00c80171b2a009c391404586b2006400b8d95004e35040f480052a9607c46d585af002e36540138d41003207a412183b926f64e0c2b98da90ada552c6d5835903e201146cd8267009e01b48f68d8e80db05b46d386512399013e00b8d95035e0ee40138d410032090c0f4937b000a1fbc86e879d0dde43ec21b801b0396033c059804e808b005c6ca81af0772009c6a08019048607a49bd8005008a1fbc86e879d0dde43ec21b801b0396033c15e804f818e363a022c3b9004e350400c80171b2a090c0f4937b000a05ac6c7804503961d2485b86ef0036033c06384372369011600b82b71b29005e00c80271a8201fc11f82651b56005c6d1804f1b3e01b42b681f3008901b60138d41003201fc1328dab002e368c0278d9f2aae36a4134954f01ee367400581f3004e01b46a0404f802e368c03f825d1b2e09946d5801926f6009c6a080bb066616046ce833b1b4207fc02740bb9b520cec05d406d8b5a1bdc3b090e6808b555c6d48269004e3504aa78641008a01b200bc01900fe09946d580171b5218fc12e8d970176009c6a0937b066a367490e86f70ec2553205dc019004e35040fb807f04ba365c1328dab00b636842eb83f7243a367419983391b3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ae200dc0170002093c1248d9b1b2e006c6c8815925ed006e0088d8f000600140138d41002e364c06b805f039100160138d4122da00040138d41000a366c12282531b321c5c6d540178002000c0418d99048609146ca8d9b0036001600280168037000400180831b3209146cd82411b2e091c6d582431b2a013402480111b1e009c6a080151b3e006c377959b086e196c2208da5237e369a00dc003004e35040088d8f00be470200ac001048a366c1208d97048e36ac1218d95200e0b0416491f6800300446c7800300be009c6a080010096005402292ca802b0004013804f0006022400a8da10036557a00ac0111b1e009c1e183c10029013e000804b0022363c001805f004e35040438da3008b565400d8d9f004e35041dd83bd1b4e36ac2c48068803700446c78003004e0ee41e383c51b464b2c00acdab023a369a002c00300a607940ef86a9004e3504160801a8003009c6a08001000a365400a81e5002e0b04164801b83e6366400cd15b0e3e367200bc1e5212900560088d8f004e350406e80111b1e00540b3801500361bbc3cc80111b1e05b46d38001000a365400b8019058201146cf8003259600446c78053004e350441193410ada0d6c6d281df086e553c8df8daa808b000c96580111b1e05b46d381651b22009c6a08069244e161200cc0032596005400d86f70ec200446c781651b2200040028d95002e36640138d412212365c84a81ff291e36a2002c0271a8200446c780dd003236640b480010022363c0018053004e3504002804502ca05b40af8d911b4e364c965801b0dde42dc0278d9f2a9636ac95482b3065a45d489f404f800600446c7815f1b264b2c0b68da702d200040138d41066636748a886490c8218bc8b5401b8006017c013801b1a8101160b48015802a000a00cc0111b1e000c02f80271a82020c6c9815f0e8d005e0088d8f0006020c6c9815f002b017c01390971a8100060088d8f0006017c0138d411b3605ac00b8d990106364c06b80151b2a0af40004015802e366400a9406802f005400c800300be009c6a080111b1e366c0b590dd21f61fbc37780171b2a0af45884017802a00446c78d9b02d6000c02f87ef0dde005c6ce800300a6009c6a081e30ada0cd41998da122ba367a00bc0271a82002c00b40198006014c0138d4103ca07a40ee8d94802f000c02f80271a8200140588013259602fa00acd9b002e365415980111b1e05ac001805f0fde437439990c5002a00446c7816b0006017c0138d41000a368c96580871b2636648158ca51b22564448c40158022363c0b580271a820acc00a86df1b31005600180271a8200446c782b301064c3c6c981d91aa100063f790bf0dde000400a40178022070c16740118006009c6a080190106364c07480bb008a42dc0018019002e017c02a8053004e350402782b30d5600446ca807f03ca0a0c8ba80b31b2e0a8c06582511b56178c341959308ae367a065c0111b2a011485b804f056601fc0f291751b2e000c00c80b3002e1aac05d80831b26017c3f7941702ba410203fc0111b2a009c6a081ed00fd02ee00195a1003102ce0088d95008a42dc02782b322ea365c79a801880ff013c00b80c110ed004600b804f01820acc0228787000600640418d93004e350498782c72b4e07646cd801105ee0c8c1298dab0e2e21e2008c0271a82000c00c80831b26013c1638d9b00224192027c04f00fe3652027c005018a000c00c8083002e009c02780450f32000c00c80831b26021c6d18017086e017c01383b926024bc41b08dab1b4215b42b98da92902365c124879d02c6201203fd4070031013e08784511b3d011600180190106364c02f80271a82001437780451b2a01fc88a959f009d01fe0018019010e368c0418d93002e01fc6d2844d1b4e14640228d950e66017c0138d4101d21f4203fc0170006009c6a08019008a365498786a70dde020c6c9805f01d644f46ce8305280d011637780271a8207b400180190106364c02f80271a8203a400d4019802e01146cf845b1b4e11446d280271a82366400c8d950006017c06f87370f6a01fc6d183bb0a2a0f9c19992dd2ab901fe00b80451b3e116c6d384511b4a36640138d41000602146c980eb02c6145c13940458032365400b8437008a1bbc3cc80b300fe0d7a059c017086e011437787991b4601b61dc835a808b009c6a08d99003236540f4800300be001402280cb018901160138d411b3200646ca81e9002e10dc001805f056601146d3844d038d011612180271a820f1458891b50e9100666cc8017086e000c02f80271a82001400c80c50d560b1c1628d9b048a07cc0368d9f008a1bbcabb91351b4e0f1439d879c808b01b46cf80271a8236640028019018a07cc1638d9b048a000c02f80b31b5201144018da5226e369c1e2873b0fdd011600280c5002e1aac21b80271a8215b40ec804510fe44dc6d340b3800a031416280170d5610dc059856d0af6011434184551b4d02ce0018053260901b60028019018a0b1400b86ab23ed006600b800300a6030400c8d9f06d2078a00cc0170182033c001805f00a6009c6a080190dde0774027c1e5003500663cc8017018210dc00c8da70006014c3948045878a1e641b04019802e10dc0018053004e47fc96581e30772566200bc00300be014c0138d41000a033406382b3019e) (q (ReplayFast.packedGroup 6 0x1eec1ae83e71d4a146c73248fba44638b244fc89f016906467b98ef51d9a377c28d819091d71aa42a6858c876f0ee41de83b71f8d23561718b0e87d70ef432083ea91830f1ca1848b581b6227e21f9430803f03cc00f80c690ff04f425e48798a8e12dc1d3487780fe0f5c91f487395260c6c49f4089803a069404448559ffe3464679846f19ad16062508caa840b088411e40ed840a1604076406d80da213e91591fc80c301848e8428f89de0a3a424c4ef15a1050e0a1924283bb008c02981dc908f137c26d895488cb10442324843800238941188e30904f41dc840832890234f3426e84db12e9201e5388a7d04d629da402c54f071a17ba401c09310e6026444f47e3877a52ea389c00d00ca08c404681390e251f5e38e812a8fa306fc92787cd853e456a3e3c24121b91ee621b8929189e11dc471437586ea45c497841cf89b60d24a1f81ce8f4f24a461c47a58cf619fc2c7479d807a0eba3cbc797192e180c53847978c0217fc524479194f629c42fb8d208f1f18049c6478d870e486a3c5d1f70b2d1cb6302871e88fb062c23e872c8ce71a1ca3343018efa1f54180867320091d8e3b188348f130ccc216478789ca098a3bbc211296905a635581688edf16a45d3476b92a2134c5f544b78c52486a147c4dd022e101c25b940e84c7045c269828e82d3119c0b482630c7d1d8e3df931a8ebf3efc78985191f6d07a630581e88ebb1a243458a948eb31a2434589aa8ea3259c26e94b88e93014c9898c8e8e8f34544998d168e8b17c45fc4743a20e1384408427d84fa0a0c02e463b8c762fc23a0c7c705591cfe2269211252d0e5e7ec8fe11bea360c1cb912e8e7717e4a5f4729881213bc221419182ba06422c2c5ff0b091c96267952288a71a5c22943cf8b360f3a1e2c3c521a11c26038870881b7036ca9d472380e254e238fc69929f51c761c194fc8e37134498f4717891e520a387c3bd22f505062a88140827f154409f4375877e0dd20e6c6a703991c1e1168d668df303cc05246f780d63bda37ac6a71e711bce1eb8fb28403053c10046ef82922dfa371c17902591b863558f5c8dbf4bfc85046cd8d124cc21eac3d527d519d620891328ce31a14995466189b632d21cfc4d7073d197e267915e8cb70ccc19e84328cab30b42748c3a8ca717a42f683db2839191e03b93c48c87057c06c81948323018c0c8445784a2115a31fc679281518f690394b08c77232c0c5894c8c6b135c1a4847b292918be05081188c37167462c46078a7a0b842cd8925039d179619095028bc713a419090ec8baf1a442dfc59d0c0238222d8c7a3104507a62fd81e88b5f1a2492645ad8342054a2cac09f021d162e24990708b0f134c08b8b288b0b136c33a4575853a46da2b8d20b2a5d14ce354950a86470c8c7fc830a8a5b026491045078aba1dac1b144fd89fa34a43088d2a89fb18243058d2689e70e0c1a883b089cf483439291de88b71a9c2334457878e15d47fd44558be650e2229c5430c2215e2224c16302c24b8a1fbc12328dd0f66343868918450f4e30194e8879f14f470f82fb275d0f062fc8609176e40521d3c5ed0bd20984319437b8ce2192a1bcc9ad120e308211ac6a304690d8e14d831305590d6e1698331a1260b52191c26303c505ee0bd832e85ff0a7441442fd8a2a387a17bc0690cfa498a17ac215295d0b8623780ba857b153c2f642b98ede30a2147d08910ae1df43ea87cd060109ee48b8315126909e618e8a1e84eb1a24943417d824e04ac0be84c284e735fc1cb8d7c84bb36c474c425591760b8457e42498c12417a10dc06b23664f5210cc5ad07724e5a075c21501d5083627e8539079a118a101c22101ce5102100c077007d07e635381d9211a030434095aa83ef180c2ff8a5c83e3275c2cd89d483df0894114826127a107ae2b7844283d30f9432541e18be63b0a0e9c0bd054653720e8c62123a9073e1a493c6839b15341b4858c83970a7c667409789ba2562049c093012a025c49640939302024c56541c991f623aa072c1c91c0603946ad41c981aa03746a941c78c7e3df20d6c63b0c8e190c7c54193854604b20b8c1711cd603746b4417181d203646af41698cf21a0416941479a5e051a0b3cd5d13f90476206868f250210cc23683471c150466244926481ef0c74301802b09be4032075c5f119b502ce15180b281bf085414e8321062a0bfa06bc6790146032e21983470ac502fe250842e817710141a484db083d02ce92a87d727764972058c1830a1901fe11085ec80f70d3c9a64069870e17b2027d4f509ba1364661404ba8aa414c661404587560ec4013c07b0079006e0b88225186a41da00cc67f0cee0b4200bc8a1064222d200ac4b10e35004e1d39284802301c48f74005a5ca4ba49f28c62800718ac31983d70bd900060088d8f000a4fd400282b300363654a0380050566006c6ca80271a82005c00080031b32022412380151b56367c2df81cc800b00446c780271a82005c6c980d70002000c02f80051b3202241238241048a36ac6cb8d9b039a518c02286ef23423642002c01b1b2a00040138d41261e00146cd80131b2e09346d5940703f6161c1608018802700146cd801b1b2a07ec11b935c800b000c0438da30036365400280111b1e009c6a080171b26035c000804d00be094c81b8dab2072004a022d2f72256) (ReplayFast.packedGroup 6 0x7f401280491d0203ec7b9404983fa008c02990ef004a0774475857b0d52033c8cf8049045a50cc01882a7053e421448b804d01e603eca808e431bd63d543898ed8809b36cc1188e76809300340fe80230102017c03e8025233e01247528ea91cca36cc75181010c82380480490bb0e0501260fe8025019e01f48cf93b501e603ec7218deb1f223c5c09e919a801b07f4011805321de00940ee88eb0af60acc812807d233e003438c8031045a012402685b1276a03ec7c882451ee5013602682471bda3f4c78e922302023912026cf731dea377c08088fa80934094006871903fa008c02990ef004a0774475857b00621aa4040805500a201f48cf846d06ba02bc28a80490b6a06e41209457032209341c6850f0a72013412982471ec501367e682e91fa9012623680af0a2a1c64116804d009223ac2bd86a90ada033c15981bf0fa20a7c8428705122e04a428784b100da3f32258c46d0a72091c7668f6f1eea12c432a435d801a07f4011805321de00940ee88eb204a0d742da912501e616c675482471d010d76812800d0e3207f4011805321de0774475857b00621aa4040805500a201f48cf82410322093405c82c51d52094c74540b988da02e2126c1fd03ba008c02990ef0d520b0453d424188da015402882a30173245c34182a515ed00360fe802300a643bc01281dd11d615ec354800d28660a7c48b90852aa615a4067808100be0144812807d233e04a4018889f017209341238ecb1bb23d2c7768f47026646748dd40b98172040484040b99f0a09047b0403183fa008c0ee9433053e554c02990ef0d52415453d925a801b013402481fd0046014c877802503ba23ac2b680cf05660204812807d233e08b4006803106ba091405c86150dfe3cac0808e1d011616c405a46ff83fa467c012807d004602040ee82b3045a185402990ef0af61aa42b686ff02023e9c1608a7b22b60eb439b8b9c8dff0acc89285690dfe213e06885b18b621c8237fc0011c7e213c41146159fca3c946f981012446393205cc04d0092033c05c435d9df622d45874031801a07f4011805321de00940ee80490ada033c1598031087e2302018c247001a07f4011805321de00940ee88eb15a208b42bd86a90566020402a8051204a01f48cf80310582529c48b82a506ba29ec19b8191075a0c1c287801486bb07f4011805321de00940ee88eb0af61aa4a5382c10202449415885b5068217a430a944a8063091c1298ddd1de23d9c91181011c5100360fe8025045a0124812803104a6091c1ae800d276a03ec7b3400d83fa008c02990ef004a0774475857b0d52033c812807d233e3a1473e8e5f1b5e040416094a7224a37fc152840f0b6a003409e84990a2248221aec031048e094c0fe802300a643bc01281dd11d62b44116804d0af61aa42b680cf0102409403e919f08da1bfc73e8e8306ba0b04a538a7b066e064412e830700cd1bfe1238253009207f401280cf00460204812807d233e4ed40798ddd1eca3bc4714851b001a04f4904403183fa008c02990ef004a0774475857b0d5240940188e8701e603ec16280c1224a1bfc7c2403183fa008c02990ef004a0774475822d009a01242bd86a900fa467c1228b11161200c407982c50182449437fc6830b6a103ca268bae806307f4011805321de0774475857b0d5215b4040805f00fa467c75a8dbd1d2a0b04a538a7b066e3ab412e86ff00623a7a588c0cf01f604047378dbd1c0a00349de4b099d764ed47d34ad1845a013402481fd0046009406781dd05660144812807d233e227c5888ad116124ed407980fb058a0c2c729912b1e563e147b081271aaa42d2588cb11049a091c7768dd91e9a488c0808e2096232c3c1208f611bb63bbc08092231c4d2c3e7c28de31df604049118e32961340945688b08913f07f4011805321de07742b68025019e409444f8ad116062c2673d82411d0d2c0e23681fd0046014c877857b03ba1aa4040805500a201f401280f3058a030489289170d0616d457bc50f081e14e48274ad1a04a094c12682471cea4ed47a2489f809a012405cc2b3087e50c405c47198e323ddc1268f488e3309041238f5680db01b404790b9113e1c647d78ded0dfa47f2036cedb1daa01b46e248c1918202e21e2c16d0882534c1e24ac982be05ac7804a7b86821a0a524c775146e1c247de839b1bf128de7d7839b1bd91dd6789839b1ba91cde7de83931fb90bbe0c9830b025906462f4819083eb402c48b812882cb0ef40b2808f0fc642fc0388ef480df01bc32181f50e6e1dd417749fd8d322f7a00acf731eda3e047bc8f7b1d9e0e4c00a49f790461e6c86c86fd0f6a47f484d8dee86bf0d7c7e645158d56119c9d18681054910f67e486411ee50ba621e851515a2339417489f093571a1c3448cca838f3f9c0e38fe89303343c6918d2126aa33fa4b3cb0317be0b8c4dd406d887e01b249ac3c721b524b63548925853e0b4a48cc40917891ede09793be8e7b3a8c7548e651d163a04038816107d6065639e819486bb3a0c72f851b1d090646a2b823c80cf064403380711b59064637f83e70f6a1edc86c873906ba064474b8db300623a8248bc4150d05245618b8af9230226c2483cb0917fa0b8c4e04903921a24bc17189508f7706fc2a289028e0b0d04a2e425d9b6209746da839b1d551bfe37f870521b2))) (q (ReplayFast.packedGroup 6 0x33c159805f00aa01440088e671e4a10fc1e383c5126a35147918ac91d8e1434a5386d90482046a008c46d0a2a1aa42b680cf0566017c02a8051006200bc28686d90482012421f80db0e421e8c008835e809315b475a893502c2057474684831cb500be2368539005e10ec61740318566144428b850d005f3ac47f4843f00230f1c863400f83fa0774011800108da014c87788eb16061454040805500a201f40078f150022144428b850d1f9500460fe80230102003c7e6807d1e2a014c877802503ba23ac0008b031d4611b428a80cf0566017c02a805100220f241e18fcb1f86143c25f9123011e3b5a008c1fd0046014c87781dd11d600045818081001e3a8c03e8f1502be003402f8030801f07f4011805321de077447580011606467c812800d0102017c03e800f1b6637346f68ddf02be146c9d586e507d5003e0fe802300a643bc01281dd11d6000458190250d5202d4006807d001e3a5c1cd8e651d52004428d87e3019e3a047b580f30736474c7164011801e07f40ee90250046014c87786a911d602d400891250b6a54bc0248161005e190474093b51ec5012600081fd0046014c87781dd11d615ec354808100aa014403e8e65058a02e2017c00f03fa467c0ee802300a643bc35488eb016a02040b0802f1d2e4ed47c6402f87360ecc60c4011800211b40fe81dd004a4094011805321de1aa4475857b019e020402a805100fa03cc28a8e650a36058c39e8ea70582245c287400f83fa077401290250046014c87786a911d615ec05a800d019e0acc02f807d00223c7477a8f09077a19041cd800f07d2455c0b287b302d63b1437e8eff005e0b04a53812f03e90046000846d03fa467c0ee802300a643bc35488eb016a0034159805f00fa057c28d804914923ebc00793951b02023c39a87331db61bf43f78011005e0edc3db8fd4809307f4011805f001a000428d815f077a00c63f787331b01000600681fd0046014c877802503ba23ac2bd808100be409403e919f009201340688001020237ac7b98f171fa6057c21e83bd217a08b411880311ea90006026804903fa467c0ee80250046003406782b30102017c03e808b1b9a37b4000815f275654da045c0d1009a012400681fd0046014c877802503ba23ac2bd86a9019e0acc02f807d027a384c78e808b077a42fc0b5816d1dfe064478c413d81a2013402481fd233e077401290250046014c87786a911d615ec05a800d019e0acc02f815f027a391471d8e2d077a0e6c0078715045a08c40188e22827b057c04586fb217e0ef451b40d1809a01240fe802300a643bc01281dd11d615ec1598081204a01f48cf8f711bd23f2478a81011c82488c116823100623d4a026c1fd0046014c877802503ba23ac8cf807d00be020415986a90af6003405a8049009a0344067813d1b9e37cc000815f031d04f60fe802300a643bc01281dd11d601f402f808105661aa42bd800d016a012402680d1224a16d4067813d1c2a3c9404583c7217e05b45648f2303230b0448b82a514ad04f60fe8025019e077415980230102017c812815f027a3dfc717818f878e54da09ec0af03fa009403e8109019e077415980230102017c8cf813d078e1854116823100623d6a09ec15f218e1fbc21b87330c8614448c3849881a3033c0808fe51e420f1c0af87ef219e431c3998edf0882063c7f0812f277e416c1a240b58ad21f340df404d8772012400681fd0046014c877802503ba23ac2b680cf0566017c812807d233e013409e8823078a1e7c3d090d9207e1ce43b087b5016a04046fc8dd11a621904387815f031e09dc3e380f6816b166406782b3224a00042da952f0116034405a8dd502d619049718c62827b07f40ee802500fa008c02f805321de15b40068049077223ac2bd86a9019e0acc02a805100da0644080813d1c22022c85f816b02da3bf478782c1294e111c48b8a56827b0ee40af90c70fde42fc21b84410e66022c09e8e3c83230ee405780cf05661454786815f218e1fbc22087331f7204f628685110c8501b641181970f36154437e81bd045a47f2026c04d02023e1477c815f1269013606782b3224a15440268001109e3722026c3b9032e3bcc715815f2a6d012600681fd0046014c877802503ba23ac2b68081204a01f48cf8049009a01b472f8daf1d063a1408091251bfe15a409e8e7f237648ac411406d83fa008c02990ef004a0774475800d009201342b68081233e064408091250aa215a40368eb51b7a3a7c0cbc39b001e208c3c9834c80db07f4011805321de00940ee88eb001a01240c88101224a16d42b4804d0af61aa4067808100be01f48cf83c700da399c6db8e03027a12f474682c1294e0a9420784990a22065c1a0825c80db01240fe802300a643bc01281dd11d600340c88101224a15a4a97806c832301340fe802300a643bc2bd81dd0d52020402f807d233e3aec7578e69078e19040c882c1049a456c1d6825d173906464968e8f0376058411690bc809b07f4011805321de15ec0ee86a9004a033c040805f00aa0144812807d233e4ed407980fb058a030489289170ad254bc287804d048e094c0c88df100da37e2129ce5300da3922123cf2100da3caa0c8c13d03223fbc7d38fe5077612f20c8c3c700da12f47cd406d8c822eb2026cf851df237847bd8f671c620ef443f4049a04a) (q (ReplayFast.packedGroup 6 0x1c2c046809a851f01c40a383d9032b033433381b3091a1d040ca804b164a3114a888c4e832b2bf40b1c695173e4f645d240cd83660d72038c147019a173c0078719090601c428c944d051e2c92038c0cd0b9e003c38c8483028e0ca41ec87391f4a1cf424c849f0bce1444067834d0a4e14c429a8fa91f3e3c1c0b18071077606541f34719828e0ca438c8fa5209e11cc04e87348e33127c04e8718819b1cdc3998761019a120c0a383290f063e92399c0cd0906051c2cc87330f0706cc3c1428f98562dec622828f18711e0e28c873d07b21d04a268c45150630e23bacb1915062c5a28cc51912a91cce241814707b21ce45d3873d0bce17e46318c430e6630da3b0c0cd036611b424181470e6e0f6439c8ba70e7a12c42f3474583661d062588ba68e7b13742698c1e8bcf204c41a85e7175d1ce64b2895912ae1cce27792e28e47189c314805c819b199c0a383290e4602745d38739209e1264066820b0e651ce694d81b3013a07940d081530dc604b408280590242554c10587a5000a0db47498fad1e763e5415d84568e6f0edc5d34147828e2bf239ac1a102b2054c8cf86e3020d1c6624c81a102b2054c8cf87188e47199c04e83290e46413c24c80cd04162e9c57e81470e670edc7d24723836602740d08ee702a61b8c096810500ae016403a8225070a475c9e8414786422d4a015c02b028d1c8654889b505cf0b9c45d47198dc6041238ac5a318a11c4e23c8b6c8e1f102c5274709868e40f2381c4d309be303a37fc4d112a51bf629d89168df7028484046e5818e0b3a333d337175d195649884d31631120e2418b52842f24f45a982171745190e25f87448737014c814425d869a131c609419184ba03740c88d4b07260e6c6a441dd83ba055a320cd8501ba3ae231ac8db08f230c230ac2df1521179e3f586b48bc732ac921425384a63122066c10f0216066406645d580763b9a2d8c17f08d516a62d4846b09410d761ae8b528b534ccc3d7457b81464a421e2c3c516f5156633e86810f1515563338c3c8aa700f41d6452d8b5216744eb451992ca11c44ab45178cc22eaa283c34911a1138e2a7923e898f17fc2fc8c1887d7318c60d827707d6313a174c2e923b912fe2f985f918bd12f649e831d142912c630085f91471120e18b893c888f17fc2f98c16827b1a4c202829d088e04f42a985590d99111e34984051c121ad441a87bf05fe155c9c9443f8b4a1b241a483e90cd619b4997939a887b136c1a4815d0cd619b499793c687d70f947d843e98b0a51aa1e3d47d188d025e2678096878b2dcc2d28b78877b0c7c6b643b99646169459243b7975a16945d74361936a0bb445d404d86e201321afc99f18410d7618a8a14869b17ec2ff8c548607498c1c3830705790be6110953500fd0ba60489076855b516c5cf4277985633bc62b4273882a0be2130c54f0d05094e62d8819182909462449280849b0d245cf42478a9e245a120c7b90f4d07765838158833b0d3c2164197975e2bf417282df11760274548419184e6351a0c7cd6101d239b20b6c0dd01b235aa030c25100c105ae2fc8e0682cb02442834161814610d20aec5ff0c6904f62aa9116823714f42ea40ed8be61e0a06dc53d0b36156a068c68729bd02e634f85e2816b1394361408b83fe533a037c5e90bda0984112406d96d20f945bc4067891e1a8ca4c404da02a4a242ec4049891a0672017cf0b1a422bb469540159672212456a400f801e27bc9f48c54801f318c9f485a713b900060fe802303ba014c877800101da0ccc35487bb001b0a7c8fb400183fa0774011805321de1aa42b68025019e0acc040805f00a2409403e919f000215fc2c1800f005e0a9c14f9085122e0a94094800d14ae012483b831122b61c1408083ad002a0134962904d0c6e08b403680671f923c5c7528fcf0a3201ba033c53901163f1432a83c509ca3abc12e806681173f844fb8fb880db3ae47e883c51fd901368f394ac8093008c49680512349005600a8e8480632fa45f984e317b900360fe81dd005e0034012402f801e40940fe802301020154000805321de15fc0ee86a900a201f4012919f037606fc3dd8347060a0d4c01786d70db240d43188101091e44ac11e82210bce1434093924b075e131c1698297152224f4345944500622d5c5d88bcf17862f1447a85fb0812161a018c52d01321d02017c1fd20b9004624686dc801f40940fe80230002014c87785830afe18140ee86a900fa00948cf846d001e06ec3dd83050a2a004420a891721d20a5c19a90350212024426184e1099208f408882110cd200bc42b92ff13fa1b3a017c7670efa0ab41818a88802307f40ee802308da009402990ef0d5200042c180550afe01f400787bb060a14540df81bb00a2456c23682a3206a042429080ab11ce413a007c46d0d52020414f8917054a1a0c81a840f209e295c29c400d81e64202000c1fd03ba008c02990ef0d5215b401280cf0102017c02a8051204a01f48cf88eb0af6003405a800108da2c0c28a800f00220ee40178031009239fc73186410e4640843d88e9d2b06143c74482c1122d0126411806d21b236bc6d687b50a360faa018cdbd00da3a7a017c3b905661c2421f83c506c243643da803107ce00bc3ba403188da14442868dd300da4be2017c3eb07ce3bcc1cd8dc8802311b428a86a90ada) (ReplayFast.packedGroup 6 0x4fdc09e8afd0d0a00441508ba7127a0edc5d685f905c6065483b89b5173e02440d984dd14f212f44258ba10fee104c9558a4f1751065e9418baa832b41bc333413d80224fdc08ac19720ed033618b8321140e139408b830110ad00465d7800980e21a140a3848327ee2e9c0048afd05c62d4c49e8ba5136a13640668ba3022a00440d988450c02285208ac93d16a62e940668ba309b2120c3428b9f196e04f45d081150c0206cc50a41158d0a211408a90ea82d71fdc9a740098db60022089c713116d035e24291f2819b0c5c3c340cb89ee1192038c009028e4fdc5d38667032e1b6c038907311222bf41718ba517422e744da84e90bfe135c0d9835d21d501c633393f725361b6c33f8297028e1a1457e869505c62d4c5cf8cb7174a26d426a81b306ba28543008dcb0b7e01c45d58ba91746187405bc38d0bd1004619090010ef641f42708011281d01c62729398801300245d7401182224f72004d3f70e6e0022007c11709a60332004c009001e035c065400f828e003c34a80b716a601c400486b5106a1df4a078111174e4b8c27093dd0022258c08b8c4280231a142fc8216801f02dc5a9807100122c7459185f90772051c007846d0022035e0508666802324c434292811632195413184e50eea4c8c58d400f964617e434789310022382426f800e816f2e9c1db8afd001201c45a98ba70146051c05b846d0af610ba05bc6950d6a20d43be940f02222eb497185f909c219c49ee84a9174501c6241866900122bf436380a3174e01c418a80b7019711b455940b7975a0c8405185a50bca4c9c84892e3294620d441986050fe6400406b80cb016e28c461f81131881032e50384ef019628cc6248c4b022752d42a581b3249e43f2065d079174101c60048afd174e028c36383c5011a11b49938071106a2dbc3f980b7881a032a046c0a3156501c60a39327106640049718a0709de2dc483c8b6c801300249fb400fa946540c8488605048500261ec8009011a003c6158c5718c62c945bd85f90d360c8405b8785290a0844038896509ba52fc302860b0c123174a5a8c6080e330ac2fc869b064202dc3c29107022201c40899443252e313c27094c88227413c2938472816f217c36586d129164a5426d860518ba31843c68c1a80e30c8434d9107290a0444108807109aa136c6278c1b28860bdc61c8c61080a4a5429f82ff10ad01c62fc90ed108a213427090010f8a4a5c2629295187219f463080bb00d2306a007c08d001201c405b8005078a532c34781130b4a003ca84846d08e230dc353944309ee4844232400f816e532c0388009011a0f14347811328fe13742d2809b001e0f6409e8c370e8a0c8442290ed022b1dec3a1411381360c8400283d918aa257414784dd10ae1b4494a86050c7200bc422877b0eee521205bcb9f001201c4046816b038a1a3c23683d908e20d341dd80b72a12065461b40b786421a3c2fc80b70f0a217c36586d129164a5491884dd0c0a257c3c68960816f0c8414e847108fe11ec34784a5220e521408883c709ba381ca5f8113022a43b43b883c90c160b8c27a87df218a43ec05b90d3057d0f1e28c944312b50eee23689d1032a2c5a1a6c08d0012315458e83c7051e30c4190885724024a541c68c52838b11b45b5932108e22db40cad44309ee4804908833b08c505ae1ec81950d1e4c9c41a88330efa4004147816b162a30a44aa8321290a17e42f29295038a08446128c27108e152c0348c0a82d74c9c41a877d0d1e0fa40b59107290a0444108834d12c6306470382f7097d0d3619090910c0a4c9c4199001106a1a3c2fc85e5252a19c4703895f12c21e34918428f8efa308c62a8b1d12ba441ca428e070222084412e82f70c8505ae591816b126106565b98b6b16f224dc2fc84dd0ce101c639b8b9f069a11b4004847f08e201c4a8488e1051e30da038c009069a11c4038808d032a051c5d385f907760f9c8838111196e199c293c09d0b590f9e347878510be522c94a86d10c0a149a1ddc34909b640f2038c46d13a201c41478b16869b00240a38ba7175a1a3ca5190912a06181429383e9173d090e5908b1f0f1a2c4a0cac00916e62dac5bc83c5069a2bec34d83e916d2051c121408d89062ebc39b8009032a0eec236944d196e0a3c04643bb87ce15d458a8c290642528c97183bb184d15d657e8bad06424244302868f07d21794a518527973a2ea43c68baa87cf315458e832129464b8c62983bb89c209ca0cacb7316d606541a6c46d08fe11c499088b716da0a3e0d0809d09ee48040ac83cb0a71065657d869516f21b24363932707d220d45b4927f068e0652121d4a32122540c5bb86050f1a2dd20cac14706ba528c01d934d16ed0336422877b220d01c658a847f114500260048097028e120c1ec8ba715fa2eb45a98ba300e224f204bc0970e7a2552038c5f90ae9004659186550ffd0026004801108da065c3338735196d00460a383290012003c2e780711f4a0044333409b87722c72004c737028e0f64004846d019a06cc3a081970cce058c4e8809b0d36012c6228ae5189d058e0d081530dc6042204dc16313a102365cf88bb08fe2eba004c071028e0ca41ec8009032a3e92004c1e5025e01c40a38329054e171c2b6828f032e199c71a80cf03fe082c1048f37111635dc7b38243025a00240358b0d1da2)))) (q (q (ReplayFast.packedGroup 6 0x1ed4486487f92960c74511485f854249e2321d1110c85213e18a8b5c9093136c5dc4847908e2cac26d8b34908f135c26a8b2690731a0455d4823830605fc23147d98cca501c2c847b195f20c545014707aa7a1c1c4fc47878f0e0b9443384dd117d1e1e49784dd16011ace26e84db12d916762ce8a1882f70a84256817b209916765ab80df179915c65aa80df17790e8e1a483a28a5b0b8c4d843b9a88e264a0cad4f1077232ea004c009032a1e1a004c6db00121abc3d880b3032a14b4069802d00e100263d887d90f6202cc3578009054206542b8852d08aa1a1436d8ba90b3a257451a8c47063a1364a74884510ae202493c452d836606e4296461b932e137c6484571832a186c62941958d6615c405986af00121acc0ca93f288ab115451a85f718a5208651383191545206640c897309a2262a40cc4df09a6320a281c40b0986132428181268fff28845fc80df16bd1fbe5108bf9042a2d7a3f1c98909a225b23efc31d14411f6e2698c7c8d671ec435987d9816606dc1db47d1944e0c545b247cf8f9e317c2fb8a388f9f17c4a1346d389ba1b4a3dac31d134d1ace05986af027a1acc3da47bb8f8e1ee23dac7bb174e1ed422a80b30d5e002409f87b120ee024425e86db0d0a1d4441787c1173e1f36a928ba08f771eec3d847c78366241a3ddc0b303660eda3dcc2df15391ed63da87b08f6f014c0eb8a7e8f6b02cc35782ff00111ece35780088f6302cc9f947af899e2f8a3d3c54d0b1d1e8e03a81588f430154148479584b6083a3bbc3131361177654081588b3f0ccc9c5435b8f2a1dda17ac58b18e903f610a82f526d61772059c0fd0b3e0d6c05985990d5203c60ec938b0a8a03c23cfcbbf0c06289a3bdc9330ef651e207ec0fd17591e6e15192788f2b17c42fe8a728e171c2c64484db19791e363c68cc109ae31ba3c6c4d514b51e2e35585990a8e479c0da833522b60a8c0374787975a167e2cf8ba88f07076437a477b89c250622d5c4db19050d6e07e85aa803315ac33b867f06b6031c02b817f00311dde69285f714e916ae4da85ab17591dd69628cea8ee349a454a40fd8db603f23b7d253083d1d160b388f10e891d865d8860314311d166fa8d831d6e42a477141339bea3b8c0998f268e874c4491e85ea8e73287418e89448033077c00c470183be48f49a3442f817a0c9c16741eba3e20b3a023c04717aa11c45e34177807a446438040fd81661ce40db93ed0b3202cc29080b30e7206dc357859924ce1d1407e904f01661ce40bb842f0d5e00b4347876d016606dc34285990e8624f45cf8ba517522a4406081eb17411d1635780b302ee10bc39c802d0d5e1264060846d0d1e02cc2cc876d0d0a1d0ea388b9d127a2e7c54880990e8615ac0da8347142a180c13a47438a8e2b0c9c08bab063e53fc3ed473da226420a39cc177289e26d239bc2ed12191cce6718bee8e63042c03e81088ae31664290442f81660d44059859914d105de0bb86af016600b4a97842f0b3215c4933945d112910be2cc85210d52166424c833327160004819830502150eee02a8059035105de35780b30b3205dc290842e82ef1664059852101820eec35780b32a421664354854506d654bc016952924ce25e437a81cd06d243a44d781db0002116c678915524e202ac0dd810502ee3974533823c885f1aa493384a30dea07341b4842f08c1176e9f88c911486324c308854324f2176c10a8b7c8e33136c4b74715869209d22fac5f506e2524a389ca21062a2d7a385c4d509ae31aa381ca23062a2d82369c31b013216ba16bc40509d2135416b41eb89d207aa16bc6d3253e0b5c04880af0f291bfe0c2879c8d63034c32ac54f054902ce0598ba68c8723e423d88e88997105426540b3816616745d446398442527a13dc27b062e0c745074623a6960b3a2f3c4df18d11796205846a8b7f338467a45ad89b632ea2d2c4110e6114b6296871513a9163680f810c86d7188c1b5858c8b2b135426d89e0830b01440c24589881a1a0a2c1d1db10ad15d607c82d48a4f02f4167451991ea4bfa27ac325064e017216cc2d9064e13d216cc29f05b24d2ca0444f5818e0b52223c44715d512168ad83aa88cb30c42388c2287cf1f6465840b381660f9a223c4470bea304a217c5890b06116c06182c526be440a1f3c76f136902ce05983bb83b21aa42cc8f388167119436d80b307762a42059c2a727da0a9c357842f0b32119435481d90872121418f8839174e2e945d08bab173e0f9c27485f3081e2e8c0599471127a136487540b3974a2e8427480b3095219a4aaa8b9c8953027c448442f83b216645d2842f174112160ec86a90b320b44a8582cf0f4a0f6c05e862500ba526c00e951687770764354859907750fc60d0859487770a7c1dd43e788121aa41f384ef0cfe0fc2232c821174d10be20284e908ea1aa41f8867f00320b5418f80af22150fc634786a919f2163c1ac860508861f3c97f43e789de102416882d5063e02bc36943c986b2504a1e3c4d709aa31a20f5c6b10d660264202920f0f7a40043e481eb25fd0f1620a945c877715348fb8cf8877353c426e898e876f2bf417189b486bf24f426f8b9c869b404c548432187e20c068c78d7085ff0a8417bc413149d0afe0539076851f103c0ce4263870a0112121c7030dfe256210bc35f181507161c6807e827b) (q (ReplayFast.packedGroup 6 0x162a255ca8517f5047634a80090d5e047402382e305be263c35a88350fe612ac3dd871b27b217dc4b981b70372269a4b9c99313f11c6e26081b7137112ae34a811d05c61abc38d84ab12e5264e0da933e931f4cdc00486af0d0a2f1c5ea8663137e101404e82b100e206cc0db829717de11545f6854315d11eee34a86af131e4f642f987bb2489263e9d28bc892e71b1c00480d30f6206dc4ac471b823a1a54023871a909f213c50f4585976616145e1411d9fe64cdc04f80090d5e25cc171811d0cc626fc95a9421056241bc0d9889128de0d1c5f6829716ba287c0889015042a48ec3f8411d80124cdc34a809f0d6a20d4a0d87d5266e027c4489337013e002408e49738d5e25cca10933f036a1ec24b9c6950e3700242a086af0f76255a08ecba1174e2e74274811d0e362e8a4b6d279175125a61a88adc846708cc91b4959937e26e44d389b1062a4f624a6cc6907ca32ea486c685121a26fc44389a6928f42549279236928326e4a9289ba91db31b426b8cbe900717dc2f88a268127200c04988ec925f17dc9ec491394322f3c5e580eb16ad217e13d885f10fd1ffe22a8bf710be1ffa44aca17062a2d52443c5f729d1205644a89688fd733645f647b192da4062394c68b10290fc624983f0887b11ec21e45dd8d321ca20d8c5f10361036e2fc80da809313fc02445a38d0a26aa273c4d51225129e3558f38811f023c273421b83e6086a0d8c5a303610b662fc84a6817f4b8451d4071817e1abc16c81b30bba09ec0db908500e1177616c85dd05fe264a2eec2d9017e00240d985dd04f60ba40db90850e261ec4353c6950a8117760d982d9017e0024150929b036e15c43ef82e58d1e150216cc0bf0366177416c80d306b90b660d982d9017e267c17245dd85b21a9c2ee907915b11a9e0d982d9017e1b2400486a704f60ba483c8787036e1c4c9d285410ff219b434a87c5084233dc3d8478794320c545ab46a785fe0b62172c6a705ca219c18e88868d4f24bc18e8a0284f309e44a343f7a7fe2d621b5cbf1179a483c5ed42d9817e00240d982d905d21a9c1b583f68d4f1aa414f81d924ed0fde35381b70e250ba6512831516c50b660d980bf05b211b4569808d09790b6605f82d903661b2400483f7128206dc3c381410fd62f245eb840505d125061fb89890f0f06dc0d980bf001215c43ef82d90d4f1fac2a043f7817e0b640d980090f0e1a9c09f89410fd61ad441a87bf0faa06dc15086c917722f244ac8091209a0fdc0888c6517c525060db8bf88d4f02fc16c80090d4e16a43f583e9108f286418e894085b30a8435481d905b11e1e59f85dc8d4f06dc3ef45dd817e06cc25e45a9927e0c7450b4571944a0c744a6436b8d5e11b41b5808d08e50dae089831727fe11e443342f596aa0c5c49f41fd96c60c5c4a640bf836602fa0bcc3450cf2164a05fc1b7017e27544d740bf817e27442dd817905420bfc94d904d02f6015c02d862503ae04a49b3841509861b6c286417993a21b6c4e885bb017e115419480090d5e0bd40bc868f12e61d4404e904f09321ad47288fa5106a355c3f985630a8210745e6417985ea274405f85bb08aa1a9c2b885a90ea24a6c04e867f06d61bd40eb81fd150217740a981791dd515c635784550b52211c65b85708b530024657867085eb02fc0508891001227442dd80bf0c5e1a3c9f8857b1fe61cbc317868f0d5e1ad441a87f301424a6c20782f5068e196c2b1951d1aae48622bdcff31c1115c600486950d6a20d43be859d09b615c205fc0bf0db627422b8c571142d02fe05f857b0f66034c3c3457b8d5e02fc669898e817f27442dd80bf02f60a043db40bf8af627442dd80090d5e0ca449480bf034e12847d28f29002e03640648eb88af71c3c00489d10b761abc4ef89dd08161a9c2bd80a30cb607342d4860509c21bb22bdc57b0e5e1c7493549dd88161a9c4ee49df88161a9c23689dd885a0ccc55d457b8af624a44c7c455131d15ee38787b2817f028c2bd80be93a3265c4e889d5853e1aa40ec82d105aa05fc842945d0a9a07d419e904d234a165a4e8c997135f0a7c35481d905a20b540bf80c7133f0a7c63349978d5e04f24c9d06f289926460948b4a8e1f0a84387498f801219c24c5c0a125222a3a4c4c34f256925fe4a484d317c525ee4f1897a92fb508c65d497ba11e32fa4bcc4dd1285246648c8bc292e71a3c0238e0892e30df45a243b9a88e0ee426f8c8a92df27b454f496d81a61c1a4b0ca4b063a25ea4aac95516bd257e5708aa292bb0484ab98aee92b32f5ca928bc892af034c3894955862e252249bc6090e3d16562ca89eb09ae277a2d5c4cf0b5524d66028bbf02a22fa42fa8c009263028499148fb8a9a21d214ac23b0529161e20484ef0b0d2356a58817f02191f8e46a89c68fb71f8c26f87da91f323e426a84dd132123e665e84d912f92256266896a8e332254a93871891d723ac4bf84db12e123ae26e84df18d923a604c95249183230464a48e78be22792007c317001d230626f899a917f2a7c18d894a89971d942df411fa81248dc08f936d00b905e60bc814d0209049609284ca916b049426441e383c6083a098c9f50262371c76046b3a8b231a42688cb08bcf2fb426a8bc88b5b1acc2f343c7878e16b4643489f979611fc46445e78bce25ea44ad52712f91f7e3ef89489117) (ReplayFast.packedGroup 6 0x238443488db11ba222426c838e801f1a1c00747af924e52923d5c5051fd91dee33c83448eef265c471473ba5de17ba39cc7790f551cd645b88db1146238439d8868872f480c1cb400380061c4238dc7110a9e000a388c54f0bd51b8e37181e703da35ca371cd6f03e63cca15dc6e305760adc74746e39ce23cda0c7d2ef068905b60b6818e8b0f0c5c2c346a78542245a34ac31f2432165a27bcc4d09ee258a331cce709de33fa317ccf309de3422214c2a120ee153421446158cfe0d122d5cb83042a292a2cec21514a515de26e84cf131914b61ee850c89ef2de459180cd1885139e6148b2316f23a6c51c44c1814e0ac2214c4290d0507c62d381f0812b02540e7c59b0a7a073a065c6ab091a030406544ab8b56216223dc4d709a2137c4c344718a861844499843b0aed114e4bc8bc287871ebc5e443719336045c67e42e389a613444b5427985461c72128c6910d262f6211fc6c50ef5058e3bb89a88013002457e415d91da136c26a8c8a820f4aac5ff400980122eaa076c47107d1018e5e68013880a139a004c0ed266e1abc34293f30c5e05740098009047e0b8c0b18063134e240c29684dd2659018e07693f3266e18bc0ae8013001208fc40182e302c601c403184dd1279018e3428bad27f224f4a5f8b528013004c083806302ba4cdc07693f30c5e00243578685036e08fc40182e312061f8c0bd89b909ba1ed4304805326320d4401e94a8847f4cdc9f98063036e004c0ae80ed0c5e1a5400486af0db60b8c48189bf1372269c3da892e8027018c0ae93f301da4cdc04e81b720f608fc24681a102b2004c39a423f82ba1abc99b93f300c606dc016880301da41ec317869500121852031c25100c5058e4dc80710b3a4c54489406382c6057422a933701da4fcc317800900c61a5413d87510d5e32dc704406382c64cdc076810727e618bc3a8815d0d2a00241508063209a104c0bd805702520e0c26184e1047e43dc255423fa5b209e42a04063a7e60a840b1815d266e03b408380090d5e05ec0298057047e0e6c82681290822293c208803d054218bc21b8383064601143ce84c322b60ccc32b865d196e112c22e8f291fe23f4475c8fdb1e7e37dc0af806307861c420b1c15d27e603b499b809d06e212340d08159002641ec0b14371a7e64cdc004869501da18bc0ae84550d5e32dc35a85410bce20d44ab8cdc82bb4fcc0dc815d04a31b6c4cb415da66e03b49f9862f0d2a00243578caf12e5054e0cf912a820f0024076815d27e6094499b8371020e11ec34a88f709821a144229001109620040a9893108a601c41db4453926a4a5415b845317511306076815d27e64cdc1b881070979054e076841102ba13dc99b848d24020cec54593f306e2041c1b7825108f623dc49880090d0a054c0db84c11096203c17194791385130640b887f0362222a0a9c8f702a61b2c425884525b21e1440790010ffd054e42385a9102e1f7c1a4928a820f12340d0809d02b2054c03a810700261b8c0208053042612b2009c48d240213dc0098ca688f74cdc498932886e34fcc0dc899704a31b6c0aec15d0d5e32dc26086630e5e4cdc076815d04f2340c236868505be212c3d68a9101420944936834706e224f213cc27b203209e423d906f108d198e0ae933701da41cc65745f18f0e11ec42744c18be24fcc26080ed02ba1abc3978cb708da4cdc00486af014206e40d9926d068e19cc48345f1a7e613040ae93370be20b8c331847b036626fa331c1b3137117c635781b3120641bc48a44c182ba13040d985f108f60b8c4df45f1a66e06cc076907305c626e2260d33701da41cc0ae86af0cc611ec260415d81da1a54004815d1a0617c439786a70e3638246818695001216a442386b5106a20cc3ea880b200209ec150904d0222319439c8411149e217a38dc6a701da18bc99b46a78be21cbc0ae8d030d2a00243d88e088c2b0b8c4ac43e39c121854640415d82ba06e40ae81b507c51856342881327b233ea2f8c15d0d5e0e8601686dc82bb1a54004815d08aa0e845f68bb909ae38244ab87de87431a5438d415d82ba002435786a70f8d057600483a102b915eea3283e910e5057634a86af0cc61ee4260815d15fd0e860768695266e0024839872f07421a1435a8e09106a185470c43a1a66e03b48399470823b25f4a1184cf19e903b634a80090d5e0474076857b27e60e8417187b3138e259c48189b90be213742388e0903721ed23d9c0ed036e4fca1d0d3370142506a1b8ca1517462e741b883a081db047434a80090d5e4fcc3d980ed17ae241c4a48bc908e213742bd8bfb0be238240d987de81db1ecc9f9811d0d2a0024357857b110e2e7c07688350d6a11c44b3894314362f7403884dd071e2f62443c0090d5e2e7c07688350d6a11c40d989668af71b6c2bd47bba4a624623d9d3f30af6262c99b457b823a1a5400487bb05c61ecc2bd8ff30d6a20d40dc81b7121915ee3a88009076e06cc22a84bd0af51ece3dd811d0d2a4cdc00480a120de1ecc0dc8887124609ec2bd47b3a66e1eec83787b292e706cc2a08906924749ac93d872e910f06e44488d028f77047434a80090d5e1a147f982df0cc64cfc49186b5106a221c4fc871b036a1ee238dc0090a81185640994ff158d047699b811d0342185404e815902a61b6c95f8105233e06dc4cb458b881e))) (q (ReplayFast.packedGroup 6 0xdce25181b70306126c1ab83a30d460dca184c00f06110e8e19481a7028e1d441ec83a30e6a238430488de86130abc260400f80f600240d3800f06120a840bd850300a6008421486d7086110a6150817b00a6008414084290646083c2e286668863059c467442b8012005c44988b9120224243438dca86130c24007c07b001e0a840bd805700b62644215928d0bc6456ca7b850c885710ac9bb86b90db910ae92189230a1910a64508428801f01ec0db840f086200841058051018a049c007842b00a2069c00886bf0d461dda215d5190021003e218802100a2049c062807b258a00041059193081e06dc19481a7001e0ac43d28011090e0614479847d12b1003e02880c5258a01540c6827b0012069c157842b0bca22840078777830a23cc3d9832908fb051c23e400f8cee121c225844f10ea13f49ee836f001d17960628329034e47dc9bb87a7292e45042f281470f6611f649785bf104d10c6207807b034e11f43bb82b1112210c4940867b008625641998dfd157603223bbc40f036e069c157877702ce21ba3bbc0c9018a015c2f782f703c6171c35191f70eed2286350929888fb11f449180c890df2154a8c87b290ab002446748279d22036478243738e7e11441b9834488fb0ca40d38147074622ea03dc1b300f50e8e1d180e901b235621d1ce6101ba359204acba7173a2ea449e8bad012a2e7a066c93d07462d4c5d280cd17450e8e58d847d15f5060e36b84a280f7060c1d182b100f6029a3bbc6a315750e8e15081ef10a9060e33386d700f6060c3bb83a306f2010c0d380a7056241dc413868101aa16c44ac43a380f6060c3bb83a28307010c03d849b03060e8a400c3d910961fdc3f5cba7173a09342b047b98d0e4d421d1c1b7034e153c053907707460084105800100a61bd400143a387b20fe46fe88dd10b2222446d88d1074621a20c1c49b034e4ccc260845105420abc0628183028e370449e4777898219ec33f82a10192249c41c474d827a0faa06ad0771bfa0084812800100a60aec11280d514051c3e15d8afc80f701ec36b86668d7719641074263869e098a184c6d7026f06dc008409ba5ea17a203dc54f081e06dc03d809b05421a0c09b802100a206141398990826f153c2078137071a22d4139850d07ba17a20b8c2bb114104de06481a70a0a264402b805921fe04dc0b886a111e20c8c31993d10f7104de06484a102ce1dda04dc0c90a9e06dc2e881e5065216c409581370042082c0008053044a026c18486a1124e164a184c54f0005026e12084a10576026c3a641378b6203240d38137112237f40218958826f09ec19480c90a9e069c15789130d0604ac282868d06121a840b8801711e221847698f051a7a23fc46687eb21da09ac09b886e82e31a84282817102ce16fc35d816c86130ca412084a102ce005c498407b8a9e103c0db830905421a0c351870f0042464c028821313220c2c03d821110011c3e0db83090542140c387840f0a9e1a0c35185c7000a069c0b687768bdf015c02882908a074ccc8d4830c8613069c49a82b11122010c184850312b237f4010805300a20154112850b0bdd140e1c6850292b3005c19481a7025637044334309881e47a4184833308a210c2184c309002124d62a7840f055e1a0c3518010926314144788fa28bcb031428585e4925f3a4c06c8f068bdf19fc33d85e506760da431985ee8e770db48c6873a924f0cec0374923890e1b7248cd4b30b5d24562b192ab0692326a489c38d292d215633f89768a13142482a820e8e2b1db442a8cd71a46328c38a8a7d063a269200dc01b2a020432486c2a106160c3411192bf00360432421c6b50ce220d43f987bf0ac6109c4b045bf8b7e00c2001c225000516c61c693da81ab210c06a8db91d0a08c473c41838cf61a040c185b0900b20148e68272920f14140b688f11bf6362479691cf1dd123ce6a684c4911f327407b89a0911b0d2466b47658eca17f42fd85f914851d963b28a6f0c0632523b2c5ff0c02291a2dfc5bf0e66166c3b245bf8e66166c2df48858bfa180469144419d723ca47e88fe31fda110406c88f28e9b3cfc7af8eb91dca1d347d2400fa96e003c9838980910729f46958b9b1a322d4474d8cd690c3220c4308885111e033444648ff8bfa180447f4467a3ee119a481cc5318b209ac62f48ed9896313458d869b21c9238e5be8b2d19263a6c5214613962a309c3098b6a91bb085c07288d291b31adc61048b794de22dc68648d796862e34685861314c922de45b8b4689cf139c62f48b79992347c74d8b9281af456c06b447d962a11f458c43f587ea01dc1d648a3866a0eba3dac775258a1e72007c00f169d118659187b5162507b6230846a8263350c0f6813088c303d4230488ba3724a9423142198016086243bc8d709ca23623c0c335074d0ffe43b91ae879b3614074864126ea3ca2046c08d06ad0f2e1fc833b079a0ec401b83fe86fb56dc1fc838307960df40968780910f4aec1a243eb87f20faa42fcc6318360f94627485991c223441f288d8909f3ca406c8eb89003265c51d8c571836259434380f68fff190407780e11ac11f8e79a871a8e770cec39d47c786764bbc92d47ab91e21eaa3dcc88911462344a8988688f6b0f9458d400f9a42268c5cc800f1a0d115e28292031f9e360c7f78f3d03da115a3d9c8d911be) (q (ReplayFast.packedGroup 6 0x15c4c8432f85420a269bb8281a2b60112041c0830db6020c134c6d9057d02fe5cf8ba7207618f2041c0830dae02fa129c7df0b520d241ce842683ef4c6ca9281f718e502fe0078095036e41bc2d180830eda06cc15082530646187405f91f70d1a1ab4227845f06ca0a0481282690cca181425e82ff1c1e0c7c65b870e8503083c086828925e650da05fc61d012a003c150808304a60c8c0db906f06ae168c3b69077036602fc080902501e609a433284bd05fe21345cf87c5196e0bfc83b809108061c3c133817a84d3025483b800f01e60074080808304a606cc150911311160fec4c886ad00b6091c0bd40bf8c3a025400782a10106094c19181b720de0d5c2d1876d20ee02440d9820f04d20a040bd8625097a0bfc365884d173e1d5c3e28403209e02fc1198823065d100e2a785af04ea4c6c2018345071a1552312c54f04d20d5c2d1876d012211b424c8875071a19645cf8711097a0bfc10885af201e101c518461d812a003c0db906f20ee06cc30e4399873217fc3008a3c8c3b02442cc876d05fe2e7c25e8cb70ce2315c677827485ff1e3c60986031469094e83781b305fe16ec24c82530c3a0cec1b3947702f6014c1fd89388c3b16443ec80010e7a444ca5842538c3a18940bd4083801e02540d99077036e41bc150873506460afc3eb8083067e0cec8fb86a306da016c02a80590ca605ea041c3570eca1db4048808302021afc33c86770d460d141b78b9f0d1212f4425884d0fee1eb43e28ba70c7a1adc8f182528d6f1adc15c8349241e166c63b463d8f6a158a041c7650746083c1ec84bd109a2e7c3e287eb0d7e1a8c31e808329611fae236848f084e16bc2028c0d069230c23ebc1b3036e166483787650eda41dc04883d9097a212c42687f70f8a2e7c400866f084a2e9c3dac91525ce0d2460a47778d464a8a3a6c1b70b8d1cee40b903d1a451cd60078095036e06cc3b2906f0eda41dc04882a105fe153436e86a12a321a9c341846d08060f6490184bd102616bc3f382170a3a308235cc3570e991766486817511a902560d980948b7f17e42ff8ca28aef171c00284fd0c563f021ccca4b0c0631a214ed2d9120504662bb8cb909a6260a04ac1b70129037e96c903d0916309a04ac09501bd00be96f802e81bf04dc36b8119026e037c2ec829d036e09ec1cc95190b7e0a7409b811901be17641cc9519036e063413d8687105e1fd40a387af12064b7c9838667868e19261b780448bb31c740a245bf9aae0f646288c53261628d22d5c6891a7216ac6634399853a003c09b80df073218ac24783290e3a14140a38431a4061ebc7d543998b7a1a842a68389008a0ccc3da94d48713153419d897081bf04dc0db829d27e2046413d8329008608a406f86d72a320fe43158147071222dc46b8bc911c60f943d78fa0871318ac1ab876d0d0e212c40787af1206379c7c785d925b20e6415c859b1829037e09b86d7053a06dc08c80df174e09ec3b6814727e21a1c41789030fea14fc3f540df84f604640db829d0eda051c1fc93f106520e2445b84310d961e146298b1d16e6037c51a44318d12253469d4389826e1a842de827b023206dc14e876d028e003c24793f106521a1c4229001086253f42a6833b07122d12218c3f90a0a480c7ce907d08c10a762f28137053a16fca8c8147036e04641ab854f0e7613dc09b86d72a3206dc08c876d086116fea8c86d70d46153c20980030b6201bc02b805b0676435a14ec137001e123c0a381b702320d5c3b6854f0dae0fe414e873b086213de1c68415068910c65d3876504f610c433585be853b153c19485bd0d42199c28284f724060a747d48f9d0b2619240fd8f68853b153c4934139972a2d24690829d0271199e1c694fc8bcb0e14158c54f00dd04e65ca8dcb14e1046613d8329001e028415881b70d021794a608cdf1122199c021872b0f2e04ac08c8a450a0a34f47698e371bca04e44c28a831319199e44885b127b60e24a1645e5801e0284158867f00121dfc04d833525391716485890504d624022dfc47d0d0e43b4218853d0e65130642785bf1e4e036475b447d902e09ac43f44318d0e1ee440985bf10ae43b483e86990d2e2cea18ec31d12a110ae4478a768853062c5fa43a380ae17bc0f143738a7a1ee2184c54f0c3a3232007c00f0db2199a17ac8b3116209ac45740ef80ae17bc07742bf836e04f45d740ef8b8e078a074c43f05e903560b980c4819b033474780dd1aed033607080ef1ab1025636c8010801f06cc007407b9956525a00bc4d918f5003e00782bf001e01ec00481a70652025405382b1036e0a5c33d80170042464c10580510d7e0314669804f01aa10aa00bc297036e002400b86d719a6013c066842a802f19ec340832901d21afc0ff830906e605c41bc883906660cec9ed817d008a010c00b4373834e4ccc8ff80c5098a014401e801686130ca40d38167266647fc06280512b6e00f40a388fd1b82256a074c00919a62154066c329034e337c6bb80e91e050256007807b08da126c0c181b706120ac406680212326082c9628081039a025445183b2812b02543d940cd8cfe1a040c181b706e61f5c38e80cd007a014406283a2819b069c00b80cd1bf9005e19481a7002e21846e0886b10da21c44328e9b10c503360c184a3093603140908429019a1eca214c5bd0399) (ReplayFast.packedGroup 6 0x3e6414e84cd06e9028e0078073002200249e88147065207941c1837d014610dc10587af1af63e5c7c782191f41028e03983290a0a10c2041c613145900460398009036e003c008854d026a0cec19983cb075500260418009066606dc00792b506760cf403980a3028e06cc76483f9065208a406290630f5e0d741c486cb1f1e3e845d384c90f0a23642308111281e01b2051c009067e0cec03985e88107002404181b7001e01cc008836706d20ccc95a833f0d4254642c7849b03ae06cc04e8a8128de00049608104811b33143058cc8810706cc007807300120cec19992b5010614942cc8359028e02343c6870b02ba150c9d782fb2915023600781b7256a1664764835d01be2e9a041c5bd010500260db800f00e60cbc09b8009067202fc19b8357011a028c0d9946f0dba41fca6282bb02b201d4020829500a6078a05fc1350db9002609b832f017e01cc00792b502f606cc94d8229036e04e400482650d7e0e7633c867706890996194849b086e051c3d7826507122e9c5cf8f971f1e12941a483748273153409a80108013002427e8cdf0b4631c41948f8f03663474441826b027104de00781370e9a06dc1ce86bd01190e7605f800f026e06dc2cc92b50366051c12ed06306ba09721c4c32907f21ebc1328fa11f1e3d3c5cf8ba709160e4c72b8a2a826f16f409b432f836601cc1a18137026a06dc0078335256a0dbc05f8265828e0ca4831835d0f5e2e7c5d3930709163e3a12ec29d174d02fe039854f017e17a212dc12d03ba4e440aa40bf817e04dc0078335256a096c23686bf0cf61a8c94d837884b702fc039854f026e04d40078335256a0e3414c825d036606dc14c807506ba096c04881dc84bb06dc95a81b306ba0e8c12d812d012251ba05fc0730a9e04dc09a8335036e0e342cc800f256a0a641ec825d03660d7405f425b84ba0f645cf884d0f8a100a09ac5bd29a9020e2db801080e7003c039833b01060ccc1c481350cae0eaa09ac3330eea0eaa041c00f0106040e36b8134810701cc96a800f07b604dc041862b0c6215f4a8c825b0f6e083c0d9809d0205020e19f833b073901ce04180730dae1944599801082d7212c13a816b222d01ce007808304ca1b741d6862b0b7a1a841eb9519131215b4194833706722d142c9877500b60ed41ee8301065e130c1f380cf2a3e00040a392031f3a35e47c98fa91ed201cc8bb43e792ba126a1ebc62b07560f442a68b44875b0e2419c839d836601ba1c4d08b0bc90d960f7897684cb020c13286d7001e020c09a8265870a18ac36e85bd0d420e22041c1370dae04dc0db8083001e099494d86810cfe53141ab8344865f01bc962829086130e9c02d800284cb04dc0db8083001e0c241328357011a028c207907f067206cca3782bb02b2010403792c484cb0cbca8c86bf04ca1dea197d2b504d223ec24d4309836604dc2de82f5036e020c007830906ae023402080a3081e41fca3782bb02b10c260db87650c0a003c95a814720c60d741ec88010cd6383a17ac05300aa18ca15dcaa9160e4c0c2614269a56a126c0bd877704cb153c315417b8d0218520bcd03d17f9040e03a810302b1026e2a7809a827b15340bc40cd8576033417a4135805a0042092c12504ca1e52092c6330f42078a041c00f07ae020c0d9809d026e1b5c09a9519024904d60078083253604dc36b809d03660f5c1a1848f026a51bc95f813d0c6618ac02b838d025904f633d8b4528260e340008b07020904d609b8083001e06cc36b809d07ae16f4092c6330c56014c1c6804103b9020e0d9800f066a4ad41eb8329036e020c064849b00221b5ca8c863304ca03ce1bc870e81df255c06ac78705d2198444a40c58d0e16aa041c343010606dc00883350eed020e007867b010620e40648335256a0ca41bc8147147e3a3a041c083001e4f4c1578a6c8107003c19a92b5093619ec007834108d64ccc06a80c500a22962007c1b301060d9400783330089025600e81a50219003e00780598db609a2007c3650106025400781b720de06cc15080ef026a015c02c93bb024a03cc0bd93d10bb2082c000813d0dae5464319413d8c0a153c83b80910542413c19786790d1a0d141848347027a0f9a197d04f0b26480c7f68fcf1e7a15cc5d441358542264420a84c30a1a016c1ee93d102f503ce04a9077001e11b40778365010602440db906f03660a8402b93bb024a05ec9e8854f0c0a03cc33c868d068a0d1c0a28135084e1ef480092030d9d04d6423814511ea1b3c42b83d9174e52f451640f3812a003c0d9808306ca41bc15090ff22b60eb424c86d72b6d03be04a800f20ee104c1508a4f06ca020c048906f03660cbc33b86a310ea0d1c077910102020074079813508c62644270936f00ba0e7465b8009009e2f4421387bd0f7e40043f387470bbe14721cec22312ed03be00780950366020c197841306ca0a8407781351322130c22e810d2a3647841d74135a77604d2077c365012a06cc041832f0cee21d41a386a30d1a104c1508a4f08da112c07784c3132103be04a800f05420c8c1b2808320ee02440db906f0366015c077812502f64f4430283e7073a166435d43e7828a2f4421387bd20022cf4367439d828a210c35a883510661fcc3df9001084e0e741f38cba873b18042af853d14990d96041809503660a841c2838302f6))))) (q (q (q (ReplayFast.packedGroup 6 0x240069085135e002414f800d21020244046874101660f0c09f92d1264e20d43df80f287871abc059854f026a1a3c35a88350f7e03cc3f9855d0ac64aac337834707460f5c1c286dd07560fb41d343a38f7e0e8a046c08d031a17943b2408d801202cc1e5808d07f6179420183c2811b002405983cb083a023499388351016110e5fd8b5f14422fdc0758bf886cb105411f408d801202cc197867704e60d94270808d20064c9a046c6af0dbe2124046441d81661074218c68f08531ad42a088350fe6041a20ec68f01660a7c35a883510661fcc3e4855d0ac614ec337834726be09cc20a838d06ca13841a2835908861612201c68f0d6a150441a87f3255634042678ccc87f70f2c1eb92150d650f2e1e587131c120f9e3488bf687970f2c33586910e061ee21e5c6b51c1220d43f983ca87af32cc26784db18fd0f5635a88350fe61bf42ae43cb8fa21c4c9738702801b00341dac8bd001107be0f7869110fe19c20f7c6b503de38221b8c53d0af1003600480b3053e00341b886a903b224ec2a691f70d290dc6004800d01660a7c1b882910a9e1a3c35a88350fe6016404b8e090eca0e141c4d3d105eb0e9c17a83d10f390dc620a8371031a1d942a7838524b2358c1bec3dd074d0dc600480b306e10dd6348854086e31a3c35a88350fe6016470483cb0d1e0df435a88350fe64b9c2b18719068e0c8e1c1804480b31f7c40b92e710fd0036004829f00b21aa40ec892b29b201c4989817f0a961c8c006859680b30024059837106ea0c8c34786b500b220d21bac371012e09ec1c4800886e309ec004837506e20e241da83cb979e13744b143b586fa0ed426e8453072a2f2a1dac453072a252a1c4c0b30ce10dc60c6876507120e1c33b806e80b31d943df87d500b20f2c2fe8cc919fa0dc41da43cb9496297448f93c3022e0d1c324922e80b31f543df85f90c0201645288a63076b48bc33393c2875b05141d1c42117950e260c6832f00110df64a484dd17910dd693881cb03aa4554557929680b301642fc8601022e298a197c29f048d0ca63b2876d10250c8e19185f90c02284a191ca110bfa2e4a18ecbe517962324392894a862b2e3c26a8b8686132f2423f88c685f7138492142bfa0c2328215dca451f710abe18e8a28853b31843088c5c852b0cec921845925750a468268227025109a60fb839884cb233c2148950844f015c113952a84b7132c8c285ff14810866603838f1451084e32180f283df20d440b87df230621fa0f1cc0317820d24a6f40e981d23ff20ebcc7909b632b2043c08723f22cbc14840e9a80203a44aa41cd910a29f42fc8a70801f003c514417b87b20bfc70741718676026a09cc8d30a0e236a09bc46d23e60902092c2750191047e19a854f061100be017856281b32e5410a8a70818b470c37f40598bf21804490400980b20022058c4150989010602081dc814705b4467408381b23cc2030c60b1209010602080510259003e18a8b668013003c00482a1167e06cc94d80d30a06153c04193d100c217a41c59377014602c436b86ac81630024150800f167e4a6c28181b301a6153c04180610bd204d41ea833b0306118a051c33b0b7607342dc87d90b221274859800102ce22ea030c00f00120a840d980d3010606dc94d9077167e0184051811f024a0c8c05881350a0a4f44281830d018a05241bc84c0826b048c20a838d0991049608f95190db9047e0518009001e0a8494d8b3f0935036606c8ebe82073af406c8f2c818b14144788dd71152229c45988b1114a22bc30388ac8163084c8fc8a7e81470024150800f0366034c2a78115057d0186004800f054206cc069808327a2153c83b929b0a062cfc0f2820b03fe028c062811509360de408182130082047c1b680b104fe018208fc05b15e901862828457240636ec7e78f3d1fde01846c1411588265452051c009001e0a840d980d301064f440db929b167e028a081c503061a05240b3817081e72f2498d8be28147128c66986b88107003c00482a103664a6c59f80830dae028c06282f500420492062d51905ee126a051c00f0012020c36b82a10366034c83b85bd05ea0314186811f014605341e89342818b46bc1338af48147003c0048b3f01061b5c0db83570b7a0bd40ff82a10366034c2a7929b0a060c2c08f86f307b609a443a80f28107002408a800e8013003c081800880e701d42594011a7a2026c388838d044a014c02b804104b50026039800927a200440d98083166603141a781470f5e0ca47d680a3174d03160398009001e020c008814706522ccc9e881b3256a07bc09a88b7018a1fbc7a74135a7a21ebc19493d1256a06cc7d680a3814603362cd8ba88147139c62640838012028c1a88ba700e600249e881b301460d44008834f068e051c2cc81ef0652240c476835d0106135433940c999aa16745c440a3836e028c5d340c58c122fe2051c07300124f4400881470652028c3d78f8e8147028c19e833b00e6004400493d1028e0ca406292bb098610c2062c329028e028c039800927a2003c0d980110e9a06dc95a859903de1a8c8fb87af06ba020c157829d083a38e2041c083185102fea29889c81470ca400792b5001201cc9e881b3028e00440db85990722028c0bd929b041607fc06280bf174d0316064849b06f2033205fc329086e1ebc1ae88ed1f2e) (q (ReplayFast.packedGroup 6 0x37e004829f000e006c05d90852102024406a93f101be07ec1849085016605441e140df81aa11b49f880b30392190c06f92ab07864d7c3f8815d067e514480084e10e9d03569f880b3035605c406a8712835702cc35593f1035607ec20186b283f74d7c1a1920083574fc406f83c70d1e0f5205dc0090036001c9f8827b016e02cc56c817111d616b41ba8718816f072c0ea80b68037001c00480b3053e1abc00d908508e61a3c9f880bb00d61c4a05dc68f27e2382403586b30d1e4fc435a8e09106a20cc405900100d62fdc2ed84db06ca331a035c6b5106a1efc3f98541255633a464c80bb1999006ea2680090166001c13d806b0d1e006c1b794fc803709ec059801a81bf4fc414c80df0be206aa06fd3f101bd05c60b88e08835707241b9864282e319ac34887b917ed037e0778e0901be0f9a05bc6ab053e49c40609155054a104c19f846a80d71a3c9f88685016e119425d852b2652211442590010ff61fdc03584710bea303205bc68f27e2090c704406b982a5394612401ba7e2382447585ad24661c62008c685109a38243e2866d0d220eb2003c009000e00443ee82628023002414f86550d5e003400380110db641dc00d800901660a7c24e88ef00d602dc1e6800102da0c9c06381ab109d02de45e81350f5501ae32893d080231794003c01b001a0024059829f05661abc0f28007079600443ee840f008601ac36d854f034e04e42828929094205b419391c9016e406c103820b0cca4bbc220416d8c460c3205bc0c7025210a2035c011081e00243ee83cb00360034059827b0db616c449482fe802300241e5801b002241dc05386af00120f2c00d8473002241dc048868f001a02cc36d813505321ad441a87f30f7e09a4109855d255619bc1d1401180361abc0068009016610c42398171117a1b6c2a784f700220a64302835d04b5001e00d800d001202cc14f863703f607fc000806b0fba103c02180b70db6069c2a793610d060b24166816d027214144788dfb1f0e3cb47d48d89000e091410d4139805e09cc1c688b50c3e143205bc06b0012006c059829f001a1954a1787dd008600040ff86db0fba069c20781e5057a02dc9e7812b120d01ae00081ff0012006c059829f0d5e04e483b865506ae01aa09cc009053e19540068431000207fc00d800901661abc840806b88e6127c7dd83cd0271006e00486fb003600241e59085019e00342e880b3053e1abc2f286db070a4f44302861f00d610bc28694150252413c18681f7863e4242035c39103ca07ec0ff800125de413c24c8fdb1b0a3f447c183bf00d60ddc8cc87a8835f07442f5401b80120f2c37d8009210a0a7c00686af003606bc21781f70c3e0744a4d801d0ca2083a0fbc54f085e0acc01787110bd204a4111937706760e2c186805d0a1e0b2c00e86db1616126422b41af803600248428043001a174405986370d5e07940fb8621044a1b6c3288659209e12640d741f78012421413d805901221a3c00680b3005e1b6c0fb401b80b202443478009210a02cc00686af0462153c00d86050db61db49778357209e12f427b825a865f13d41864253864e39ca00dc54f000207fc0fd81d5210a0034059829f005e1c4433285e90db60f841b793770eda0b24186801b08da1ad441a87bf04d238241298846846301640488009210a0034059827b285e1b6c05b832e835f3cfc6fb8f5f1f0601940d782310e9510c619a809a885314143a2425b8d1e382437687330996175c12d42ff85fe090c33843cb853e19521ccca570a1e4714293432f8d1e07de357876d209e382435a83990dd607da0f7caaf22aa131205bc38d057900be2a780b6801b002414f832f03de0024197802f001a1aac14f819da2b6102c214411f853e110a017c11f031a00341e58009065e1f7425e846d0166103c0ce802f08b210a2017c11f065e00342368009031a0f2c3ee86af251a0d1c19a9243292e18d427083fb005e0c7c42987f0823f00341e58009065e1f7425e846d0166103c08f819d0eca10c42278459868e18d4229c2432079113e197840f08520032218c7dd08da067414f854f0d061abc139838d277655ac26485c7089610c4393444b860e2012218c46d01661a14164800106161ffc108888910d203dc468411f881e047c214c46d085910768ad92488797002437d832f801a0cbc56c432b84d60cac88f43c38f7214f444f432f80120034236829f065e1aac06091f70a290cbea26800c85f70d245e54059a1020022006c009053e003402c81ef8d520764038854b0df6527202cc009001a1f74059829f078607bc14882630d1e1ad441a87f300b2090c3b28e0883df0f0c006906f00121f74059829f065e06340f783fb063e1a3c0c686b5106a20cc405900108520f2c971838305f50fee14f8227095a075439343cb8c36176c93c84df13310cbe006840f00121f74059829f0a9e098c1978273071a4d843b2868d09c21ad441a88330fe6400402c86710796186c70f88c087971ad441a87f30ac60d1c44343c3801200343ee80b307860fec0c683cb086225fa1fdc7dd083a0fea221c54f26c11076131824287f702cc3a083ca8787002400687dd01660a7c1fd818d07861a3435a8835101610a422143fb801a103400487dd0b610f0e2068589027f0d0c9ed40f38aba1fdc41d82510d6902361288e08801b) (ReplayFast.packedGroup 6 0x128c66981251ea101ae00793f10fa60312030c35704ee4fc4239849f1ea2032406a80710ff21f142118427080a075a015c0f7001a001c015806b001206cc14f81b7210a420404880610dae026c6388797001e168c477849d06760e34409884b0a0a291448c88570fee3f3c6688ccb198632b4955856f0e3d01861ab837909360fac35280612a1901ae01580070db600240d9829f036e42043b280910db2003c09487d301bd01860ff92768057003495a81b3066a0ac2006c00700d60a8483b81b3036e024401584150012018435580a327e207ec8fb800d014e1db4a46846d091e09dc15785a304ea040a006c06b0012018435582a1036e028c0d9915b005607ec9f890770122010c003906f15ae0032051c06b0542002403086ab048e00aa030c06b20ee02440db82a10366001c06c93f100c204fc3b680a30dae0abc2d18c071026213442288570f8a202493c815d026d028e030813f0eda01ac15081b301b241dc0048091036e001c05186a5106e0c7c0bc87af166e05ea051c2af0b4613f419480a304de215ca50413f8db6001c06c80610db206dc070c35704ee15da030c06b005603640048253000e41bc0638061034e038436b88cf0b0212840b39243030a0082070c06b20de0a840d98009008606dc36e86a522b60b549bb800107f21ecc0c88b9c80c3036403581b30056002483783fb063e094c83b80c7036e001c36d862b0db2171427e85c7000a3afc04180e1208614d403040d981b201ac01581b7054204a61c6824704e60d5c95d839c81b301ac015841501b21b6c09c40d9805601ac20a838d099241bc1508009089605b40e1806b005610541c684c9089648dc10880d9000e0a840d981b70f2e153c14a800509ee0d1c09489a51946137c39d412998ae1a1c88f842a80c319047f88061121500ae03582a103660a4401580f787960022015c06b054206cc0db802b00121b5c35280f703a604a4186831f027e05e623e87de827f01ac150802b00121a9407b81d302520c3418f81b30522153c36b80d90db24ddc3b681b70eca0f6490185e91026181450240f780d600ac15081b305220ed406cc40f0a9e53b400440a38b4620443cb80a31096213438a8d1d0fee1f1497381368147168c3cb80d9192e267407b8a70805706cc0db800701460d5c13b802b0db6141424c904f057500ae40882af0055040e06c8cca8147001c03581b3036e1e5c83b8091008641bc0068007001201ac150840f03660a442a7868320de510410881b70db600142e380a3063e040c40386c110321f6c135888e8147001c1509077281205b49a586ef0002028a081c7970db600142e38211063e0c9c16585c5100e04fc1a3842d02f21bcc1c5850f0a6a040c041862f0cc6182c343888e82f30d1497785e8827f0abc0bc406b8012078c352806b053e105409f891680d706ac00480b7001222f40d58009053e01ac9b0833915ad01ae10c80090df606cc00392052102024402181b7039201aa10cc009023e06ae10381ab0dae18ac0d981b727e209ec36c85050486480c3d78d3f04272cdc50541ab800e081c0db81b3240a09ec137829d035503165fe86870189037e2d1884b0fee2ff406c8d1d25ce037a103c0090366078c36b820703aa50bc38d42078d4a0a7c16890570a9e4ddc2f641e3800e2eba0e7c00300b61e020e4c6db001906ae62b8c390486311434384ef141505de10785ef224e1c9a0aecced19a232741708d14826f339c665920f1a1d037e4468ca281b3213442587c50fee1584337853d084a334206ac0d91a4100ae2d1802b1811031681d80718ac24b7c29e8d268037006c604400d834e1cac157800c80d7090c01ecc0917fa0864601400d801a28a2015cbfd03c62f4200dcbfd08e6300c5e081cf17a100364a88bc104ca00aa003c1b3036e003400385bb00e2002435481d90871001e01e80090d56006c14f800726f200344068291240220dc18f915b01661abc035906f248604dc928406b800e002400d803d0d5620dc18f9077053e47dc20980b3014e52340f6846d24a100f60038009053e006c113800d007a1b6c4068291009b0e0c20a80c5098500f600686db0012001c00d803d0fba41bc20793f10d1e02cc35780d50942013435a842d0ce220d41a387df156a15c201ec007003600344068009001a001c05986db27e21a3c357876d209e01ac3ef8e088037001c004800d0036037c0ae87dd0d560a7c013c03d004e0d3c9bc83b0807b1f74355829f069e0ecc01e817703fe060e98982d082bb003436d800901be1aac006801b053e057484284130306119c0ce865d0186406ca618a8c82bb00240ae88bc833b4de4242415d81be02dc00440df801a1b6c00d80df0d5e05740b8c4a1051d057600486fb01bf003435780df0db6413a06fc00d0db6001c004908101221154059868f0d6a20d406f87130bce337206fc68f01771ad441a87bf0fe64e941b5401b800e002414f800d27e2006c3ee827b01761aac36d819d0fba02cc338927305ca0ee205dc0bb0012006c23686fb000e1f7431a827b27e202cc207842d00f60d1c1218685261219cc62c40d58df624a205dc009000e006c05987dd0d1e09ec9f8835f1c11013693985410771006e003800901660a7c00d80bb210a420404880d501be1c4c3c385f10e060ba444a847f03f618441a4804d1185))) (q (ReplayFast.packedGroup 6 0x1d8c9934215a5422a6a103c73710cd07ee49e8b531742161c5d141f590ae207417e8a5483c7026453c41d79c3e10ec9d741cd81020ff20e4c551057d06de23d88148367001c01241b186aa49220d5c007128d069626682e2833b153c4bb41918d0207d200cc3550031060e34c82d681fb17dc07e408b8116173a0bfc5fb1155028e05181c082f7016c43c41798c5a2f020bbd393084e4f0c1558ace82e30cd4a0a415f8d6a0f8c41a415d8bfa17ec50b4127a61a049a0a7c89b1545053635a88351066202c8008e090d8e2e0409d879b117d050680c8670827f0304246810a827b1b6c2e6413786a610b2094c10f2a660412093c0a526450496199948c823f12aca8183d6823b06049ee41198c0a146208ac1151402180c55e41158bf617f44fd4103824e23ca07bc38705ea358a077c09913fd038601a8723005d037e17688cb119206c446640d988ee327a06ac29f22b61c1484540c9a6ee422a020c04128dd00f601e89c8818b001c42d40c38a92245a051c00703790186244926c809f152ca73403d807a3022026c0072959012e6c292d31bed011664d85ff1a3500f61368a28801f003c4c684d112e9003e26f84d31909003620384fa80130024240847510f500264f8847910f9001e003800d001e0a8400481b30d520764a6c9081127606dc0bf899f22b60c7c192927728ba15349ba906f210a1c1407a91f7082a0a4409e94772a32165c2cc81cd0232168c15786050c4e0e64422884b20021ba401e8a450da900f60e6853907c2062432582770e75003e0068009053e1aa40ec94d905a205fc19682670ab25172006c00f00961b6401e800d054204540d98060801b003c006804b0db21a8c36b8009053e0114a8681ff033a0a948fb82d128a24c4c8164045801e012c35186d7007a1b640068009036617940db818d2102024414f841320fe11b48ad937907620534264804d008a2adc5d58ba9175a0e3c50a404597c62f242038044809b2fb45f9832b17dd012e007803d00120a7c3ee86a5210a028a022c713023a16ba01ec00f001a00240d9829f0d4a0a2200dc1ff2a19003e0068007001e0a8400481b3036e006c152803d0a9e011201ec00f00120a8400d82a50d5606cc0068343050100de0c483ae8037003c004908103660a84006801b0db600f406993d1070a187c32b83af029a00dc197403d801e06cc00d800d0db60a8401e8291044e013201ec009001e006c00686db27a2187c01e8253082a143492c403d8036003401e93d10c3e00241c280cf0db606cc131904f0ba20acc1c8800703ca0a9c2828a4509320db47ec8fcf077e0ddc39c82f2807b002400681b32102098c053401b801e002484081b703660a84006800700364a6c3ee803d008b05045fe403d8a9e4f441c286dd074e0f741e8849f2686053c29c401b800e06dc0d9803d0036003c022906f001242040d982a1007a0a440068383082a089c00384fd0c5606dc15982a729d6012c19284f50312013c16590330755013e0d2801d00be033c0f280050b8e3cc475f8d8d05e6057c3bc90cc8097003c022906f001242040d9803d036e12b491b81d5059e4f842e38508808b00340078009210206cc150803d0522105482683830986089c00384fd0c5606dc053934b07f60d3c147831f0b8a01140c291c30aa5011629480050b8e020a01ec1b3001a0e142a78388804f0884a20400f801a009c022804b00120a7c84290810d56003c36d841309460a948ad937923ee0674233945107620fbc0619246801f081c0048045036e168c02586ab053e06cc006800717a2013c01e83832426138400784d51a32343c1958d14801f13f43c8800f016f211480086de807b00f45e8404f800e01141038009036606dc5e8829f009607ec01e404b808a00340138007001206cc8429081036e02442f28791009e1b6c477804b00b310541c184c909862d040a691c3075d012e007804b17a1013e6048a2917fa300c5b38c0725ce08549448248807b2fac267803c8097012c48c4045801a2624013c009004e011405b83b4808b009c06a81b304f6001c006820700b202440db85a30f221b6c027904f105e21143e090690e3a011406489190189009e06a80d901be0024355800d053e06cc01340df81b2047c00440d980b2035400686db014205c206ac00d0e3a06dc003820703661dac01e40c9930626149078994818b32b465c9129198501165c48b8b241e2e42015d3770089006ea43803c801b003401582a1167e06cc94d801b0012031436c86b080c3153c069401b801a00ac0db82a103662cfc003800900360a942a7880d01c1006e003802b054206cc0db800d20ee024494d8b3f00c2034c36d801a80c300340158b3f036e001c150907701224a6c09a801b0db612744778505148a09dc1ab8fb880570034015800903660a7c0db87dd00c21b5c35286d9019254342cc81ff05a20c7c12e40c9801a00240d9829f210a1f7403080c50dae1a9406a80c908224d7c9bc84c30a261af42268177138a49ba064c009053e0034842908100c206cc0db87dd018a1b64015809108da03bc152853b0191035600081830041032614c93f11001031635280a38db213ac93b409b955e47c40aa4061805600240d9800d0452420404881b70fba421414f800700c101ae13381ee80c3003c9f8827706ae018403581fb18e2) (q (ReplayFast.packedGroup 6 0xaf215fc0b31fe64c9c41a87f3057e4e945d542e5a4d6204a15fc0b305ae0afa171c5ff09063822170c70524350826a2681898d1e15049d688eb058d057e38294768117022c0af85510db61abc2e7415f82be082414f82f70311072e2a083e91799057e357815f0412072c477829f21020244059868f264e150441a87bf03121aa445e854d24ee245c06a87050afe0a642f482c7842a309a10dc145042a23d20f6c6af11de4c9c41a87f30d1e088c2ff83e90435072e104829f21021f740af8d750311002600482ed141a23120afc209053e4204045815f0d56031493081cb03b654fc20981ed21d245520afc20921020284842829f0122057c04580b303121aa42a68917058e0876347821c858f421484080a1053e1aa42a68917028a1abc24c904f01661544163892d2a025024382848328ee111c3f042c7853e19742a686510d52245c116825b0a0a1aa4067829f0e0a47dc1ef859703b60004163805d021a01dc1cb425b80a202f43ad421d828a011c35a8541106a20cc3df9001042a146430293d106d5085698d952517a50826045905883131544357808b0b95057e04586af0aa2173a094d40114f20fda074c55101d21f82045c1290db6154435785c7000e1abc0458129279212340fc4129800e1abc9e481ff0d5e022c0c4877f02be0ea4172800703fe082c0948d6c8313001c05986af02be08540af808b000e32bc05981ff07522e742ff90630cd21f820afc15f0116001c35790732791057e04580070d5e07fc10593ed075235b4986812981560b84094408b800e1abc9e4815f01161abc17a83210aa21abc0af808b0952513417a81a12562024401d80b30b8e1aa40ec932704b620d417187f30ece001c10493a506024cec550818906c608745b142f58dba0b9632e830084b7015c21780bd01360b3a0afc08b0166057c2dd84c704b6162ca26932705ca20d2174c0b305cb1fcc2b1829d849a2e7212dc6af02be16ec36e4153813e054a0afc6af0aa2171c36d829d0166096ca26825102be2e74126817484b71abc14e849904a202cc0af829d0aa21abc2e38285000e094404580b30416096c1518205221a497a0afc6c90d8a057a12dd44d0d6a20d43438b9d05f617fc1f4825b15290a7604585510d5e171c36d809f053a0b2e7f98251016615045d5429d8a9e19442f48335230d042e391804e8117001c35793c9000e02cc165810b0d5216ec0ec808b02e607bc171828785ca025c143871d064a24ea143c00701660b9404b81ef050e062402a829d05460dfc24242e5a89a4c9c41a8687097e51c4409429d8166513499388350d0e04ec1968d05053a025c25f881285c7013c3148627050d07be059944d264e20d43df868700ae10bc05e813b059e18fc0f78097102617e41448ab0850f062402e827d007202220b9c007289a02cc9948b9d050e0bea045c2cb000e513408586af093202cc2dd82e305ca15442dd81d90d52001c05986af041602ac17a854d025205cc49d83bb073653e472e946101160ccc1d942e5821602cc00382cb0b760b8c0ec86a9009e189c31486af0932082c055812902e60e14a7c8e5d075d0b8ea2682e3173a0a1ea32843f29a1042e35785510b8e1b6c08541758d6a382c41a8bdb0f7e4e4c5e6410b83fe042a00ac251002a1ccc29e87bb0e522bca085c00705961d442a886af0b8e0a1417e944d050e05d433b810b085e08141108039035d05d600382cb289a0bf43a88287021610bca0b832502e90a1e12880b305d105d61108231050d042e003825101660b2ca2685510d5e171c17e86b51066400441a87bf0ea204ec08582e51c1105ce05e810902ea0b3a085c6af0932001c10580ab0e3a04a408593d1070a05cc0d4860507ea0d1c3b7851885fb001c12882cb289a02cc9948b9d05f60fa4a3242fba89a2e742ff87e085970b2c2dd82f30efe0be6249828e85eb001c09d871d24d64b644168c0485e7001c05984c705e6124c00380b3081e10b48748347027601ec22942f3a8e20b8e263872f1fe61f82165c6af0aa2171c36d82cb04a23fcc17180070166150416b8aa0831f0d3c9e88385031d0ba60a682e58be62eaa171cff304a202cc35a88350ece0b2c2a886af0b8e15045d582e30ca2138a171c89105ae02441b18b6285c30e6c8f842d7833a0d3c1c2823907610b2e2a886af0b8e001c36d80b3057f3fcc39782510d6a20d43f982bf059317fc5ce42bf8fc24aac45f401397e62f3c0098bdc8577094402386b5106a1fcc15884d525562fba158c8350fe6086e9558bca83af1ff442b81d682bf011c0af40ed84a202cc02386b5106a161415880ed04350ac690a8bca853b53ac02e42958f7e1d9c3f986870abe541c154841910510a264a78bdd11d22f3a140d2ab117e23e43f04227800e4ca4059828110e6519407682268503131c10d87b9207a14f417d42158ee20bac21e821484eb4ca412880470af61f82022c5510abe158c29e85f9008909be2ff8bbe84d30df42f4425b8d92096c5ab4263978a13345e3425d905e2b9c3dc425b8626204a124d01126c5045e08b865e848f079c88f4243869e4142118c38700fe0be433e830283a30744017404d809a0a84a2040d7853e1aac06b422993820bb446340ed8d2603b2113ca970636250a111cdc3136d086e5d98bbb072a2efa0f1c93f17622a4c0f18bb28433) (ReplayFast.packedGroup 6 0x16ec2a6865b0b25029e05386dc81b30fe400285c709fa217c7f540d78dba103ca6040378b3200da038c34700e1032636e80c5892a546200bc47b002d00de343884b0fee4aac01b8af080c3102c244812500c102ee20688f2814f1254147408b881e53140314081958a301a031c009175d01362ff8bc08097001c41840478d0e438a00bc1b7034a005a01bc68704b900262a880090145004e72782628017068404f87a307e10026009800b006e011c004829f0d5622f48ad80c88013004c02380090d5203540264009811600dc00981b30166420400586af08e6127c1e68d850012011c36d822d009a04bc01d804b03e6233416c88c8809b004c01b800b1179011e01b800b0026420414f8007011602cc111868f0bfe06cc02382a50a7615743fb883b15b24c9a023c6af093e11cc1f483cd11a500de00486db002602cc84080bb0d1e00240238007006e002c048804d078a51349d68541179a4c6c620404d8d1e51342a08c590492317a01bc19d070a08e410f83af006e14c429b80bd0b19011e0598013210202ec842800b0012024402682090db60f14023404d80121b6c0598013210202ec842800b0122154402383c5009a025c094944d01d220b413740478d1e513435a88350fe6011415c8249005f093460a400b8012004c14f80070166262c207868f2592002c14782d70db611b406f854113b1002e009840f053e02cc004898b25921a3c3ee8007040e088c2ff84df0016018c236842d083a0d1c3558563207a1fc418b900110122eac4b681128017137c20787dd016615442a780d700160b8c0e2804c801717fc343846d085a0cd403f817d099207ea004c013005e1a3c840829f0166011c00487dd0016020435586af09461b848ad908a81031abc04888ef00b24eb42a0897b058d002e009802f0d1e001c0598081044500260238013005e1a3c840808b0012029c1c881a70d5e0a7c0598417051e0d3c23685410c763c440d984a11ad610dc355800b23ee4ddc78d8f1f25e21e4c1a54009808e004c017868f000e02cc1118009010348d40e54009805e004c0038207008e0a7c207806308da2b04004406389be17fc34780b3264e15043f0883503fa1fcc8748106808f004c35780470fba020403186dc8103004c01780b30d5e0a7c2a782a511de4c9c41990010d1e001c11181ed07d20b841e28118808f00bc0099081008e0b5c0534047805e004c0038223117a00bc0098007040e17fc840829f0166103c6ba854f10a2002407993270a7a20f45ec8bef11921fb406c402f802600bc11d90810142421404886af016602ec023821d07062d6c36e4047805e08dc35780470e22196436e40478026420405080b30176011c040402f80264204050908501221abc04580b3017600bc10e84150e3a0e0c36e8253229e130a017c0132102028405980bb008e00bc040d085012202041e2818881770a7c17b80c4810302cc009908101421a3c04880c5008e02ea017c0130d5e4204050908501220a7c003808b0166153c15280470dba057c34787430d6a20d43df802f043a1414023876d042a086c7c38f4103ce26e2017c41504e60e340178185238a0c3c9ed4065804646aa019d19f004602041d940158d56104c95b4013a7da4164009808b03b2129c045801303b20054354843901661b6c7f99327106a20cc3f99001274a2f6c5f8872d0f4d005600981d901161bd400981d901160054019854d19f20cec199908a8067131c3bf80150b165134059932705d220d200ac77f0026076435480b3002a019401981ef02160a1a019c2f9002b0bcc0b940138aa206fc00986db00260054060848d012a00cc0d0820d1c96138427f805d02d20d645d683cf175100ce0098015024e123406080ab0212104c29794aa802b004c36d8013002a02cc2c580ec802b416400a80b3006603b6a269327106a1fcc5d68089a5ce2ea2032c3f300720a0c044403385f2004a00ac227098e004c0598493081e10b41a385630fea131c343947106be20ba009d059002a004c3bf828500664cec03281d504be35b2032c6ab00ca074c546830080cb0a1499d822b00c74f4432b83008067004c00a907301661a3c65786b5106a1fcc5ce8ba90bfe4aaa00ad05900260304355808b01660054019877f050a018c15183a903a60b4c0ea8a8d063e48643324063827602cc009930d002a1dfc3a892d91756018c31093d080c7004c060930d002a02cc01980ab27a218140318105000207dc6b6406380264f4430291f11ada070c0598ba90d1e046c993403380264c34657401580264c340598caf0d1e1ad441a87f305920a02009d05904a2022c0598153008e005400980ed007600cc993854117b6018c5f84033850a4cec01d8391025e011c0f2822d0d5e081410f809b09323e0c6fb8fa500ca091413890cb006503b60a98047011602cc357855109320d5c14e8fba802700540a9804704a202cc35a88350fe603b401d80130bf20aec158927f068e4b9c0ba854117fd05d61c2908a81db131c076401582a6011c12880b30ea20054993814d02ea20d436385f30aae2a8414a8bcc802b054c05986af03a2126400a82310e3900560598047264e20cc04585051fda0054151802683a31d4413a85ff03c5054e16582bf0efe054c04f81dd20ce07420eec54f03ba461c19a807e83bb461c19a81dd0472)))) (q (q (ReplayFast.packedGroup 6 0x1869b48ba080a32e7426b8ba4808f2fbc26b8bba8043103492c8185205a090a00ec6a50dae54642de81d90a96163c314927705461a0467c83db0666001c24d833b0866029403791d729ae08e4010809b00a21b9200dc5f926d1005e00393c9000b001436c8062801f160c38f4005800a1b5c03140058012005c0078347000a001c1a6866928e2422c1a0834329da2eba007c00f003600745cf804580fe17e43438044803b018c00e848f0aa2006c026804718b6313426a807b097e0dca01ccba900722e8202ec60b2631011e0078bce803b006c0318bad0bf21a9400e805d016e312461784050d3a0cac14b804680bb17e434384d5008b212c3fb80888073135401b401d801e006c610801d175900de2fc868726d100765e58bc325ce4ab43f8401b802e0d1c00280070aa21aa40ec86dd0b7a07042a6859306760d9c01c8086802f1b7400e8017091e547ca86801b1752036c3f8900103fe0ef4a45401b800e006c4af4017803a1b2400786dd000a001c5d68037002e2ea429e859b01b61fe43f987c5008a2f540eb9392808b036c3fc87c5000e516c3649393084e0aac55540178d4a01c400b8bca806f1a9400381d90b7a00dc2a6859306760cf419994ed211604ea01bc00700ba1c1a00ec00f0dba00142a88061010200dc022848f009a01ec045801d0ce6034462c401d89aa025406d87f12002007204ac8f91a2200ec1e083e129dd022e2478551009a022c3398c5e8117123ca868551009a001c36284d50036082c6898ae3062a1c5c29e8164808b001436e8061010201145d285f90d0e1354068884d0f8a022c2028c328117135420f846f186501166268007001e1b7403080050102022c01b8551012a01342368c010a7a2ac461b8045014e12fc14b829b05522de431c929e812b1b7403080050102022c04a8c00814f101434e86cc812b14f461b846f014d007670f801d002500de04a807f0bf200da05bc59b189102562588094814f4e4c3e187f70abd0256022808b89aa3132040c6a503b216f4040854d0b260cec1b38087066600e601c8edc810f0cec0ad4081aa3211b4343855100ba17940c6816b00ff13545d2407b891e104c2a794ab291a0cec1344061801e2e7a02ec5bd2a32076435282a31276536c19280fb2a2e4fec043915b0765012e2c891a50a650076270935a800b00740078007000a1a9402582b900ba00bc03d80170cd10176352800703b254642de805d00c101ee017859b0bf21a1c83188d910961ba403d81e918150186a8f951908da2364030807b86922e72030c68718163074274817e8097001400e8007098e012c0308bad0cd2006c5d480db0fe240045d28a61174101c656d8a948037123c00d83a880c31a9400381d92a3216f402ed4710cd20a8ca6d857501ea03ec0ac823b2a2d012e002800f0096418c01bc551207a01342368036808b1a1c2a8884b105e1fdc3e08c5b2742013423680448097546423690630d0e05ac5cf400587f215440078357000e002413b885f000a076402e804b075219a202ec499209e3ec2025c551001e002413b835707f2217c63885bf0d0e0014025846d02d630aa002c5c7000a3ed2026c5992a1a0012025c3f906ae07e4a8c8277209e217c7d84045995230a201bc68710961fdc0b585610a7a309200ec5510145005e151832a801f005c36d801705f2002400b804b006e1b642df8493000e1a1c2a8858b000a171ca878045081e01342168347066a003c03081d5092610b403d85e3116a0a8c27c915b00ba0b3404a400f89261b64003820f003a1be41678071001e40f2038c07b0bc613e427a404d8aa200142df8687081e10b41a38335009a0186007930918b9013603d85e3116a13e413e404589264ce421a800f0e1100de36c85bf0926001c0ec854d0b16543c01b840f001e10b43c4834719f2166481e4037881a43a403d4017808a1b5c03f8017006e4c3404580070012013452294b72a1e1a1c038404d800e09e438e8143069e4eec8e18adc808b029c00b4037a61a153c207818e802f01fc030804b0116002400b8045261a001c00486d72a1e07243958687108a40041428091009a0a8c01b8143148a020201bc72b030a4eeca2492a5283e00dc332404d8e561a1c003950f039220bc3b48091154a02dc20693db06de31849838363172d011636b930d081e01141518139004d0116489804c802f4c34004808b009601fc06b8551002e0a8c02284950d4a1072022c62b01b1005e2a880090116012c03f80d71d92001c343813b019212545c2807b0b32005c42587f7081e10b41a38044819304ec39580c909fa10349ed836f260e318206bc54f261a035c151923907fe138a06bc40f000e04ec4898017019212545c28599085a0d1c19a85e90c0a131c343884b26121fdc399855b0cd6282a064c5bf016d01fe02580610a9a076435480c9050a16ec2078593251e1e22030c89100c101c66018c070be60ad2030c0d701d2018436b808b000e0024a8786870e5601fc0e4884b108a203c800807124fa317405b82a324f23182038c72b0d0e072442587f700e101fe02580d701d2018436b808b00120a1403f927d01da013602680b681db0a8c1108311040a540432393e3020902de3438c3912ca31142c38b7a80ff1cac003950f0a9e0cd403f85e9122618140268a450d0e02da074c6a903b2) (q (ReplayFast.packedGroup 6 0x1fc26a800927924c345cf407f80de01ec04a80b300fe2eb41a68a15175217f404d406f80f60254059868500122eb47f993c9069a285499385fd106a204c26a806f173d026e3428671102607d204cc449214902560048bae8117151c4de808a812717043c1408b8b8229aa043c6a92a5e16cc04381ba8113026408b906b2635020e0028bfc81034c9c41a880b0efa0202037cff301664c9c41a86c50d821b24004806f0e5e027ca0d405187060142040ca850c12138407e407f8b6e1e0a039c5b7166501be1aa840f18ea0c8c17240618d5216dc07840418dce25ba004c1bb174a002403d85c3170a0104599906280831b5c5d6800900f6170c5c2875d069a1a9435f846d0112019c36b8ba90c1601843e785fd23ce28bc5168347001d002639086d700de1a9403d85c301121afc236807f010602043d880d30a9215ac054835100e623dc020817109c211348318ba507f2022c344868b112e0024565408ba66a45249c7885880df01ec03781bb01131a942da93b1010f07642cf40818a8e26f4043406f974a1c8403d806f0546020c2a482a480df01ec2e1950d034e020c24380ad00de02040448087100618ea044ce1b0f1618ac1ad8e1d0c225292037c07b0b86543404184870ea2406435280890eba204c42b808b0e7e4d64270806f0c7624cc4a5818b119101be2e1854723ce0cd4037408b8b865434243846d010e18ec42688130f8a215c18e893309ca21dc0c58944811301ec2e1950d0106121c3a8846d2032069c352808b0e7e4d64270851f0fda213469a878b0111022e03d85c32a1a020c243875108da40640d3808701124f0499a85490ad60d4405a40898c561a2405f8d36810f170c2a381cf23cd020e03d85c32a1a01fc24d4081910217f4049407f8b86148203dc005174d01c63d792031f12079c7a1406b8d02040a031c6890d161d5200fc01f059d01769b287e280a3105456e91c30985009e2a78026809b2fd45ef8265290e11dc41f4027838a009a017c62b09fa3e2a002c0630db20012010c9e9121e279c2c389b280132a9c07240058dae2e94010802f053e1a94028937723ee1bec35f804d054e033c00280090aa20acc2e48c67078a14141788ce30ee61e645cf945b1fb250ec7e74051805e008484086a501ea0404492831f091e11b437d8b9f03062e82026d0810d4a00142a8856d0097011407a85c90d7d011614f8331124900e62fc804a806311bc4e7402f8aa200140df4021974a1b5c0188039009a0a7c6338551000a0114209829f0d4a22f42e482610c56456c9bb908b0f5e2eb41958021005e3f02026c551000a01148408091053e1a9424d89ad002e1afc36b88bd0a9a03548139277068215fc90d8b9d0a2e2e7a025c5a70c16541440f82470c9900e636b80310fba0a7c84080050aa235d435285c90ba6005a018c0310071011e14f8016808b00142a881bc807300144da403185ce2a42010c55103e1005e00b909324ed005e16982d126ae031a002c0210db600240038005002e008436b950f28ea00c45b38039180e0a8c1428bf50096300c02280468097001c36b803116ce0a8c35481d90b761e0c93b40478a7e184449988571016417c10883112676044409182eb09722faa022c4e109ca09fc5f5403985460a141029239044200d4193854f035d0086002800700424f22018c313154900865d680170042001401885bd0f0624ec0ec924129b500c615186a506562ea2010c0070cd10076363859b2556182c135911f0fe21fcc1279001103a387c325864d09da41b200dc05507020fb43ce4017802e006c00e802100621b5c0f28687097e2eb406687af17522eac409869700ba07845058e0f045e2074125816f20da1932018c6d90dae0014343951908da121c45d84bf175a2e7c5d58609260e0dbc5d2884d0fda00c4505851f0cda038c2d7403189c213949098ba28043005c00d801d00421b64018807f173d00c636286d90dae1544243840b15ae01341a3828f008e4e8419987f1268a40042708e1f17e6135c5df40218db21a9436b81d92a3216f4243802100261d4401c85a508a2012a010c1d9054624eca6d832508a216443ba946129e614042428298803b005c36c801b002e007436b8687004251ec25f92030f5e084a010c6d70d4a1a1c2a881d92a3216f42368071004212fc40988450f9600c45f08bd5088a0f242ee40318d0e12fc409885700622e8449b8baa8063204c3e58bdd00622fa434c840915be20fa010c007285649ac0e0803b010e1644a09877526ee35c200ec017003a1b5c002849b2a3200845cf401d802e0014022806b00e21b5c00d801d174a014406692d9175501463438bdd18021a6427484bf180a1844505401d803a0142035c5bd00710146946834f00a1007600286d7003a011435e80390c5603345d5860901063afc06e90311b1901169a5811d017500765f984d709b22efc4a7834f003900e60ec94db29b20b3c31f806b0f49007602c927c8037005c36b801b0db2001400e8039173e01145d6401d802e007400d4071800a22ea01cc487081610b41d2854f0dc20ccc1349344803b07642de86f48037005c36c801b002e1b5c002801d00432eb401c8ba48037005c36c8005002e007436b8687173e00845d4947b175a2e9400d8ba08043001400b801d0dae1a1c010805117522e742ff8bad174a) (ReplayFast.packedGroup 6 0x492c151830705aa4dd40ab4029957e4cec11e805f221a4762000c07b001a002c000801f805a1732000c041019e002403d800d025e002c11686d7007e2afc2b280490d7a00040148469046e08ec0d1806c8003467c000801f02b100a6005804100f6003455f86d700aa00a495d92ef0f8e022c5d280710f5e480c0188fee8053002c03d8041001a2afc00480550d4a043c08680bd0076505c1688d050dae033c097822d0eba418c5d2802911e613dc886862b00d500a668285050326055401482390346014a02ac07b0dae002400686a500160104087810d017a00ec1fc80cf000a1c040ef923d058a016c48b93770a1a2e943d792030ebe362c7ef8fe907261bdc378403b8076422c02c815503264dda029c62b175a0d141b7866900e2014a024c565157e1b5c35280cf025e08b40c3819900fa1af402482cf282e4dd402a805f08d208ec02e806d974a01ae3d782ad00d3361c8988df880bf017c5d08b9f08de2e9202fc6d70dc61d640b189bf0b2a272c4ed89cf0bf620fa02ac03b09e61752024c7012622077c91e930f00b64cec11e94f90a1a052c10080b124061ebc7f48e551f7e3fbc20d8216807f15a403d400f93ae27344e7860b001d00ce5d280318062273200dc001262635b2006c00b001a1b5c82e400d80f60034354800b007e002c0198041091e01240bc8899003612245f3846d001a104c1b490e924ea04ec270817e809301ec0068545001600cc020848f003622641a8841306d243a41a2871d06de0e1402493552895012654c8bea8067002c03d800d0d5200cc01fd10f20b900ce019807b001a1514354804108da12649d885b50b3e000401f92670156456ca9494ed058a4f6c199810524ae061c3028ba5175a1db402485230fca400438f8ba080930f9455386c300da085c0448952807f12641a893b0806701ec0248040801b010403d800b00920034055905d004303042478730801b003436e401b829e3022006c0330d4a0024005807b0082012401086bf007e0154a0b82a3063e0c9416a80af001a467c9f782050aca408c3158917030a01c400d400d8012002c03d8033001a1a9401086bf007e015415182d5282e0c9402083f90092033c00285650156245c08793770a0a080c90183bb0e1a18ac3d78d8b1f7e3f7c7f4805f07261bc202ac041001601ec010804901561cc4004807b0016010402480330d4a008400686bf007e02ac05e921100d21594811805526260db4682834511e60dbc49e8a9117462e7c5d085e1174901a60878841174a26d415686e280c34c44849830a80a7239c42587ad136e0e7c4df403fa622077c029825728910086006807b0a923fda006c6a500f600342b486be801b1a9400682a322b50036005807b008201240558061001a04143a48022801b010400680bd0d4a01ec03580c2801b484402080fb0016018409d846d00f6012401980ab0eda1a940108063001a24f40348079007e014c0ef8569157101a61828130801b0d1c0064021866a01ec004800b0e02496c2348569263900364ed88e70042003488b4061873603e40ef81ea8067002c03d804100661af4599403386a201240558731006602f408781a9010a01dc1d94049881e1b7424a81368083002c390401b939a273c88589d2801700240da807a801306ec00486db0012002c03f80c1091a032c00d8041034246ac1068075039a104c725804901325232020c00900fe002c04a81c080370024005807f012601ea005c08720b2002436d8041001605743cf400b80f6021c020800900fe006c005944d01664c9c41a883310164004034841500c209445cf806f155a1c1c70484db177608fc5de406f8a8e09cc1c6826880d3513499388350d0a05441a68812808301ec039801b008201bc03487ce80df0104043800900fe01ec00d800b289a02cc99388350f7e2e7c36281a10f9e494c20f8421068e02448f3820b021e0e1429883aa8083021c004807f00f6006c005944d01664c9c0398b9f008213c4034806f154220d440580b3159a0c7c8b48bad150e2a7c07589f880df021c03d807300fe006c004800b173e513402084f100d22eb403780a70dcd01be0598a2317fe528c040831f22d22d82020c0b3264e20cc80088351016094402080691c121244383879b12dd010605993271066400441a880b0f7e09447048707104201040bb896f054649e41f0834709220e141d5400b813e002a00dc07b00fe021c0598009003601bc994944d264e20d43df809b022a0574144409ba6520502037c493081e04da00dc07b00fe021c059800900e60be45cf944d01522eb43629327106a1f542fe87cf0a8e006c03783a7143a0dbc2038219096a026c27780ee8153513499388352032381c49e40a787c225a204fc09f06aa5222052c6d920b9026e48e84ef123502562a4809481334ff40c98154812b4c34060848d015604fc28a8333041615aa049d30d091a024ca4191ab034202aa049c20b1665022e95d833b067a130a034c547070e01a4134817b284a0892043c19b001101fe00486d9279101be2a380f6801301bc004905c80df2e9404a807b00de01fc049808b0166002401693c9142a2ea49868691195e1d44a63814c80ff0254004807b00de1a3c31b80b30d0a00b47f98087142a2e845d4893d264e13a495984d9106a10043f486170c320f4c04c406f80de))) (q (ReplayFast.packedGroup 6 0x17f452f400b80022bf416f8bae80131664548800115fa0b6c4da85c30b7a2e9c5d480090fe24b9a004c60b0d3640043fd948b056e0dc2002c00115fa000400383b7175e002436c8ba50146000400383b7175e2eb44da800904aa2e9c01c8ba90d421a6c2d385f90d0e00340a3800b21ca1afc5d58495202e0012006c54d0d4241ec15081ab0d4e009c8fb8d4f02422642005c6870bf2001c4da8001076e2ebc01c8ba90d36169c0a390e51756001426a84d909ae2e7c49e8b9d0d7a0d3c0b040058002051c5a98007136a095428883b7175e1a8434d800b1742001405c86050c4e18a4241837b150202741f292b11739002e247841306d22a2c22d84e129220604876850b09060e3407084b7210e19d2004cbad001206e450a400980162e940008007076e2ebc4da8255045a17f4006846d092a123c5cf8ba109aa101434f800917521a842da93b1068e167c88b81ab06b900260038009136900360008007076e2ebc4da869b001a2ea4004c60b0b420022006c6a1221d002600389b504da17f4116800104aa002440e881b0ea64004368831f028e41ec25e82328017000400383b7033500262fe8b30800b52d4927804e80071254a6286790d7d0006000807b0006152488e400380060014000829f001254bc19b92c6800b00240008005000e1b5c0059085002a0244050801a8013000c000829f00f64b1c93385990002000c354807b002a0024050829f258e003484285450322245c8fb8705001e0b442cb831f0c0a2ebca269090801f166414f80a1210a06e42bf925b209a09ec007868f289a025c3e78e08801f4a4c4b28c39185631145bd86890b0d00362da926680130004001807b0012001c00940098d520a7c8ad93b08007000414f8007001a421400b86a5000600b4004400380220004003800d210a0a7c00b86a50fba11cc8428009000e0a7c840801701661a9434680910fba1ad441a87bf001e088c00180df1282136c4dc4003853e42143ee9081000e005c33b868d0d4a0024059800f01221d0c001816d026a0c7c08f86b5106a1efc10a8bcb2a062f3a001c0070e8606e40018057160a415c13392d680230004003800d210a0a7c00b86a5001200b40008007001a421414f80170d4a1f742398001000e0034842829f002e1a9400481b90fba00f4146849f0b9a007a007c0070b9a2cca006c001001a06e400880150122003c01480b30d1e4ca4a2680190d6a20d43df87cc80334ca442387610ce1003e000800d037200440218015001e001c05083530032088c01086db0b9a1482010c0a10166001c012829f048212840d3928d004201840b6831f24824b8c0b388f0804314140d3820709be09ec095808d0266180c8c28a1e8033001c0dc80190db61734146803d23ce008200cc2af0142008a008c00d0002003c0038b330b9a1b6c0068001002a06e40078019005222f41a8868f0166024414f8007209e1ad441a88330f7e40040088061085e01441488145042a04649e8401184f6179438e8145002208545e685f7143100a60078bae8033001c05081b1003204f42504023945209042508bc10c06069c46782651a660132010c825005d007e4128f8280270d845d7400f800200340dc800d0002005400386a5001e0a7c00b86d9008a030c07a93752a02141435f85690056010c90186d9127a2e7c5d2945b0265003e352829f000e1bec00b400d801a003c00a80910026006e36d8005032a2ff40598bd714f22f2200ad0810001004e000800d0012001c00289f321020244050808312922f5c5e484dd14f1003e000829f10560022006c6d700020024352800700964202004c007000a0024005c22917f9002600386a5008d000600580a500f600341d080010d56002c00486bf091e1c82004c00100f6003400585b50082123c060802111ca0a8c28a833b001244840a491ab00360192004c0c111ca12bc00a904503320192000c00b20ba01ec00085450d520104004800d00161b5c9d885b5221e0d1c2cf81db16664d248ad926705460b14160833324ae004c00782930476193a007c00f1749004e0b88b410a59003e36b8495092e2eb4151846d019e003c11c80ff0222480c42e8b9e801f2d3400983f9025e068c090806305de00a433492031efa19148a4400180f600340008a690742000403d800b0dae499c018800f04b20a4c989854929d9003e018801f001601ec00080410dae1a9435f8495068e499c236856729da4c4c83a802302e22ae4009800e8063007c004800b00f6000402086d716661a9435f8495068e11b400682cf01f603e407a81590476418c55c800f937e003c5d6401f801601ec00080410dae2ccc35286bf092a0d1c23680cf001a04bc98881df212648f4987915b20c6015c02d946d058a14340b8812d174a0fe45d6801f005200c439981c68063168400740299d663d64770808f1f3d007e36181ad0cd2282410b400180f60034005801f00020104067800900f60034097800b045a1b5c35e802904b211a414994e127de067c01a9313030a039c13f87af174a480c0348fe90a363cba014c00b0002002403d800d0d7a15a42b28029233e01f4011823d2ae20552014c00b0d4a0104004807b001a424c12d8abf0dae00a408682c3122e4ddc01880e7234a496a018d2030a0a18ac3d7807100663fba014c25b21261a940c380290472) (q (ReplayFast.packedGroup 3 0xeda001c001175a0014548800b00122bf416e82db11761b645d2800d174e08d45d0800f28e219a41a683190556000c00e8b9f17524abc3028609032d003e2fc800b00022bf416e88bb0db22e9416d89b50d361a2c274800f173e13542378405141643b472c828b0da618343078910801f1b645d28003018a24f45d484d9006d0036548800b0012000457e82dd11761b645d282db136a1a6c3458067174213a40068ba90c16298442b800f036a28541a694e9141624f426a8003173d003e2fe81b514290036548800b00022bf416d89b505ba22ec0338ba100121b645d2869b0d160314a8c81b5173e11b450a834d09aa) (ReplayFast.packedGroup 0 0xc0008baf27e600145d740038dae000a002c0070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41251 : (runProg 6 (evenMask 217) (s41251,get4 s41251 0) p41251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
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
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h63 h64 h82 h94 h96 h97 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u33 := (R u97 Z1659 97)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u3 := (R (R (R (R Z4421 u32 32) u36 36) u96 96) u100 100)
  have u5 := (R (R (R (R Z4423 u32 32) u36 36) u96 96) u100 100)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41251 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1002,Z5205,Z1002,Z1002⟩,⟨(R Z2082 u100 100),(R (R Z5644 u32 32) u96 96),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u62 Z2790 62),Z7046,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4768,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1215,Z5318,Z1215,Z1215⟩,⟨Z2261,Z5728,Z2261,Z2261⟩,⟨(R u121 Z2963 121),Z7241,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z587,Z4892,Z587,Z587⟩,⟨(R Z1470 u61 61),(R (R Z5433 u32 32) u96 96),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2438,Z5828,Z2438,Z2438⟩,⟨Z3376,Z7456,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z749 71),Z5018,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1900,Z5544,Z1900,Z1900⟩,⟨Z2649,Z6869,Z2649,Z2649⟩,⟨Z3594,Z7727,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z3829,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨Z1058,(R (R Z5241 u32 32) u96 96),Z1058,Z1058⟩,⟨Z2159,(R (R Z5665 u36 36) u100 100),Z2159,Z2159⟩,⟨Z2855,Z7107,Z2855,Z2855⟩⟩,⟨⟨Z482,(R (R Z4800 u32 32) u96 96),Z482,Z482⟩,⟨(R u121 Z1268 121),(R (R Z5348 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2293 u100 100),Z5748,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u121 Z3046 121),Z7272,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z629,Z4934,Z629,Z629⟩,⟨(R u63 Z1566 63),(R (R Z5450 u36 36) u100 100),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2478 u64 64),Z5858,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3430,Z7479,Z3430,Z3430⟩⟩,⟨⟨Z797,Z5049,Z797,Z797⟩,⟨Z1949,(R (R (R (R Z5589 u32 32) u36 36) u96 96) u100 100),Z1949,Z1949⟩,⟨Z2673,Z6895,Z2673,Z2673⟩,⟨Z3649,Z7790,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3866,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u7 Z1132 7),Z5261,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2207,(R (R Z5683 u36 36) u100 100),Z2207,Z2207⟩,⟨Z2888,Z7153,Z2888,Z2888⟩⟩,⟨⟨Z529,(R (R Z4829 u32 32) u96 96),Z529,Z529⟩,⟨Z1378,Z5374,Z1378,Z1378⟩,⟨Z2339,Z5771,Z2339,Z2339⟩,⟨(R u62 Z3189 62),Z7294,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z669,(R (R Z4981 u32 32) u96 96),Z669,Z669⟩,⟨(R u97 (R u65 Z1703 65) 97),Z5486,(R u97 (R u65 Z1703 65) 97),(R u97 (R u65 Z1703 65) 97)⟩,⟨(R u57 Z2516 57),Z6713,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3500,Z7630,Z3500,Z3500⟩⟩,⟨⟨(R u82 (R (R Z915 u66 66) u81 81) 82),(R (R Z5121 u32 32) u96 96),(R u82 (R (R Z915 u66 66) u81 81) 82),(R u82 (R (R Z915 u66 66) u81 81) 82)⟩,⟨(R u7 Z1992 7),(R (R Z5606 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2705,Z6923,Z2705,Z2705⟩,⟨Z3710,Z7817,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4734,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),Z5288,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2236,(R (R Z5703 u36 36) u100 100),Z2236,Z2236⟩,⟨Z2923,Z7193,Z2923,Z2923⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4846 u36 36) u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1402 28),Z5399,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2401,Z5796,Z2401,Z2401⟩,⟨Z3322,Z7390,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4998 u36 36) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1790 u3 3) u36 36),(R (R Z5516 u32 32) u96 96),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R Z2585 u18 18),Z6762,(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3550,Z7684,Z3550,Z3550⟩⟩,⟨⟨(R (R Z967 u67 67) u81 81),Z5141,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨Z2030,(R (R Z5625 u32 32) u96 96),Z2030,Z2030⟩,⟨(R Z2745 u61 61),Z6988,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3755,Z7843,Z3755,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3801,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1009 82),Z5214,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u57 Z2095 57),(R (R Z5650 u32 32) u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 Z2827 63),Z7059,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z386,(R (R Z4772 u36 36) u100 100),Z386,Z386⟩,⟨Z1227,(R (R Z5328 u36 36) u100 100),Z1227,Z1227⟩,⟨Z2272,Z5733,Z2272,Z2272⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7257,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z595 u92 92),Z4899,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1490,(R (R Z5437 u32 32) u96 96),Z1490,Z1490⟩,⟨(R Z2450 u127 127),Z5835,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3384,Z7461,Z3384,Z3384⟩⟩,⟨⟨Z765,Z5030,Z765,Z765⟩,⟨(R u97 Z1908 97),Z5549,(R u97 Z1908 97),(R u97 Z1908 97)⟩,⟨Z2658,Z6881,Z2658,Z2658⟩,⟨Z3609,Z7731,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z247,Z3835,Z247,Z247⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z5245 u32 32) u96 96),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z2166,(R (R Z5669 u36 36) u100 100),Z2166,Z2166⟩,⟨Z2864,Z7119,Z2864,Z2864⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4804,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨(R u28 Z1291 28),(R (R Z5353 u36 36) u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2299,Z5757,Z2299,Z2299⟩,⟨(R u121 Z3059 121),Z7277,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4946,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5456,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2487,Z5866,Z2487,Z2487⟩,⟨Z3447,Z7484,Z3447,Z3447⟩⟩,⟨⟨(R Z808 u96 96),(R (R Z5075 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1963,(R (R (R (R Z5593 u32 32) u36 36) u96 96) u100 100),Z1963,Z1963⟩,⟨Z2681,Z6899,Z2681,Z2681⟩,⟨Z3665,Z7794,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3875,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z5266,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2220,(R (R Z5688 u36 36) u100 100),Z2220,Z2220⟩,⟨Z2897,Z7163,Z2897,Z2897⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R (R Z4833 u32 32) u96 96),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨Z1385,Z5378,Z1385,Z1385⟩,⟨(R (R Z2346 u110 110) u125 125),Z5776,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R u62 Z3193 62),Z7303,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z679,(R (R Z4985 u32 32) u96 96),Z679,Z679⟩,⟨Z1729,Z5497,Z1729,Z1729⟩,⟨(R u121 (R u97 Z2541 97) 121),Z6725,(R u121 (R u97 Z2541 97) 121),(R u121 (R u97 Z2541 97) 121)⟩,⟨Z3506,Z7636,Z3506,Z3506⟩⟩,⟨⟨Z935,(R (R Z5125 u32 32) u96 96),Z935,Z935⟩,⟨(R u7 Z1997 7),(R (R Z5611 u32 32) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2715 u100 100),Z6935,(R Z2715 u100 100),(R Z2715 u100 100)⟩,⟨Z3716,Z7823,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z4739 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,Z5295,Z1182,Z1182⟩,⟨Z2240,Z5711,Z2240,Z2240⟩,⟨(R u57 Z2936 57),Z7198,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u28 Z563 28),Z4862,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1409 28),Z5405,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u63 Z2407 63),Z5807,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3335,Z7395,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z720 7),Z5004,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u97 Z1805 97),(R (R Z5521 u36 36) u100 100),(R u97 Z1805 97),(R u97 Z1805 97)⟩,⟨(R u82 Z2602 82),Z6790,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3566,Z7702,Z3566,Z3566⟩⟩,⟨⟨Z976,Z5149,Z976,Z976⟩,⟨(R Z2053 u36 36),(R (R Z5629 u32 32) u96 96),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7017,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3760,Z7847,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3808,Z141,Z141⟩,⟨Z1023,Z5229,Z1023,Z1023⟩,⟨(R u121 Z2121 121),(R (R Z5656 u36 36) u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u63 Z2836 63),Z7074,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z440,Z4780,Z440,Z440⟩,⟨(R Z1232 u96 96),(R (R (R (R Z5340 u32 32) u36 36) u96 96) u100 100),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2280,Z5738,Z2280,Z2280⟩,⟨(R u57 Z3020 57),Z7262,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z599,Z4915,Z599,Z599⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5441 u32 32) u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2454,Z5843,Z2454,Z2454⟩,⟨Z3390,Z7466,Z3390,Z3390⟩⟩,⟨⟨Z780,Z5037,Z780,Z780⟩,⟨Z1924,Z5570,Z1924,Z1924⟩,⟨Z2662,Z6885,Z2662,Z2662⟩,⟨Z3620,Z7778,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3854,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1079,(R (R Z5250 u36 36) u100 100),Z1079,Z1079⟩,⟨(R Z2186 u122 122),(R (R Z5674 u36 36) u100 100),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z2875 u127 127),Z7124,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z499,Z4808,Z499,Z499⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5360 u36 36) u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2310,Z5762,Z2310,Z2310⟩,⟨(R u28 Z3080 28),Z7284,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z653,(R (R Z4954 u36 36) u100 100),Z653,Z653⟩,⟨(R Z1605 u127 127),Z5462,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u128 Z2497 128),Z6085,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3458,Z7488,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5102 u32 32) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5598 u32 32) u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R Z2691 u36 36),Z6909,(R Z2691 u36 36),(R Z2691 u36 36)⟩,⟨Z3689,Z7808,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3879,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),Z5274,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2224,(R (R Z5693 u36 36) u100 100),Z2224,Z2224⟩,⟨(R u128 Z2909 128),Z7168,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨Z547,(R (R Z4838 u36 36) u100 100),Z547,Z547⟩,⟨(R Z1389 u92 92),Z5383,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u62 Z2356 62),Z5781,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7366,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4989 u32 32) u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u97 Z1744 97),Z5506,(R u97 Z1744 97),(R u97 Z1744 97)⟩,⟨Z2560,Z6733,Z2560,Z2560⟩,⟨Z3524,Z7663,Z3524,Z3524⟩⟩,⟨⟨(R Z942 u3 3),(R (R Z5130 u36 36) u100 100),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u71 Z2013 71),(R (R Z5615 u32 32) u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2719,Z6942,Z2719,Z2719⟩,⟨Z3729,Z7828,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4747,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1203 u32 32),Z5301,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2245,Z5715,Z2245,Z2245⟩,⟨(R u57 Z2946 57),Z7223,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z573,Z4868,Z573,Z573⟩,⟨(R (R u28 Z1417 28) u32 32),Z5410,(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨(R u63 Z2415 63),Z5812,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3352,Z7435,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z733 71),Z5008,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1879,(R (R Z5525 u36 36) u100 100),Z1879,Z1879⟩,⟨Z2620,Z6816,Z2620,Z2620⟩,⟨Z3574,Z7713,Z3574,Z3574⟩⟩,⟨⟨Z980,Z5158,Z980,Z980⟩,⟨Z2070,(R (R Z5634 u32 32) u96 96),Z2070,Z2070⟩,⟨(R u62 Z2774 62),Z7027,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3775,Z7851,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u3 3) u36 36),Z3825,(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,⟨(R Z1046 u5 5),(R (R Z5237 u32 32) u96 96),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2145,(R (R Z5660 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u63 Z2843 63),Z7079,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z459,Z4790,Z459,Z459⟩,⟨(R u57 Z1239 57),(R (R Z5344 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2289 u100 100),Z5743,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7266,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z615,Z4927,Z615,Z615⟩,⟨(R u62 Z1518 62),(R (R Z5446 u36 36) u100 100),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2463,Z5850,Z2463,Z2463⟩,⟨Z3424,Z7471,Z3424,Z3424⟩⟩,⟨⟨Z785,Z5043,Z785,Z785⟩,⟨Z1931,Z5582,Z1931,Z1931⟩,⟨Z2666,Z6890,Z2666,Z2666⟩,⟨Z3642,Z7786,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z289,Z3861,Z289,Z289⟩,⟨(R u82 Z1108 82),(R (R Z5255 u36 36) u100 100),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2190,(R (R Z5678 u36 36) u100 100),Z2190,Z2190⟩,⟨Z2879,Z7144,Z2879,Z2879⟩⟩,⟨⟨(R Z518 u3 3),Z4824,(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u28 Z1347 28),Z5367,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2319 u61 61),Z5766,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u128 Z3103 128),Z7288,(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨Z657,Z4973,Z657,Z657⟩,⟨(R u97 (R u65 Z1695 65) 97),Z5473,(R u97 (R u65 Z1695 65) 97),(R u97 (R u65 Z1695 65) 97)⟩,⟨(R Z2502 u110 110),Z6457,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3472,Z7602,Z3472,Z3472⟩⟩,⟨⟨(R u82 Z908 82),(R (R Z5117 u32 32) u96 96),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R u7 Z1984 7),(R (R Z5602 u32 32) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2697,Z6913,Z2697,Z2697⟩,⟨Z3694,Z7812,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3883,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),Z5281,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2232,(R (R Z5698 u36 36) u100 100),Z2232,Z2232⟩,⟨(R u128 Z2913 128),Z7179,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4842 u36 36) u100 100),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1393,Z5393,Z1393,Z1393⟩,⟨(R u62 Z2364 62),Z5790,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7379,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4994 u36 36) u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1765,(R (R Z5512 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2572,Z6755,Z2572,Z2572⟩,⟨Z3545,Z7680,Z3545,Z3545⟩⟩,⟨⟨Z952,(R (R Z5134 u36 36) u100 100),Z952,Z952⟩,⟨(R u71 Z2021 71),(R (R Z5620 u32 32) u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2740 u61 61),Z6971,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3738,Z7837,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z4756 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1207 u32 32),Z5307,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2252,Z5723,Z2252,Z2252⟩,⟨(R u121 Z2956 121),Z7234,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z579,Z4883,Z579,Z579⟩,⟨Z1449,(R (R Z5418 u32 32) u96 96),Z1449,Z1449⟩,⟨Z2429,Z5820,Z2429,Z2429⟩,⟨Z3359,Z7440,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z742 71),Z5014,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1895 u5 5),(R (R Z5529 u36 36) u100 100),(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z2635,Z6853,Z2635,Z2635⟩,⟨Z3586,Z7719,Z3586,Z3586⟩⟩,⟨⟨(R u28 Z990 28),(R (R Z5195 u32 32) u96 96),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z2077 u100 100),(R (R Z5639 u32 32) u96 96),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u62 Z2783 62),Z7033,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3793,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1003,(R (R Z5209 u32 32) u96 96),Z1003,Z1003⟩,⟨Z2083,(R (R Z5645 u32 32) u96 96),Z2083,Z2083⟩,⟨(R u62 Z2792 62),Z7048,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4769,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1220,Z5320,Z1220,Z1220⟩,⟨(R Z2267 u36 36),Z5729,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7243,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z590,Z4894,Z590,Z590⟩,⟨(R Z1472 u61 61),(R (R Z5434 u32 32) u96 96),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2440,Z5829,Z2440,Z2440⟩,⟨Z3378,Z7457,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z751 71),Z5019,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u97 Z1902 97),Z5545,(R u97 Z1902 97),(R u97 Z1902 97)⟩,⟨Z2652,Z6878,Z2652,Z2652⟩,⟨Z3595,Z7728,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z3830,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z1064,(R (R Z5242 u32 32) u96 96),Z1064,Z1064⟩,⟨Z2160,(R (R Z5666 u36 36) u100 100),Z2160,Z2160⟩,⟨Z2857,Z7111,Z2857,Z2857⟩⟩,⟨⟨Z485,(R (R Z4801 u36 36) u100 100),Z485,Z485⟩,⟨(R u121 Z1274 121),(R (R Z5349 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2294 u100 100),Z5750,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R u121 Z3047 121),Z7273,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z635,(R (R Z4939 u32 32) u96 96),Z635,Z635⟩,⟨(R Z1574 u32 32),(R (R Z5451 u36 36) u100 100),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2480 u64 64),Z5860,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3443,Z7480,Z3443,Z3443⟩⟩,⟨⟨Z799,Z5052,Z799,Z799⟩,⟨Z1950,(R (R (R (R Z5590 u32 32) u36 36) u96 96) u100 100),Z1950,Z1950⟩,⟨Z2675,Z6896,Z2675,Z2675⟩,⟨Z3651,Z7791,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3868,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u7 Z1135 7),Z5262,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2210,(R (R Z5684 u36 36) u100 100),Z2210,Z2210⟩,⟨Z2890,Z7154,Z2890,Z2890⟩⟩,⟨⟨Z538,(R (R Z4830 u32 32) u96 96),Z538,Z538⟩,⟨Z1379,Z5375,Z1379,Z1379⟩,⟨(R (R Z2342 u110 110) u125 125),Z5772,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R u62 Z3190 62),Z7298,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z675,(R (R Z4982 u32 32) u96 96),Z675,Z675⟩,⟨(R u97 (R u65 Z1704 65) 97),Z5488,(R u97 (R u65 Z1704 65) 97),(R u97 (R u65 Z1704 65) 97)⟩,⟨(R u57 Z2518 57),Z6715,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3501,Z7631,Z3501,Z3501⟩⟩,⟨⟨Z917,(R (R Z5122 u32 32) u96 96),Z917,Z917⟩,⟨(R u7 Z1993 7),(R (R Z5608 u32 32) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2707,Z6928,Z2707,Z2707⟩,⟨Z3712,Z7818,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4736,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),Z5289,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2237,(R (R Z5705 u36 36) u100 100),Z2237,Z2237⟩,⟨(R u128 Z2924 128),Z7194,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4847 u36 36) u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1403 28),Z5400,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2402,Z5799,Z2402,Z2402⟩,⟨Z3326,Z7392,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4999 u36 36) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1791 u3 3) u33 33),(R (R Z5517 u32 32) u96 96),(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R Z2586 u18 18),Z6764,(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3551,Z7698,Z3551,Z3551⟩⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z5143,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨Z2038,(R (R Z5626 u32 32) u96 96),Z2038,Z2038⟩,⟨Z2758,Z6991,Z2758,Z2758⟩,⟨Z3756,Z7844,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3803,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1012 82),Z5218,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u121 Z2112 121),(R (R Z5653 u36 36) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 Z2830 63),Z7067,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4774,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u96 96),Z5330,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2274,Z5734,Z2274,Z2274⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7258,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z596 u92 92),Z4901,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5438 u32 32) u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2451 u127 127),Z5839,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3385,Z7463,Z3385,Z3385⟩⟩,⟨⟨Z771,Z5033,Z771,Z771⟩,⟨(R u97 Z1909 97),Z5557,(R u97 Z1909 97),(R u97 Z1909 97)⟩,⟨Z2659,Z6882,Z2659,Z2659⟩,⟨Z3610,Z7732,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z267,Z3837,Z267,Z267⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z5247 u36 36) u100 100),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨Z2177,(R (R Z5670 u36 36) u100 100),Z2177,Z2177⟩,⟨(R Z2872 u127 127),Z7120,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4805,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R u28 Z1300 28),(R (R Z5354 u36 36) u100 100),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2300,Z5758,Z2300,Z2300⟩,⟨(R u121 Z3060 121),Z7278,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z650 u69 69) u73 73),Z4948,(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5457,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u128 Z2488 128),Z5869,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3451,Z7485,Z3451,Z3451⟩⟩,⟨⟨(R Z809 u96 96),Z5078,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R (R (R Z5594 u32 32) u36 36) u96 96) u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2684,Z6900,Z2684,Z2684⟩,⟨Z3668,Z7795,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3876,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),Z5271,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2221,(R (R Z5689 u36 36) u100 100),Z2221,Z2221⟩,⟨(R Z2899 u64 64),Z7164,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R Z544 u67 67),(R (R Z4834 u32 32) u96 96),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1386,Z5379,Z1386,Z1386⟩,⟨(R Z2347 u125 125),Z5777,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7332,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z680,(R (R Z4986 u32 32) u96 96),Z680,Z680⟩,⟨(R (R Z1734 u33 33) u36 36),Z5499,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,⟨(R u121 Z2544 121),Z6726,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3519,Z7638,Z3519,Z3519⟩⟩,⟨⟨(R Z938 u3 3),(R (R Z5127 u36 36) u100 100),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u71 Z2007 71),(R (R Z5612 u32 32) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2716 u100 100),Z6937,(R Z2716 u100 100),(R Z2716 u100 100)⟩,⟨Z3718,Z7824,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4741,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1189,Z5296,Z1189,Z1189⟩,⟨Z2241,Z5712,Z2241,Z2241⟩,⟨(R u57 Z2939 57),Z7199,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z564,Z4863,Z564,Z564⟩,⟨(R u28 Z1410 28),Z5406,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u63 Z2409 63),Z5808,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3337,Z7396,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z722 7),Z5005,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1808,(R (R Z5522 u36 36) u100 100),Z1808,Z1808⟩,⟨(R (R Z2607 u118 118) u122 122),Z6791,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3568,Z7705,Z3568,Z3568⟩⟩,⟨⟨Z977,Z5150,Z977,Z977⟩,⟨(R Z2055 u36 36),(R (R Z5630 u32 32) u96 96),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7018,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3761,Z7848,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),Z3818,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1027,Z5232,Z1027,Z1027⟩,⟨(R u121 (R u97 Z2123 97) 121),(R (R Z5657 u36 36) u100 100),(R u121 (R u97 Z2123 97) 121),(R u121 (R u97 Z2123 97) 121)⟩,⟨(R u63 Z2839 63),Z7075,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z452,Z4782,Z452,Z452⟩,⟨(R Z1233 u96 96),(R (R Z5341 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2281,Z5739,Z2281,Z2281⟩,⟨(R u57 Z3021 57),Z7263,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z602,Z4918,Z602,Z602⟩,⟨(R u62 Z1507 62),(R (R Z5443 u36 36) u100 100),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2455,Z5844,Z2455,Z2455⟩,⟨Z3415,Z7467,Z3415,Z3415⟩⟩,⟨⟨(R Z782 u32 32),Z5038,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1925,Z5574,Z1925,Z1925⟩,⟨Z2663,Z6886,Z2663,Z2663⟩,⟨Z3632,Z7779,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3858,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R Z1098 u18 18),(R (R Z5251 u36 36) u100 100),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5675 u36 36) u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R Z2876 u127 127),Z7127,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z503,Z4810,Z503,Z503⟩,⟨Z1341,(R (R Z5361 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2313,Z5763,Z2313,Z2313⟩,⟨(R u28 Z3091 28),Z7285,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z654,Z4963,Z654,Z654⟩,⟨(R u97 (R u65 Z1689 65) 97),Z5465,(R u97 (R u65 Z1689 65) 97),(R u97 (R u65 Z1689 65) 97)⟩,⟨Z2498,Z6333,Z2498,Z2498⟩,⟨Z3469,Z7584,Z3469,Z3469⟩⟩,⟨⟨(R u82 Z901 82),Z5105,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5599 u32 32) u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2693,Z6910,Z2693,Z2693⟩,⟨Z3690,Z7809,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3880,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),Z5275,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2226,(R (R Z5694 u36 36) u100 100),Z2226,Z2226⟩,⟨Z2910,Z7169,Z2910,Z2910⟩⟩,⟨⟨Z548,(R (R Z4839 u36 36) u100 100),Z548,Z548⟩,⟨(R Z1390 u92 92),Z5388,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u62 Z2358 62),Z5783,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7367,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4991 u36 36) u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u97 Z1746 97),(R (R (R (R Z5509 u32 32) u36 36) u96 96) u100 100),(R u97 Z1746 97),(R u97 Z1746 97)⟩,⟨Z2561,Z6743,Z2561,Z2561⟩,⟨Z3528,Z7668,Z3528,Z3528⟩⟩,⟨⟨(R Z943 u3 3),(R (R Z5131 u36 36) u100 100),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u71 Z2016 71),(R (R Z5617 u32 32) u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2720,Z6943,Z2720,Z2720⟩,⟨Z3733,Z7829,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4748,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1204 u32 32),Z5303,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2246,Z5717,Z2246,Z2246⟩,⟨(R u57 Z2947 57),Z7224,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z574,Z4869,Z574,Z574⟩,⟨(R u28 Z1418 28),Z5412,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u63 Z2418 63),Z5814,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3353,Z7436,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z736 71),Z5009,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1885,(R (R Z5526 u36 36) u100 100),Z1885,Z1885⟩,⟨Z2623,Z6835,Z2623,Z2623⟩,⟨Z3581,Z7714,Z3581,Z3581⟩⟩,⟨⟨(R u28 Z987 28),Z5178,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2071,(R (R Z5635 u32 32) u96 96),Z2071,Z2071⟩,⟨(R u62 Z2777 62),Z7030,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R (R Z166 u3 3) u36 36),Z3826,(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨(R Z1049 u5 5),(R (R Z5238 u32 32) u96 96),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z2151,(R (R Z5661 u36 36) u100 100),Z2151,Z2151⟩,⟨Z2848,Z7080,Z2848,Z2848⟩⟩,⟨⟨Z461,Z4791,Z461,Z461⟩,⟨(R u57 Z1242 57),(R (R Z5345 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2290 u100 100),Z5744,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7267,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z620 u5 5),Z4928,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u62 Z1519 62),(R (R Z5447 u36 36) u100 100),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2472,Z5854,Z2472,Z2472⟩,⟨Z3425,Z7472,Z3425,Z3425⟩⟩,⟨⟨Z788,Z5044,Z788,Z788⟩,⟨Z1937,Z5584,Z1937,Z1937⟩,⟨Z2667,Z6892,Z2667,Z2667⟩,⟨Z3644,Z7787,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z293,Z3862,Z293,Z293⟩,⟨(R u82 Z1114 82),(R (R Z5256 u36 36) u100 100),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2194,(R (R Z5680 u36 36) u100 100),Z2194,Z2194⟩,⟨Z2881,Z7145,Z2881,Z2881⟩⟩,⟨⟨(R Z519 u3 3),(R (R (R (R Z4826 u32 32) u36 36) u96 96) u100 100),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u28 Z1349 28),Z5369,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2320 u61 61),Z5768,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3105,Z7289,Z3105,Z3105⟩⟩,⟨⟨Z658,Z4976,Z658,Z658⟩,⟨(R u97 (R u65 Z1698 65) 97),Z5476,(R u97 (R u65 Z1698 65) 97),(R u97 (R u65 Z1698 65) 97)⟩,⟨Z2507,Z6581,Z2507,Z2507⟩,⟨Z3473,Z7603,Z3473,Z3473⟩⟩,⟨⟨(R u82 (R (R Z911 u66 66) u81 81) 82),(R (R Z5118 u32 32) u96 96),(R u82 (R (R Z911 u66 66) u81 81) 82),(R u82 (R (R Z911 u66 66) u81 81) 82)⟩,⟨(R u7 Z1986 7),(R (R Z5603 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2699,Z6914,Z2699,Z2699⟩,⟨Z3696,Z7813,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3884,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z5285,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2233,(R (R Z5699 u36 36) u100 100),Z2233,Z2233⟩,⟨Z2914,Z7183,Z2914,Z2914⟩⟩,⟨⟨Z553,(R (R Z4843 u36 36) u100 100),Z553,Z553⟩,⟨(R u28 Z1396 28),Z5394,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 Z2365 62),Z5791,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7382,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z705,(R (R Z4995 u36 36) u100 100),Z705,Z705⟩,⟨(R (R (R Z1787 u3 3) u33 33) u36 36),(R (R Z5513 u32 32) u96 96),(R (R (R Z1787 u3 3) u33 33) u36 36),(R (R (R Z1787 u3 3) u33 33) u36 36)⟩,⟨Z2581,Z6759,Z2581,Z2581⟩,⟨Z3546,Z7681,Z3546,Z3546⟩⟩,⟨⟨Z961,(R (R Z5135 u36 36) u100 100),Z961,Z961⟩,⟨(R u71 Z2022 71),(R (R Z5621 u32 32) u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2741 u61 61),Z6981,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3739,Z7838,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4759,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1208 u32 32),Z5308,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2254,Z5725,Z2254,Z2254⟩,⟨(R u121 Z2957 121),Z7237,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z581,Z4884,Z581,Z581⟩,⟨Z1458,(R (R Z5419 u36 36) u100 100),Z1458,Z1458⟩,⟨Z2431,Z5821,Z2431,Z2431⟩,⟨Z3372,Z7443,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z745 71),Z5015,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z5530 u36 36) u100 100),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2643,Z6855,Z2643,Z2643⟩,⟨Z3589,Z7723,Z3589,Z3589⟩⟩,⟨⟨(R u82 Z997 82),Z5197,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R Z2078 u100 100),(R (R Z5640 u32 32) u96 96),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 Z2786 62),Z7034,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3799,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1006,Z5211,Z1006,Z1006⟩,⟨(R u57 Z2086 57),(R (R Z5647 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2825,Z7052,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z369 71),Z4770,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1221,Z5325,Z1221,Z1221⟩,⟨Z2269,Z5730,Z2269,Z2269⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7244,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z593 u92 92),Z4896,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1484,(R (R Z5435 u32 32) u96 96),Z1484,Z1484⟩,⟨(R Z2448 u127 127),Z5832,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3380,Z7458,Z3380,Z3380⟩⟩,⟨⟨Z754,Z5027,Z754,Z754⟩,⟨(R u97 Z1903 97),Z5547,(R u97 Z1903 97),(R u97 Z1903 97)⟩,⟨Z2655,Z6879,Z2655,Z2655⟩,⟨Z3596,Z7729,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z3831,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z5243 u32 32) u96 96),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z2161,(R (R Z5667 u36 36) u100 100),Z2161,Z2161⟩,⟨Z2858,Z7114,Z2858,Z2858⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4802,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z5350 u32 32) u96 96),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z2295,Z5753,Z2295,Z2295⟩,⟨(R u121 Z3048 121),Z7274,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z641,Z4942,Z641,Z641⟩,⟨Z1590,(R (R Z5452 u36 36) u100 100),Z1590,Z1590⟩,⟨Z2485,Z5863,Z2485,Z2485⟩,⟨Z3445,Z7482,Z3445,Z3445⟩⟩,⟨⟨Z802,Z5054,Z802,Z802⟩,⟨Z1951,(R (R (R (R Z5591 u32 32) u36 36) u96 96) u100 100),Z1951,Z1951⟩,⟨Z2677,Z6897,Z2677,Z2677⟩,⟨Z3661,Z7792,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3873,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),Z5264,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2212,(R (R Z5685 u36 36) u100 100),Z2212,Z2212⟩,⟨Z2891,Z7157,Z2891,Z2891⟩⟩,⟨⟨(R (R Z540 u67 67) u73 73),(R (R Z4831 u32 32) u96 96),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨Z1381,Z5376,Z1381,Z1381⟩,⟨(R (R Z2344 u110 110) u125 125),Z5774,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R u62 Z3191 62),Z7300,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z677,(R (R Z4983 u32 32) u96 96),Z677,Z677⟩,⟨(R u97 Z1706 97),Z5492,(R u97 Z1706 97),(R u97 Z1706 97)⟩,⟨(R u121 Z2535 121),Z6716,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3503,Z7634,Z3503,Z3503⟩⟩,⟨⟨Z921,(R (R Z5123 u32 32) u96 96),Z921,Z921⟩,⟨(R u7 Z1995 7),(R (R Z5609 u32 32) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2710,Z6931,Z2710,Z2710⟩,⟨Z3713,Z7820,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4737,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),Z5292,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2238,Z5709,Z2238,Z2238⟩,⟨(R Z2927 u118 118),Z7195,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u28 Z560 28),Z4857,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1404 28),Z5401,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u63 Z2404 63),Z5800,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3328,Z7393,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5000 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u97 Z1802 97),(R (R Z5518 u32 32) u96 96),(R u97 Z1802 97),(R u97 Z1802 97)⟩,⟨(R u82 Z2590 82),Z6784,(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3563,Z7700,Z3563,Z3563⟩⟩,⟨⟨Z970,Z5144,Z970,Z970⟩,⟨Z2044,(R (R Z5627 u32 32) u96 96),Z2044,Z2044⟩,⟨Z2761,Z7006,Z2761,Z2761⟩,⟨Z3758,Z7845,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3805,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1015,Z5220,Z1015,Z1015⟩,⟨(R u121 Z2115 121),(R (R Z5654 u36 36) u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 Z2833 63),Z7069,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4776,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1230 u96 96),Z5334,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2275,Z5735,Z2275,Z2275⟩,⟨Z3018,Z7260,Z3018,Z3018⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z4908 u32 32) u96 96),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5439 u32 32) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2452 u127 127),Z5840,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3386,Z7464,Z3386,Z3386⟩⟩,⟨⟨Z776,Z5034,Z776,Z776⟩,⟨(R u97 Z1914 97),Z5566,(R u97 Z1914 97),(R u97 Z1914 97)⟩,⟨Z2660,Z6883,Z2660,Z2660⟩,⟨Z3611,Z7769,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3839,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1076,(R (R Z5248 u36 36) u100 100),Z1076,Z1076⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5672 u36 36) u100 100),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R Z2873 u127 127),Z7121,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R Z492 u66 66),Z4806,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R Z1313 u18 18),(R (R Z5356 u36 36) u100 100),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2304,Z5759,Z2304,Z2304⟩,⟨(R Z3069 u127 127),Z7282,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4949,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5458,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2489,Z6029,Z2489,Z2489⟩,⟨Z3454,Z7486,Z3454,Z3454⟩⟩,⟨⟨(R Z810 u96 96),Z5080,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1973 u118 118),(R (R (R (R Z5595 u32 32) u36 36) u96 96) u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2687 u36 36),Z6902,(R Z2687 u36 36),(R Z2687 u36 36)⟩,⟨Z3675,Z7796,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3877,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z5272,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2222,(R (R Z5690 u36 36) u100 100),Z2222,Z2222⟩,⟨(R Z2900 u64 64),Z7166,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R (R Z545 u67 67) u73 73),(R (R Z4835 u32 32) u96 96),(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨Z1387,Z5380,Z1387,Z1387⟩,⟨(R u62 Z2351 62),Z5779,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u63 Z3231 63),Z7346,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z683,(R (R Z4987 u32 32) u96 96),Z683,Z683⟩,⟨(R (R Z1735 u33 33) u36 36),Z5503,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,⟨(R u121 (R u97 Z2547 97) 121),Z6731,(R u121 (R u97 Z2547 97) 121),(R u121 (R u97 Z2547 97) 121)⟩,⟨Z3521,Z7639,Z3521,Z3521⟩⟩,⟨⟨(R Z940 u3 3),(R (R Z5128 u36 36) u100 100),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u71 Z2010 71),(R (R Z5613 u32 32) u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2717 u100 100),Z6939,(R Z2717 u100 100),(R Z2717 u100 100)⟩,⟨Z3719,Z7826,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4744,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1195,Z5299,Z1195,Z1195⟩,⟨Z2242,Z5713,Z2242,Z2242⟩,⟨(R u57 Z2940 57),Z7200,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u28 Z565 28),Z4865,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1414 28),Z5408,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u63 Z2411 63),Z5809,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3341,Z7423,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z723 7),Z5006,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1816 u67 67) u100 100),(R (R Z5523 u36 36) u100 100),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2613,Z6807,Z2613,Z2613⟩,⟨Z3569,Z7708,Z3569,Z3569⟩⟩,⟨⟨(R u28 Z978 28),Z5151,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2058,(R (R Z5632 u32 32) u96 96),Z2058,Z2058⟩,⟨(R (R Z2770 u118 118) u125 125),Z7021,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3762,Z7849,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3823,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨Z1032,(R (R (R (R Z5235 u32 32) u36 36) u96 96) u100 100),Z1032,Z1032⟩,⟨(R u121 (R u97 Z2126 97) 121),(R (R Z5658 u36 36) u100 100),(R u121 (R u97 Z2126 97) 121),(R u121 (R u97 Z2126 97) 121)⟩,⟨(R u63 Z2840 63),Z7077,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z453,(R (R Z4786 u32 32) u96 96),Z453,Z453⟩,⟨(R Z1234 u96 96),(R (R Z5342 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2284,Z5740,Z2284,Z2284⟩,⟨(R u57 Z3022 57),Z7264,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z605,Z4921,Z605,Z605⟩,⟨(R u62 Z1509 62),(R (R Z5444 u36 36) u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2459,Z5845,Z2459,Z2459⟩,⟨Z3417,Z7469,Z3417,Z3417⟩⟩,⟨⟨(R Z783 u32 32),Z5040,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1926,Z5575,Z1926,Z1926⟩,⟨Z2664,Z6888,Z2664,Z2664⟩,⟨Z3633,Z7780,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z287,Z3859,Z287,Z287⟩,⟨(R Z1101 u18 18),(R (R Z5252 u36 36) u100 100),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z5676 u36 36) u100 100),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R Z2877 u127 127),Z7141,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z514 u3 3),(R (R Z4813 u32 32) u96 96),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u28 Z1344 28),Z5363,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R Z2316 u61 61),Z5764,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R Z3092 u64 64),Z7286,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z655,(R (R Z4966 u32 32) u96 96),Z655,Z655⟩,⟨(R u97 (R u65 Z1692 65) 97),Z5466,(R u97 (R u65 Z1692 65) 97),(R u97 (R u65 Z1692 65) 97)⟩,⟨(R u128 Z2499 128),Z6341,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3470,Z7586,Z3470,Z3470⟩⟩,⟨⟨(R u82 Z903 82),(R (R (R (R Z5115 u32 32) u36 36) u96 96) u100 100),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1977,(R (R Z5600 u32 32) u96 96),Z1977,Z1977⟩,⟨Z2694,Z6911,Z2694,Z2694⟩,⟨Z3691,Z7810,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3881,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),Z5277,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2228,(R (R Z5695 u36 36) u100 100),Z2228,Z2228⟩,⟨Z2911,Z7171,Z2911,Z2911⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4840 u36 36) u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1391 u92 92),Z5390,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 Z2360 62),Z5784,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7376,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4992 u36 36) u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1755,(R (R Z5510 u32 32) u96 96),Z1755,Z1755⟩,⟨Z2563,Z6744,Z2563,Z2563⟩,⟨Z3531,Z7669,Z3531,Z3531⟩⟩,⟨⟨Z948,(R (R Z5132 u36 36) u100 100),Z948,Z948⟩,⟨(R u71 Z2018 71),(R (R Z5618 u32 32) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2731,Z6945,Z2731,Z2731⟩,⟨Z3735,Z7831,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4752,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1205,Z5304,Z1205,Z1205⟩,⟨Z2248,Z5718,Z2248,Z2248⟩,⟨(R (R u57 Z2948 57) u61 61),Z7227,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z576,Z4876,Z576,Z576⟩,⟨(R (R u28 Z1419 28) u32 32),Z5413,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2423,Z5817,Z2423,Z2423⟩,⟨Z3355,Z7437,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z739 71),Z5010,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z5527 u36 36) u100 100),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2632,Z6837,Z2632,Z2632⟩,⟨Z3583,Z7715,Z3583,Z3583⟩⟩,⟨⟨(R u28 Z988 28),Z5180,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2072,(R (R Z5636 u32 32) u96 96),Z2072,Z2072⟩,⟨(R u62 Z2780 62),Z7031,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨Z184,Z3827,Z184,Z184⟩,⟨Z1051,(R (R Z5239 u32 32) u96 96),Z1051,Z1051⟩,⟨Z2154,(R (R Z5663 u36 36) u100 100),Z2154,Z2154⟩,⟨Z2852,Z7081,Z2852,Z2852⟩⟩,⟨⟨Z478,Z4792,Z478,Z478⟩,⟨(R u57 Z1248 57),(R (R Z5346 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2291,Z5745,Z2291,Z2291⟩,⟨(R u57 Z3032 57),Z7269,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z625 u5 5),Z4929,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u62 Z1520 62),(R (R Z5448 u36 36) u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2475 u64 64),Z5855,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3427,Z7473,Z3427,Z3427⟩⟩,⟨⟨Z791,Z5045,Z791,Z791⟩,⟨Z1945,(R (R (R (R Z5587 u32 32) u36 36) u96 96) u100 100),Z1945,Z1945⟩,⟨Z2668,Z6893,Z2668,Z2668⟩,⟨Z3645,Z7788,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3863,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5258,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2196,(R (R Z5681 u36 36) u100 100),Z2196,Z2196⟩,⟨Z2884,Z7149,Z2884,Z2884⟩⟩,⟨⟨Z525,(R (R Z4827 u32 32) u96 96),Z525,Z525⟩,⟨Z1358,Z5370,Z1358,Z1358⟩,⟨Z2334,Z5769,Z2334,Z2334⟩,⟨(R u128 Z3114 128),Z7290,(R u128 Z3114 128),(R u128 Z3114 128)⟩⟩,⟨⟨Z663,(R (R (R (R Z4979 u32 32) u36 36) u96 96) u100 100),Z663,Z663⟩,⟨(R u97 (R u65 Z1700 65) 97),Z5483,(R u97 (R u65 Z1700 65) 97),(R u97 (R u65 Z1700 65) 97)⟩,⟨(R u57 Z2509 57),Z6589,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3475,Z7627,Z3475,Z3475⟩⟩,⟨⟨(R u82 (R (R Z913 u66 66) u81 81) 82),(R (R Z5119 u32 32) u96 96),(R u82 (R (R Z913 u66 66) u81 81) 82),(R u82 (R (R Z913 u66 66) u81 81) 82)⟩,⟨(R u7 Z1987 7),(R (R Z5604 u32 32) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2701,Z6916,Z2701,Z2701⟩,⟨Z3707,Z7814,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3885,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z1167 71),Z5286,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2234,(R (R Z5700 u36 36) u100 100),Z2234,Z2234⟩,⟨(R u128 Z2921 128),Z7185,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4844 u36 36) u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1397 28),Z5395,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u62 Z2367 62),Z5793,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),Z7387,(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4996 u36 36) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u36 36),(R (R Z5514 u32 32) u96 96),(R (R (R Z1788 u3 3) u33 33) u36 36),(R (R (R Z1788 u3 3) u33 33) u36 36)⟩,⟨(R Z2582 u18 18),Z6760,(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3547,Z7682,Z3547,Z3547⟩⟩,⟨⟨(R (R Z964 u67 67) u81 81),(R (R Z5136 u36 36) u100 100),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u71 Z2023 71),(R (R Z5622 u32 32) u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2743 u61 61),Z6983,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3752,Z7839,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4761,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1209,Z5310,Z1209,Z1209⟩,⟨Z2255,Z5726,Z2255,Z2255⟩,⟨(R u121 Z2961 121),Z7239,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z583,Z4887,Z583,Z583⟩,⟨Z1461,(R (R (R (R Z5431 u32 32) u36 36) u96 96) u100 100),Z1461,Z1461⟩,⟨Z2432,Z5825,Z2432,Z2432⟩,⟨Z3373,Z7453,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z746 71),Z5016,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u97 Z1898 97),Z5536,(R u97 Z1898 97),(R u97 Z1898 97)⟩,⟨Z2645,Z6857,Z2645,Z2645⟩,⟨Z3591,Z7724,Z3591,Z3591⟩⟩,⟨⟨(R u82 Z999 82),Z5198,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z2079 u100 100),(R (R Z5641 u32 32) u96 96),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u62 Z2787 62),Z7038,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3800,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1008 82),Z5212,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u57 Z2089 57),(R (R Z5648 u32 32) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2826,Z7055,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4771 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1224,(R (R Z5327 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2271,Z5732,Z2271,Z2271⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7247,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z594,Z4898,Z594,Z594⟩,⟨Z1487,(R (R Z5436 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2449,Z5833,Z2449,Z2449⟩,⟨Z3382,Z7459,Z3382,Z3382⟩⟩,⟨⟨Z758,Z5029,Z758,Z758⟩,⟨Z1905,Z5548,Z1905,Z1905⟩,⟨Z2657,Z6880,Z2657,Z2657⟩,⟨Z3606,Z7730,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z3833,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z5244 u32 32) u96 96),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z2162,(R (R Z5668 u36 36) u100 100),Z2162,Z2162⟩,⟨Z2863,Z7117,Z2863,Z2863⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4803,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨Z1288,(R (R Z5352 u36 36) u100 100),Z1288,Z1288⟩,⟨Z2297,Z5754,Z2297,Z2297⟩,⟨(R u121 Z3058 121),Z7275,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4945,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨Z1591,Z5454,Z1591,Z1591⟩,⟨(R u128 Z2486 128),Z5864,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3446,Z7483,Z3446,Z3446⟩⟩,⟨⟨(R Z807 u96 96),(R (R Z5060 u32 32) u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1954,(R (R (R (R Z5592 u32 32) u36 36) u96 96) u100 100),Z1954,Z1954⟩,⟨Z2679,Z6898,Z2679,Z2679⟩,⟨Z3663,Z7793,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3874,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z5265,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2216,(R (R Z5687 u36 36) u100 100),Z2216,Z2216⟩,⟨Z2894,Z7158,Z2894,Z2894⟩⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R (R Z4832 u32 32) u96 96),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨Z1384,Z5377,Z1384,Z1384⟩,⟨(R (R Z2345 u110 110) u125 125),Z5775,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R u62 Z3192 62),Z7302,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z678,(R (R Z4984 u32 32) u96 96),Z678,Z678⟩,⟨Z1712,Z5496,Z1712,Z1712⟩,⟨(R u121 Z2538 121),Z6723,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3505,Z7635,Z3505,Z3505⟩⟩,⟨⟨Z924,(R (R Z5124 u32 32) u96 96),Z924,Z924⟩,⟨(R u7 Z1996 7),(R (R Z5610 u32 32) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2713 u100 100),Z6933,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3715,Z7822,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z4738 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),Z5294,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2239,Z5710,Z2239,Z2239⟩,⟨(R u57 Z2935 57),Z7197,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u28 Z562 28),Z4860,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1408 28),Z5404,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2406,Z5805,Z2406,Z2406⟩,⟨Z3333,Z7394,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z719 7),Z5002,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u97 Z1803 97),(R (R Z5519 u32 32) u96 96),(R u97 Z1803 97),(R u97 Z1803 97)⟩,⟨(R u82 Z2596 82),Z6789,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3564,Z7701,Z3564,Z3564⟩⟩,⟨⟨(R u28 Z975 28),Z5148,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z2052 u36 36),(R (R Z5628 u32 32) u96 96),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2764,Z7008,Z2764,Z2764⟩,⟨Z3759,Z7846,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3806,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1021 u92 92),(R (R Z5222 u32 32) u96 96),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u121 (R u97 Z2117 97) 121),(R (R Z5655 u36 36) u100 100),(R u121 (R u97 Z2117 97) 121),(R u121 (R u97 Z2117 97) 121)⟩,⟨(R u63 Z2834 63),Z7073,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4777,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1231,Z5336,Z1231,Z1231⟩,⟨Z2278,Z5736,Z2278,Z2278⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7261,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z598 u92 92),Z4911,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5440 u32 32) u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2453 u127 127),Z5841,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3388,Z7465,Z3388,Z3388⟩⟩,⟨⟨(R Z779 u32 32),Z5036,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1921 u69 69),Z5569,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2661,Z6884,Z2661,Z2661⟩,⟨Z3613,Z7775,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3840,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1078,(R (R Z5249 u36 36) u100 100),Z1078,Z1078⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5673 u36 36) u100 100),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z2874,Z7123,Z2874,Z2874⟩⟩,⟨⟨Z493,Z4807,Z493,Z493⟩,⟨(R u82 Z1322 82),(R (R Z5359 u36 36) u100 100),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2306,Z5761,Z2306,Z2306⟩,⟨Z3071,Z7283,Z3071,Z3071⟩⟩,⟨⟨Z652,(R (R Z4953 u32 32) u96 96),Z652,Z652⟩,⟨(R (R Z1604 u96 96) u127 127),Z5460,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u128 Z2490 128),Z6041,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3456,Z7487,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5089 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R (R (R Z5596 u32 32) u36 36) u96 96) u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2690 u36 36),Z6906,(R Z2690 u36 36),(R Z2690 u36 36)⟩,⟨Z3677,Z7802,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3878,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u7 Z1146 7),Z5273,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2223,(R (R Z5691 u36 36) u100 100),Z2223,Z2223⟩,⟨(R Z2902 u64 64),Z7167,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z546,(R (R Z4836 u32 32) u96 96),Z546,Z546⟩,⟨(R Z1388 u92 92),Z5382,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u62 Z2354 62),Z5780,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7349,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z689,(R (R Z4988 u32 32) u96 96),Z689,Z689⟩,⟨(R u97 Z1743 97),Z5504,(R u97 Z1743 97),(R u97 Z1743 97)⟩,⟨(R u121 (R u97 Z2550 97) 121),Z6732,(R u121 (R u97 Z2550 97) 121),(R u121 (R u97 Z2550 97) 121)⟩,⟨Z3522,Z7659,Z3522,Z3522⟩⟩,⟨⟨(R Z941 u3 3),(R (R Z5129 u36 36) u100 100),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u71 Z2012 71),(R (R Z5614 u32 32) u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2718 u100 100),Z6941,(R Z2718 u100 100),(R Z2718 u100 100)⟩,⟨Z3722,Z7827,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4746,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1198,Z5300,Z1198,Z1198⟩,⟨Z2243,Z5714,Z2243,Z2243⟩,⟨(R u57 Z2945 57),Z7201,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u28 Z566 28),Z4866,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R u28 Z1415 28) u32 32),Z5409,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u63 Z2413 63),Z5811,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3351,Z7433,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z725 7),Z5007,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,(R (R Z5524 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2619,Z6814,Z2619,Z2619⟩,⟨Z3570,Z7712,Z3570,Z3570⟩⟩,⟨⟨(R u28 Z979 28),Z5157,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2059,(R (R Z5633 u32 32) u96 96),Z2059,Z2059⟩,⟨(R Z2771 u125 125),Z7024,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3763,Z7850,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3824,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨(R Z1044 u5 5),(R (R Z5236 u32 32) u96 96),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2136,(R (R Z5659 u36 36) u100 100),Z2136,Z2136⟩,⟨(R u63 Z2842 63),Z7078,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z456,Z4789,Z456,Z456⟩,⟨Z1235,(R (R Z5343 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2287,Z5741,Z2287,Z2287⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7265,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z609,(R (R Z4924 u32 32) u96 96),Z609,Z609⟩,⟨(R u62 Z1510 62),(R (R Z5445 u36 36) u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2461,Z5848,Z2461,Z2461⟩,⟨Z3422,Z7470,Z3422,Z3422⟩⟩,⟨⟨(R Z784 u32 32),Z5042,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1928,Z5579,Z1928,Z1928⟩,⟨Z2665,Z6889,Z2665,Z2665⟩,⟨Z3635,Z7781,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z288,Z3860,Z288,Z288⟩,⟨(R u82 Z1103 82),(R (R Z5254 u36 36) u100 100),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2189,(R (R Z5677 u36 36) u100 100),Z2189,Z2189⟩,⟨Z2878,Z7142,Z2878,Z2878⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z4814 u36 36) u100 100),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u28 Z1346 28),Z5365,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2318 u61 61),Z5765,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u128 Z3102 128),Z7287,(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨Z656,(R (R Z4967 u36 36) u100 100),Z656,Z656⟩,⟨(R u97 (R u65 Z1694 65) 97),Z5469,(R u97 (R u65 Z1694 65) 97),(R u97 (R u65 Z1694 65) 97)⟩,⟨(R u128 Z2500 128),Z6345,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3471,Z7601,Z3471,Z3471⟩⟩,⟨⟨(R u82 Z905 82),(R (R Z5116 u32 32) u96 96),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R u7 Z1981 7),(R (R Z5601 u32 32) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2696,Z6912,Z2696,Z2696⟩,⟨Z3692,Z7811,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3882,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z5278,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2230,(R (R Z5696 u36 36) u100 100),Z2230,Z2230⟩,⟨(R u128 Z2912 128),Z7172,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z551,(R (R Z4841 u36 36) u100 100),Z551,Z551⟩,⟨(R Z1392 u92 92),Z5391,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u62 Z2362 62),Z5786,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7378,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4993 u36 36) u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1764 u66 66) u100 100),(R (R Z5511 u32 32) u96 96),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨Z2566,Z6749,Z2566,Z2566⟩,⟨Z3534,Z7672,Z3534,Z3534⟩⟩,⟨⟨Z950,(R (R Z5133 u36 36) u100 100),Z950,Z950⟩,⟨(R u71 Z2019 71),(R (R Z5619 u32 32) u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2735,Z6968,Z2735,Z2735⟩,⟨Z3737,Z7834,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 Z362 71),(R (R Z4755 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1206 u32 32),Z5305,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2249,Z5720,Z2249,Z2249⟩,⟨(R u121 Z2955 121),Z7231,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z577,Z4880,Z577,Z577⟩,⟨Z1447,Z5415,Z1447,Z1447⟩,⟨Z2428,Z5819,Z2428,Z2428⟩,⟨Z3357,Z7439,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z740 71),Z5013,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z5528 u36 36) u100 100),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2634,Z6852,Z2634,Z2634⟩,⟨Z3585,Z7717,Z3585,Z3585⟩⟩,⟨⟨Z989,Z5184,Z989,Z989⟩,⟨Z2076,(R (R Z5638 u32 32) u96 96),Z2076,Z2076⟩,⟨(R u62 Z2781 62),Z7032,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3828,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1053,(R (R Z5240 u32 32) u96 96),Z1053,Z1053⟩,⟨Z2157,(R (R Z5664 u36 36) u100 100),Z2157,Z2157⟩,⟨Z2854,Z7106,Z2854,Z2854⟩⟩,⟨⟨Z479,Z4796,Z479,Z479⟩,⟨(R u121 Z1265 121),(R (R Z5347 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2292 u100 100),Z5747,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R u57 Z3034 57),Z7271,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z628,Z4931,Z628,Z628⟩,⟨Z1553,(R (R Z5449 u36 36) u100 100),Z1553,Z1553⟩,⟨(R Z2477 u64 64),Z5857,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3428,Z7477,Z3428,Z3428⟩⟩,⟨⟨Z795,Z5048,Z795,Z795⟩,⟨Z1948,(R (R (R (R Z5588 u32 32) u36 36) u96 96) u100 100),Z1948,Z1948⟩,⟨Z2671,Z6894,Z2671,Z2671⟩,⟨Z3647,Z7789,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3864,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1129,Z5260,Z1129,Z1129⟩,⟨Z2198,(R (R Z5682 u36 36) u100 100),Z2198,Z2198⟩,⟨Z2885,Z7151,Z2885,Z2885⟩⟩,⟨⟨Z526,(R (R Z4828 u32 32) u96 96),Z526,Z526⟩,⟨Z1367,Z5371,Z1367,Z1367⟩,⟨Z2336,Z5770,Z2336,Z2336⟩,⟨(R (R Z3121 u92 92) u122 122),Z7292,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z664,(R (R Z4980 u32 32) u96 96),Z664,Z664⟩,⟨(R u97 (R u65 Z1701 65) 97),Z5485,(R u97 (R u65 Z1701 65) 97),(R u97 (R u65 Z1701 65) 97)⟩,⟨(R u57 Z2512 57),Z6705,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3498,Z7628,Z3498,Z3498⟩⟩,⟨⟨(R u82 (R (R Z914 u66 66) u81 81) 82),(R (R Z5120 u32 32) u96 96),(R u82 (R (R Z914 u66 66) u81 81) 82),(R u82 (R (R Z914 u66 66) u81 81) 82)⟩,⟨(R u7 Z1990 7),(R (R Z5605 u32 32) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2703,Z6919,Z2703,Z2703⟩,⟨Z3708,Z7816,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z334,Z3886,Z334,Z334⟩,⟨(R u71 Z1169 71),Z5287,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2235,(R (R Z5702 u36 36) u100 100),Z2235,Z2235⟩,⟨(R u128 Z2922 128),Z7191,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨Z555,(R (R Z4845 u36 36) u100 100),Z555,Z555⟩,⟨(R u28 Z1398 28),Z5397,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 Z2368 62),Z5794,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3318,Z7388,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4997 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u36 36),(R (R Z5515 u32 32) u96 96),(R (R (R Z1789 u3 3) u33 33) u36 36),(R (R (R Z1789 u3 3) u33 33) u36 36)⟩,⟨(R Z2584 u18 18),Z6761,(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3548,Z7683,Z3548,Z3548⟩⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z5138,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨Z2024,(R (R Z5623 u32 32) u96 96),Z2024,Z2024⟩,⟨(R Z2744 u61 61),Z6985,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3753,Z7841,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4766,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1212,(R (R Z5314 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2258,Z5727,Z2258,Z2258⟩,⟨(R u121 Z2962 121),Z7240,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z585,Z4891,Z585,Z585⟩,⟨(R Z1469 u61 61),(R (R Z5432 u32 32) u96 96),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2434,Z5826,Z2434,Z2434⟩,⟨Z3375,Z7454,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z748 71),Z5017,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1899,Z5542,Z1899,Z1899⟩,⟨Z2646,Z6858,Z2646,Z2646⟩,⟨Z3593,Z7726,Z3593,Z3593⟩⟩,⟨⟨(R u82 Z1000 82),Z5199,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z2081 u100 100),(R (R Z5643 u32 32) u96 96),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u62 Z2789 62),Z7042,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41251 ok41251)
