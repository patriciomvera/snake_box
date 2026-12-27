import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s38558 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 6494019607249497178132) (lf 57349)) (node (lf 123708011454621) (lf 1035951066443415563) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115288670369) (lf 900825483422728232) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832804045) (lf 9150593983432754987092) (lf 14832804045) (lf 14832804045))) (node (node (lf 9740205138888510980100) (lf 3539303) (lf 720660608143589402) (lf 9740205138888510980100)) (node (lf 10920724719606218129416) (lf 117659287601196) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 48933703852101) (lf 9150485875051465343020) (lf 48933703852101) (lf 48933703852101)) (node (lf 16644882632) (lf 7969624018563054534664) (lf 16644882632) (lf 16644882632))) (node (node (lf 1187857) (lf 14630469643) (lf 7969759141945038684196) (lf 1187857)) (node (lf 62126769446957) (lf 136352864600136) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731147) (lf 918834387058524214) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 6494019600652427411464) (lf 2007253) (lf 2007253))) (node (node (lf 963870386419851398) (lf 100064887177270) (lf 882802290296651824) (lf 963870386419851398)) (node (lf 135802102669463) (lf 810733702350274588) (lf 135802102669463) (lf 135802102669463)) (node (lf 47834326425623) (lf 8043744292016778559552) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178773) (lf 7453205258689818394636) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204357) (lf 3162443) (lf 891794095449096212) (lf 1204357)) (node (lf 11476983971) (lf 1117019159478976523) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 981896874993221672) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 9150639020528540401750) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1663115) (lf 3506547) (lf 6789167515727921758234) (lf 1663115)) (node (lf 1417261) (lf 12080414772) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 1053936878321745964) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131407411765419) (lf 6051207670890045292552) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879587985) (lf 1138800) (lf 7969885242734605287460) (lf 11879587985)) (node (lf 3959857203) (lf 136353669906516) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461298487312) (lf 1035927977370370102) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577781975) (lf 8781478916191355863048) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043618172539944263818) (lf 105562176880704) (lf 972878680488017976) (lf 8043618172539944263818)) (node (lf 66524816023605) (lf 8265042150715703230492) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332287348821) (lf 1116998268758130752) (lf 53332287348821) (lf 53332287348821)) (node (lf 3440925) (lf 765688907835981836) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 6272631657866327261206) (lf 2483101701)) (node (lf 99517413499013) (lf 116558702215196) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 123152819290152) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442819) (lf 128650377511012) (lf 15772442819) (lf 15772442819))) (node (node (lf 6346382602072256233604) (lf 123154362793995) (lf 7305649331493499338784) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 12214730806) (lf 130304007577741) (lf 130304007577741)) (node (lf 8634058124478226456714) (lf 864790092018352180) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 110620845065368920025317422) (lf 7305604282303086018568) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7748434236364146507923) (lf 123154362794024) (lf 828753596270444582) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 15033303136) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 900822187572265018) (lf 14430134419) (lf 14430134419)) (node (lf 991345) (lf 5682263784414951669772) (lf 991345) (lf 991345))) (node (node (lf 88521223348365) (lf 1053952271081603083) (lf 88521223348365) (lf 88521223348365)) (node (lf 32439015923739) (lf 1035913683048103964) (lf 32439015923739) (lf 32439015923739)) (node (lf 136903762043093) (lf 1008916274405441608) (lf 136903762043093) (lf 136903762043093)) (node (lf 3457321) (lf 5682272796012252938260) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221666949) (lf 3162463) (lf 7305739397988488773654) (lf 13221666949)) (node (lf 1035923583015338118) (lf 14227767336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118211393167559) (lf 8264961094718503436332) (lf 118211393167559) (lf 118211393167559)) (node (lf 15504007335) (lf 134702523088952) (lf 15504007335) (lf 15504007335))) (node (node (lf 81605370723245044590002182) (lf 12214255627) (lf 828750297735561248) (lf 81605370723245044590002182)) (node (lf 1450159) (lf 117660629778496) (lf 1450159) (lf 1450159)) (node (lf 130305886871693) (lf 9150639001836842729524) (lf 130305886871693) (lf 130305886871693)) (node (lf 811091) (lf 7305649318299359805448) (lf 811091) (lf 811091))) (node (node (lf 954862087519248530) (lf 1053936877918584843) (lf 7969786166841337839658) (lf 954862087519248530)) (node (lf 31339772796951) (lf 85768618180636) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311307530389) (lf 7822320312737077985344) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227913) (lf 6272568601973985820684) (lf 3227913) (lf 3227913))) (node (node (lf 10805829783) (lf 1008922871206674443) (lf 10805829783) (lf 10805829783)) (node (lf 1581231) (lf 94565516541992) (lf 1581231) (lf 1581231)) (node (lf 1558297154224275482) (lf 1008918473428697164) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375413) (lf 7969714097152671875092) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548869) (lf 3178821) (lf 7453277320681902964756) (lf 548869)) (node (lf 1008911880453079196) (lf 123154631360608) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5033730115) (lf 105559827677224) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034775) (lf 9150639019429028773972) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 900799099506311300) (lf 3457387) (lf 6493992588950267789338) (lf 900799099506311300)) (node (lf 90067113590792198824411146) (lf 128654404042796) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12101460473106039095364) (lf 9150539918246993887276) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16644882632) (lf 6124985639985762959368) (lf 16644882632) (lf 16644882632))) (node (node (lf 5435957261) (lf 15033171979) (lf 7453277329477995986980) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 13691027532) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 13893198023) (lf 954863183272247350) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 7231916385199915925512) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738740763) (lf 102262098051083) (lf 972874282441506864) (lf 50031738740763)) (node (lf 12282290327) (lf 7527091322972686172188) (lf 12282290327) (lf 12282290327)) (node (lf 135804250415303) (lf 981890279399964736) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162391) (lf 6272631652368769122316) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335431) (lf 3342667) (lf 909808494898135060) (lf 1335431)) (node (lf 15235113123) (lf 1117021358502264843) (lf 15235113123) (lf 15235113123)) (node (lf 55531042054213) (lf 1117004865827602472) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709823844512) (lf 1117012562409193562) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 81000833945388945089052676) (lf 3408249) (lf 828746999200677914) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 136351522422836) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291179273090748661770) (lf 7896026217641687826484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071986469458493610) (lf 6789077433839769534472) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1812111379) (lf 954848888546885643) (lf 6494019617145101828134) (lf 1812111379)) (node (lf 12550840499) (lf 126458199326806) (lf 12550840499) (lf 12550840499)) (node (lf 6107603027) (lf 7379562422871689527354) (lf 6107603027) (lf 6107603027)) (node (lf 8120901689) (lf 7969876220142187741192) (lf 8120901689) (lf 8120901689))) (node (node (lf 18143888236565) (lf 1116998268757737483) (lf 7969885260326791331908) (lf 18143888236565)) (node (lf 11511308769138242388008) (lf 8043735265026314502172) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 66526963769431) (lf 918844282663174216) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211553) (lf 7969786150348663422988) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 6494001593950499291158) (lf 4630618117)) (node (lf 98967120789636) (lf 10469802012) (lf 98967120789636) (lf 98967120789636)) (node (lf 954873085387358340) (lf 1117021358502264872) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 195719848542276) (lf 1117021358502314090) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 7527046286980775231620) (lf 10470121500) (lf 6494001599448057430048) (lf 7527046286980775231620)) (node (lf 1062946280693907596) (lf 112162668904506) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535388921925) (lf 9150485879449511854132) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943847) (lf 6125039683181291503624) (lf 16040943847) (lf 16040943847))) (node (node (lf 10182981046450943836164) (lf 126450682626059) (lf 7305793449980110340134) (lf 10182981046450943836164)) (node (lf 1387137825643986964) (lf 917604) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1744981) (lf 9150539925943575281722) (lf 1744981) (lf 1744981)) (node (lf 925761) (lf 6272559594774731063308) (lf 925761) (lf 925761))) (node (node (lf 990879889489084564) (lf 1117002668079775816) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1414162721943142426) (lf 9150638988642703196188) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709622493385) (lf 9150593976835685220424) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244331) (lf 6125012668180596998164) (lf 3244331) (lf 3244331)))) (node (node (node (lf 73735) (lf 3318163) (lf 828744801116946454) (lf 73735)) (node (lf 26940786663461) (lf 819240) (lf 26940786663461) (lf 26940786663461)) (node (lf 7896134315035445444742) (lf 8633913990591875072044) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781959) (lf 5460866824533992112136) (lf 16577781959) (lf 16577781959))) (node (node (lf 1433745) (lf 12886007872) (lf 891800692518862880) (lf 1433745)) (node (lf 16040452267) (lf 126456722931776) (lf 16040452267) (lf 16040452267)) (node (lf 990904631520952460) (lf 837769593765707830) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023669) (lf 738665111987978248) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 1116987273641295883) (lf 882798990822244394) (lf 1237015)) (node (lf 65424633159703) (lf 6641602571436743295004) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510599237781) (lf 8486403099391829803072) (lf 121510599237781) (lf 121510599237781)) (node (lf 3178765) (lf 6125012663782550487052) (lf 3178765) (lf 3178765))) (node (node (lf 1302679) (lf 116557561593940) (lf 1302679) (lf 1302679)) (node (lf 1532087) (lf 981883680853491752) (lf 1532087) (lf 1532087)) (node (lf 120960977617098) (lf 112157703045196) (lf 120960977617098) (lf 120960977617098)) (node (lf 3506485) (lf 6789140490831622602772) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286731) (lf 3162439) (lf 7453313349478921994260) (lf 286731)) (node (lf 1335331) (lf 128652189450340) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 954873077803057192) (lf 14161584323) (lf 14161584323)) (node (lf 12913153249393756454942) (lf 9150566962934502342742) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 109960827576452) (lf 3285391) (lf 738675006653104154) (lf 109960827576452)) (node (lf 129204227498147) (lf 102266661453876) (lf 129204227498147) (lf 129204227498147)) (node (lf 110514274869385) (lf 9150566939844758159404) (lf 110514274869385) (lf 110514274869385)) (node (lf 1630363545429098570) (lf 7305577260705321746440) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 3288604689) (lf 1138788) (lf 7231952429390097743908) (lf 3288604689)) (node (lf 864788446912544912) (lf 136353133035596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 62128917192783) (lf 8486466144289054965814) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986667575) (lf 7969786148149640167432) (lf 7986667575) (lf 7986667575))) (node (node (lf 87421711769747) (lf 900825487650652224) (lf 882806687403638840) (lf 87421711769747)) (node (lf 1515577) (lf 8486322014807327686684) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 1008911877164236864) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293463) (lf 738667310071709708) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3539277) (lf 6051225692985136201750) (lf 1597579)) (node (lf 55528894275619) (lf 10469310492) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681079912863791333380) (lf 981902372551442472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 1053965465221365856) (lf 1859683) (lf 1859683))) (node (node (lf 95117487743109) (lf 3539321) (lf 909811792493494298) (lf 95117487743109)) (node (lf 1351106279510409228) (lf 112162400469046) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129206509478091) (lf 7084387492795500675124) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726061) (lf 7969669054559328321544) (lf 15906726061) (lf 15906726061))) (node (node (lf 10403094675) (lf 1116978478823964700) (lf 7305703377987562766374) (lf 10403094675)) (node (lf 12282388643) (lf 123159932829786) (lf 12282388643) (lf 12282388643)) (node (lf 6107586627) (lf 7527172404258653405242) (lf 6107586627) (lf 6107586627)) (node (lf 16711884985) (lf 891787499318853640) (lf 16711884985) (lf 16711884985))) (node (node (lf 1279039888305635348) (lf 954873081494143048) (lf 972885277557784644) (lf 1279039888305635348)) (node (lf 136902151184565) (lf 9150539909450900865052) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426865737) (lf 954873079682203720) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195173) (lf 828739302619283468) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3277145) (lf 747680006884605974) (lf 9463472261)) (node (lf 56628540153895) (lf 136349911810076) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687899719) (lf 7084360466799689891884) (lf 56630687899719) (lf 56630687899719)) (node (lf 195719848296484) (lf 1103472078591655956) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 385041) (lf 11543830572) (lf 7453232291282698944544) (lf 385041)) (node (lf 3288719403) (lf 123157785346106) (lf 3288719403) (lf 3288719403)) (node (lf 1495239061920104516) (lf 963869283820683316) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040911023) (lf 7305631303900850290696) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670547) (lf 9060614184) (lf 891803991053746214) (lf 117108525670547)) (node (lf 99517816152213) (lf 136354877866086) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 1008908578629353530) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195139) (lf 7305577262904345001996) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 112156897542155) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 864785690750451752) (lf 102816351084699) (lf 102816351084699)) (node (lf 9150593986187843240136) (lf 1053952271484534856) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3440941) (lf 693635711844433940) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1122439) (lf 3391845) (lf 7969885235038023893014) (lf 1122439)) (node (lf 26940786663433) (lf 16643981352) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466157489704943750) (lf 7822284272944942678060) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143526567) (lf 6124949611188743929864) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695883) (lf 13690830859) (lf 6789149506826970382372) (lf 1695883)) (node (lf 1450033) (lf 112163608428616) (lf 1450033) (lf 1450033)) (node (lf 1062970472097415308) (lf 864791191529979958) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023651) (lf 6789149491433807593480) (lf 2023651) (lf 2023651))) (node (node (lf 10256777044238822162438) (lf 98963563118599) (lf 7453313364872084783152) (lf 10256777044238822162438)) (node (lf 11437512780695877238806) (lf 9150359765465805717532) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002018649834406036) (lf 918839884616663104) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293453) (lf 7305604284502109274124) (lf 3293453) (lf 3293453))) (node (node (lf 10625756950164884652048) (lf 117656804786262) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1499295) (lf 954863182198259752) (lf 1499295) (lf 1499295)) (node (lf 120410617757850) (lf 9150639015030982262860) (lf 120410617757850) (lf 120410617757850)) (node (lf 3473719) (lf 738671708118220820) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548899) (lf 3293511) (lf 8781478922788425629716) (lf 548899)) (node (lf 11208532131) (lf 136348770959460) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 1053952271081603112) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018385) (lf 9150593984532266614870) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 614411) (lf 3359091) (lf 747682205907861530) (lf 614411)) (node (lf 8633859947400709554314) (lf 116560312827956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564270277) (lf 9150593961442522431532) (lf 14564270277) (lf 14564270277)) (node (lf 131407546245323) (lf 666607517949919240) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10805715085) (lf 15704342539) (lf 882795692287361060) (lf 10805715085)) (node (lf 105564995960976) (lf 14227898452) (lf 105564995960976) (lf 105564995960976)) (node (lf 62128917192777) (lf 9150566945342316298294) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130743) (lf 7453313342881852227592) (lf 16712130743) (lf 16712130743))) (node (node (lf 120409073885339) (lf 963875882433953856) (lf 891813886658396216) (lf 120409073885339)) (node (lf 35737953558569) (lf 9150422815860589019164) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076770979996205891734) (lf 1035933474928508992) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244315) (lf 747674509326467084) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3260753) (lf 6051252714582900473878) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 102265050841116) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 119854284357672) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181492323) (lf 1053965465624068192) (lf 7181492323) (lf 7181492323))) (node (node (lf 95118293049477) (lf 3383707) (lf 6125057710773940551712) (lf 95118293049477)) (node (lf 95119232770189) (lf 123157516910646) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314800843) (lf 8043645206227906461748) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929895) (lf 6125012661583527231496) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013723795) (lf 109955994943499) (lf 8781442903887011250214) (lf 12013723795)) (node (lf 6863008549520194945170) (lf 136354072559706) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916739) (lf 8265042167208377647162) (lf 14295916739) (lf 14295916739)) (node (lf 1941725) (lf 972852292208951304) (lf 1941725) (lf 1941725))) (node (node (lf 88521223397517) (lf 1008916276754251848) (lf 108857960038470) (lf 88521223397517)) (node (lf 136351858475188) (lf 1008892085149630492) (lf 136351858475188) (lf 136351858475188)) (node (lf 12691900407449987498056) (lf 8265123239698251857992) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260711) (lf 7969903243938975268876) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 7231916392896497319958) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 12482723880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 8486313016404165951532) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219110) (lf 1103490771094913056) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 385031) (lf 12080701492) (lf 7305703374689027883040) (lf 385031)) (node (lf 7449468971) (lf 136351925076026) (lf 7449468971) (lf 7449468971)) (node (lf 121509793849541) (lf 1008905280094470196) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856716849) (lf 6272631650169745866760) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136348821) (lf 918828887084204043) (lf 91265773994022) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 774704900767809564) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1531270608053633044) (lf 1053944574903140410) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3350935) (lf 666609716973174796) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 112159515082828) (lf 2080595991) (lf 2080595991)) (node (lf 12953542815) (lf 981879282806915112) (lf 12953542815) (lf 12953542815)) (node (lf 1117015867454570696) (lf 9150539935839179931724) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3178801) (lf 6789122476433113088020) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3539301) (lf 6125039693076896153626) (lf 1122313)) (node (lf 31338833158153) (lf 105564659515436) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 9150449846254446313516) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143297191) (lf 7231754255613330292744) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433759) (lf 14228217940) (lf 7969741127546529169444) (lf 1433759)) (node (lf 62125695688745) (lf 123158724870216) (lf 62125695688745) (lf 62125695688745)) (node (lf 6376005711) (lf 8265042165009354391606) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 747672310303211528) (lf 1859763) (lf 1859763))) (node (node (lf 118209782210711) (lf 1116991671687872523) (lf 8781478938181588418608) (lf 118209782210711)) (node (lf 12416639143) (lf 7379508363183486566428) (lf 12416639143) (lf 12416639143)) (node (lf 1761367) (lf 8486457142587358347328) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 6125039685380314759180) (lf 3244303) (lf 3244303))) (node (node (lf 106113677910173) (lf 119856096477274) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362477601) (lf 1116992771199516712) (lf 4362477601) (lf 4362477601)) (node (lf 14832853149) (lf 981901274516242516) (lf 14832853149) (lf 14832853149)) (node (lf 3277113) (lf 7231871355800711905300) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 6789167512429386874900) (lf 90117)) (node (lf 123708011454609) (lf 1053965465221333003) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115221553312) (lf 954868679756480552) (lf 106115221553312) (lf 106115221553312)) (node (lf 14832803997) (lf 116555749556308) (lf 14832803997) (lf 14832803997))) (node (node (lf 79791760605864921497911300) (lf 3359083) (lf 7969714100451206758426) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 123156845821996) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 918828889500385324) (lf 44535120437257) (lf 44535120437257)) (node (lf 2031846) (lf 5682263782215928414216) (lf 2031846) (lf 2031846))) (node (node (lf 1140957193) (lf 14630871130) (lf 6789194542823244169252) (lf 1140957193)) (node (lf 62126769446953) (lf 116561923440716) (lf 62126769446953) (lf 62126769446953)) (node (lf 6375989319) (lf 9150503894947532996662) (lf 6375989319) (lf 6375989319)) (node (lf 2007221) (lf 6789167505832317108232) (lf 2007221) (lf 2007221))) (node (node (lf 7896026205551422750854) (lf 1116992772206690358) (lf 891809488611885104) (lf 7896026205551422750854)) (node (lf 12282388647) (lf 9150395794262824747036) (lf 12282388647) (lf 12282388647)) (node (lf 52232641372183) (lf 963875880890449984) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195157) (lf 720652911562194956) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335429) (lf 3195211) (lf 7969885233938512265236) (lf 1335429)) (node (lf 12013854883) (lf 128651921064042) (lf 12013854883) (lf 12013854883)) (node (lf 42336097181763) (lf 1008918473160097832) (lf 42336097181763) (lf 42336097181763)) (node (lf 6510223393) (lf 1117010363386036310) (lf 6510223393) (lf 6510223393))) (node (node (lf 1155085) (lf 3539315) (lf 6789194537325686030362) (lf 1155085)) (node (lf 26941055131685) (lf 126455917625396) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 9150638997438796218412) (lf 1663051) (lf 1663051)) (node (lf 129207851638955) (lf 6124994647185017716744) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 792721505079361672) (lf 16644104312) (lf 972867685371740196) (lf 792721505079361672)) (node (lf 3557187619) (lf 119861129461846) (lf 3557187619) (lf 3557187619)) (node (lf 101553901350691461298454544) (lf 1053942375879884854) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577781943) (lf 7305793433487435923464) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043618171440365453450) (lf 105560632983563) (lf 101161378644024) (lf 8043618171440365453450)) (node (lf 66524279119913) (lf 918820092602056732) (lf 66524279119913) (lf 66524279119913)) (node (lf 48934106603593) (lf 7822338331533634011208) (lf 48934106603593) (lf 48934106603593)) (node (lf 3490077) (lf 7969759128750899150860) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 6493992586751244533782) (lf 4630585349)) (node (lf 810742502000967812) (lf 117658213859356) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 954875284611965122) (lf 1117015860944044072) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 15772442787) (lf 1117021358502264932) (lf 15772442787) (lf 15772442787))) (node (node (lf 7526974222789667537028) (lf 126452897726475) (lf 738678305187987488) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 136351656640566) (lf 130303739076749) (lf 130303739076749)) (node (lf 8634058123378647646346) (lf 9150449850652492824628) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13503521126143666798638) (lf 7453178234893030866952) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1220629) (lf 123151745089547) (lf 7969822193439333613606) (lf 1220629)) (node (lf 1387139475112869924) (lf 136354475212896) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14698569923) (lf 9150485882748046737466) (lf 14698569923) (lf 14698569923)) (node (lf 991329) (lf 5903624713299868942348) (lf 991329) (lf 991329))) (node (node (lf 121506840682645) (lf 109960491827272) (lf 121506840682645) (lf 121506840682645)) (node (lf 172627285393450) (lf 85769423978524) (lf 172627285393450) (lf 172627285393450)) (node (lf 123709622509769) (lf 8486511190180933402696) (lf 123709622509769) (lf 123709622509769)) (node (lf 3522857) (lf 6051207677487115059220) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221798021) (lf 3211615) (lf 7453313350578433622038) (lf 13221798021)) (node (lf 1035927981061849222) (lf 14362001448) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023060679) (lf 819749696892747820) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 1103490773510832196) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187979) (lf 12214951990) (lf 7305793446681575456800) (lf 1187979)) (node (lf 16040468655) (lf 119859653066816) (lf 16040468655) (lf 16040468655)) (node (lf 121509793800333) (lf 1116991671688364084) (lf 121509793800333) (lf 121509793800333)) (node (lf 811059) (lf 7453223270889304653832) (lf 811059) (lf 811059))) (node (node (lf 954862087049461892) (lf 94567060602924) (lf 7231952432688632627242) (lf 954862087049461892)) (node (lf 31339772698647) (lf 1053928081825529884) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330785941) (lf 7896107289032050409536) (lf 121510330785941) (lf 121510330785941)) (node (lf 3260681) (lf 6493929530858903093260) (lf 3260681) (lf 3260681))) (node (node (lf 1319071) (lf 116554944118795) (lf 1319071) (lf 1319071)) (node (lf 1581215) (lf 1116987273641295912) (lf 1581215) (lf 1581215)) (node (lf 1558295504352788506) (lf 8634085144969901506636) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391797) (lf 6125057704176870785044) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155655) (lf 3195205) (lf 7969786154746709934100) (lf 155655)) (node (lf 8265006124671624773776) (lf 1117015860944044043) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5033746499) (lf 105560632983592) (lf 5033746499) (lf 5033746499)) (node (lf 53332690001951) (lf 1117009263874408532) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 900799099506311300) (lf 3506539) (lf 7231862351899992031258) (lf 900799099506311300)) (node (lf 90068884478223274941366282) (lf 11543642156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12101460473106039078920) (lf 8043744281021662281772) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2031816) (lf 6493920521460625080328) (lf 2031816) (lf 2031816))) (node (node (lf 2214731785) (lf 15033524320) (lf 792723699739787300) (lf 2214731785)) (node (lf 91882494649641645491159056) (lf 126457528238156) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16040714443) (lf 954863184077553718) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 7305703361494888349704) (lf 8121147447) (lf 8121147447))) (node (node (lf 85231410240267290920763402) (lf 102263910432826) (lf 972874282844225584) (lf 85231410240267290920763402)) (node (lf 16577388711) (lf 7822239228152575868956) (lf 16577388711) (lf 16577388711)) (node (lf 119311441649815) (lf 9150566950839874437184) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211543) (lf 6789140486433576091660) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597575) (lf 3440973) (lf 972858889278717972) (lf 1597575)) (node (lf 8338730055520019054755) (lf 1117021359777448042) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 1008922871206674472) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101296800) (lf 1053962167089184858) (lf 15101296800) (lf 15101296800))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 828747000140202010) (lf 81000834017446539126980612)) (node (lf 1351106279510458404) (lf 102266795671606) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99740291233317385855918090) (lf 8264961099116549947444) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1062978719843958954) (lf 7231799291609604079624) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 3422724115) (lf 1035913683047514123) (lf 6789167522324991524902) (lf 3422724115)) (node (lf 12148170915) (lf 128657222615126) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 8265006138411358617658) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264353848) (lf 882780300064096264) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 18143888236557) (lf 1116998270033264704) (lf 891820484667686980) (lf 18143888236557)) (node (lf 106115288719541) (lf 8265096193911231774748) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526426882121) (lf 9150503904843137646664) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244321) (lf 7231952416195958210572) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483200005) (lf 3178841) (lf 6789149499130388987926) (lf 2483200005)) (node (lf 810742502000967812) (lf 126454307012636) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 954875284410613892) (lf 136347495825448) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 195719848542244) (lf 1103490769484300296) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 139275) (lf 1105960) (lf 6789149504627947126816) (lf 139275)) (node (lf 1062944631225090188) (lf 116560715481146) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388921869) (lf 918833287546896436) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943823) (lf 6493974564656153624584) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182981059645083369476) (lf 126453166161960) (lf 882796791798988838) (lf 10182981059645083369476)) (node (lf 1387139475112755220) (lf 16643981412) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 48933972369477) (lf 963872582355566650) (lf 48933972369477) (lf 48933972369477)) (node (lf 794689) (lf 6493920523659648335884) (lf 794689) (lf 794689))) (node (node (lf 990879889489084556) (lf 954875276826345483) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12550824107) (lf 1116978477548830748) (lf 12550824107) (lf 12550824107)) (node (lf 136904298930389) (lf 109958679789640) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260715) (lf 6789095454835348815892) (lf 3260715) (lf 3260715)))) (node (node (node (lf 188423) (lf 3342687) (lf 7305793441184017317910) (lf 188423)) (node (lf 31338833174565) (lf 15435874344) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486430125394151096454) (lf 837764096207568940) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 5682227753418909384712) (lf 16577781927) (lf 16577781927))) (node (node (lf 1695889) (lf 12885426187) (lf 7969885240535582031904) (lf 1695889)) (node (lf 1433767) (lf 128655746220096) (lf 1433767) (lf 1433767)) (node (lf 1062962225558880396) (lf 7379562420672666271798) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007267) (lf 8781388844198808289288) (lf 2007267) (lf 2007267))) (node (node (lf 47832447049751) (lf 1116987274916986924) (lf 891806190077001770) (lf 47832447049751)) (node (lf 11437233557518980268054) (lf 8264916049926136627228) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 119311307415701) (lf 8633977051981774651456) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195149) (lf 6272586616372495335436) (lf 3195149) (lf 3195149))) (node (node (lf 1318945) (lf 1117009263874179083) (lf 1318945) (lf 1318945)) (node (lf 1532079) (lf 1008905279020367912) (lf 1532079) (lf 1532079)) (node (lf 120960977617050) (lf 1117004865827799116) (lf 120960977617050) (lf 120960977617050)) (node (lf 3522869) (lf 7231862348601457147924) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548875) (lf 3211591) (lf 828743700665794580) (lf 548875)) (node (lf 2617548835) (lf 7517011979) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 981894675969933352) (lf 15235326147) (lf 15235326147)) (node (lf 12913153249393488019486) (lf 1008923970986836054) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 106507) (lf 3309935) (lf 6272640667264605274138) (lf 106507)) (node (lf 129205167038635) (lf 105565196386356) (lf 129205167038635) (lf 129205167038635)) (node (lf 14564270279) (lf 1008900881242652716) (lf 14564270279) (lf 14564270279)) (node (lf 1630363545429098538) (lf 7453151213295266594824) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5436088337) (lf 15436144742) (lf 7305739405685070168100) (lf 5436088337)) (node (lf 105564995961004) (lf 117661971955796) (lf 105564995961004) (lf 105564995961004)) (node (lf 53331750395977) (lf 8634040096878999814198) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040055) (lf 8781442887394336833544) (lf 2040055) (lf 2040055))) (node (node (lf 120407194837147) (lf 900825483422728203) (lf 882806688343162936) (lf 120407194837147)) (node (lf 35737953558581) (lf 819740901605031964) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108004270019068102) (lf 9150593972437638709312) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3326231) (lf 7969732107153134878732) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3178833) (lf 6125012669280108625942) (lf 1335443)) (node (lf 29140078370853) (lf 94568469331996) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943860034904068) (lf 1008923970718318632) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6913040483) (lf 123152819322976) (lf 6913040483) (lf 6913040483))) (node (node (lf 95118293082253) (lf 3187075) (lf 7969903251635556663322) (lf 95118293082253)) (node (lf 97318390292645) (lf 116560447045686) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410282221763) (lf 837768494254080052) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906480301) (lf 675614717204676616) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013707411) (lf 94560953106443) (lf 7453277330577507614758) (lf 12013707411)) (node (lf 12282388627) (lf 14630551642) (lf 12282388627) (lf 12282388627)) (node (lf 6107586579) (lf 7822320309438543102010) (lf 6107586579) (lf 6107586579)) (node (lf 1121531563521802424) (lf 909801896888844296) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1279039888305635340) (lf 963880277192015879) (lf 107758448410692) (lf 1279039888305635340)) (node (lf 105565532897460) (lf 8043744272225569259548) (lf 105565532897460) (lf 105565532897460)) (node (lf 66526963769417) (lf 9150539933640156676168) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162407) (lf 882782498147827724) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3342681) (lf 747680007824130070) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 11543085096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98530627489893313900199942) (lf 7822230229749414133804) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 1103475377126588436) (lf 1892455) (lf 1892455))) (node (node (lf 647185) (lf 11543085067) (lf 747685504442744864) (lf 647185)) (node (lf 3288719399) (lf 12483067962) (lf 3288719399) (lf 3288719399)) (node (lf 1495239061920104460) (lf 981883682330198068) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1076488969238724782) (lf 720650712538939400) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 117110136283283) (lf 9329049640) (lf 7969885243834116915238) (lf 117110136283283)) (node (lf 101716973625493) (lf 15704391786) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531272257522516036) (lf 9150593969139103825978) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227907) (lf 7453151215494289850380) (lf 3227907) (lf 3227907))) (node (node (lf 2214846491) (lf 1035940071326973963) (lf 2214846491) (lf 2214846491)) (node (lf 102816283967642) (lf 918828887084204072) (lf 102816283967642) (lf 102816283967642)) (node (lf 1008925627905638600) (lf 9150639012831959007304) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3457325) (lf 7969687075554907602964) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1237127) (lf 3424613) (lf 7969903249436533407766) (lf 1237127)) (node (lf 31338833174537) (lf 98967589650476) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 8043645201829859950636) (lf 1646665) (lf 1646665)) (node (lf 127008828350631) (lf 6272523563778688778248) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302663) (lf 13691347020) (lf 7231871364596804927524) (lf 1302663)) (node (lf 26941189365801) (lf 116561655005256) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695823) (lf 9150449851752004452406) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 7231871349203642138632) (lf 2023635) (lf 2023635))) (node (node (lf 10256777044239291965446) (lf 98963563118603) (lf 828759093828583472) (lf 10256777044239291965446)) (node (lf 12416639155) (lf 6715425576528734748700) (lf 12416639155) (lf 12416639155)) (node (lf 9002984002601856041108) (lf 9150503900445091135552) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326221) (lf 693631313797922828) (lf 3326221) (lf 3326221))) (node (node (lf 87046201075363972919820304) (lf 117657073221718) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 864793395251757214) (lf 1008906378532012072) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 15101305051) (lf 1117004865827897420) (lf 15101305051) (lf 15101305051)) (node (lf 3522871) (lf 7969732111551181389844) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 882786896194338836) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 1053968763756265483) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 109958679560232) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018337) (lf 117655261184086) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1155211) (lf 3391859) (lf 7969741122048971030554) (lf 1155211)) (node (lf 8633913991695816810634) (lf 117659824472116) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 119310502109321) (lf 1035922479141126188) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407546245291) (lf 8781316786604770230280) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 11879456909) (lf 15704612970) (lf 7969876235535350530084) (lf 11879456909)) (node (lf 105564995944592) (lf 126458065109076) (lf 105564995944592) (lf 105564995944592)) (node (lf 53331750363153) (lf 8634085132875273601078) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023655) (lf 828737103596027912) (lf 2023655) (lf 2023655))) (node (node (lf 120409073868947) (lf 1008911876090232843) (lf 7969885253729721565240) (lf 120409073868947)) (node (lf 66524816023607) (lf 864776897878818844) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108004270018969750) (lf 9150620994035402981440) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3277083) (lf 6789167508031340363788) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3293521) (lf 6125039690877872898070) (lf 1089541)) (node (lf 55528357404677) (lf 105563585773596) (lf 55528357404677) (lf 55528357404677)) (node (lf 117111747322053) (lf 1117012562409111592) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772475619) (lf 9150639026026098540640) (lf 15772475619) (lf 15772475619))) (node (node (lf 112710479093893) (lf 1105931) (lf 6493992592248802672672) (lf 112710479093893)) (node (lf 130303739125925) (lf 12214632502) (lf 130303739125925) (lf 130303739125925)) (node (lf 129207314768067) (lf 8265006135112823734324) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856897071) (lf 6272586614173472079880) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161207443) (lf 112159246352424) (lf 7231952430489609371686) (lf 14161207443)) (node (lf 1482805) (lf 15033204832) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 900822186766958650) (lf 14295916691) (lf 14295916691)) (node (lf 16376496348) (lf 74773099577352) (lf 16376496348) (lf 16376496348))) (node (node (lf 86322065875085) (lf 1008916274136809483) (lf 972886377472131142) (lf 86322065875085)) (node (lf 136352328261814) (lf 8634085118581622439964) (lf 136352328261814) (lf 136352328261814)) (node (lf 12691900407449987481672) (lf 8634058121173113978952) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3309863) (lf 909804096851623948) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3473755) (lf 7305703369191469744150) (lf 11074117765)) (node (lf 127005875298467) (lf 12885426216) (lf 127005875298467) (lf 127005875298467)) (node (lf 113812943986883) (lf 810742498443296812) (lf 113812943986883) (lf 113812943986883)) (node (lf 13208400238163494748198) (lf 1103483074781839396) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 385055) (lf 12080021515) (lf 7231952427191074488352) (lf 385055)) (node (lf 7449468967) (lf 109964048269376) (lf 7449468967) (lf 7449468967)) (node (lf 130305886871749) (lf 9150593965840568942644) (lf 130305886871749) (lf 130305886871749)) (node (lf 974947) (lf 6493992579054663139336) (lf 974947) (lf 974947))) (node (node (lf 117110136283269) (lf 954857684640038923) (lf 972868785286086694) (lf 117110136283269)) (node (lf 1098977826827436180) (lf 810733698323644444) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1531272257522401300) (lf 9150639005135377612858) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3547567) (lf 8781316788803793485836) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 1117004865827602443) (lf 6375596059) (lf 6375596059)) (node (lf 1581243) (lf 1008900880973791272) (lf 1581243) (lf 1581243)) (node (lf 1117015867454554312) (lf 8634040108973627719756) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211569) (lf 7231844334202947633172) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40134925950981) (lf 3359079) (lf 6789122479731647971354) (lf 40134925950981)) (node (lf 31339370061833) (lf 109962706092076) (lf 31339370061833) (lf 31339370061833)) (node (lf 48933703852103) (lf 8043681230626878980140) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805189808295) (lf 7305541231908302716936) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695903) (lf 14362402902) (lf 6789167521225479897124) (lf 1695903)) (node (lf 62126769446959) (lf 13422592072) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449747535) (lf 900819988549009462) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 7969741112153366380552) (lf 1728691) (lf 1728691))) (node (node (lf 819742003734659206) (lf 1116991672963498036) (lf 7305793455477668479024) (lf 819742003734659206)) (node (lf 12416639127) (lf 7527082315773431414812) (lf 12416639127) (lf 12416639127)) (node (lf 52232775721031) (lf 8634031095177303195712) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260687) (lf 6789122472035066576908) (lf 3260687) (lf 3260687))) (node (node (lf 123705863954589) (lf 1117012562409111563) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953526449) (lf 864793387331960872) (lf 12953526449) (lf 12953526449)) (node (lf 15101305045) (lf 9150566961834990714964) (lf 15101305045) (lf 15101305045)) (node (lf 3359035) (lf 7305658332095684329492) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 7453250299084138692628) (lf 155653)) (node (lf 864779649745649808) (lf 1053965467436007520) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1597507) (lf 963875879145439272) (lf 1597507) (lf 1597507)) (node (lf 14832738461) (lf 1035944470044786772) (lf 14832738461) (lf 14832738461))) (node (node (lf 9740205152083120300038) (lf 3391851) (lf 6125057707475405668378) (lf 9740205152083120300038)) (node (lf 58826892337187) (lf 11543543852) (lf 58826892337187) (lf 58826892337187)) (node (lf 48933166948361) (lf 9150503889449974857772) (lf 48933166948361) (lf 48933166948361)) (node (lf 1884360) (lf 5903624711100845686792) (lf 1884360) (lf 1884360))) (node (node (lf 2214731789) (lf 15033171975) (lf 7231916400593078714404) (lf 2214731789)) (node (lf 62125695639569) (lf 117661435084876) (lf 62125695639569) (lf 62125695639569)) (node (lf 7449731143) (lf 7896161326730020814902) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 765686708812726280) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 900822189384204346) (lf 7969885249331675054128) (lf 1269787)) (node (lf 12282388631) (lf 6863008536317934354460) (lf 12282388631) (lf 12282388631)) (node (lf 119311441748167) (lf 9150548936441364922432) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227925) (lf 7969714092754625363980) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597573) (lf 3244363) (lf 891794096388620308) (lf 1597573)) (node (lf 15235080355) (lf 128650377510923) (lf 15235080355) (lf 15235080355)) (node (lf 46734412161093) (lf 112156897542184) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890961569) (lf 1008926170815397978) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 42334217805837) (lf 3252619) (lf 7231952423892539605018) (lf 42334217805837)) (node (lf 26941055131661) (lf 128654940913716) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979623499) (lf 1116987273641852972) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458690250) (lf 6272568599774962565128) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1204243) (lf 16643981323) (lf 90166262366244) (lf 1204243)) (node (lf 3959873587) (lf 123159664394326) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 9150639002936354357302) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 7453367386077380771848) (lf 16577650871) (lf 16577650871))) (node (node (lf 8043618172539877081226) (lf 105562445316160) (lf 8781623057767711047736) (lf 8043618172539877081226)) (node (lf 66524816023593) (lf 8486421093999130017820) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526426882133) (lf 8265060189303468556360) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522845) (lf 6789194529629104635916) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3473749) (lf 738672807629848598) (lf 1409392645)) (node (lf 98967590576290) (lf 119857237147676) (lf 98967590576290) (lf 98967590576290)) (node (lf 7822338331541218279556) (lf 7517012008) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1053968771877191842) (lf 136347495825508) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 7527046280383705464964) (lf 10470088732) (lf 7969732118148251156512) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 105565599039546) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8634058124478159274122) (lf 8265042163909842763828) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503521126143398363182) (lf 693629114774667272) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 46732801187861) (lf 6711214091) (lf 828753597209968678) (lf 46732801187861)) (node (lf 1387139475112869908) (lf 15435874404) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14698569875) (lf 9150503897146556252218) (lf 14698569875) (lf 14698569875)) (node (lf 991297) (lf 6051198665889813790732) (lf 991297) (lf 991297))) (node (node (lf 121506572181645) (lf 1117002667811340360) (lf 121506572181645) (lf 121506572181645)) (node (lf 172627285393434) (lf 1116978477548732444) (lf 172627285393434) (lf 172627285393434)) (node (lf 136904298930391) (lf 8634085142770878251080) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162411) (lf 6789077440436839301140) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7231862348606289805445) (lf 3244383) (lf 828744800177422358) (lf 7231862348606289805445)) (node (lf 1035927981531652230) (lf 14630469672) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127008023044291) (lf 8633895976193365557292) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040911047) (lf 134703462613062) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187975) (lf 12482723851) (lf 882793493264105504) (lf 1187975)) (node (lf 11745452199) (lf 123158187999296) (lf 11745452199) (lf 11745452199)) (node (lf 130305886822541) (lf 7822257256844736544822) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 738665111048454152) (lf 679987) (lf 679987))) (node (node (lf 7822230220957683957892) (lf 94565516541963) (lf 828755795293700138) (lf 7822230220957683957892)) (node (lf 65424767508503) (lf 85769423487004) (lf 65424767508503) (lf 65424767508503)) (node (lf 117112149942421) (lf 8265042170506912530496) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293449) (lf 7231799293808627335180) (lf 3293449) (lf 3293449))) (node (node (lf 10671579287) (lf 1035944469373550603) (lf 10671579287) (lf 10671579287)) (node (lf 12550856879) (lf 819754091852234792) (lf 12550856879) (lf 12550856879)) (node (lf 121510733373595) (lf 1008918474234003532) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424565) (lf 6272631656766815633428) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548871) (lf 3227973) (lf 7231952420594004721684) (lf 548871)) (node (lf 1008911880453079184) (lf 126450683117579) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13356277955) (lf 1116998268757737512) (lf 13356277955) (lf 13356277955)) (node (lf 12913153249393756520526) (lf 8634058128869695373398) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 109960357789828) (lf 3539307) (lf 7305649328194964455450) (lf 109960357789828)) (node (lf 90068884532267569981440010) (lf 136350985551916) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119310502125765) (lf 963864885774172204) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925227) (lf 6789068426640514777096) (lf 1925227) (lf 1925227))) (node (node (lf 3288473609) (lf 1106020) (lf 7969786163542802956324) (lf 3288473609)) (node (lf 106114751783085) (lf 128656551526476) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714439) (lf 9150539923744552026166) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 7453277314084833198088) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590831888008332066826) (lf 1116994970222805003) (lf 7305793459875714990136) (lf 85232590831888008332066826)) (node (lf 16577388695) (lf 8264961085922410414108) (lf 16577388695) (lf 16577388695)) (node (lf 135804250415255) (lf 1008911876358930496) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227927) (lf 7231862344203410636812) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3457357) (lf 81370169344020) (lf 1204363)) (node (lf 1351717) (lf 136347495825419) (lf 1351717) (lf 1351717)) (node (lf 55531042021381) (lf 116554944118824) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101264032) (lf 9150639022727563657306) (lf 15101264032) (lf 15101264032))) (node (node (lf 81000834017453136398098442) (lf 3473785) (lf 7305793443383040573466) (lf 81000834017453136398098442)) (node (lf 1351106279510458380) (lf 105565330604086) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 99740291233317385788735498) (lf 819754094939258932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071985919098699946) (lf 7305586267904576503816) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1812127763) (lf 85771236016156) (lf 6789194543922755797030) (lf 1812127763)) (node (lf 12148170899) (lf 14362214486) (lf 12148170899) (lf 12148170899)) (node (lf 5839151171) (lf 864793390553235514) (lf 5839151171) (lf 5839151171)) (node (lf 16712130777) (lf 891787498379329544) (lf 16712130777) (lf 16712130777))) (node (node (lf 15944730714125) (lf 918844280247222283) (lf 909834882237677636) (lf 15944730714125)) (node (lf 136901614297269) (lf 8486457122796149047324) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287332425) (lf 7896161336625625464904) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277089) (lf 7305739392490930634764) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630683653) (lf 3211609) (lf 7231871356900223533078) (lf 4630683653)) (node (lf 98967590576260) (lf 128653330300956) (lf 98967590576260) (lf 98967590576260)) (node (lf 954875284611965060) (lf 6715425585324827770924) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1603336999258325028) (lf 1103463281961631756) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 139271) (lf 327691) (lf 7231871362397781671968) (lf 139271)) (node (lf 1062946280693858444) (lf 117660227125306) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 42336231399437) (lf 9150503893848021368884) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 6789122469836043321352) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182981059645553156100) (lf 128649974317067) (lf 7969876236634862157862) (lf 10182981059645553156100)) (node (lf 101716973740197) (lf 128658296356966) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972369429) (lf 9150566947541339553850) (lf 48933972369429) (lf 48933972369429)) (node (lf 3162371) (lf 6789068428839538032652) (lf 3162371) (lf 3162371))) (node (node (lf 990878240020267148) (lf 981896874993221643) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12550824091) (lf 819749693805658152) (lf 12550824091) (lf 12550824091)) (node (lf 136903762026697) (lf 1117002666804543560) (lf 136903762026697) (lf 136903762026697)) (node (lf 3309867) (lf 7231817312605183361044) (lf 3309867) (lf 3309867)))) (node (node (node (lf 319495) (lf 3514795) (lf 882787995705966614) (lf 319495)) (node (lf 22542605918217) (lf 15704342568) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 9150422824656682041388) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 5903588682303826657288) (lf 15503777959) (lf 15503777959))) (node (node (lf 1302667) (lf 12886040640) (lf 972865486348484640) (lf 1302667)) (node (lf 16040452263) (lf 12885819456) (lf 16040452263) (lf 16040452263)) (node (lf 1062970472097464460) (lf 7822284278442500816950) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007251) (lf 6272640657369000624136) (lf 2007251) (lf 2007251))) (node (node (lf 10256632915856606773254) (lf 864790093561856052) (lf 7231952435987167510576) (lf 10256632915856606773254)) (node (lf 11437512781245968695334) (lf 774704904525938716) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 121510330671253) (lf 900825486107148352) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244301) (lf 6789095450437302304780) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293661) (lf 1008923973335646294) (lf 53330676293661) (lf 53330676293661)) (node (lf 1532063) (lf 98963563118632) (lf 1532063) (lf 1532063)) (node (lf 120960977551514) (lf 1035940071998275660) (lf 120960977551514) (lf 120960977551514)) (node (lf 3359031) (lf 7305649324896429572116) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 7969822183543728963604) (lf 286739)) (node (lf 2885984291) (lf 9329049700) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 1008916274136809512) (lf 13624729795) (lf 13624729795)) (node (lf 12913148743045081579550) (lf 8634085150467459645526) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 221195) (lf 3342703) (lf 6789149501329412243482) (lf 221195)) (node (lf 129205167022243) (lf 109963242962996) (lf 129205167022243) (lf 129205167022243)) (node (lf 119310502125705) (lf 8634085127377715462188) (lf 119310502125705) (lf 119310502125705)) (node (lf 1630363545428901930) (lf 666607517010395144) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5436219409) (lf 15436177510) (lf 828752496758816804) (lf 5436219409)) (node (lf 97318457409680) (lf 119860995244116) (lf 97318457409680) (lf 97318457409680)) (node (lf 62127843418185) (lf 963870383332311094) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130791) (lf 7231952413996934955016) (lf 16712130791) (lf 16712130791))) (node (node (lf 102814874558611) (lf 954868683179196480) (lf 8781532985775163473976) (lf 102814874558611)) (node (lf 31339772813353) (lf 9150404801462079504412) (lf 31339772813353) (lf 31339772813353)) (node (lf 972895731106496662) (lf 105560633278528) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3162395) (lf 6494001588452941152268) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3211601) (lf 6272586621870053474326) (lf 1597587)) (node (lf 55528357437477) (lf 98966515908636) (lf 55528357437477) (lf 55528357437477)) (node (lf 112713432342723) (lf 117655261069352) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181475939) (lf 1117015860944076896) (lf 7181475939) (lf 7181475939))) (node (node (lf 112710479126669) (lf 3219847) (lf 909811793433018394) (lf 112710479126669)) (node (lf 97318390292621) (lf 117659958689846) (lf 97318390292621) (lf 97318390292621)) (node (lf 129206375243971) (lf 7379562419573154644020) (lf 129206375243971) (lf 129206375243971)) (node (lf 130307833036972) (lf 5903651732698609958920) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 14161191059) (lf 98965375057960) (lf 792724799251415078) (lf 14161191059)) (node (lf 12550824099) (lf 128657491050586) (lf 12550824099) (lf 12550824099)) (node (lf 14430150867) (lf 7896107285733515526202) (lf 14430150867) (lf 14430150867)) (node (lf 2007277) (lf 7969903241739952013320) (lf 2007277) (lf 2007277))) (node (node (lf 1279038238836817932) (lf 963880280480464968) (lf 972885277960503364) (lf 1279038238836817932)) (node (lf 1116998273120780468) (lf 8634040082585348653084) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12691792317210438565960) (lf 8634040106774604464200) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3211559) (lf 891789697402585100) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 6494019608349008805910) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 12080021544) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 7896017206044386557996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 1103483073708097556) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253963) (lf 11543863340) (lf 7305676353091263610912) (lf 253963)) (node (lf 7449485359) (lf 126456320278586) (lf 7449485359) (lf 7449485359)) (node (lf 1495237412451287052) (lf 9150566944242804670516) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584211025) (lf 7969714090555602108424) (lf 7584211025) (lf 7584211025))) (node (node (lf 99516339626117) (lf 864785695515344940) (lf 7969903258232626429990) (lf 99516339626117)) (node (lf 1098979476296319140) (lf 136355146301546) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1531272257522515988) (lf 102262098395194) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3252619) (lf 666609716033650700) (lf 3252619) (lf 3252619))) (node (node (lf 2214846487) (lf 1053954470104891403) (lf 2214846487) (lf 2214846487)) (node (lf 12953542839) (lf 954857684640038952) (lf 12953542839) (lf 12953542839)) (node (lf 1117015867454570708) (lf 1117002666804641864) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3506477) (lf 6051252713483388846100) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1368199) (lf 3457381) (lf 972859988790345750) (lf 1368199)) (node (lf 31339370061861) (lf 100067101294636) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535120453701) (lf 8633941012189639344172) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941383) (lf 6493884492663606050824) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433735) (lf 14228185172) (lf 7305658340891777351716) (lf 1433735)) (node (lf 35737416622125) (lf 117661166649416) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465227) (lf 7822320307239519846454) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 7305658325498614562824) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279781031942) (lf 98965375549492) (lf 7969822198936891752496) (lf 84023517546408279781031942)) (node (lf 101717107957927) (lf 6862999529118679597084) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 7896161332227578953792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162383) (lf 7969687071156861091852) (lf 3162383) (lf 3162383))) (node (node (lf 10625756967207516225552) (lf 1035947767908483083) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1581121) (lf 1053942375476805672) (lf 1581121) (lf 1581121)) (node (lf 14832853205) (lf 963886876006727764) (lf 14832853205) (lf 14832853205)) (node (lf 3178809) (lf 6494001592850987663380) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 7969876226739257507860) (lf 1106053)) (node (lf 12013838499) (lf 126451354222603) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 954875276826345512) (lf 15235375299) (lf 15235375299)) (node (lf 6510338129) (lf 1035945569556414550) (lf 6510338129) (lf 6510338129))) (node (node (lf 1269899) (lf 3424627) (lf 747682206847385626) (lf 1269899)) (node (lf 8633913990596238000266) (lf 119858847760436) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13490495625) (lf 1053936877919043628) (lf 13490495625) (lf 13490495625)) (node (lf 131407411962059) (lf 5682272789415183171592) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10805715081) (lf 1106032) (lf 8781532974780047196196) (lf 10805715081)) (node (lf 1466419) (lf 128657088397396) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 1008906379606097974) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023639) (lf 7969822176946659196936) (lf 2023639) (lf 2023639))) (node (node (lf 6862900449933387776138) (lf 105559827677195) (lf 891813887597920312) (lf 6862900449933387776138)) (node (lf 66524279136297) (lf 9150449837458353291292) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108003719927611542) (lf 1053947873438023744) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326235) (lf 7231889365801174908940) (lf 3326235) (lf 3326235)))) (node (node (node (lf 872488965) (lf 3342673) (lf 7305631311597431685142) (lf 872488965)) (node (lf 88253503491431971867082756) (lf 109961632350236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 112713432342661) (lf 123152013983784) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007363) (lf 1117015860944175200) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552835717) (lf 9060024331) (lf 6789140497428692369440) (lf 112711552835717)) (node (lf 97318390243469) (lf 126456051843126) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043708269824413548682) (lf 8486367063997741006900) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076833839) (lf 6789095448238279049224) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013756563) (lf 112155286634507) (lf 7305739406784581795878) (lf 12013756563)) (node (lf 31339638579237) (lf 126458870415456) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698602707) (lf 8486403096093294919738) (lf 14698602707) (lf 14698602707)) (node (lf 2023663) (lf 972852292611670024) (lf 2023663) (lf 2023663))) (node (node (lf 121506572230805) (lf 109957874253835) (lf 111056983294026) (lf 121506572230805)) (node (lf 136352328261812) (lf 1008892085954936860) (lf 136352328261812) (lf 136352328261812)) (node (lf 123709622509781) (lf 981894677446475848) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326247) (lf 972854491232206860) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 792716003158392854) (lf 13221601413)) (node (lf 127005875364007) (lf 13422362664) (lf 127005875364007) (lf 127005875364007)) (node (lf 118210990497987) (lf 9150395803058917769260) (lf 118210990497987) (lf 118210990497987)) (node (lf 16040911075) (lf 1103483074916057126) (lf 16040911075) (lf 16040911075))) (node (node (lf 647199) (lf 12080734260) (lf 7305739403486046912544) (lf 647199)) (node (lf 11879702699) (lf 112163071557696) (lf 11879702699) (lf 11879702699)) (node (lf 112713566560397) (lf 98963563511860) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 6789140484234552836104) (lf 974931) (lf 974931))) (node (node (lf 810733704834072708) (lf 94564711235595) (lf 6789194546121779052586) (lf 810733704834072708)) (node (lf 1098979476296204436) (lf 864776894657396764) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 121510599237843) (lf 1116994970223247418) (lf 121510599237843) (lf 121510599237843)) (node (lf 3178761) (lf 5682272791614206427148) (lf 3178761) (lf 3178761))) (node (node (lf 6375596055) (lf 1117004867103031372) (lf 6375596055) (lf 6375596055)) (node (lf 12953510047) (lf 1035922479140667432) (lf 12953510047) (lf 12953510047)) (node (lf 1794139) (lf 9150548943038434689100) (lf 1794139) (lf 1794139)) (node (lf 3244337) (lf 7305631310497920057364) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40134926016521) (lf 3408231) (lf 7231844337501482516506) (lf 40134926016521)) (node (lf 10920724719606218145828) (lf 112161729380396) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 44535120453641) (lf 8265042159511796252716) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870067985174806694) (lf 7453115184498247565320) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695919) (lf 14362001419) (lf 7305676355290286866468) (lf 1695919)) (node (lf 35737416605737) (lf 128656283091016) (lf 35737416605737) (lf 35737416605737)) (node (lf 5302214727) (lf 7822338321638029361206) (lf 5302214727) (lf 5302214727)) (node (lf 1108019663920054450) (lf 747672311242735624) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 963857191810515078) (lf 864791193073483830) (lf 882802289357127728) (lf 963857191810515078)) (node (lf 101717107859607) (lf 810733701544968220) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775720983) (lf 954868681635692608) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293455) (lf 7231844329804901122060) (lf 3293455) (lf 3293455))) (node (node (lf 106113677893777) (lf 1117012563684425818) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953526433) (lf 102262098051112) (lf 12953526433) (lf 12953526433)) (node (lf 15101305037) (lf 8634085149367948017748) (lf 15101305037) (lf 15101305037)) (node (lf 3440955) (lf 747678907372978196) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 6789194534027151147028) (lf 286725)) (node (lf 1008894837821505680) (lf 123152819290119) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4765294659) (lf 981890277923356712) (lf 4765294659) (lf 4765294659)) (node (lf 8265136760400524181660) (lf 1053958868554301524) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 79174032212100) (lf 3441003) (lf 6272631660065350516762) (lf 79174032212100)) (node (lf 58827831877675) (lf 126455380754476) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852041) (lf 954857686519414828) (lf 48933703852041) (lf 48933703852041)) (node (lf 16644882632) (lf 6051198663690790535176) (lf 16644882632) (lf 16644882632))) (node (node (lf 3288473613) (lf 15033491552) (lf 7305703376888051138596) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 123158993305676) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7449862223) (lf 8265096208204882935862) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 6789194527430081380360) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738724379) (lf 1053944576715079738) (lf 7969903263730184568880) (lf 50031738724379)) (node (lf 100617327796375) (lf 7084369465202851627036) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 8634058116775067467840) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277077) (lf 6125057699778824273932) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204359) (lf 3260747) (lf 909808493958610964) (lf 1204359)) (node (lf 12013887651) (lf 128652189499498) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 112157702848552) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101296856) (lf 119854284439642) (lf 15101296856) (lf 15101296856))) (node (node (lf 80999653353768227677749252) (lf 3375481) (lf 7305739400187512029210) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 12080513076) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 6863008549512073887796) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071986469458690218) (lf 6493929528659879837704) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1543675923) (lf 16644137080) (lf 972867685774458916) (lf 1543675923)) (node (lf 12282405043) (lf 14362116182) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 1116992771199991862) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 882780299124572168) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 1116998269764829248) (lf 891820483728162884) (lf 1286173)) (node (lf 11511056563710617616424) (lf 7896161312436369653788) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 53332287348809) (lf 8633995070778330677320) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178785) (lf 792710505600253964) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 7969732112650693017622) (lf 2483134469)) (node (lf 94569074278532) (lf 123155772080156) (lf 94569074278532) (lf 94569074278532)) (node (lf 918844288368394372) (lf 128650377510952) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 55531981545509) (lf 1053968764158951526) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7527046286980976582794) (lf 10469212171) (lf 738678306127511584) (lf 7527046286980976582794)) (node (lf 1062946280693907620) (lf 109963645616186) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1679437) (lf 900818889037381684) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 6051252706886319079432) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10182836931262867980292) (lf 9328951336) (lf 8781478932684030279718) (lf 10182836931262867980292)) (node (lf 11363446580124630417428) (lf 15704342628) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8043744303020015894674) (lf 954865383100809274) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 925793) (lf 6124985642184786214924) (lf 925793) (lf 925793))) (node (node (lf 720662262378037388) (lf 1117002666804314123) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 172627285327898) (lf 1053928082228723740) (lf 172627285327898) (lf 172627285327898)) (node (lf 136903762043081) (lf 1008916275210747976) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195179) (lf 6051225691885624573972) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1105927) (lf 3277151) (lf 7969822184643240591382) (lf 1105927)) (node (lf 8486322024707295297670) (lf 15033172008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023109831) (lf 819749697698054188) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 134704670638160) (lf 16040911015) (lf 16040911015))) (node (node (lf 1302673) (lf 12483387450) (lf 7969876233336327274528) (lf 1302673)) (node (lf 1433771) (lf 12885721152) (lf 1433771) (lf 1433771)) (node (lf 1062970472097464516) (lf 8264979114614571089974) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1666396739890462770) (lf 7969732104954111623176) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 954862087519248516) (lf 94567329038380) (lf 7969822195638356869162) (lf 954862087519248516)) (node (lf 30239992635415) (lf 1116978477548240924) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510599237829) (lf 900825485301841984) (lf 121510599237829) (lf 121510599237829)) (node (lf 3326217) (lf 6051225687487578062860) (lf 3326217) (lf 3326217))) (node (node (lf 1302683) (lf 1053958868151468043) (lf 1302683) (lf 1302683)) (node (lf 12550856863) (lf 864790088797028392) (lf 12550856863) (lf 12550856863)) (node (lf 120410684874907) (lf 9150593979034708475980) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473717) (lf 6493992585651732906004) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 7305739396888977145876) (lf 155659)) (node (lf 1008911880453062800) (lf 128649974808587) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13624713411) (lf 918844280247222312) (lf 13624713411) (lf 13624713411)) (node (lf 105784551419033653416149022) (lf 981902374027870294) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 109960827576454) (lf 3162479) (lf 7453223280784909303834) (lf 109960827576454)) (node (lf 102815948431523) (lf 100067638165556) (lf 102815948431523) (lf 102815948431523)) (node (lf 13490512069) (lf 981879284283686956) (lf 13490512069) (lf 13490512069)) (node (lf 61030076604459) (lf 7231790284410349322248) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957257) (lf 819211) (lf 792723700679311396) (lf 5435957257)) (node (lf 106114751766673) (lf 13691125836) (lf 106114751766673) (lf 106114751766673)) (node (lf 130855776895174) (lf 8265105215404137693238) (lf 130855776895174) (lf 130855776895174)) (node (lf 7986798647) (lf 792708306576998408) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590957989897410068490) (lf 1116994971498381370) (lf 7453367412465659838520) (lf 85232590957989897410068490)) (node (lf 9076626847213796245654) (lf 819740900799725596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 8634085138372831739968) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277079) (lf 7453223273088327909388) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3490125) (lf 5903651740395191353366) (lf 1335435)) (node (lf 55528357404707) (lf 136348770959472) (lf 55528357404707) (lf 55528357404707)) (node (lf 97926090784102505085681668) (lf 116555749425192) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709823844512) (lf 1117012562409291866) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 81000834017453136196747268) (lf 3506553) (lf 891797393983979546) (lf 81000834017453136196747268)) (node (lf 1351104630041640972) (lf 109963377180726) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 120410416455883) (lf 819754095744565300) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726093) (lf 675614716265152520) (lf 15906726093) (lf 15906726093))) (node (node (lf 10134659219) (lf 1116978477548142603) (lf 7231916401692590342182) (lf 10134659219)) (node (lf 12550856883) (lf 136353804124246) (lf 12550856883) (lf 12550856883)) (node (lf 5839151123) (lf 9150449853951027707962) (lf 5839151123) (lf 5839151123)) (node (lf 16712130745) (lf 7969885227341442498568) (lf 16712130745) (lf 16712130745))) (node (node (lf 18143888187405) (lf 954873077803057163) (lf 7969903274725300846660) (lf 18143888187405)) (node (lf 136902151184567) (lf 954848890426392604) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769429) (lf 8265096218100487585864) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326241) (lf 7453313345080875483148) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630814725) (lf 3227993) (lf 7305658333195195957270) (lf 4630814725)) (node (lf 30239724216359) (lf 10469900316) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 6862999537914772619308) (lf 1630279) (lf 1630279)) (node (lf 1603336999258325028) (lf 1103475376589717516) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 253969) (lf 1138728) (lf 7305658338692754096160) (lf 253969)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 954862084565925940) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 7231844327605877866504) (lf 16040911055) (lf 16040911055))) (node (node (lf 99516339626131) (lf 128652189450280) (lf 882796792738512934) (lf 99516339626131)) (node (lf 101716973740181) (lf 15435956326) (lf 101716973740181) (lf 101716973740181)) (node (lf 46734814781461) (lf 8634085135074296856634) (lf 46734814781461) (lf 46734814781461)) (node (lf 3187075) (lf 7231790286609372577804) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489035404) (lf 1008918473160097803) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12550758555) (lf 837764092583575592) (lf 12550758555) (lf 12550758555)) (node (lf 136904298930377) (lf 1035937872975020104) (lf 136904298930377) (lf 136904298930377)) (node (lf 3375405) (lf 7305604288900155785236) (lf 3375405) (lf 3375405)))) (node (node (node (lf 581639) (lf 3375461) (lf 891795194960723990) (lf 581639)) (node (lf 31339370061863) (lf 917544) (lf 31339370061863) (lf 31339370061863)) (node (lf 8486466157489772093574) (lf 7379562415175108132908) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143526599) (lf 6051162634893771505672) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433739) (lf 13422878792) (lf 6494001601647080685604) (lf 1433739)) (node (lf 1958063) (lf 136352327729216) (lf 1958063) (lf 1958063)) (node (lf 8707854107422429315212) (lf 8043645207327418089526) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007219) (lf 6494001586253917896712) (lf 2007219) (lf 2007219))) (node (node (lf 10256777031044682629126) (lf 98965375451188) (lf 7305739412282139934768) (lf 10256777031044682629126)) (node (lf 11437512781245968597014) (lf 774704905331245084) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9003002018649834406084) (lf 9150485886046581620800) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260685) (lf 7231817308207136849932) (lf 3260685) (lf 3260685))) (node (node (lf 10625612834976808796176) (lf 1035945568885194763) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1499311) (lf 837769590141796392) (lf 1499311) (lf 1499311)) (node (lf 990912328639266970) (lf 1053954470507790412) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3408183) (lf 7453223277486374420500) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548883) (lf 3260743) (lf 828743701605318676) (lf 548883)) (node (lf 2886000675) (lf 136347495727115) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 109957874253864) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 1008923971792142422) (lf 1843297) (lf 1843297))) (node (node (lf 352267) (lf 3482023) (lf 7231871359099246788634) (lf 352267)) (node (lf 6862972516324592599178) (lf 112162266251316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512009) (lf 1008900882047959084) (lf 13490512009) (lf 13490512009)) (node (lf 1630361895557480490) (lf 7969660047360073564168) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 9731940489) (lf 15704580202) (lf 7969822192339821985828) (lf 9731940489)) (node (lf 864788446912544912) (lf 123159530176596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 62128917192781) (lf 981884781841825846) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130775) (lf 7305739390291907379208) (lf 16712130775) (lf 16712130775))) (node (node (lf 120407060603027) (lf 954868679756480523) (lf 7453376419664914595896) (lf 120407060603027)) (node (lf 66524279136309) (lf 837755300114546716) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108004270019068054) (lf 1116998268758032448) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3195163) (lf 6789149493632830849036) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3244369) (lf 6789095455934860443670) (lf 1597603)) (node (lf 55528894308389) (lf 100066027552796) (lf 55528894308389) (lf 55528894308389)) (node (lf 117111478853827) (lf 1053962166686400552) (lf 117111478853827) (lf 117111478853827)) (node (lf 6778806307) (lf 1035951067114553440) (lf 6778806307) (lf 6778806307))) (node (node (lf 112711552868493) (lf 3416479) (lf 84668704227354) (lf 112711552868493)) (node (lf 130304007577771) (lf 119858981978166) (lf 130304007577771) (lf 130304007577771)) (node (lf 129207314784459) (lf 7822284277342989189172) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 6051225685288554807304) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 105562444922920) (lf 7969786164642314584102) (lf 10403111059)) (node (lf 12550824083) (lf 14630649946) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 8043681238323460374586) (lf 14698586323) (lf 14698586323)) (node (lf 2007261) (lf 909801897828368392) (lf 2007261) (lf 2007261))) (node (node (lf 88521223397525) (lf 1008916274136809479) (lf 972886377069412422) (lf 88521223397525)) (node (lf 1116998273120780468) (lf 963856089681149980) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12691900403601495457864) (lf 963880278936961096) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3227943) (lf 7969885229540465754124) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 6789194535126662774806) (lf 13221568645)) (node (lf 88859811120685952419553286) (lf 12214255656) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217821735768226848774) (lf 8264952087519248678956) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13208400242012121219142) (lf 1103490770692259866) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 385035) (lf 12080021511) (lf 6789194540624220913696) (lf 385035)) (node (lf 3154468903) (lf 12483166266) (lf 3154468903) (lf 3154468903)) (node (lf 1495239061920055308) (lf 1008905279289163828) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7584210993) (lf 6125057697579801018376) (lf 7584210993) (lf 7584210993))) (node (node (lf 117108525670533) (lf 864785690750451723) (lf 972868784883367974) (lf 117108525670533)) (node (lf 1098979476296319124) (lf 16643981424) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12544182333624451366932) (lf 1116994970223149114) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3318163) (lf 7969660049559096819724) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 112157702848523) (lf 6375612447) (lf 6375612447)) (node (lf 12953542831) (lf 963864884028997672) (lf 12953542831) (lf 12953542831)) (node (lf 1117012018962530504) (lf 954875278705459276) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3522861) (lf 6125039689778361270292) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1630343) (lf 3506533) (lf 6051252716781923729434) (lf 1630343)) (node (lf 26940786647049) (lf 102266124582956) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166964805) (lf 864785693971841068) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805726941351) (lf 6789032397843495747592) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695879) (lf 14227767307) (lf 747687703466000420) (lf 1695879)) (node (lf 35737416622121) (lf 119860189937736) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436465223) (lf 8043681236124437119030) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 7453232278088559411208) (lf 1859795) (lf 1859795))) (node (node (lf 118209782145171) (lf 1116991672695062580) (lf 828759094768107568) (lf 118209782145171)) (node (lf 101717107957911) (lf 7084360458003596869660) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834291348) (lf 8043735284817523802176) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211535) (lf 6051252709085342334988) (lf 3211535) (lf 3211535))) (node (node (lf 10625756967207516209168) (lf 1053962166686400523) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 35737953509409) (lf 100063074762792) (lf 35737953509409) (lf 35737953509409)) (node (lf 14832853197) (lf 9150548947436481200212) (lf 14832853197) (lf 14832853197)) (node (lf 3227961) (lf 6789149498030877360148) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1138821) (lf 3490121) (lf 882786897133862932) (lf 1138821)) (node (lf 15235063971) (lf 126453166243942) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 963882476215304232) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689952801) (lf 1053959968065929302) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1400971) (lf 3473779) (lf 6494019610548032061466) (lf 1400971)) (node (lf 8633913991695749628042) (lf 123157382692916) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14564270217) (lf 94565517000748) (lf 14564270217) (lf 14564270217)) (node (lf 131407411962027) (lf 5903633718300100444168) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 11879456905) (lf 917515) (lf 891802891542118436) (lf 11879456905)) (node (lf 3691421747) (lf 14227996756) (lf 3691421747) (lf 3691421747)) (node (lf 101553901283135817486237712) (lf 100063075139638) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023607) (lf 828737104535552008) (lf 2023607) (lf 2023607))) (node (node (lf 8043492070650799079562) (lf 1053947874981527616) (lf 909828285167910968) (lf 8043492070650799079562)) (node (lf 35737953542185) (lf 7822320292945868685340) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777753) (lf 9150639008433912496192) (lf 1777753) (lf 1777753)) (node (lf 3375389) (lf 7453250294686092181516) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3375445) (lf 6125057705276382412822) (lf 1409359877)) (node (lf 99517413499043) (lf 112160655638556) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111478853765) (lf 1053965465221333032) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007331) (lf 126451354222692) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552966797) (lf 117656804573195) (lf 7231862355198526914592) (lf 112711552966797)) (node (lf 130304007577765) (lf 128655075131446) (lf 130304007577765) (lf 130304007577765)) (node (lf 8634004080183119200394) (lf 8633941016587685855284) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503521126143666995278) (lf 7231817306008113594376) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14161240211) (lf 117656804573224) (lf 7453313359374526644262) (lf 14161240211)) (node (lf 29140480991253) (lf 128657893703776) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134467) (lf 8633977048683239768122) (lf 14430134467) (lf 14430134467)) (node (lf 2015470) (lf 5534689831825006821388) (lf 2015470) (lf 2015470))) (node (node (lf 121506572230797) (lf 1035937872303685643) (lf 972888576495386698) (lf 121506572230797)) (node (lf 1531963) (lf 9150593952646429409308) (lf 1531963) (lf 1531963)) (node (lf 119311441764553) (lf 9150566955237920948296) (lf 119311441764553) (lf 119311441764553)) (node (lf 3408169) (lf 76972122832908) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11074183301) (lf 3539291) (lf 7231952421693516349462) (lf 11074183301)) (node (lf 819750800901554310) (lf 13690830888) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127007083520195) (lf 8043600165833586163756) (lf 127007083520195) (lf 127007083520195)) (node (lf 15504007367) (lf 1103490772705525816) (lf 15504007367) (lf 15504007367))) (node (node (lf 647215) (lf 12214919222) (lf 7453313356075991760928) (lf 647215)) (node (lf 11879702695) (lf 116561118134336) (lf 11879702695) (lf 11879702695)) (node (lf 121509793849485) (lf 1053941276368257076) (lf 121509793849485) (lf 121509793849485)) (node (lf 974899) (lf 7231862342004387381256) (lf 974899) (lf 974899))) (node (node (lf 954848892909928580) (lf 1035922479140667403) (lf 7305703380186586021930) (lf 954848892909928580)) (node (lf 1499191) (lf 1008892084880736284) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 7527172407557188288576) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211529) (lf 6051207673089068548108) (lf 3211529) (lf 3211529))) (node (node (lf 10805829787) (lf 963886877550231636) (lf 10805829787) (lf 10805829787)) (node (lf 1581239) (lf 1053936877918584872) (lf 1581239) (lf 1581239)) (node (lf 52232909840411) (lf 9150566957436944203852) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309873) (lf 720657309608706068) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740061023700435124228) (lf 3457383) (lf 7305631313796454940698) (lf 9740061023700435124228)) (node (lf 10920724715757726105608) (lf 116559775957036) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 48933166964745) (lf 900814490990870572) (lf 48933166964745) (lf 48933166964745)) (node (lf 16711999689) (lf 630578719991365640) (lf 16711999689) (lf 16711999689))) (node (node (lf 7600842271574581133446) (lf 14362435670) (lf 7453250307880231714852) (lf 7600842271574581133446)) (node (lf 62125695672361) (lf 13422690376) (lf 62125695672361) (lf 62125695672361)) (node (lf 6375989323) (lf 918834386253217846) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 8781397851398063046664) (lf 2040053) (lf 2040053))) (node (node (lf 963870385950048390) (lf 100064618741814) (lf 7969876242132420296752) (lf 963870385950048390)) (node (lf 135802102669479) (lf 8486313007608072929308) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 9150539929242110165056) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 7305631306099873546252) (lf 3326223) (lf 3326223))) (node (node (lf 123705863938193) (lf 123152013983755) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953460897) (lf 1116994970222805032) (lf 12953460897) (lf 12953460897)) (node (lf 15101304989) (lf 1008922872280514644) (lf 15101304989) (lf 15101304989)) (node (lf 3473723) (lf 7969741118750436147220) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p38558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x95c070526985ae49a2996c813104722d4411532b813e0b7407f44c1814213023bac06901c21dd4459875d0106001c45b53298c3a1842955c0692651205607092ab02dd1de607087750ef222cc452875d102a4ca6040800908a5131605084c4a64f01d416f80fea64b120c28e5323810a4b340fa532181d64c7e07e8314a63b00f4055531b81d60c6298cc7610f914c5627a806908164c5298bc069262b11f422a531381c21de43b080828eff1dfc070531180d205ba987c0e701f20c52986c68f0959477e30f91dea6171d8441b475580d21d52936c77501c122de9368254913722dc44d86e6a61301a4136804100fd4ace3b087dca4cb499404252a98e9607c2940c61f0a451eee03492a910d21eec1298015000e4a02954c0690eca1e449594257a552095a943c0e1250e07d2983c0e701f20c62982c2a106214a3600d80e1251a1d423e6c8690f992036452880ca60704bc938481b900a206a980c3fb0631493e92792d6a54b4a9407052ff80b60ae410d82428eef1ddc07051df81c2148c8ef8774a5fb4b340f7529f84324a7a92ec07324b94bee0348103014e020497cc7610ed94bde29586090bc1497e03a925e8513025c14452f58f1a1eaa3e5c8910f954bce038805324b14b6603892d8a5e3048418c52ef907a20143b952ed81ce0c62975c2df06314b0604d811b057a4b023abc75710794ba655292e7963a051452652e585be097a971c7e70f83225c3e052e181ce03cc958525f85be497a96fc0330042092242bc8b710ad1df63be80e0908322dc42052dd86420d1296dc32107894b6608f92b0a5af0c841a152d5864a0f12931c11924c51e0e3c188b50ebd1ece08b87b2a5a7061c964527180e607a493852d187fa047410252c986424b223e2c8b30f89487e02a921ea59f085c32a82588f6f22943db52cd8f561d864528760a52b01b41389294a59701ac07092ab02e94b261a192c7a48a0f123fdc8b90ff51dae45a876aa58b1f6418452c38c9649d6373927510dd4b0602d80c08f8f22d43e352a9a5521eda95fc20108054ade03692b6a54b1dd445987688f67026c02880c08eb3206c3abc0e10eb21dfa3a7c7b30f761d3c3ab875d10324a9295ec77901c11d5607087750ef21d3c3aa875d102a4a969528082a577229440a52b98f7621a440c52b7842e095295ac40b0b061162953c06b254d4ace03f800502d91f6e05383070ed622d43ed52b180a6021a957c06b02d94ab60298088a54f4a9c070478d914a1e32955c78d255322943bc52a78ef6482c0b647df8eae1f7a952c00908a9498e04d81c124c51e264598788a54701ac020810b254301fc932c0e124ca1d7294fc2eb00ea0de412f529d91221e6a94dc8110f4d4a661fe8204a4fb49f43d9529783b205b294ac03f00fd4a4e45987b28f2f22d43cb5291859a4a3e04f82e704360a7a408c8b310214a3645a8776a5171e9c0f8528981c24a1e93287a6834302740d05285822e021a941c12f02f51e3e3c788910f714a060b6807f24ff1e2493ec8b30eb949ee0f7814724f31ea493bc8b50f0549d645c8898849b027c12652738eae1eea442c8b7110949c61bd817aa4df0b8408d8314a4db1eec07087570ef90936173829a848b0914011824ca4d7126c04641a5813a0692934c21704a5069609b81a4a4cf0c1c3ecc0e10fb249964598774a4c70164060526180ea0bac92fc21904bd49760f4817a811b01c4046525b80ea0bac10c8260a4b304740435257813a06923f9c701087618042b7475b8eb61fca922d2450ff5495638085c10e65494e11182250df948be302922ea4a302d4278524f91521f8e45b87e2a49b1c0c1938356a4971c6437f83af0e6549269018038a48f1bfc29a85c102b215c23f6c8b90fd9491645c87e0a48714a42aa489d913a1b9a421c8ab1085215642a88b90f3d490642e886d100148fe41f923d9172215291dc2010c5d48e62ff81caa46f178491ac6e710b222ac44e47a18f421f9645587e4a46700cc01a8644a463181405a81ff039548be0fe80b5039548b617382968a6714a4299922b885e006c40488b30e9948a62d192278a4e154a912c21d04360f4a911c3d3013e086c1738298a44301c408f8086a43f01c424f808ca43b078c103521b86a204cc0ae51dd882a477290cc0a10a1210542625217825e057290ac65f0df9484e0ae80330491484607580fb040d0226038811d0111483e0048005000213dc23d857f08a605bc906c817241722443c7520988d6481e32f86690df94816194835481ef03c407b8038a407087410f86fc8b2b1c842ca80770a1211aa900c0770a1211a28ffc1350a8d47f62fe84eca3f71bc437b8596a3f313d429051f7823a078410351f5823a47ce0388086a3e30474038849b011121864598860a3df04bc0af420f8bfa13c2104c20f01ce08228f6c6b30e7547ae37f87130e6547a634586850e2a1cca8f3c071023e022a8f2c071093a022a8f1c12108020c628f0c51d1022477e4598832a3bb028428484bc8b37166c3798594a3b71acc37691d98c0a1cea8ebc69b05d20a6a8eac221052d21c645b8870a3a71bb48e8c6b3239f17f439d51cd894a178a8e5c679238947268e48dff0b4a385a8e4c5a90b5e37d28e3c5390a7600e28e2c22105ca099a8e0c5a70a2647021cdc39b074a2fda8e1c5150a32379a8e0c4510911) (ReplayFast.packedGroup 6 0xcc0ae53f3807a120c267808127e34be405453ef8d5e1aaa9f6c6cb0e7d4fae938802123e54fa600f91f2a7cf07a417083fb06f60fca146c2d7042e025c03692bd0efa1edc3e6828ca7cb0b8c18a534b80e64d2a9f1c0f904094f86332846aa7bf0afc39d53dd87fe4f6e09093d0a7b30b6495e53d78bba063a9e7d3cf06214c061709300a7ab0cbc1e953d387fe0c629e8c2e106310f661ec80fea79f0b0439d53cd82be059c0998354a79718ec35553c98b7e14d43f953c7880e114a9e2c57902f94f0e01f807e8f531dac3d453c1a64a112297ec03d03564bf29dfc363252d4ef605381470f0a1db29ddd30b0a394ee696681f0a6f34de493453b7807a01fa9dac32107854ece26780a8a76318042b853af8e620eea9d6c62103e14eae2478468a753199423853a7869a09223c7c16f0f1e09629d2c7310d154e8e2068444a74300dc223539990da1dfc3ae881b27314e7e2438084a73b480c123539b8e62175a9ccc0830012114a9cbc6ff0e754bd630d857d03e24bd40b753958b0605d2945c86d25154e4e2a88148a72321a4361538fa6fa0fca146c253051a4e361af83bf07e54e2e20183f2a7130efc0c553878c021cea9c2c76101054e0e38186ff076d4e063a987e0a6ff0cec1af83b2a6fb0bbc39f531786f64c5a9bdc40708a94de63dc87f9074d4dde28680fea6eb10342478448a6e720cc28e5371891e48229b7c789252d4db63b08084a6871034224533b8d620b22999c7650fbe0c1e1848749060d4ac605392b10ed94cbe991873aa64b104c20886fca647016c16184e501894c760ed886ca4ff01fc93f9296a62f49c40c0813907a64c461f982ef261b1c7439f52fb85861cea967c05323e51f6e16982690fb54ae60b1860303951f6e083804705521f6a3bdc4970ef54ad695c8454a5631d8403f52a580d24c8a3edc0930fb522de04992a48a6701b445b425780da095a298c5310a65482603b9208a547045499d528189fa4cca3a7c06f0e9d49b60ea92a28b2b16542cb5213821e4c9245cc4f9250122d604c930c9167026499748ab80de4b3a452c4ff2569228e04992fa9143017c909416d83aa05b244ec0772685225e0ea9310912b13dc98b489381264c72041c069010501fe034807e810301a4040408580d202120c5c0950315094e03682528157024c05540af812602ba145c0970515063604a818c831f02540c7445580de1152053c093014d12a604c84a888a701bc229445980de116222bc06f08ad0966036825884ab01b412a417580d605d20b7c06b02dd05c6035817082e701ac0b944a78132129a255c099095502a604980a8815b024c056428d812e0a32256c0990959224603992b0911f22ac44e4873915621ca00dc8a50035213e452884e8fef22943fb4785914a1e12436c8b324d91d36459874c904322cc447480791662082401c80710051fae40387ea8faf201c3eb47c3900e1f0a3d2c8070f492176436885c908f21b4423482f90da20ba40fc86d103d1e8e43687a29113225c444487f912e21fa416c897105921d644b88748ea722e43a948839172220a43dc8b910f52016402889490d720144354853900a214a41ec8051079203e402880e90d321a444948679122219a428c89110a11fe644887f88f5b22443d64751916a1d42405c8b510151ec645a87b08dcf228c373489f91421b9a44cc89f0dcd1d4e44c86e680371d4c00d47518ea2006a3a6c74d00354bf6085806925f949a60369268a52f04b40359296a5cb01d497252d183c64b42923c603248d495638b9254a45b027c916521b80be486a25ec0a10979032604d80c8818b026c06243598e060d621adc70306b5472e03a91ca84bf01d412f44bf814212fa261c0a10985099e03a826684c701d4131426180ea0982132c07504c90a7e04f829e852f027c14b4299813e0a6214dc09f0535475604f91d4853b027c14e45718e0215c28ebc09f23ad11ae03b846a82f701cc0bd418180e606020c1c0730305023e038808e8187026c06140c181360302063c09b018d05fe039817e82fb01cc0be45778e0215da2b9c7010ae515be380856e8aeb1c042ba408b80e2022a1abc70306ad0d76381835c86ab1c0c1aa47338dfe1cca0cfc09d033d067604e819c834702740d1446d80ee11b2237c07708dd11a603b8468a40b1c0c9025201882a48028f3c05523cd47c602b91f0a38b01d48e2525980e6496297ed2fd00fd4dae0f0928380e64a0a991c621090e4c8a9b4c64100714d9e357873aa6cb0abc9b1c7e70fa7225c3e95295821a4a529b0c07303c205ea9afc6b3058d4cfe03981e1267d49660289258a6bb1acc273535b8e8e07d23cdc0950f3511c603b84708f37063c3cd828c8f971cc42ec479b8f961e6a786c26f1e194d661b187ba9e1b09cc7864829900a20a29abc7690f2b22cc3ca416d824e05b29aac03508954d4e3a481f4a6a3173c313534f84320bb499bc075266d4d3616f8314a697078407f5349806e112a9a3c219048d1dee0388055011503863bd80e0a50b01440389284a68b01548fa522180aa4882043c0290046021a952d2a501554d0e24b808aa67f4cfc0bd534180e605f499fc02124b1024602b8090a67b0b8c18c478791221e1a99dc47d26731b6428f53378cce098299ac8110eb94cce03480990eb24c52998c89b10f94cbe205930c84af)) (q (ReplayFast.packedGroup 6 0x23e446488e707620e44a8b92c7864a23744818345030e4b1aa8bc3b1014202742f685f312160c941c888dd068a1fa4423948b2a2e23faa97c02d003e057a34bc635050e129434b552d8aaa54ae1a295298fd6212295cc09b005a007c04e92b9038d421e04d809f013a3d9c84382a52111549e29b85eea7f703b49fd55258cba1bf2a91c09b013a41e47e481af1ed150fe04d801f013e00bc39d943f0595548614383c90d26547e44487feaa3b21d4324551b846a5232a8cc6350c95545e050809d0a7a17c2504c7430e822822a8ac09b013a41ec7b681af1f95544e381873aaa23085c3a6550f8142027429e85eeaa1b00f404092f91125542e38b87329ee706bc0d48f72aa131d044c54f85835a3e12616c2e50442098260ec2df2a0930466168c1d084e3042a83c7fb078508a611382290df9541610c8260a8031034a005503825a2052a80c4bf098a17dca4154ff813213fc43654fd8c36188479d54fb84da084c11e54f9870a05eaa7bc6190c2553d608d82b5018953ce0f383cf033953c609094ef83c603faa76c5fd09b61ceaa75c50d08dd53a616e8314a9cf0b7415994e584360a5aa71c1e3297553860f182e107fe0fcaa63c073298d537e29e89bea9bb18d432754db80c64f02a6cc4cb09923d3aa66d4cd077546b628a8427094a46b2a6bc7491c9153563a48e2ea9a7210c4435437a86e114aa68c6ad0d5e12f2a67c8530ecd53360f1820d0b8a532e10294c98bfe189aa63c0770b355316286873e86df04647aa436b86d61b7c1b754c3807a132c05454c18bbe129aa5fc05f02c552f633c826683170764096818aa9770b841f954b9821e13d440a5393809a4e4aa5bc09f05ce03faa5ad21923ba1abc3534783890a15443c18080a967049c0968f408f071e0c0a454b1827a495aa57c40d00ba1394225481580d6205298cd319051152b615294ab842e0a22a54c0630071529e31e87230df9529618786b3016e0b22a51c2d1042a0a8c14554a181fa03ac13080230115527e36c830aa93b162ca4dc1e5026e060aa3dc50928f552660f383cf05ce0fcaa4bc3cf2459525638c83ad0e65524e2de85c308895246160831b82360312189c31b01d20c4aa47c605017e073aa46c6330c95522e29385a10aa9522643d886ea58718cc961548784da14caa42c5fb0add520e29e85ea82cf04c40ce416182ce00840b054818a6e1fcaa3fc5370add51f62e59468a8f7105423554758a2a46c2226c64910e6221a221c443004a1132a37c7eb068551a62fa85370ae1518619483d2a8bf210443886490dc2154aa2ec5370ae93e7e194835a94431c942ce4a1d8a6a15ca50dc5350ae1283619383589403220c3e749f5a48a4b724f7c29307a527962fb84b70bd1274e2fc89bf833217aa4afc0950132515c2948859108615524a4c5370bd11a6e34d946114391a6e34d885b111220b4a348a010132024c35b89bf143627bc4e984d5129217ec4f2842b1419252634d885b11121adc4df8a1b143a28844a486b112bd27be50e9469140217f43578a2092931a6c42d87d30126025c15682ff129126fe04c80970d2924ae0ff81fb01fd230e0ac835a8d372874a348a0128de0264049809713de27d449589d328be17b42f486ed0de61cfc35b869b14361a544458627105e134c28a89bf0b9e517234dc1e705de51a450088c30132024c04b86cb0e761a6c7cf94530c55517e50e947528be1cfc34c8a218e824e5c5105479828a06d2a3bc7d7055d51d650e94610a1651ca495ca1d28c224ac2f484b7095e51ce17786d292571bcc39f82ef125612dc25786d2925751a450086f30e7e1adc292947313ca025404c8093012e17b4a3a8a1b0d2a221c446862b0c4e210c3d281eb0b3e154c21084e9037206cc49554758dda4d9aa39ca1d28be14dc2f487010e7e0bbc28586d30d321cea4f7d469140251bc04a809928ae178c4f2852b13de51c62de8626a8df025404c85f30bf627d4a2b89e4a8db0a4c353546b86420f22a34c7471439519e10d8298a8c702640499462a8cb026404b945aa8c7145c26954618e7e517e389945d8e822882a2dc6350d2d516628586d2a8af14a42f1545580da206495d9273257a004412a54538136046407f54518042090aa27c605245e03fc04d81caa89b10342468468a6634cc432c47a983de1ea4053544b80ba030aa24c35300be0922a23c76b10253e9e0878103021a3e9aa22c455266a020a0bac06b0b0622949068174a8871e243b45441835e029aa1fc703049150f631d86a4a87717fc0e75439808611e422a9437a66a0202a1ac5f30bfa067c01080c2a86701440615431826e4d82a17c53d0bd150b60f28137033950ae35984eea853029c3d481f0a84f04f4194819ca84b047c8f2c05723c9508e0f2817aa843111c22584990bea15c2a0fc53d0be617a2a0ec13103be06dc0ce541b848a091c1958356a833042402484cf0155505e0ce81a1027e17a2a0ac055093e022a9b4c64326d119d601a8133026a11c4337c66f0cea1bf2a09c6450df9504630087010e75503e301873aa81b1c7c39f438186ee0e0420cc419082e1bf2a05c81b08a549f693e8254a8130b8409083ff0621501e109930924fa094aa02c32706a9500e24a808aa803123c23553ff89f221b29fec2e106294fee016817aa7f301cc0f480fea7ef0b8408d8318a7eb) (q (ReplayFast.packedGroup 6 0x5f29abc10903b606b42ef93b326ae556aab7c5f9039d55b6203847708a555ae109956985b60952ab3c16302ba5596301856ea70b14749c288369a5b0144696526b80ae49aaab1c025005600c401b91c70ae55586286846aaabf0b9415b8314aabb103c25e555b825206b40c65543826a14dc0af5521a4a6097a91cc5df031d366603581dd0ef9362620e86fc9b0717dc257942e9a5b045c0454b9b8b86189a4d0c2030c5526060e5943b0262495a42dc50b0d3a107425f46df92564f2a36ec88910b51b6e38387090e161b7c36e86db0e861d043a29521111a200caa18d83130226841ef83db1a2e33a42f99483030a0f124d0cd8919e217cca4183e9030a0f146964981a61a0bbc4c089a11b32269467886cf0d920fc41f480ff1b3a34b41e183c5050e06140c38c77173602cc2ff892b0395260698682ef07be0f8c1ed8d21130225fc67486cf0d920f0c1e280ff1a460a1c0c281870406319c5c980b324715486a9095439a3a0f7c6c85521aa42360e68a83df1b05548698682ef2ab655741ef83e31a4226044bf86cf01fe548410193cb172554861ef83db19d25484aa1885eaabb556c98682ef0d6e26846cc89a519e21b3c36483f107d203fc6ce8d2d0d221a4c25284a3050e35c463b85fd016e1acc276555ba61a1adcaae83df1b323624364941f2ab63672aaed30d0d6e348468b86c9283e348caadc4a30d21548617786b707be0f8c1ed8d21130225fc67486cf0d9203fc0c38d232a421a4c8e68c670506529468055598fd622c43955557954229240a28b18aaab01d4130802f01fd48de1928187246d554e42a81b2aaa31c6c39f554f8a6a553639286fcaa97014c04655338b9a1fcaa96c6e3068d548e21495158c6a1922a68c6dd0dbe54b29e5c5ff0c554d5629e85e928f61672998c4270c9149f60f194b6a3fb1b842a7864ea27312dc27750a189a242764178876a1271c942c9444d8c6a11343484a1f865a054c1ad4a118c6a21bc441869093e71ae431c869092eb1acc05f82c892a700849aa49158142027c9e54371919e238c1b8891490fb3bc489d847922790dc684d88d511ce1a0c1b880ef005e097c43e897512a618cc31c8a1092eb1c4c341495390fa094439986850932173c2e689530d662444479890b11f2145c215914a92a70944387809b013e0b2c1168911291a21bc43d86590d72246a43ec2510e1e028404d809f0d621aac16586a90c6208b435b865910fa21c4a46891086e3028404f898112a6287c19282510e1e28541b886330d621c4c35487330d6e1a142e385cd266227cc29389e886e3285450f89530136027c513863906e221bca468649045a08dc16589750d660d544ec86f50856109c39989e90b9a270a1b8ca1f144e18e4387895304a21fb443d87530cb61c4c39986850b8e0dc42c089f2a06b44ac89f868f228d3dae31a8f5d8c9627f6a378878928f49f4041492d8d1e44e246ac8e711c6427449688d526e2232484d94d126e24fec4fe818723d6027404d8f5d014a00b400f85cb0b9e057c4a3862511e628ae050809b0062007c22484e893fb27f42f9890293fb54cc481492da13a4dc4471892d21364fec4b589311ed617f4515953313f928ae4b59371126203bc04f802f013a061c7e08a2b050e428481a836304be424a7e0c0a101361abc8fe4f6ba7f603bc050809b013e00bc04e89dd014a3dac1438a2b2a7e27f40c38f5d04ce18ec36486ac9ed7026c04f809d1ed6061ca9f89fc928f027404d8f5d2a4654541b189471f8128165028747144d552634295318b8e542a97ec1d325f9545e205928ca9a303bc504c02f04bd27e618a840292cf1714a85492d925a1d044c0492da136259c49695172a621c044fc873b0bf628224fcc7412a4e026c04e89f9030e53441438a270d5e2764052954b1ed953463a0809f013a5532496c9672a2e24b4a98909b27f654cca688741013e0274aa489f9144e061c143954da142552e1ce8952a9a31d0407880ef0142026c018809f005e02744ec89f9014a061c7b58f5d050e099c51386c90c76534435455498142026c35784ec925b259ca8b8a090bfa17cc4964f5d9eda3d741b18f68925b026c018801f013a1d0449689e913f227640c380a5089628542158f6e913f227caa3c8470aa5551630284ecaa87200c0c383c4aa833f647e581ab1e9954fe2f99532a137426ca9e892692cf1d044b3553d8e822482a9dc64b2a7321d43f35509aa12249aa9bc31f06894dc604d809d26e14fa62fd85bd14351b1628086c510d21df2817cfd503563d124b7c0e327d1251e0d7902e926b24d41198239128d24d649a823512dd54d611a9518aa67028404e85ecaa631d0449655178136027450493718bfe08040e5509ba1360ec495c820121394b1e31a82870d25427648587471241426e077802f04be00b41d8833927f603c4018801f02ba545c96388c926e2549c016801f0762057407191f3072203b446e88e7119e240c0c388ff213a54c484d95330b96081ca91509d919e038c00f91f3005e02748198e9d04da0924818509b81c6007c8f98391013a54c4a99909b0afa4272a99c26d259154c604d809d1cd606bc1fe8eb4a6e3170437f85350e2e28749b88598a58f2324a8b952707620e4447192c711cd549e050809d0bea549aa8bc3b12a62545c4715531919223740a288f8aa2f) (ReplayFast.packedGroup 6 0x3b0406180c1286a47b2468c1af020a02a245fc8d100e201dc07a86171e5a3cc448388bf2b1a01c403b80731d5a077427c80751dea019c1698115136a1dfa483c07700e2241c79780731d5a3cc40ee8f2d09f2049c94c820101ea03942de939b1d820254aee91e31e160454965835f29995776038807700ea3bd407a82d32b1b478c785539b80e201dc79681a700ea3bd423980f500ce06e473d8093008a0424acf8f232766478c3b48f0b05a621b294cc0f301ca4a62483c07700e6167cac647cb80e201dc0398ead0f96241a9abc02b003a17ecaf347cb80e201dc3e585791e2e4d5c2e59590a6af11cc9cd4ecf809a4d5a483cf310afa3cba3e5c07100ee3c5c2bc807100ee11cc48387cb1e5d27b630085350ae91f6e7678ed308ea3b422abc7db204a155c4f6807700e23c5c78a84751e355746a798ebcab9b11d475755039dea3bcc23a8ef8a7734ee403f50678e4216722abd0670aae120c4f680772b6d46ae15480aa8aaf155c4f687db08e601dc9d2918c91a303cc07295028aaf11f44f680772b6e27b423c847d203627b423c847311a21f6cae6858311f6155c8d548af8c1e21ac3c94557abba167c03b80730e4216742b087310aae248c42388af127d5736039905f2b931cc4ac8c92320471d0448e45578b3e009c00e81630bae23d41a790230e42155c29286fca3571cc4ae8515389c6139439d47578eae14824f6c9ed20cf1f6c812c73108e61a2a811c07700e61bdc378859ca04321243f5834a93db1f6c03b807113da15ac746900f08fa404a4f6c4732b3d277e3c989b590d6184a49fc6db0e55230637d86f50b391f6e3ed88d1298e01dc0148e65204223044f6893f204a26e44da91b721d6187c8a949b588e601dc03989b5090a121c8d3906f0ada15f44ef493f918227b4a63847300e224fc4da847f08f615ec23b89df0ada3c9a49fd4c700ea01cc01491ab08fa455c83a94490b06448c136893e93db03cc07281c3040d2306013801d0bfe17ec0af47db91a2419c73290210fb623044f6862701e60394a8191aa93db531c2398627120d230603b8071298e01cc7968f2f1d5a18642be862713d91f6e73294c700ee01ccac889b90fb6121c83791830afa408a3edc077137201cc01491b7230a41c427c827105a65124ae686270fb643ac30f88c124d95646a63807500e611fc23e915720ea56448c455c7821a09c4169886d102a1d74002807eab23160c811c271127d408603b95912b8e408c2439020ab8f11fc23e902aab2301dc03895c71d21419e46894c700ee01cc03891b520ce3c5c75495c91e39419ea63807700e6419c8cd906129fb15f447d5067a98e01cc23f90672373160c47d4e6580ee5794732847f08fa4682732d19b090e4662731ce650906398a8dac3fb2bbd46aea63807300e23b5479c8eb10c3e160c4f65025a98e01dc03980711da23cbca7e8ead0afa27b2468c47301ea4094ac091ab2b2246e423e847908fe46d446891a123c618ba8dad5e92369234681291ab2b2223448dc5407842e14ca7dec2390696399ea9c865091a311fc23c847d08e600ac00e80291cce46c48d091890e76512489184470d6613944688fbca56f0b5c95b51bb84da501a8dcd591235601dc8dd8487237156468d5959091a30aa446855e9805600742b695e78bfa1112af2c07700e23c5c78e847b1e35578e3db8254aaef09a4abb55e183aa07d2aedc02b003a1c042245591ab22563a8d5d1ab204a11cc038802b003a576c79d84752baa3caaaefc0f501ca0c62aeec027003a1c0c38081629e673ccc2668e7eabb701c48d580771e6146ae8d58479090601dc8dc51aba3564092aecc74511d1575e870847d21b94396871847d21c946ae239802b003a46ac23e95d5236546ae03b802b003a46acaeac56b0891574e9dc9308aba311cc34455cf84da44523edc0f301ca01dc103820d034e07041fa87db1f6d454ea2495cf2b9926e603b807522a626e48a855cda242121c88f502580ee573481255cf84da2502ae6d5cd08fa40b2ae6c0711d31572e3958753114d57262bf88faab8f3a5c23d8e94ab8b205c95d920b257a003c0b755c38c2e5602ae0c6f70de21662adfc70323b156f63f1834aab77180450d55b983aa41e2adbd1992b6b11e48c8507f857a091a7b8cf7120fe06b47bf4f71835e06a47b855b3917a21b2ad8c4b70d49540e1fe820c9d0b102c2534e6d83b2540a735ce6b1d0a39a40d58e829cd739ac73681ad1d6939ae0d781a91cd556be11c8650ab5b22ec40a55abab4e3c5aa22c019000e5112ad4c6330c91569e23e8483231956962fb9512ab470d8c75555a1a88e02a2acfc02b003a1122acec47d233940fe2bf903ea873101ca1c559b8ec621442db50f5a1ea09dc89849b980ee01d4038847b090e3bd24dac9b90b4216b44da49b99372168c4f65599846e27f2acbc26904da3c424fec9fd29194ace9598308ab2b0c7c11b8633291a1c3c93a4907920e23bc2d388faab27202c217559180ee01cc0388f3d1d6615fc798558f80e601dcac6c59b11f5562e1598310ab1317e439d5587aa524b72ac2c27104da440aac1c2711195560648e8747120d55fe03b80711e2e09b4889557d893e023aabdd1f32af3008c12f52ab8ec6205c23e92aaaaef0b4c29955758e9e0952ab9c6f70df608aaab8c13d02660722aadc1e50b16)))) (q (q (ReplayFast.packedGroup 6 0x142c17486a10da5420ea229574a0ff084c13582529f0b017c0b2442388463e1484150758bf615c2838cb49161e10ac58f504f824218b281ec3d30566488a607c42b0852303a72fc03d1cbd409608b94329f6f014c8f74f7585663cf610d82469d8314dc2f54eb18dfa4c94732c63f0071398e20484c9094d1ea606d80d103560a9c02387a89cc31994ab04e5f82064ac272cc13f0bce495a45fd0f504e222fa5bec11d2af92db6085807e96d350341f94b61826e49c25adc6af0c8212d43524b5996b22d6c5b4823716d92d6e119823516f92d665ac8b6104722d6a72bc03f021a01fa725c293058d26e637886eb0dee494c16f8260936b0ad402e80c09283025409681d925191d6604a806f0af6076c3ac956c9277047cabe4307811e0234075802508d105b632a9568809701cc025830702da24ec23f847d20e924ee03980711d6211ec75749078c0a073a462c6010ae922ee23a8f3a8f9706e40614307860e012eae4804a8ee314a42a94557842655da1fcc35f29310c1e239958102da0fe423e847f08f246c49ab804b0c5e155c18391888aaf01d4ac19156884706bc0d48f7487f30fe40b6857f2b1d0fe60b68071298e46e479e40678b961a2a025c16d0aae01cc038801d00520fe475481271e3613dc3b881dd0b061f2c7838067008a012c73b907f1db9019e03883f908e6155c0398ea91e3605b423a8f150ee2160c211878b24ee019cacf807100e63aa4093814301e603942a48149034e081c9f488fa8f9701c40398ea900ea3bc416981152b591dc61fc80711e3d108e1fc807102da155c0398ea9024e0c5c78f406787f201c478d816d09ee155c0398ea9024e3b3445d81d50226570c033878d084605ba033c07100e63aa40ea80751de2019c01387ab257a07c416b81a70352574478144238b063c7a1fcc3f900fa232a1fcc16d08fa155c239807700ea007401483f91cca56dc730914126124a5488a91732b3e159c9ef824687f31d743c4816d08fa155c0399065024e468c18bc1dd03ef160c0b7416d80ee1f2c0fb816d2b4e46620b6c55700e601dc0fb9061024e1f2c03a913d007e11cc00e80292332043c0b6875d0f024c24211911282db07dc3e5807300ee4184239816d07f246640879581233a077427c86251cbe1dc48b783ff062e1cea3b8c07700ea44f4033827105a656ca1fcc07300ee07dc830919b298e53f48ce41f782da1f2c03b8307204a07dc8c28487230507de812847303ee576c2ab87cb007e0fe4093877113724a543af927722a60394015801d018611140d388c48f8b51a4222477187f2049c086803f08e601dc4dc92950ebe1dac93b87710f8a3ed42438fb68f8b00ac00e87c5098e111a3e2c077005202a405581ad23560a84152908d292e43f23b8c01d0052108eacf82490a920cec0a543f980ee01cc838848720dd07de0b683fd0f9601dc0fb87312bb2248a18bc0f501ca00ac00e83170d66111a183c0f523c507de0fb8487090a469a0fbd1a9090646da0b6c7cb0aae01dc03a816d21ba433c0fb90d9060e108c16083f9057a430413680e5003a030c03b8e590e7624ec2ff89410a2643a21fcc423058201dc72c873b09c60fe2211c0f501ca0c52183c077007e3dfc081830708461db405382a101ea03941fd831088470c1c03b8073207a049c01f84730f0a05242a4959f07f3438c24190e8860f01dc7bf8073207a049c01f81a71ee2009c079819d077e03d4072807707f653cc86a930500ea01dc867821705ae040c049847300ce00ac00e82890f921f3400d87711126131c211844721c507de2ab807702da01d486787cb01e6009c94a82d30eba1f140fb81a7060e3dfc7b894f3033a43541df94ac860f155c3e5816d00ee07dc0d38075219e4a543b287df05a609c408680e5003a0304150830683ef01dc039903d024e01d486792950ebe49dc01f81490a9243a403b847300560074241844921c905b62ab87cb00ee01d4039810b120e05b44da81d5209e416cae192950ec61eb41fc81f6936b1f2c2ab807700ea01cc725915120de460c4da92949c971f2c2ab810b007e11cc03b807500e6120cae181f10f561d843c28e57252a413c72591489caf01dc039917b20b6392eacf8127118b15240a4416d920e1f2c0858557007e01dc0a180e500ea01cc4628e572b8605b472f913d20c25604ad381d5277217fca1d932f2afd05b672b95c30f96121c4838557021600fc23980671c96049c0ea83fb03e21eac3c2878d028e4dfc0b64e4b80ee01cc7254e5780ee46d48cc48c5920e23124dac1d502161d8c3d695c303e1241e3e58557021603cc072807700ea009c00e81a7035e06a448391511f6a42bc060819d05420efc4da92c1056a447c8b5930904260b5c98c49b5804e03cc0ce83bf00ee01d48a89183136a4a543ae87c529e652ac8b54e4ba74a41c2483c557034e1f2c2418907090e06bc03b84731c963eb49d28fb69c971f2c72580e5003a030c06086b301e6009c0cf85f700ee1374731873a9c97039400e80c301821acc0798027033e17dc23984e72bb61cea4dac077004e0b4c16b94f322bd241e0d481a700ee039400e8e571ee242b48a980c2917f09b488347cb80ee01c42ab8f170f9622fc76895811e5a185c038807700e63ab40ea812702de1e343d58e4b01e6039400e811303e2069c0d781a91cf6) (ReplayFast.packedGroup 6 0x57960308446abbf1c8437e553baa760d2aaeec7231d61576e2fa85372bb3018c02f8574aba321d4a8d55c98a52570e21495232a8f551c43b55b78a4e3842ad9c239046e2f42928c60524a156b6215923e9b4f10ac2148da6ab3f0e541a1558f80c61122ac6c42b28bd561621594cda99a21142a949c19ea2234e2c18f589063047c4e044d38e72134c469850b1061560e0bd859caaff0a0ca2d552baa56156aa3bd47710ed55de2158648aaeb1f9cab4c8752919556e18f870f0ea5553e18f8342a9fb1c8c1c754fb8a7a424aa7bc5e70df952b60cc94aca9e31c4c39f54df863e0e4c1a154d3863e0e4c11c834289ab135484e864ea99b21d4a8a54bd8e7e1adc3484d8988363622a20c23717b520aea20882aa95b17ac376873aa9571fac1a4549f8de617aaa3ec05b01851b963728558a8ef211c2ad546b883a1912a20c8730c9150d62a2819b0bd550ce11b948ca33705148cd54298856489aa11c4150a1212fa70ac5a51c29215642a945692bf05144af50dda1ba166aa10c71d0df94fce38a867c938b1c8433e48db814200e40ae88da930727144c18393009537fe6ff87470e8238026ffcdff0e86382a6c8cd910e921d146c9c74b1c7936466c987430e8236426c9cda10e8e364a670cce10e8a32fa9f5c2dd053d4f7e01a802502c54ee6444945aa7670094124539baa52154a9c2c7451b394dfe29f8038a6b317f49cb53578e2e164a922d24527694cbe2ac9319908e21da97ac71b0cf94ac637b86f10b254aae0f28137033d4a9645487e310820d143728554a547534c2aa52998c6a272a946d5bd11514a062a086fca47f14a4a2b923f0aa548e60a28a3a90ab2154a3c52298dd21cea07ac02901ea0a7a8fec30f0599478ea35924525ad35ee70387491af5475665b8749199d46e62149228997732ec3a4874b19b132ee65d8747198146d633e867f08d1363e6c7874b0e9238e26c7cd8f0e8e36728d5c43d09e1466e3f59536a30b32fc3a48cdea2d7077c07f5169828a291a8afc5ad0b5e374a89cc3970746295a7ecd0131fb2187c80b5021a042156a872c22105ca0a7a871c0e901ce0a7c019819c9eeb16b42d08af49cc71d1c7034e4b83be081a515c10f270926062ff8980944b018ca104a0f820a50a2505c1d725e9280e08792a48eb3140c3ac49ff821e4aaa4fbc11d011d27ce139935893cf0454a4f49e3821607c24f0c4f929ed05d60ee81748ceb143433a49d789f64a8a4eac10f250127463588e4a939f011c8d549c784e656124e0c2df2af526fe2fe8a2a937b076c91c49bb8bee44e24dcc7012a9d26d602094fa935f04249d949ad85c253c24d4c0452881267608493f29173044c45c48b58a0222d2459c4fd116522ae16c88aa914b01bc45248a3807a228a34ac5f90d290dd611183749337018c7ba499789ea398a4c9c11b1369234602288d092cb0b8c8f1496183c205f24aec1372ab5256e17694bc92b317e4a6f4957826e508a4a6c11f27d5251608f889c9127040c449494383ce068249ec661137124ce17291d4925345ac8b484791e09246626084bf0a6e236e207857491a7130425f8037083626fc14e48318e721cfc37983cf0bd520be32a90828d2b06642f644d38e7206642f586fb07a50ab604a809728d506ce48f88db03660ab404c809311a6185c34a84d509a614544948749105d1a5634a86b110621f5c3a48093012e255c157899c8d2b1a5448c49298856243a0d9c1b311a71d1c48441b391b61ce40d98626855f08e415741b38d2a24cc0d9890f0b3e1a541568099012610ac26a882b10e6210c2ad85530dc247f44e5823911a61ac44a641b38e720254049809713ce1ac44ad89e304720abc3ea87a30c5607ac10081b3125124ce34a82ad0132024c2e485cb126624f435889450a2a109c269882b10e6250a4a2c741138d250e3288239139d24f63a08a1692671d04514482f8e72266c4c989970f9f1724313469b84024f2a34ac099012e1a5415680990126222c41784d30a2a135421087490e82518c44687a50e72025434d89c7142e26a4505842b13d617242bb862f028608040da892e8d370264049888b105e134c28a84d528c6221c439869b0c4e27fc31a89cb12851a6e34d89ff137610ac2e689e08d37173c2e589bd085626ba156c9330126025c4e886b30d5e25745098a0f0d360ab417f89448d37026404b87cf11061a5634a89f30d6e554434d49338126025c499893d13ae1abc512896528ca08e4a3b888c927b1acc4eb493392b224cc358893c92b32584049809704720abc3e7888328ca2754319869b0e82256433f89ad0d5e27024eac097012608e415790e30fa1256651486af13b524ce4ac86af1265273e3a08968939708dc32549619396258435886af12b125864e58960939b1ce48724961926624f635989d528ca18d444388730c9608dc49e493392c2519431a888710e6192c11b89329397025404c8093012e08e415787d10f9e1f94439923d1106192c32894650dc21b8c21485e306921d043a3814313961abc51489e713ee51f450149cb939a272c4e7947d13b543f638990f58b961cca872c56f0de61cca871c8730c954376849936aa1b31d1c4b950d58b7e15ba867c2df04c909fe11a827f291a21c43df47798ef2000c009943686eb0dd413150c18432098a857c75d010142b61fe94cca11b)) (q (ReplayFast.packedGroup 6 0x744b684d32db2154c64783e9133e328c6cf8df11a4a10ac9cd94d2933f18d491f8d73190a37744cf8d02991f37dc6448e091afe18d44cf83e91a19154e00e896d09a65abc2ff897d0aa6288e381966c932310a46d54553999a48fc67044d389a638b46fd8c911c22377c31a85270856154c42288750c9e08d461d496dad5e17fc35a939691331cc482f401d803a25b4b6c89910e06266444c874907d2269a4f8c635133d269e7248ca51c464a8c69386352d41267e388969f29a52266b57962912da5b644c88703133231e46cf8d85047218d41f48cf3134e1c4418f889910ea52346cd83eb2db52666661874919c526464b696d909a65abc0ca96632cf61bf41f483eb0c62264419d89990e9232946938e232d424a8a4ccc6312c5231e467989a71b0a08e4388831f11325b7443a948d1b3526464be96af032a134cb31967b12da5b644c889958e922d5a4c8c6fd0c625abc1f583e9030a58a42ff8da1134e367c66196d72daa5b74b0a8d9b24061ae41ad94cd2cea06ecb48497d9afe1d24705496d89a6258ea6a8d8a92ab3464b5095f0803b134cb5781950dfe0fa4b31967b0dfa0fac6478995003a0cec4b689550e92258c4f88a232d5625fa4aac955133e25f4b55899892db1bfc1f484d32c525abcb6b96dd0056191401184492da10076294801d0e925b3c66f96af07d25b3c01595c3198d00ae2e79668803b1bfc37e801d2d9e330465b8cbe803b00a400e802b12da191433f96d313220e440254cb78a521bfc37e86312d5e0fac0c296292d9e5b74b6f8cbc932b323cb57819509a61bfcb31967b07d232dc4ca8c71990e1d246384995ad5e065426996632cf61bf43188239132a35e63a48d0b270237d24cad6af2c52065426996632cf61bf431883eb132a33b46ba8711063e14acb6e88992ad235e265bccb70e925b3c6674cb7ad9e32da647d6af032a134c37f96632cf60fa46bb8df91a2e33bc11c8c730e92323a68bcd870e9238aa677ccef0e92383cb518d1699df33bcb518d809bf3134c6fc87492d9e334a6fcc4d32d9e32e26bbcd770e9237e24c1c983134d5b7e35c94cd2cea108425194acadbb5abcb6dc73f27961b3c49556d98a5214ac6fb56d7a64a1074a5656d582aa5962b69c24706a95b3e38184d32d5e5b3c1ad9203048e009403196d1a95a589426256cf836e4f2ab3dc6f30a8e4c9420d94ad8bfe13a40dc93ca89a75abcb1485ff033257a41f68695295a0fac01484d3246259ec07f56cd8c0615c236ec6dd23995ab6b568342ad971c8437e8e658c7a3992b64c83f0aa957b6af68038ad8f10e42ba56c5806e091a758c7211d610e4e6c583931a315a0e2df8a1a99935a0c66456c38a7e529ab60d27529195afe977851ca547338ca698d26a4470ca491183d306b60a0c0a192a28a1f1b3c28756bd8e9631e2b5dc5a516495a3643888412a325a342aa56b987764812b5bcb3b2d6b1d1c5a456b3aa521562b21d6430fc15ac621584291b515abe1ed96a8ad5b54e4a6e56ab84725a8a7aec7130e660e447ae56a3863e18d429387112d455aa6b049604ad4f4c64a6e568f875a5a3aa6fc0e110ce183a0cac03303294e0611c831f0a561c449c094dead4b08e418f96a38ea621bca8c56a18e225a7e18f9380ad3b02ec483569b8852227ab4cc31f0e22223ab4bc01b0a0220942535695903e21dab49c5c114355a4621084a309d15a3e0ac8356ad1b050c116835aad17180cafd52a3a5465a22b07d60f07260e7c52b56898c6a1a4ab43c7d710f15a1611a8a54ad0710a43b8568184723daa13fc25104fd59fe08e81ceacfb18e438786b90cb3094432c567b895e17b2b3cc0230066058ab3bc4610b3559d6a2b86dd0d2159ce01b8546ace34b3c250566f8ab24c64a8a566d8d6a1ceab35c5d3236155fe43b881f091548fe252842b0ee248fc4228185111255fc1e956698e265802b33c3b32a61598eaf483d30066598ab32c41908e1598e01b854704515986215965f8ee2597698c8650acb7050c2cf8554ac8b0ca41d89644acb30eec1ab44d18a2a1342b2bc1c90396595602c8162aca71d245a056518e1a149c44f563fac7e2bcab20d64115f1593e35b94f0ac9b04ec0bf564b8a7e5082b24c53f0df9591e93b8812ac8b488c1aa5643a47a1782b20c5a3164958fe2d38b12ab3f0c7c119959eac4701740e64cdbac46336a66cc74319b158f635b873eac77582c5a15235a46a4732b1cc3df1b2158de29491ccac6b008c01b8444ac6716bc2d88af8ac630bfc15543a187420e8c52d562f96862c042d68b20ac5b0e7c538562b809623bab14c09d005e57a2b13c4c12c4b142ca7856238e8e338a66cc74119b1588631c86b90d25587e38587091951587654f85a91535586e1fe81ceac3314d4a10561781c603b410692b8ac2b584c01c8195832a57a2b09c335066e00e2b08c09d01360732a5cc0992971583e556839514b5583610681caac171d1c5ab56098e961d1c576560785ba0a62b02cb412c071d24572560187661ccaaffc741168157f61198342abf714d42e0856eabf3143423455f780720cd47585045a08a160c88f55f5881e130a9abc53526ad57ce02c80c0a88308e4a2053578b824d5aaf8cc911b16534c68c4c43981a1d2c62155ef806a00940ae55ed8e4618fc37e55eb82360302af4c3d305ce0a62af3c2711e35) (q (ReplayFast.packedGroup 6 0x15841ad546d8d6251b26efc6791bbd5a1e2fe935093ff13dc4ff49e785aa279a670c0bf19c1134e2fe84d2934f17e44d349cf820e273a4ddc6af137526a608289a8acf717cca4141978bf2065aa3fc5f528fd574e0978960a8e317eca3846c581321b1298bc1e9262d571608595d289d701acae244e989d61ce427456758caa4ad40b6566d83aa4e6aa1bc483008602023dcc7b90ec601fc0038254912f27fc23e920b112e005c00294369cdb02547365669861e0c3407f5663aab24b72b2fc5f30c555926389937cac8b014c045563f90e21942b16c14525b958a60308444ac2b0cb41ab560d840657c2b00c4af0bd157c61f183e101fd575e16682cb061a0a7a8fec0b323f93ea604e809b1f5113be04d80a109dd572604e80a10bdd571e0bb838eab6f37c472f40c5822e0312aa6c7970ebd45862fc9160aa1f0804a1d54ad8a6e14ec92b54a783be495a940c1cf039604c4a5f523f80c2058a8b0d50f19be00e2691c53f083d345e39296488743348c91f83a11a2d442619394a685570a1c1554eb18a6a3ac2880c3bd220543fe3909280a1f73e3c88482a521fd3e6e8ae90fb05523e6a7d4c0e301da58327d1c0a129593e4e7c991611f520a9c8864f939f260a8c1548fa29f273e4c152910087b337c4aa64197832e0f62aa6c53d2a9955a616e8296aa8b0a1c1e154dd80ae0232a6bc1e502f926be02489aea9ab086c14e54d386520d5aa28c1e724ad461e0199450a2ab455479a8271230d52b62078038a85705bc007886ca737049c0b7538585ce0a7a9c0c68f0515106e20d84bca6ef0e3c0f4817c9e3b3c748ba827122854a8e1758260a47f0e845494191832207240f08140a477160c7365223864e55328c1cf0f22fa11e48c151d5abae3b3266fc5450bf2337c2f584bf032e03da8c2d6d92b6e37ea8b3c1930bd5445e01f80809aeb103470749c79aea3b744e390f0a15b08cc13e506d84664b5a835c38f1eeb04ec37e4eaba2ea445c15191669cbf1c949404e2d829e00e2708c3bb06a9383e195832d007137c61988df09bf30ddc37e4df58b1a161c37e4d878a7a337a6bacd871ae937c619980389bbf0bb41304ddd95e616bc57c4d9d80da571a6cdc35d06b60c9c1dd4d8784ee09a47784d8182b20d7265bccb715dd35ee30191c7007205442b84d79817e55126bbcf752c7d35d689689c71e0d1de603787789a472aa4b168aee9a2f0e9452a4d0d95de2b0c1cc8a7099df17e40c985ee944305e45104cedac1e2952675c5ff272d339e09981350df9338e358873a99c31814a154cdf8bf217a266ac321063e339a664c20d038d331e3989190998724ac07f80b313010f662a285ea87af0f5c1ec4cc18e82472265fc5ff0e7532f656f8adb0b462b8265bcadf0b4a2b8265acb150b4a2c8a648c543097d323e66885ab198d322e6458b208b6316c45894195805a0652645cb010b462cba00ed6af003a167ca644c7f932a2bba63bce67068531d68368eab08fa41aa639c39514e131beb578c678bfe48ea62fc83d0a3d30c6393868a93e31d049c249a7833217ba4cfc2a91cbd264636c8756930707ec9e5401d803a25f24b6c40d08d9258e31a869092ab1724345401dad5e00742e48066803b5abc34d801c911b149c6184553863e5a021f5c8a90e55007619b801c87271d143a08c76866f1d043a28aec805710ac4c8401d803a00ac37796af0bfe59b41ed96af07260cbc19483370dea1bec98683eb07da0f3491885ff032a05ec5cd859d111a4dda1c9cc73065e0ca437d89d312c626641c9863512aa5b642a98aee92ab38442938954872737dc6448e091a1a35fc6fd852b13e1065600f81632c2100ae01596af065e328a015c02b2d5e0cbc19486f50df6274c1ed83931af6461468b819519421d2463a4195847206546e88d231b3a10a4a6995290ee106563a48d6b0852597a015c33700560f344d3402b805606521c9c5cf2c0100ae31a96af065e0ca418e86fb13a600ac1c9852912da260c3a48c8d18fe267c633496d92da08e4637842918be31c63a48afe98bf358cb518cea92db14a431a896d19a2331c657899f8e225a6a4b6c7492b8632d21c9c6350726322c62f8c7b0a4e1c4493a952287270e4c11c8cee872732e43a48cd2832b0cbc194819518e235dc31a91d51af235d4676852b133d065637d89d2803b06544b6801d07b6258a00ecc8f032a00744b683db2d5e0e4c2ff8b9a87275abc4ac83e9072614a491f95c31b550e4e2ff8a230725323e0ca8c8e99034bbc2904195832a0072639c69b2d5d31beb538770930731ccae48c6e92fb5324b5749778bfe18a20cad6af07d20f6c651819512c7535c6cf4195ad5e4c3435b83db0bfe2e6c1f48ca312fa25644b183930a520654ae18c80911b260c4bb41958c6a5abc0ca81852cea128c4468771108a21d4a6e82391331223621094ac832b0654b5785ff2bd20f4c011828302c65a240e68887111a028c42187d7055e33221c9cc9119aa34646df823907260c7c21496ac92c72564b5783e919460f6c98686b712c614a491193cb03fe06dc8568356994717fc2e289670c5207fc8564c8f92da2c824cfc711133d321629394cc85635a1c15849a7ad5e08042ff96452cad267e31a96a489a7173c317401dad5e1a6c269801c8aa70cec3a489a689a71c4c269874915dd134e3898b56803b) (ReplayFast.packedGroup 6 0x4e1e1759520910f57fc5a1867f15f21bfc2458b3b0d6e1b2459f863512c6221c439952326622c5c9c38b06a893339c01c490b8e020e3c0f4906b137205f22c0c5811681122e24586b315061abc59f8b411676299c11a82ff2a3221e43eb82ab15a20f6cb01481d84520a622c0c3b12c05122e5a08b3b0e362c1c2458b17085651242c08af9088651d428a890b103a167c399966b167e52f4bb5c6650e7d59ae5338735167618ec35886fd150608d4bb9834d048920762458b3b160e2c5c215858108862d0457c8515121651d4a2f881d0912113ca5e969092172c5c485966a8b0357fc2c054bda8922cec583848b162e10ac39c87350e36545443788830e7e1674a5e81e9006a18f4a7c964aa97b1a345838b3b0d6e1b3c4b184bf094a17a4598544996762c1c2458b1708561c6ca24853d16625aec59f8635094a5454437888329795aee364930ca8eb2d0c59d8b07162e10ac5a08af9088658cc2ed9474ad235da459f54498a4a2cec583848b162e10ac88f8b3f299a242eb2096bb0b0319fc5a1448b8b022a7c245853716622c1c59d871b223e2cfc31a84a5297a2cec31a888710e6272c5334581891614dc59886fb0a4a2c1c59d890b2b0216040ad8159238e291c88f8b3f0d6a1294aa886b712c6222c42e91cd030a061c568828f07a5447e38d86c90e7d16062c086fb0e7215dc1ad80632aa2471c364823f0d69160629d85390df61bdc38d96912aa21b2435a823f048200e2245cb412ed65dc45838739168219fc57c8515091601840318571223e160454f511f96765de4bbd448baee219fc9d08b0716822be428a87390e6a2cec38d8447006a1034992848b0b3e1ccc2b89449069e299caa58a9f046e4176772847f223d122e5a0867f15f2145421087392eee15c42e08b252efa0c9c0bf848b045a1606398835c89170c9c55c8711063a2cec328886f10ee207c244848b0e620d745338247057e1ac459f86350ea61604832827b20b95df65a08af90a2a2cec54f977904925dee398911514ce0e541cf8ab907be2b92bbcc23714cd5dde59d871b0ad61ccca24834f14ce448c11b8a9ea743008c9d057718e721cd45a08b3b0e3615bc2ba97710c7e480c37e832b153e1d045a185cd2eee5104bb957718e7215bc2ba8b3b2ee25dd4bbbc6b1167e18d42cf8b071682173457c84270a2a4cc443b8731103e4644533954b0912122c227827904f65dcc15f9182aeeb5dac5a057718e7215d42b78b4116762a0cbb8815902ae2a7c12582392ee619fcbb55773960e2d0457c84270a2a4462bb8ca83160e2d0452380a50e822d0c2e68af9084e14547d9976f80b203228b4c7710ab62cc42fc9168aedb0474103576b8e822d0a8bfc48322fd56deadb8038aed31b24a7857678a7a106abb2c06900d601bc756576383b2074c74f41f38c3e07cabb0c069021a0b44070575f8e72072abaec7010bea1ceabadc5f30bfe067abacc73905915bd630196f4818b01440625753a7d217ec2de94f780c215ba83dd4f707a532b6ba98cad035a41eababc131026a17aabaac6030ae9435629a90d4aea706bc6564f69835e06a47b457518966107aba7c21907125d36175825e905f1414417569b8206020ab3ac2e9053d41f63878fe184a25a6a7eec6010aed3f6e7ed81ad03523df27edcf6f035e41f27e7cfcf1ea13f5e7e48f469fa73d5c7e981ab1fc13f367e681ab1fb53f3e7ee81ab1f9d3f267e481ab1fad3db67a78f471ea21414109840708ee59d2656cf7b03523db2631c7411889286650c8cad0466318a50cc237046a31324bdca1912d608e44bd4a09941203faba5c35308055cbe020972eae93010404048a186a62282ba3c031088d5d16096816eae87339c0ae5741a4065122b9fc12d03195cf61148296ae77079c1e79416ae7307540f7573784424cdab9ac22924595cce33086fcaabf557c39d5731888e00d40ae572f84ee01fab96c03d01015cae0528a8cae530674b91c0212e455c9e62d92dd18d55c9627d85051f691f6616a87d913cd5c8e01a8446ae4300dc01a83392649499e04b82d10546499a407c80f0ee55c7e3588ceaa75b044c9d6571d84420b9412f56e7adce099409d80f902f55c6e08f92eaa9af04dca6b571980a6058ab8bc509082a11c2b8ac245268e5c4e19383ab00be0d5ab88d45508aa5c3e00980190a655c3657081ed14855c2e28386c6ae1317cc2f55707825e05fab82c2ed04c95c0e0f48180ae030514a9b52b3821a4acc041534980c64d2412556ff92ae1672b7ec6f70bd55bee0ac9468a2131c0c88456f98d5e4e5ab47c3272d1d5bde30084f0adeb471c2b756f38d4e0a0c9da56f18a821662b77c3ab24995bb61d59404a483018c7d145e1a4821782b75c1df03395ba63598312a673045499c531380d24c4ab73d25304c55b9633694008487090ca69922cadc700fc09481a902160dfe0c6954d01010dd61ba84712cca00dc1bf8262adc30d8c1399268adbf07742be939aadbb140cab656db89ee15fcab656d989fa102c22949e38c36075c4f14783807e1e0a9cac1dd27295b5e20384772dab15442174ec18bea3b02b69d5372da354a4a4556cf821a020ab56c76301015aae31d946cad4f482c0b749d38de6274ab52c6a1097d5a8e0c392f683df042c0f792cd01015a8618e8752ad3f160c44b569b864a0db2b48c7010dfa))))) (q (q (q (ReplayFast.packedGroup 6 0x4aec93992bd04a607740ed835f1e7e50c47a056d7afda01bc7a5811504ee0104041875d10224a4cb6b8f4705a6084cbea82531eb60d7c2858f591ea653fcb6c81dd03b615e479f949b1e815b5ebf68f4b022a09dc02080830ece20f43b287df0eba2044c00865330063d6c2858f591ea65b642c18f3f07125b5ac01cf4b04ee045416a86d9185a0c241518f48b00313cc08a93151ea6142c7ad86d90c3b1874291494183063cfa11ec4fb1eb5021e04380eb092e00dc336846a82e3140c7ac4015b0023d1c169811d00de2df48f28f571e9e101c00a8f4d268a47d47a2803b042609a47aa84f7022a5b6c4a0881310323d043e387b124e6094c1af823d07fa52647a4401585a609bc1b18f552db6205c40c920b24e605c400a8252b0035fe47ad811d05da199cbffc08704c15fe6bff97f91e955ffea128b7d1eae04749108f452ffe0b7c9e957ff889e3d1c7b6826b1e9a10049ed57f9823a47947a797f50a0a2df40478f5708e655b47aa92bb0db2045441b97f8affb03f4bfdc3ff25e15fe629186191eb15fdeb6c97f58af2234c79f97f383c24d02bf8c02101115fbe0878082afdb11f423d84751cd23d5c8f88f4ea5db0a8c13483088c3b11f4282889508ae18743058f5885cb0b949764e5986be0f741ff83d51e8639640ea94b3255d5fae20584091ea23d3cbf4c4910121562e07582e72b15501e04b9406afcf0d7cbf2cf492fc752647a057e184d25f7e7a28f552fbb195428281150db25f54734921f268a3d5c7a197bd08f620dc95d84572fb715ec7ac57d98caa141495d87b708aa00640b657d788e60232beac11505b609c4be9c47d105d5f46169806d0a661df49628211042e21a41508f490d82525c916868d079657a2be7c6c1098e1a3425f4947800600444a357cd8922022a9b0d71d1e91187600982d50db2045427b806f0efe20f4291861d1eb125364a68f4326c25c9609b92b59e82479e0ed8f58929b074c4ab8f409157584423994251e9e125c7a897250caa101c95a809705b61954455850523ce25347a651e786be4cfc7a194251e9e101c036826b1e8a479c2398f5508aa044c95d97cba57a0a260eb8f58847b0854151823d051227d64fa92daaa4b198ca925633891e3982b17c0b3039d3ca6b178f2908fa46c2b17c47508f23ce26eed62f1bba58cc2d98b16a18f188430c90c6af93290452385af14a15f1e1aa924d2d7b017c0af4a0f8356011c30f8a0eaa835af464c4cad995a5502be2c5890b0a1bf27b1d7c5054e0a8c7b157c59ebe0a9482157c38b221bf20bcc1792f831c942cb4a3394fe28cc0a28a72a2cf17e48b35027af82409c2668f54af83133c2648f52af7f07542bf8172af7b13dc310847b0a455eee031844aaa1b040ca86416580b20592bdcc835104612a2bdbc35f11555ed652a8a61028a28c2bd9c10f090e148c9858080af6330b460e82caaf5f205427597ad802e114abd5c1e707a55ea65338a5b03da28c2bd3c13d03395e962a8847715e55e8e5f395b31811584608f808eabbf14d4aef4fd382b2180cb08442388463f4abd0c01f005e0922bcfc5c920e926963a2874113495e7615382a51fcd24563588914a0ef1acc8ec502fa05e3f1a7bbcf7720ee06b47ea55178136007c04f802f04920b129eac4fd2a2d4d8e836936305553f3e04f809d27a93dc60d68f789ceb3dc47e74e739ce65e7473782a31ce95e7615282a71db55e6e07780ed11aa0fcab53c5f30bdd3bfe776868f1dfd28be0d581f0914b07640968583114a5a9c40b49ab93561d245175461813e0274a304e739ce63b641548f00af3300dc01a833881eb0b2c16680f526555e5e2a185e8af2b0a4c4e8979385965e4608d80c29a3b1d0c3a08d1caf1f187c0eb81f4af1b1d1c5a1578b951e5e265598145146d5e1e3a18a66a883018c1244cd7824e07740b74c57834e56825f5cbeb19ae08d462b509da882324c1198c3c89af135c84e865091031b8c1a1475b8eb62202bc2c59f0e6d5e0e2458b3ca66b4cd4b6c47378e6e189a93ad2750c915e063a08aa6aeff36c43a08db2aefb02dc166577b90a61eba404c81110115de627b91e12db1568608496d909965682bbbc10f286d5dce3a38dc8aee32aa411c8b4aade716bc5a056d782f600cc1335691809a5b5a3ecc1150fb159ae1908287079127164e284630d15580e358863b0d4d19663878658a15b4b8c856488790f61f822c0c63b0d921a9a245c48b0d922cfcbba960315722cec53388870b0251d454f448baeea580c55c8b411676299c443839109161d2457283b107b62a7c568823728ea4b5c59f87e10c761fecb79540f8e02503ab01cb4107be580a443c48b2bfe2d0c37f88870e7551d611b8395235b0c7c7b55169a2d219f2443d5ff1686221cb485169a70e0e0c37e4887967657fc5a18a67110e2a7c11b867f15f21c6c399859f2a3221dc42391ad162e10a48b451ad8d1a57fc5a1867f15f21c6c3998b411676159c30085f5160e2cc4b1391ac910f57fc5a186ff091659ac3648887167e1ceca3a86010bea2c1c2528b30a8eb1c6c59d95ff16861bfc399859f0cfe2be4b35865d0d922cfc245873b2ee20ca437d866528ea2c5c2e995c30a522cc42fc85f1285a1672bb8c6fd06ae14942b195c3162d59aeaff94f1168552f6175926104be088c1aa5475abfe2d0c251888729e1) (ReplayFast.packedGroup 6 0x96623e81f70a0a01bc16c809701c221b43bf920b0eba206c12c837d0caa3d1c60e90cf1e8a0d7c020808327a63cfc2c197ad27290df604b82d90a0a096403781f70efa49cc3bf881b08fa021c3aa97f908ae3cfc2bc93d31e8e5edc0c0425980de07dc3be92730efe206c23e80870ca61d5444a97f908ae006479f857902fa06041af980504b23d1496f8f4706fa4932736c3f503ee0ffc7a181d725124cfa275c2d927010f9e275845282e7021c16782d5300e3d2a043c0871cd20f9c23997fe810f0f9c2398f5503ee05cc7a880871e8e03ec24384831eae3d3ca00944d0cca15e42c58f591eb63cfcb6d82db1cda607a1f3cf5530220f9a9ddd4371e9d0f9e7aa81d103c63d0c0f481e71e7e52cc7ac861f07ce3d5c2be816f0f2620f442988b90e8216e21f3c3e72af64eeac12c74911714eee0f18f431eaa07dc0b98f51010e3d1c07d98251eb61994a008f4f30520b5c7a4908d1eb250dc813861f277560ae41e851cb05303ec0b98f51304a3d6c33294011e9e3d540fb80871e8e01b40e89827a57a1d84a1b58259eaa07dc0b98f51010e3d1c03681d101f60b6c95e8761286e02047a7803b000a1034247846926ea111c2bc95bb102a162c79f41f7821e044c0fb5823802a3d0a172d4011e9d05ce0b982e4b03b02040048454aafb11d49e3417391a605ca1f3c3e71cd105ce7aa81e31e8613dc08988971cd205cc7ab83e781ce55f20b9c3e71eaa0744089862102e61e4c3c6883d0f564d4cbde56db8a065b6c7a857ff81ce023ab6dc50709fe3d6c7a984151cc155ee04a981ea7af08a414f49c1853e13141df93d68223044408681f79e860054734417383a207a40f38f3f296607dc7ac408783d205ccabd835f13823d6c79f80e701f2021c7a897ff0ca6098401180372db6022a043c0f9010e49b6336826093836074073802323e605ce1f381731e7d0f9e0f18f4282e739a40b9810b07ce3d6cc0e82191e8a010403f875d0f1207440f389c1296605ba1f3ce69021605cc0e8981924da608c001800500824a9c7a282d505b23d2c1f38f48b04705cc085926d24fe607e0f38f40af7f01047a2557b81ce03e4abd417381ce03e40b9957b302a607cbdf8172b0431e4c40d8456b03f03e412f802301ce47cc0b957bfaf7e194c333866d1eb63d44bffc0e723ca3d3c1af8f550a0a101c23a8455102e079c90594b3272a3d62bdfc0e701f25ffab6dc0151e86127c8f294a11eae3d3c7a88f552f7e4834b6d417381f239a40b9950504ca3d1413c83791e9905ce0b982e583d23cfa0b9c6671eb619b47a885051cd20b940b98f5885cb39a407380f904be08647a282771e960c6473482791e9a09dc1fd8f4a82e73d442c18f5b0ca607441af81730f26206cbfc845900fa004c00b92a705aa0b647a58f4907ba0b92c0ec0f9266d606e2bd96dd0c26219c40b57f98b06115a936c35f2e3a3d2416c809701f2097c10c8f450046099407391f31cd249b4282866d1ea15fd623e8f54afb70acc18a578f86be097a1f3d25f07ce539ab8dc10f262557864698f3e9383199c2bc8037138255b62868470a96b0b647ad82d11e96199c11153d385be307413298051e894d2e090934aa67f043cbc7529b89ea10242544f6d882a028403b8e4d0d6e1b647a5866d127a30b4867971707b252d2418c0151e86044c2278473093e12747ab8f4f1eda1884203933f2f7a1b647a5971b07ea20c479f96db25365782418c3f5002a3d0c310811309ee4f4c3298455102e1eb4418981703e94f4e1c490cea67f13dc41b92bb20ff5f6cab64e59927a0e2c72683830dfa50947a7840702e200547a197cb08ea3d4c22a881724163964b8d4015b0363d44bfc8f5b02e25fd4c0e8f47023a2df48f28f571e9e55b440c927327a63d2c16980151e7e4cfc1af907ea7a70bbc9e9581da3ea008c17582610cda199c7a897f91eb5606e24b89f6a0ff606c109825320fe09a47a689651e95606e9a28f448f1f003c008878eb033141c7ac581783aa60561c48f3e9eeb04e47ba5813842a0b5c1368254844b60447aa42239eaa604408f8e691eaa04847a198131e8e03a41128f5104460982112c1211e86047c7348f550202234c44b42238202047c7348f5502423d0cc098f470446089401b81d501d6393423584712f8a11cc2bc8f572e923d64310875d10c2184ac09c09705ae09b4936981189f23d624a0c5790b062502a18c1dd03b6075c79f8f4128623d0a338c2eb1c9a00cc09e86710dfa397c39082668ce300cc175867104c1603e3c4980f06be0e240b98f3eb01f199c8e251df89f2477ac06c68d053d602e02a8f4504d258447a5542b906e20cc3c6942ab013125c04754a1892e19b4a50846ab00f01c408f80feb00b09e41368f4d06fa3d1aa54d32529515cbe03a8e4d2e5e01fc7a2803b0432010c01c93251e9d5f2ebeb811300de13d404c98071e965cdcc0297cab00f3d64a1294d9022613d430f851d106e4aecb6c857b12763d5ac02c4f525765b642bc811300de0264b9b8f5903ae187c2c180e11e7e219ca6b8f410bbe1842c00c49d29b95cde16782d105a60b547a48f472e6e3d6abebc4751e9e015cbeb57f784d2084c16984f700de0454075850b1eb23d4c04c97f71e86075c30f886d1066600423a91e51e9d600627b851d23ca5362bfbc09909ee01bcbf697f71032)) (q (ReplayFast.packedGroup 6 0x3d2cc0389ad1cd23d0c7aa827303a63d34070877d13aa4f9c94e88691ea60efc0c785dd0d8e1a3426244ab806a04dc09c813b01ae00b4013808701fe39343388f472a4a19cc080806d1e82025400d873d0dfa3d640ed877f105212ac7a986bd8d3a19ea255c40b0bbe12b434686d281af19c47a3806d026e3d0404a8139003613cc0ba80d709561af47a8879b1eb6142c4ad8f548f373d24bf08f4b115639a41398f4d07a64f9a35ec4ab0ce23d1c0ba80d71e92085c27980eb00da04dc7a0809500360494284850d1eb23d4c7ad81db0bbe1a3c3bf879b10520efc45a97eb1cd209cc1388f4d27ce3d2a255c6711e8e05d406b8f49026e3d0409d86bd1ea214242868f590be23d4c7ad81db0bbe1a3c2558c368d7b3d543388f4702ea035c7a484f300da04dc7a0809500361af47ad850b12b73d647a981db0bbe038443393288d7b13cc09b8f4100363d6432a81db280d035e09b8f4123ce13cc07586711e8e01b409b8f41012a006c01080e10efa4af43bf929d24e64aec41480d71eb6256c2848f511eb23d5432a86bd0032101c0b68f4f2fc23d2ca1283191cda39a235ec4f301d6115444a86bc92b704dc7a08095003613cc3388f4700da038494e812500663d4c255829f077e26f47ac46bd9cd211cc04544ab9ea613cc04a801b00da1dfc414868d0956177c7ac44ab89e600d401084ad0956102c20484c71ea23d3c247844681af13cc09280330a1a142c7a88f591ea6177c4de840b01ad19ee26284bf0bee17aa339ce4d1eb2140c27f8f511ea655b4a8097c28ce30e2435e417583ee3d520b9c6730cf61bf206bc4ad01a30efcc06401b8036035c7ad401b80360b3c019825f05b23d2416a8f4b02e63d4400d80df01b60344167812500660d7c1c48f3f04c2194c0ba8e691cb23d520bad439255e3d3c905899b0ec63d547a2847d2e9105ce0ba801b1c9a05cc7a9895b0ce23d6a4adc0350066256c33c869d0666377a338c2cf003600cc12f8f5502e63d4c284817505b23d24351801b01be036c0688125006a0084726835f06660e241c58e5f0dfa3cfc2348545255e11cc8ee87931eda131c62f417382ea006c167803309463834199838902e619c47ad82d91e9248b4358943d04c119c601a86792ada150433881409bbf397cab64173877e38341af801b01b604941c48f3f1bbe39a4957878b0f2e05cc2868f5b1eb20b644de8f492a9b0f3c7a04173803600d40168173092e3d6c33c846a9bbf3d5406d8e0d00360e2479f835f024a0de4957920b0ec6534c1c58333006655346ef8f5aaa9b05d400d802100660b6416a8f491e960a4cb67824b2f7d383600d82cf0d7b00cc12f417580360b3c019825f0036035c7ad82d91e9243941e78f41006a00b401380212c260efc092835f07123cfc0a0854502ea3d4490c8f591ea626f43cc878d252d05d601a802d004e008400d80d71eb60b647a490e52c260f3c1c481410a8a0f5416a8f4b059e05d47a9931b098905d601a802d004e008400d80d71eb60b647a490e52c260f3c1c481410a82151479f835f1e8204947ac85df0b0605d435e8e0c81b311f4beb8e6881af006c1678033266d006e06882cf024a00d40108027005a021c7a382db05a60b5c7ad8f4b1e92006cc038e6901ae0efcb0983cf1e82036481e8f450da63d64c118545098a3d4c984954d1379608e726952481b33d647a382d71e920b6c7ad86a11ea61a3406b83cf1e820efc1698f4b010e00b4167801b300e39a401389ad1e863d5406f80db024a00d430f85df137a1e643ce8761105221ac256860f0012102c2bc8f512bf211cc1be40d79e8e0b4c7a58087005a0b3c00d98071cd2009c4d68f4301fe3d5416b8f4905b63d6c06f80d1006a00cc726829f245a1a7c18783f30666397cc1686c91eb204ecab68f3f2d3e3d4200dcf4705b63d6c2858f530a1a3d442058f591eaa0b5c7a482d31e96037c06d80d901ae0b3c09280330d960a6414f82b3077e0f3c7a28f410426177c4de87990f3a006c43580410c2239a430f9822b05b1cf434f86fcb05353c41dd55018a161a74a80494d86f62532c13c4730c3213e40fb883d10d6147426391dd091e17747a798110c1d607ea3d8e690c3213e40fb848f1e9e50dcc08875d0ece218441e860f2426177426391dcb03742347a4581188e618640fb81dd03b63cfc7a08137286e1d9c41e9381300a15e430c84f903ee50dc3ae876710c220f490984c723ba17743065805810e05f2bffc06909f207dcc1357f982fa3cfabdcd30d2f6d409e27d8f53204e4e0434784092f715ede01b84712e2e55b423684f31ea63d6c7ac97b71e8e08847a4868f0926125c2478f571cd23d3ca6c861908125ee490957b79eb213ccbdb51df83ae477abdbc4730926125c2478f571cd23d3ca6c86190812010c9098a2b106a09b44118f450952086c3478f48adb70b8c1ef8318ad9f07dc72694371e9e4c94040847308fa121c7a88f57127a19b4be2846caaf74e7c7ab54b384e25b3a9edc2791e894f4e30f81d71ea213dc24f981b1ead41fe435881b1e9e4f4c7a884f720fd4f4e239862103ee3d6427c81d71172147436c84c71eb6477433285dd2e2e15e4307538183ee3d4c81384f50a394a26286808705c6601c00f89448eab15e42ee860e86fb042c04042598a0a01bc16c809704b2075c7a18e6d27b5) (q (ReplayFast.packedGroup 6 0x30b47a4822330291856020810106fa020c7a1827702423d2a2abc27102224db2299c35f02f5141620681110a461b64b198f5a88b31d9ca3d97170af2609c7ac42ed8cca1a02133c17d02f6161c2c68df8847b3d24a798f40842715e42c197f8831f0044043817a82eb1034b19417385da199caaa41718022021c9e2413f85be04fc7a882610ca6199c7ad981902ea50e209fc2df24d9035e35882cc8037075ca7f401180223d440b8801b1eb1034630b851c803700cc0b98f4705d65e3c0b98f4705d6034479f81dd00223d442c180d71e8204fc09e801b024a00cc72693950f26206c0ba92cb012e02640098f491ea611641e7865321ca099c351838b0df905ce0b980111ea2063c7ad865501a23cfc0ee8583003604940ba878f259505ce0b98f4b031e034479f835f06c63d341fd9828831f05cc7a582e3031e035c7a080350066025c04c8f4904263d4a0c7c175031d05ce0688f3f03ba00447a885830036049408881731eb62054019809701323d247a9823d05cb1a84b3a41738222034479f81dd00223d442c1801b0caa5f840b9423d81ae5532109c50b0d420a7c0cd84c4831f034479f801b03ba00447a88583024a20520b9d4552e1e116206bc0d11e7e02540088f51003605d47aa84f724763d62013d3151ea500460688f3f077e034479f80d7047a3d1c1b18f4d031e39a411281730ca60d7c035801b006a0084013802d010e393417280111e960fec7aa83f303ee1c6cb09821304da3d1432f86650dfa3d6c09f8f41012a1df443486c70d1a40f2109c035005a009c01080d11e7e035c00d81730ca608940c78e6905ca0d7c04383631e9a00447a583fb07e6584c7aa81f7280e3d24a4c8f41028202542a085330eea084c2398f452b1611a2008c0d11e7e063c734822502e6194c00d8125006a044413880110a1a1ee4905816f0af211a423989470ee9004600d8111044a05cc329818f1cd209c4a038f4901ae0d7c7ad85052fa2004404a83f52fc514167ad86d91ea9004608897d106160044af187dc85cb0b841738f4b1e9204441389406847b19b40b9418f892e008404641739eaa3d640fb803502e611ac0688f3f03ba13e40c784971cd1063e01a817308d611cc238857901a23cfc00d812502de205490580032d5905ce0688f3f0036049427985091eb23d4c7aa81dd013207dc40a8f5503ee034479f806b09e63d640ee801b0a123d4c04c886d0eba00d42bc857d08da3d5c24684951e9e50dc73440d781ae3d640688f3f09e607747aa81f7024a006c2848f5301324a9a06bcf551eb207dc01a80d708d6194c23485410af2034479f801b024a39340ee84f9259602543c78f411e8e04f40b940d785ca482c3b1823d1cd214147a380d71e963d5408894372dca3d3a06bc033031e0b7c06b4505847a39a4172920b0ec61e449398473003612b42828f4b01a6063a11ec2e50f2620f42398015092212547a18f551e9e3d5c310938120fe3d2c0c792890479141624793bb1ea912ae2558082895b09c4a5984ab800e094a172c0d11e7e0b941dfc1dd1eb10b960688f3f024a4aba0c7c2e101a23cfc00d8125006a009c01680871c9a03fcc038101024239a47a181d5255e4a9c905809500061d8c7a08081027a04fc0c740d7b0323d6c33c826081a3034406b82ef1eb5095e1068f4281af034406b82e11e95035e06880d705d63d1a06bc0d101d2008406b82712fc239a444e8f5081af0444b9280d101fa04dc7a08095006a3d6428380d71cd2095c7a882e50ca6125c23542e584ae3d4408880e90aae1dec7a24257822219542ab97de81af5c9403681371e82025400d92bd25761df4939808701ae3d4432a816d04ae00641af84590af2060206bd725026e3d0404a801b01a203f409d8139006a393406b818f88e6482206bc7752626194c02182e481a304dc7a091e7005a009c04380d701fe03447a1836f077e3d6c9a58f4b0db213ec0c781010ce23d1c09b8f41012a12acbe840d1877e3d6cc0c81371e82074c25580d11ea60efc7ad818f005a009c04380d701fe04043388f4700da025400d8125006a00cc070877d253a21a4a0386c71e921a344e044ab89563d4406b81371e82025400d80350ca611aca0084971eb23d3c7aa97ff1cd112ae0688f53077e3d6c0c7802d004e021c06b80ff020219c47a3806d026e3d0404a813b003600d432a8505095a3d0c0e9877d10d219ec34686c681a30efc7ad818f005a009c04380d701fe04043388f4700da04dc7a0809500360494019850109563d4432a84ad1e86074c070877d280e4a744348f591e9226f406886c6895b040400a836f2fda20bc73444ab81ae04ec09c80351c9a12ac903847089570efc7ad8501005a009c04380d701fe04043388f4700da04dc7a08095003615e47ac81db0bbe03844338614877f063c0168027010e035c07f81010ce23d1c03681371e82025409d81390036049401a80331c9a1cf437e8f5903b61af47a984ff0bbe03843bf929d10ce20a44de8615077e15e4255829f1e92501c32986d289571a3431d84ad2ada102c7a8418f805a009c06b86711e8e04dc7a08095027604e400d80351c9a063c7a89209091e125c7a78f551cd209c47a589ad1e86074cbff8f58831f00b4013808701ae03fc08086711e8e01b409b8f41012a006c092803509563d6c32a97e10a0a) (ReplayFast.packedGroup 6 0x1f1c0b9818907ce3d4a0c4c0291e8a05b47a48f4b01064adc3da87c702e6009c03b808709460b8407f894b0cbe19943568f5b0d1e253a0b9c21705ae025c7aa8f4b004e004c734806901fa13cc284850d1eb23d4c7ad84eb1cda4c120b6c16d1e9500a67aa8f4b004e01dc04180131cd2021c014875d2526604cab58f491eb614349954029802639a40fb9308804f009c7a88083010e3d540148f5302e63d2404f93271e8e084c0098e69262a206c3b3847d03ee0fec7a68273010905ce7a880831eaa0a7c0b982591e8d05ce14f82831ea2020c0098e691eaa00a47a993151026208c013808700ea24f416f8a0902e64c9c35683d51eb6027416c868f11663d044ea8189130d0a7e0148f531ea23d5414f92eb1e8d0a7e04180131cd24c5440987c7042e4cf47ad84eb05c24c12014cf5527a2009c04380a1264e3d1c7a8808305ba3d6c17180ff005209647a486a107b60a7a12cc4f7002639a423e81f705ae096484142dd802639a416d858f04b309cc22d416d85ba5f6a013cf5101fa05b418c931f0106004c73483f504b23d1c1ff8f431eaa0fdc7ad80271eb2205c3d6933e87ef004c73482db0b1e09b47a282b307ee3d222c7c0131cd207dcbe94027802639a428580271ea9096698f873904b25ec2144d71d24be0b2a12cc6671eb613cc0098e691eaa07dc7ac82591e925c741c483ff1e7e5a7c7a1416d81fa05b418a80fd002639a41448319057e3d1413c845b87f63d32144ce4d0e7505b60418f51002639a47aa81f708fa05b42858f53262a206c3b3808482db13cc7a880131cd2020c7aa81f708fa1d3ca228e4d1eb605b47a38f5904b2557c7a4425788fa5fba109c2dd0631020e041933d1eb60a247a386551ea2194c342847305123d1c041933d1eb60b6c249848f1eaa3d3c109808700ee4cac7a48f5704ae0f9e05082e101fd095e7aa8087204e185c3108256842714247ac8f5301320f9a041d3fd05123d1c3298f5508aa020c7a882131e92025c16b8f5907cf123c7a784931eae004c73498112ffd084e24780770026004404382b32656019422d84612f6e03da041c45508e60a247a38f5503ee194c0098e690022021c32a84f71eb63d641f38f49211a0acc7a98f4504da0104041875d1022084cb6c43e79eb2004c734806907cd1156329868487cf025c16b8e6c85133d543298c2d1e920f9c7ad82891ea2004c73483f784b23d621f3d6db219d0a2616f86711ea905c69298260802705c47ad80131ea2125c7308015804a0232009c2891e7e234c00a8f4305123cfc7aa81f707ee3d2cb9b84551eae127c27b81d50026163cbd7401387ee3d2cb9b82891e7e3d5427b80151e8607540fb84551eae127c00983e70b1f11d4a6e8f4e88ab13dc0ea847b0afe1d5400997ae82e30fdc7a597371eaa07dc00a8f4305123cfc0ea806b09f61b642c78f5102e23d5cbde857f285505c67a88f5508aa3d1cbf081708eab11ec3ba458f8d6e125c2c780991ea65544a3d458f9eb23d540fb84fb05123cfc03583f71e965cdc00a8f4303aa1dfc43584970db2187c3ab84c70b1e3d4c900875523b9163e7aa94dd29b10fde08f808f284a3d3c7aa80151e86125c9e98f5885133d5400a8f430512163c1fb8f588b1f00547a18f532f96163c7a843f787ee3d2ca128f4f002a1df4360878f092e162c4a284151eae18b4a508481182a602c7a3478f87ee3d2ca128f4f023e00547a193d3011d1b0600898048b1f0fdc7a5811f30110fde3be9737002a3d0c00880871c9a1b047a8858f1e9a0fdc7a181f70022021c0be858b1eb218b427c8909120a4a1a2c7c497011e0c1c0bd808d01d6163c1bb802524111b0636098011e9d1df600a8f430ef7187c7ac46c189ee01bcb9b81f70022021c23a84070d82127c90f817d1e8a15e4229877b25763d3495e827512711b0623a80151e865f2c7a984f700de5cdc0fb8f570c421dec7a683f70d8207d47a387ab0f4e09bcbec886d2e223d6c04b865330351dee00892708d835cdc00a8f431eae101c23a84f700de07dc1fb86c10eea3cfcba78f4504ea20c47ad86672e0a30b4c0b92671e911dd60ea857f07cd1b0600a8f4307ee0e4417886c104ea3d14363c05501191b062018c00895713dc23a937a88ab127c00a8f432f963d4c27b893b011e49ac04684551e9603a40758f4f0046009440c92bb05aa1b6423a826110d220dc99c86532f9d05c67a886d905aa00547a184f703ee05c47a397dd0caa3d14ab587bd0f6e20143ee86c113ce0c24976868d07ea0fdc1508f49049a3d341e5873106b60ef20b8c49f02e21f7495d845589ee023c935808d01d23d3c0118475080e0984329845482e300547a189e707ea0fdc7a68379275d03667a880eb1e8e03647a286c71eb65f547348831011d0366169806f03ee13cc0758011010e5f747ad850b1ea63d6404c840b01b205c43be886d257a49cc3ae92bb08a625042bd835f1eae12aca0a8e6882e3004404381d703ba3d0c79f801502e239a4b6c8819103649cc3b3853309551b1e16982f10a163d4c7ac80d9013207dc27980fd010e5fdc73480412dae4c4c0eb8f428d7b3d6c2858f531eb20364205809900de07dc2798011010e08847a482d10d7a4af495d84531282160cc0a46bda8620774c0a46718ce21434339d7b924d919c611180872aa9088e8678c1d1e8a)))) (q (q (ReplayFast.packedGroup 6 0xc2c0ea935a800f03640138101002639a403f81730006001a11ed2930f1200a479f8027002639a400883fd03fa3d34b7093bf0479035606c80291e7e03541df800682e700a40b9400784a63d2c06c80291e7e009c08080eb002639a4034886d257a4a846ce875d0f6e001c2bc808504aa11cc228865308de3d4206ac0291e7e009c08080131cd2025c04a80d51e923d041fc87ba84a703640148f3f004e04040098e6902423d0c0ea89f30f763d341af83fb04a6025c04a97e484a700a479f802702423d0c0ea8f55020203ac0098e6900d221b4950875d000a010c042939f102a3d3c23e8f570af251347a840d980523cfc013810101d6004c734806904e209b41398f4b1e8a3d3409083fb1eaa3d0c0ea80d910da4af43ae92bb286e094c7a78009000a4a9c40a82510af222547a8840d275503660148f3f004e04847a181d5012e0254bf380d884a7009c08080eb01ca038c0098e6900223934a1b80811e9e121c23e80631eae3d449ba87312802513420683bb1be23ac20c7c219004e03a412f416b843252a206cc0271eaa00a479f8101002639a404b800f1e924abc4cd920b1e9e1d8ca1b402980523d1c0c780131cd20364139837b1e990446159831281b300a47a3818f06be044494992691e9205ac1fa82530d82009c06c81211e860dec1e78f4d29a6071c1d089672f51094e0148f4702224a4c0c7835f24d23d24430802701b204847a18f550d8215e408080131cd2539c7a291bb044a036c7ac82138c3e184a0b5c0291e8e0444949818f06be49a47a486c10e4a009c06c81211e863d5407480131cd2393452d830f02d655a4b9e82110b0e094c7ab80db140505ae1ea818e8223009c06c86c11c9a04447a382230e4205ac7ab858724a64b9408883891e8d05ae3608027002639a406c81111e8e088c390875d1eaa040407280e3002239342438615286e3d147a7925f04320e1ca544111909620cc3ae802701b204847a18f550d8215e408080131cd2044413682731e8a3d340b58f57090e18841be94370b6a00ec7a7854913363d249ba82d71ea213dc4a6877882d7009c06c81211e863d54360810101d6039407180131cd200440438e4d0b16161c2c6873104ce3d449018f5908fa13dc041861f0a3a3d3c26393810d06107431d84be8223009c7aa86c10202004c734939f1eae162c7a8847d0109036636080d91ea2162c7ab80131cd204442438f5482231b0406c8f511eb2162c7ab80131cd23d2c0148f4704e2009c0808557106e3d5427c86190a3a148c28294d90db23d3c7a98f5b03ee199422c40d98d8215e406c875d102204447a580291e8e0b4c0098e6904e24a4c00880871eaa13dc22980190a66094a088c0132fea39a206cc011010e05ec7a580291e8e1b042bc835f1eb20b4c0098e6904e2009c28180d903ae3d0c1b797ed04ae12b4004940b0f7903660138101002639a40348f5508fa4e6400182568053021c008838902f5009e008808704263d640ee8f3f02fa084c06c8f51004e3d640ee8f3f08ce0962013c0d91ea2004c734802700523d1c138821305ba3cfc0438077296e3d2414681110eba4a4c934816b14c50b7614686c082230a347aa80d91ea2004c734802700523d1c138811103ee02147a78473053f1034234428d9eaa03647a88077002639a401380291e8e09c40888087296e3d241468653256e4a4c3ae829f0b1655ea14fc17304250a36109817304b315e47aa822501b23d440148f47004e04440098e690b163d5c7ac84870c32607c2ab8f53106e147428294d884273d5411280d91ea201dc01380291e8e0b4c0098e6904e2044404382591e92084c7a7804309060a34989421384b23d2411280d91ea201dc01380291e8e0b4c0098e69022201a4043840d04264af4146c0991ea61424a5b421384b23d2406c8f5100ee021ca5b82131eaa089406c8f51002639a401380291e8e09c4088850d0a123d6c7a986d901320a3423686532fa10a362bc802700523d1c1698111002639a4034822501b23d442848f5301321dfc402886b04e23d542868f5b0db24b141508f5901fa09647a48e4d13c21b0c7ab868d0b0a162440e42599eaa089406c8f51004e00a47a382d3002639a4138811100d2021c04b9407257a194c3b081f71e9e1034109947b2ac211ac7a98f5b01fa1a3c3ec83f50519084e0098e69004e00a47a384730aad07de02184832fdd062633294ea82e70efc79f40d99eaa113c01380291e8e0b4c0098e6904e2044404397d501b211f427b8f5b03123d2404f82e901fe01cc79f83bf117a05ca0c4c0291e8e004c734802704e25f547ad844f01b20bbc0c483bf1e7e4fe404e92b4831300a47a3809709ee004c734847d004e0b4c138811102e701a4932402985d600a20b6c327075a0d5a041c063274e52a2014cf55004e004c73480291ea2020c32986671eb60b5436c816d02e609dc13d8f45253e3d320b9c111002639a412b803b0012010444a8f45103208643ef824705420c220b6c6d909ee004c734847d02221d743b38811107a1872041c0291ea2009c17880131cd2021ca828f45008209dc12b87650fbe600c13086bd2aa900a633686730cda021c2869554804f3d2c0138f5500523d1c16f866d0ce100a60098e69005209cc7a693011e9500a67a5802700ee020c04380291e8a05b47a492b70f6a) (q (ReplayFast.packedGroup 6 0xccc8354c5f8e2a46d261bcb61262d30960108cde983b1c0c91145b18b62322a60bc39718e5304620684170ae922be457939a981f48042764c01848a092410d975896b70464a2547cb82321f2a517c05f249128260828a2e940705740b0806128fd27ce0ec974493cf17f431749e180ba103c26e844693ab0ba4350946684330864794847f08f611dc79342198432275424284811e5927568d384871e45086610c91a8938356ac8cc49bd8bf626ee2e58626936b055c0a88e6485d70bac132499bad2a47023d8c6330f624c64abb47df8b821f7a4c3c1fd0805256e2498e60929f180c86a494da662109cabf425b84b608aa4a5c31d113525164a291b8928f14d42c946598c6619624a2d51d1089086610c91b6928314dcaed939c927b05142ad41b1828a06c249cc64b2a7220c2482c233046a3372469c71f26ed22f625b85e90a8a057c0308059137516c645e85ab0b6122f657985a515e922d66bb9641162d22ce300856e91570184aea47558eaa3d8c7b0489d8a6e549c38093e90b7a59eca0f97530262531c20785950c5a4daca1690dd065e5774a3d489782420832440c295045520c61908348905f0664af44829846e2076aba834a90330eb4a02481387620d5437a87328ac7158c9cb4691894a1b74348480f8c6655da402c2372cc11f7e29a8a1b0ade0184223840d0b251f7635791d88fb309ec77c47bd8a7a27923ddc4f70a3d1ede024842f101e02a23dac23910e21f8c440864a8f631684a14479dad6236c42138dd68f3710ac3c1479198e22b6a3c7c1d503e11b9e319870d0dcd1e0e1908c768efb199cb82477b8e361de6367873e8eeb01dc6ba47658bd2068a33bcf2709963c92326c64d0cee30923adc06127be11223aac0a31ec6410415490548e9f028c1528f9a8d8700f402380491dbd1b0620c84688d7b008c019815e8cf303a49f14677982219342128c168ce705540a78e648ce301849e0465586a652fa326cc0f182118765258b1b028a2a8a30ac119018d184e0a2902081bb13c42fb84c509d1034e2da884b109e20443d5845301ba034c0f8458fa3ba12822c6c48513c64b341be4587a75a49e49c9455782521e0a299c4ff2981141602f805b039913ae04c93d48417038c076820a895b0a1cb10446d885659ba235c13526fd116e7f0875b0cb11166349951f078511463589396883b0c9c88495ec87f304c40cf43f782620f9e0ef819e877f04641c5c05901850e261ab9065065a05fa1c3c2372a750dbe35795b086bf00dc14b829d05d22d6a121c23704860d2a185cf0722e6120c8b6430986120c2c765826d21910c2e13b82691d910c2685d8ec704e242e216ec0330042091a158c2b10c950b4e358829305950a3643887e32a5a192a133ccc723610966707835a84ab11044624253ae265bb2121d5390c9908f611b8f6a844b1acc166422383be5db2110ccc116862c842d08b2e84333ca42418f2e831f0c8411c966b050e0abc0d6834882e70514ac3855a82d710ec7ee413f8b4a50a2088c6b105261aaa072c4b727dd037e120815b06b503663598d7881ab3afc84b826d2115021e1aa835d026601640e280c30c02057a014c2ef29dd009e0299402802713e408484cb0bbe06343ce929d10521dbc25380090151004608993fe800f12c4357943c800b001c1af80d51e8e00a479f8005004e004492f8f45296a4d82008c01302d604fa003c01302d6009c09180d51e8e00140148f3f004e039407180131cd200447268223000e3d24a5a82d91e8a3d6c92f82190cee0e0c06c400781aa3d1c00380291e7e004c734816b004e040400880870442037c7a0927f007601047a2929f0566090a06fc3cf29e6525c92b85f92c5d03560098e6902d63d0c00280db00220b4c16b8f4b1eaa3d2406a8f41079e53cca7381a71e8a1decae240d580523cfc06a8f4d06c6001416b8f49004e0b4c7a58007002639a4080927f008601047a7899b1e8903560148f3f002639a40b58027020203547a293090ebe1ec4020800505a63d2c1fd82d71e92001c008808706260a844da833b07660d7c93f8f41079e53ccab7925681ab00141698f4b07f60b5c0888f48800f00140098e69000e3d1c16982d704da09cc7a58f491e8a3d341fd8110800f001406f80131cd203541bc800727b63d320b5c00501be009c0098e6902423d2c1698f4702d6035413b80071e8905ae002802702423d2c1688f4905aa3d6c1698f4701b600a479f816b1ea205cc3ae88d3301d05ce013836f002639a40908f4b02d63d4423e8101010905ae00282d11e920b547ad82d31e8e036c013810101d6038c0098e690022393433c91cb07060e2cb3285792e5e603c3ae413f8246009a002c2250009001e01380e90432098439180e501c6004c73480111c9a0de41c18f4d295209ec7a7813f1e95001601380e501c6004c73480111c9a001c7a3800501aa0de41c1838b1e9a09ec13c8f4b1e8a086406cc16b027e3d3a06ac0291e7e009c08080e9002639a413292611e8a09dc7a581210cda3d547a18f512bc2225a002c173000e3d1c06a80291e7e009c08080131cd201a4950800500824a9c7a2835f031d035600880871c9a025c04c80951e923d4c7a08221079e525c87292570d62179439d400781b200a479f80270202094c7a580d507ea001c3ae87630eca08f43d687df1e86) (ReplayFast.packedGroup 6 0x32aa943c6030aed42763808ce70aca28ba817c4cb11252fae84e8bea9eef3ddc8174fdfa50e06b40d58fdea50f00140d48f82a4ff40943d985fd26b949ee3479170a2d702748b54f779eee06bc0d48f66a4f349e47d881151f4949e6083810922e549ce3eb82aaa4d302940025267838e5abc92b4f8b85463e2a91dc93d028a3c8a6b7d23b1ada1d046b7523b8e8a1d246ea4e45a47614824d5d82102dd006e30f801a934b26944d54d979b2e1d2472252658e8638ca92ec7250b32570437d8d169c0739047138e032c6e37a2929c4a52b59493e17e83031949492627a84cb0a3a48ee97780aa915b546443a88ad127d488e2e4920d8bf615da8f3d1c70ae9345e68b95b698e7025463951d98dfa472e2a28543007146968d286d922e901ce083804500e5083e359820ea383312c5f18301181946ee27d86d90a4546de11b94ab0dcd46d6271944aa3630444285946c89a3109c2685033a066074c0ec903aa06756e48194e9daec63ad40ea8e9ca3531ac432182910d4d469e149933aa2cb169458f51098a165a9286ecd9d288e5062864c09526393a162be89f2803713d4089801b26e5395e3428683092647aa4d4c1e7079a5e9a413d24f0e5501c6038805328911dd65278145154d0a26bce8004829b17cc2f6410d808a041c152807280970d5c196804b249a4972039c129035a4ef2025d01300e6012c8b9924d06ba053415082b922ca4a1478d810d05a249848a0929504e24cca025c07300964b041ae407386ba404c7d8804500e64194093804b29a60cec3ba82a106ae0cb4b7590a9035a0a248b9810727790a2603994d30eea493415f8289104d1dd603994d30eea45cc090934d104f078c1ff82e107e60c9c38f838e8eeb534c3ba821b24591dd67d8901300e6012ca69833b22ca1dd40d690a92dd604f41ab4775854a041c809804520ca049c9de414d8096016c3ba80c080e7404c83290e10096534c19d924d06ba0d5c0398fb10136016c3ba92c1018645cc07990a903524a1478d90c9146101ce0ea8127008a06bc082814724f61e143d592a88097534c0258357065a1e1c94280728297052c0e3407380960d5c196835d29a61e1c039814c8f0f071c0e785f928a10536a69924d06ba49848a090131e3600fc0d3833b0f0e45cc94a875f24ee051c093812920ca42a40f293112935012e0a6804a80e71e1c03984028f0f016c15e941a8eeb534c07480e702360464926938a81e75e9c74280f30bee397c7074389a41a27ca025cf1b071249344ab804a8713404c78d803f06ba49340d394d3067641940938073028e1e1c3b1926122824a54a71917280e70d5c196924d03f205ec0399064829b4d141ae407386ba01cc9a28f1a80e7404c093835d249a069c19d803f028e1e1c3b183ff1cad012e92694d327f601cc80990a90252025401f806906ae0cb41ae821d034e0cec0a3878100960404081810d1f6245cc02d82bd269a539c01c914122ca1014a88404ba0260cec01f81a7215204a40a387870ec649349fd816906ae0d74040804b029a46843ba919108f246642c583888eeb08740318246829b12144d480632321052eab781a480970d7423982410096023478d404b80960d5c1ae8241249a534c9fd8e0f080a0cb4239833b047e052c2a49013007e1dd48cc847923223e8c221919f098e0364a1690a9029a209c80947759352468401f804b1c1e1014196833b0b161dd4a4e841512c24644854919f21c21094413c129234606a429981470f0e209a4d4c47f090a46643ba91908297052c809414d82f60784870414b88e6023478d803f135205340a581a7024e04a4832942d215126a61508473011a3c6c01f87850f0e1db43b189a921c243747d88103014e069c0d696eb21514376239808d1e360af472bd1732192395a4d4c7870ec61e143b682a108e6023478d803f021626a403f8fb1057a45cc864c27124c245025fcc09705a24af25f8cbf317f216bc5f850bb9bf24cb4b6c5097a5c60a02158c2fd046a0ac2845c42b28ee55da348c52b030e1a42841c0eb01f6081283fc50b2ab941ae3199330a0ab574c31750418d8219f281ec53b02b932e6a94924296ef32e45bb81871961409e3a38f42a0431d246a84fe185061b24b014f6d8d9250f27b1cdf10072190c4dc4f61803e5d1a7adc1e3271d3d66016815c9eaf0a0cb0141418df21bdc0bb81408f43061c0d8d62d0f4206c22f0c1870a521782672c2370f0517862f092d4994f329c5c2814519c93d5603193749ea7040c9db4f51962a051454e4a3994722a427a6c4cb1e993d3e29a94849e9b13d445b4f4b8e9235727a4c105116d2c865908a51028a2aa27a3c32104793d161bb85989d973b2c5734f4395da29bc1cf8aa6947328e40a28aca9e83079c9c74f3f96822bb40f68a4e9e5f216c2f44f298ab654a44184f23aa520d22765ca69073e2a8275fc6f50dde1bec9eb4e178e861d0470b4eb18eca17ba742c13d034528260e98a089cdb074cb71458d80861632734c7012bbd397e25997969cb3025cbb04e4d8be6189a612c033184938367e996169bf313f47424ddf89924a6a6cec4f72af935e635995a49aef1804b634d758be6580266fc1032e59331e01e969a998315ecb6e49a18bfa26824a4c5f512910efe0e083be87ef06dc1fb4c8b8a6a5d4a0d2c1e5034931ce281923a98e3))) (q (ReplayFast.packedGroup 6 0x1d407f403980ea00e2557c075238d26164c290729393051454a49858e62418a49cc6b32a251f768f687dd00391ff6b848c910bd9116629385a12b090f0e900867c829b14f48b3931080571ff4015814d078636c422c89c92665116699683c395fe1ff4015814d0f22272422c8985155e1d1c2fb8ac718fa2e841e184b70d5e3db4ad28dc3198a18cc49c4aaf80561ff40a68791139236ba22ccaff00561ff40a685f70f222b1c42189c9130a36bc3a383c398fa371431a828707be33e419283c308b21ffc36b87d3055608d460a49c9aa7e2aba4e1c6330e1a5b023cec37b2e0505360a68af90e8e2bfa0a6c79d005605343fe4827a82e17b20a6c3e30be6053403a953f2c4a5834b2f479d80561ff46b388271b621e746b68d371b5239342cf85c51b6e149ca14884510ea5614ad48d60904f359c01587fd104e39342cf85c51b961d246af8d630856149ca14884510ea56a46b497692b0a35aa015c7fd0056270c6b78dd52ee6272457e49c39ade1d0401587fd2536270c57ec5f713422bd457e4c1b89f2147257ec3df25de189a015d77f00562bf4bb98dd495fb00ac3a0929a805735bc6d987fd1c9a167c0158da91baa1b6c57e83ebab1a0faa57ec3df19f60e7460d402b8ffa35bc7268db30e8236ac015859f0be62bf4aa8911f0d6e374c2269585094614942f44afd87be17cc9774af580ea1decaf84a7b84f63bca4c2cd431a6634ec4c287fd1a8234a453d8d31155e34e2563c6b3272d2abe03a85f713420f8caf89625029b053434d941694f734e421585f3113e189c69a859f0a4e489c42288752b5234f4bb495851a7d26c656d874b15f11ff657987fd15fd210e30296f88ffb2bdc34587911b5a2b1c3fe88431aca47ac2cf869b14f62a5451e932b028a32e4418484393621a2c3c88dad158e1ff457d88431aca17f4b7c8a7b152a28f457e8a5d031e4a6244fc5c50c4d210e1d786052df21a6c5578747198a3054a3a8dc48ffb26c434587911b5a2b1c57d83df0dfe210c63d8cf7064a1ff46dd86af239e36e23fec28707861ff4439889f2a31210e1d883df1086359429485fd12ce5be4557832515ea28f457e8711030e18d444787fd25a9210e29483b10e260f7c46a91eb0b3e1814b7c869b0ba63704192874718fa371414394cd078610843fe8dbd10864b126e0c74719f136f603a95bf0c0a0f8c1ab835d0df20cac19694b10a0a00e491781cd2be21384a628d229b5f1d1c6e046a785061a9a6d6c9b10d161acc37f91cf1acb1d1c57c4d398e8e34e2609cc132a3135866e897691b9d34de3a58dc6904f1d1c6b2416da92a596c0b64647904e22a4323945e99eb1acc05f82ca982749cc43c489f846a304a1e0c635094a14a421592532852227c42283c1277126c64d88af0930f01d41f195f12cd2261a5cfc1432d9126c657b8afb267e36f469b8713269a36fc4d88db10e9235843a38daf0d0a37345cf818719ea14942958dad261a1714332859299eb473442f83df10064b5467a534da67e2bf26e6c0750ef633ac35a83e1269934de69f8d3b1a6634dc6dfc42b094a593c2264dbd9b9a5dfc99f86810e3636cc6df8dbd1ba24286252842b26a936fe6df933f1b6610ac9ad84a52a2a113436a90a0a6b71d046e95355ac7a11329a6ccc301ce57c26b2c7491ac94cfe345933daed21a1299dc187014a3d9a99cc0332ce5350e6a18d408dcf14ac3734db98e8e36e249cc239028a24e2999c7471b5d4cc636594f09a871d046a1532d9b62372e3a48d609acf372c3a48d669a5335043a48d289b9b36ac3a08da89b7f1d046df4db39b9a1d046e540e58bee12dc072973b0bd900ae6d9802b1b991a762f986f70de217a434e873ea6572a5411c8afaa63f4c7c37e53298bea26ea993c1ed15f14c7e03a9368a63b160ca6f53198d925aaa98bc5f726cd4bbe2eb871d2906255c9aa503ba94e073a811c43911653fd61e781a08b23164439184709c5b01d40aa8e2c9eeb04bc0be4ecf9eea05f233bc6771cf13a2e139903a92ff11e48a54951a922073a4a2c407085d248e2fe9512922f0c7c1a3491384e63c3a486d2ef06b523ee0ac88c30df615c247acefd04d63ba2477ce8d1d7a39dc78a8f191d9e3c7a474c6b10d4d237e192824f06d9236698b835a80ef3fd4745826d1fcd01d681189232b0201d403b83911197173c8f54075ab0201dc47480750e82232a03ac92300ee0e444b388fb00ee0e448f585cb0b3e23bc47a852711b201d448695c3122d236603b839123d6172c47a88ef1226243421486331289232e4a883df073a25fa03bd5912c56232c03b91ea919758ac98e931911d20ec41d7867f11f623d446f852712262364465531dab021714a6348d991b256544865319937a560298bc6fb20e94c262fa945c923b09b482448e991d22472982c4f708a54c062ee84bca5df1bec2ba52ed82b24a1a372c6e506894bae210947ea5c702fc11240cf819e0202966c1592eaa4b2e37d835691d31d2447452c58286490a95bc26f1db54ad634292af8e2a1cca3e7c5fb0f9d4aa62fd862680ef173cac0407580ee01d431d86c925e94a9e13b8efa8faf0184b11418f90de21e43fd87d70fd6063a950d42d07aa526a1e8c6fd07a25cf294dc7431b8d4a56285873ea527018ca0d42e98d4a1aac174973c85cf0b9c75f52898e8e3572655c3250642) (q (ReplayFast.packedGroup 6 0x176c2c954c195ce4fae3a48b489afb0b2c9f582cc9ae335f41f58d70a7a7023c696954b2cfd48e691c8adea52736040ac929325993146ad997a3046a3142919d23328411dd63ba8b1e88bb1bd49e9845d19ed064633c8ba082ff05fc0c08139032150ae37d942aa96f54fc36f4dc587b637123eec6050fb946ee08a91ba842713e410941f3822607ca9f1cfd327c53fd60f38ff491f7180c47d54b58e3a531272fc5f71cbd309601a8c2485cf0f2c1734d778a7235da22dc70f08b51f7e38b87de917b17dc45e44eb80de13aa1c3c3a3070d1076381841ca9670c9cbe349418e0225023a7c2f10e9d00460eb80108427075c109401383b6004aa55c6b12f2907ce0eb81f2a9535c1cb0a817ea85f18d429396a12d194ffe56585a5159936b63798dac8b2b17dc29e93ff285e1654a4154a78cca166a33ec7210df219f467b54a1a8464cb296ad2d5097e03ec0b38ec0a9231d04682545f8df626a4b84545da64a5156030844aa8a710a42138b02a65703ec995529b8e364a6aa27c6cf1a650e6e3a0839aa8931bf499285652c5133f62148cfca88f149c19295caa53734fc94d54458c7a592aa1ed4711b2119f6232867ca87702d448354378df635dca1554318a6e3d04b8453d588ca4f52a15c32b2396095467b45b38b66122a9ffc71b08c614f49ff54299eb6597aa12c43f086e472c557979ea82f14e48e55415840217fca8781310395502e2e48c6688bf06dc31644358c7a117c21a85432ea1501e31e8d228dbf1decaa886d10dbd500e560839d14dd0c6e15e831aa2cb17247264cf18b86343a1cdc39b18160e746784d0f87fa18b2601c749180534168b28b2c8b5f16bc6878d068b5f16bc2d48d04a7ff5bfca4151d98e82476268ac7090e16345283cc31f19d13f5e2df8a1c9ee310ec2784d0f8b4a343a058c24101620b327b4cfd71ed23dc483c4d11843635b2383c7071a214fe64d481e727cf059c1ab53e382b24b341ab843f086e33da9edc72108c616fc4a35139a2722952996d32d0a7a065cac153d58a7e164a9e9c6fb0b254f461aa835d02aa33da9e2ce2d19ee0d5a9dec3bb29a54eee02f8038a7730d541ab82dd2d7935b61958d6c971b1d0c5c64d118e121c2c6884f2f8be63cba9aed35d058d4ede0a2952a9e5f1bc479753af82320b229d5c6b328213d8e3808f62832751440c9938ea74f5c84222539f82c20012758c9a11a6525662f98eb0829b25640a64f2f8dee3cbc39f5399aada1cfa9cac2cb058e4e2e08d838a85bf30b416f4c0799ce057a5aecb5d17f6061c603538186f208aa9bfcd430bd14deea0f942329f54dd6b798b1e85bf098416f82c6a6db1d0c5af536981d2030a9b0d71709d14d76a3e82c8a6b7292458480a515094d5621b8cf8a69b17cc39d533f806e009412353338a6a1672996c53d22cd4cae98497291d814bbeb768253048d4b5629b85f51d6204c42f752c5ae2a494e929838ea5372abc37e527d8e862faa939c7010a6e1bf2932d23700714976029857487cb0e3c1f293f8a4a70c9c1bd817d025e0d5a8e5c15b2395490620695f8936b180c37b89b50ae102e601080b90f0d48dea7b8570a3cf04c40d151d98e862ef28e6cb410b522cb26b0c1771ac13e8e7d192dca397054c01c51c78e821d146ca51a58e8249928d0c12f071d31c663893769e47149c0a28f230aa934f629f8d3ca2d704c40af5161a34a468285dc5292d664b727a7c5bd1e9d16562ed89570b361654232947aa13b02fc30281ca8faf1f5c05f8df0927317f449c43c3878650f2839c2290539418e20c9208a0835c8c6b3503b873e2a520c7c635031d3f2e304852b246d063e0c7864a9f5f21648e64697830e14ac34b4fab863e27f26b2c063155d1b76aa985e28d2f1b7434b402b95fe359401589bd0d153e8e0c39642910721bc44196889ec714d469e4a03aeae280a799c71b1a7e1bf2486c575121a14ec29c8241047e00e2485c6670cba242a732c1e316d1383e0f081809be3180ca3485710a76370a6e9c3212d0137462ef90ba9b9f404480b8fcb201e177c2c190ba9b9b048c6994dc79b8e372e6e584cb09923eaa6e5d18f099e3eba33bc6771e6613242678e7c9b8f3ec48cf84cd232137161ef979b1a651de638e87789b8740ec0e647d78c0651a42b885770a7614e422387d700ba40ea6e0c94928a136de2ba8db7250d36f692b81ca9b770ee495f4db986320b126dbc5350bb136ce0ac94d28faf1f5c2234db180ba111a0f4c1e90b3936be1a692929af705646bd4dad8dee1bec8204da9a3e234b4a1d4d7b8df659626b7c9c9147900ae01583db0f2135b635e835a9ad7067c1fc82dd1f3d35a631982b1814a0ac203ac0752139359e03a91e69ac701d48b54d6180ea49726afc07523b1350e03a91ca9a2f01d468b4d4180ea3d8a517c075145d26d603a89b484b301d412c446b80ea11aa36fc0750dbd34fe03a8e649a7b01d4b65467380ea19ca20ec075083934ee03a94a8810701d40414d3980ea4902014c075005134de03a96f49a6b01d4b344d3380ea57c2698c0752c1934a603a916099f701d47d143d980ea0f621ebc07507ad33e603a8d7a99ef01d47074cc580ea37c2661c0751985324603a961298fb01d4afb48db80ea236a63dc07524f9305603a94b6935b01d44d64ba180ea514a495c07512552bf603a944e81ff) (ReplayFast.packedGroup 6 0x540a16dc2db0d150b8e3a18b3e85b7135c34286250bae0ec41ae93cd004a0d5437a86f90df65bb42cf82e305b61c9c381867b1b5d18962eb83b10c4a284411693b90d0a174c2cf82e328be547c5864a11adde094c35e82468c4b00ac2e987030c4a4744221462587b6175c1d8859f05c608b42e993f91422189476283570df617ac49c8b0d963a2d1c59a966116193b162e98a1104063c343424a118bae0ec49fc859f05c60b6c3968685142249841208f1308064b047628a4d163a29b45a38abf1ed210a413995a29d8b0c3c7624a1194223ba285cd6c5089140e601a802502bd40c639c86269d771d0453742e398620b8a07cc0e901f2081a752c3a726f21fd4752936f1d753e267c48363207240c497e8f5e9f0f42e484292fd1f0d3e261d393790ff23e243b18f52a1e71d0468050ef899e5432789d4a9064e489a77ec46904313ba61ee83270e46494a171c2e30d1532663a38c9881ef106407b86c08b632d5c3a3978285c716c41c8951d05c61a1276cc27b04f209cc8774b6d84f209cc85c8f8721ee43cc84281ab13391a3e7718eeb0d1e3b62491cee11dca11d476f48a5a2522db401e8041277d0b8e17185b11dd219ee1c8920506aa0cacb3a86650cce0d749e6805900c200ec012801f280a52a440985d30ca61bec1fa833b135200ac3bd8d312a3e19ec77e8677114a297c13589229dfb44a45b64ee98b620e441ae93cd004a50141aa86f90dea1bec3818dafa70e2b263bd8c5e92473bf475c8eed1ce21ea476448a59d423adc7708ee3114a3ba2171c5b107221c0c34287150e66174c171840304061894491824129e2197460394d306ae4fe437d85eb12723c4a491c71523964ee4194914885c70fd42d8868529e20b8c33286670cba4b0417883910e2a1ccc2e9822d0e060cec4918315277203ac4d086fb06520cac1a88daf005653fc260824700762b24899867695932b245848c1314f9248e38a82bf061e544c49185f31e27513c481c91111f223cc85089029e1b0904762c15f005a2bd2508c70324c21984b778ce7296524a650895188f7324a4762897f22520b5c1d487f90f713b1677c8eaf1d8a3cb4a438f3a9e033c34789868f1e014f0e0788af4a293235457a51339f6644a6139897f92fe120c23e914892ff25fc8a84e7b807e00f40024e799cf239fc23a8e7a9dfb39c477c81091df924b6894892d226541be78484751e153bf67518eb91dea31cc77e4eff9dfe3bda7dac10b03e93ece1d487f90ec601fc7a9810f1f6a11e47d94f7f890611e48374b6d87521fe43b18b6d1ea63dfa7d3c10503e93c167d387630ff20ea274ac06100c60d72086cf0f1d8a3c140868e94a77f010c7c64f7f9f0611f47bf4eb59d3e3b249df8eb49f4f3e9c7a993c30009548e2d8844d0d154ad635a95eb09d127064e092b52b6a3c6aa15c56b087250aaa8ed54b0d8e0d72a3bc35b0df615ca4fcc0fd13f11136a3b844d005527e6075921113f151de2e584d6889b0ec4381844d23d14b16381946106522266a69863d1131472eb76832707ba4b12226c3b12a761134342848b0a323c6c025856b232211e48cc8fcb8cca53c26edc7471679113659683df07b6293c5a08ac115ae1c441f18b490c6a53c435b844d1f962cda31ec6f90c7a18fc521d1cb06ad23fea7594f08b6323fc2cf85b1076247aa47fd5290d1600aca9695232a3a0ec452188ff0d0a1dec5938d3128ee050c6ed551d8a4e0ec4a8e95c30d0a547c58484430a2a10948c85523aa4654b2aa6c5f30ff9548e58c83b12a3a1a14a8f8443160614542139190a8ef10a4a3b9522aa5b54b457f553baa96487c1ae552d963e2cb429395c3169154a6a9483b116ae0ec4bc655298ba654a48f5978caa5347ac5ab54bd8a2637caa43c2d718e54ad6ad384751e29376e6ed8402a32b120c86d4da7ab3a468a575caeb232a369a913c35506ae017c8f751b9acee34c28cdc77b1a6218ba8cacb55076247ac2e786378c6e2d4a6edd4d306ba4fe49608cac9b6b10a4b2e91b89b4f2bac6d38b550b3e135a6d3caeb16aa0b6e16d8b529133158437e42db85b618de3a38b3e85b70ec416d92b489af0ec495a42db96a61a142e58b1d168e0ec42e595290886259ca8e94a91b4e226416d840321b624ec1ed83e3297a00ac78a919b227642945268b0d14da06ac28a826d09ad0b6e6d385cb0886259c5be826723263c5427c810f05b6376c28a8db485b7077432992270b0621148c68875240219b433286490ca2463c89d91950c6e026416d9486aa53172ca8e951f8bfa1c0c8f6877b07b62354758551d87621c0cb7783270e3252cc35e8135025e0e3c37e94818cc24a8a9bdc48f0b252276319908a88bf4deca4093e91e9e59ec22f889caa030fc438f85f307d21cfc413850b097e1ff401a819c889b252476084a302ce54042264e279786061c7134fb98992133c7dc55118136038c07783190591543e2f986288ab31b842ac5427813e026c16553e7aefa03fa8cdd42727cd252e39588a90c6a252cb464f21a33621e21f5c39d07d53c0e78c8f210d1e3c0aa80c421261153fe38d94fba8be1bf212cc23f04b153de31a9274a9df0cd414794e787a65eac1fc5425a446509411f88d8a85750ac1ab54e394821694521454b8a9654526bdc60302b235ec2b854d980be3cf2a66c2372a9d19be337859ca98f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bc32f859c91eb1c8490a859291e7018c85c48bb8e8629c2452c2511495204e87f8d3d00711f6e241847d22f51ee631d8e688d1f3a1c1348e888c7b00d422444d789ae144c28c8c2689af310428a8c22858707f43c340138026135c31e82c307621ea42e986050d1d1ea67e9942b25990b0e009869b05851a3e100862a8587004c31e83b109ae174c3018159259a36046d9972327420b0ca89868f03fa4c8c4a48dc28d1f180c1d881592a264b3474a89511e0d18f600984d70bae176410086030c55135e26b868a889b0e9c2218f612742056447d8d650ae110e6537841f8e8e299a14dc6c101ee03f414d822a883b37546d585171b910e9e301860508850c36336821885cf2bfc578851715f10b6e7bb826d1ed1004e33d951d00250b0e74a80a1081e0aea0e8c91316821454583401383a2004c34582db06ba056c1aa832b0df21bd437d92052dda1c0c40980870ad615a422893970d0a03cc15d82c324021994b9a86ac85871be437d841f0d324fca0e8c68b03a20b0c16d80130d0a498431d92af0b964cfc4fc86c918bd0b0e0e880130d621a2c342863b0e2a498436483c283a3004c16d868b2dde1c0c92587190ad21584901845125dd021e381938680e723d4778406798ea3dfc173401380260b6c0398067010e1c0c8f440878bf615acb7780f32856288a033c2db00e6019c04340f3a8c22352043d4850de61ccc345406785b6019c039c2db00e60d54195835d02b6004cb76920511aa0aec043856d0872288a043c073058601cc16d835d00261c0c2b4873b0d6a01cc16d835d02b6004c2ec87030ad21cec043920109d24ad49318f06810f01cc16d85d90d0a48141aa832b06ba056c00996ed11aa0aec72f80f30df61be438185690e760744393829d0dea52a41fa833b083e45a4270877d0056021c3128923117609ac18683ff1ce62f5c5ed860917b10c363128087124609ac3ed42e7ab9a3ab207cc063088d021e3129129074d01ce342891b00260b6c1fa870306761764393871503a2250404382e70806078c07c921123962e8401592610e7e01cc33286b509821cec2b483a91e0a19dc18688ba8753189413791291e16460c23a8f0885cf0b6c00985d9010e1c544a082dd00e61ad417396ef29a64984a6a81a32dde52a42ec801303a21c9c32983f506760b8401594f1062a1994245810112261ee2173c569272d021e031856b283501ce30087031862056c2b0939c80271a1416d80730026019c161401385b601cc1ae8355010e1acc16185d900263c1c1df82e705890b0e409868a802701cc1aa832b2dda4b9418786f90bb2004c0509201289e4fca0e8c72705b60fd42268aea802700ac187807306aa0b6c04392052dda1bec9e183ff0e72287c3b2835d0bb21c9c2b582b702b61accbc8832b25ca52a415083f506760ea400981d1058611a40188d32861b308c60f860918410b0e19d87da83a309ac5b68ef91ce23bb47518eb91dee40cc76486c3021201ac3d48f4c80270ffc1fa801314da0744332868f1f123e1a0e8c8a51245004e1ff82a1058611a40188d3503a22db400942c3a252248a043c35506564814aeb808705ce0b1a043c35d02b60c3cbc88087158e1a2a086c741280501ce34282db00e60434120823f01420aec2078aaf00ce5212086c07305b608fc12080a10576103c08642bb99ee290a086c23f04820284557810d261215cc46284c12c4a1762086c23f04820284381815306a24a6a039c2db00e6019c48d407392360c3431e88f30d660b6c1209723047e3d84557841d24c20b0c15d865305420fd419d85d90ad61c9ca6993f900560ea4bc1891300e63c140868e7e9227144c28c8b0e80e701cc137891280e73ff47cc913500e64262479c2db0e061fe4479463d861a0b6c4a687390806078c31e8cff139a1a2a67fc06705b530c696585748c7b090411f8703040e038c31e890d155e0d442b786fd0e2a17624a6c2db0e061fe418688f3847e23cc48dd2af0d1523ce16d85d91e0e1c5407c921103c62e8416492c527091fe62fd873a861b0afc16d868b0e2a1ccc1868567272d0c3616d830f25821a2c38a87330b96167c618830d047e13a41ef802b04be0ea4a78848b289e199449088cf123624444798519225218d44a643a987ea548c57543a787521fe43b183a71f663d4c78947f5ae364c4c0818fb08fb718944e088a5075239e43ed88bb1d4a1fd430f83631d5d283e5078ef9090a452a507c48709023bca47ad13d08fa4502009c8f5141e09ac7718ea11d6e3b1c73780131dc9283e76b8ec91ce23ae45078ef8802704b40d5801291773cac45d8f3099fb33f467f4f1380860d8c7b24f0d9d7629c2783c3b108050b6e345933d05b52f765ee95971dce09c48864bdda26e4a9c87c4bd580c2301a5e6cbcd17be18e45ee4bcf9dce448c23e9120979b2f8c5eb8bcf179a2f5438394469e0701842244f018886086277dd17f23113a7674e8efa9dd31d0c5ed4eb5a22611f488a4e9da29a120c8ab47f7a32a43821d3c27326f20e9c3fc87631ea63e742418fa08feb3a743fa87f70f121eac7d38eb49d8b43c47cb82a7225536be6d7826f04e23c0a6d7cdaf22ba49ec8bc4daf84e63c0259acf1d166a09bc1398f10966b3bec13d9136942345bc8b684791e0d25fe897847922610b6e16d951d0cf70ec4345462592fe) (ReplayFast.packedGroup 6 0x38a46f58187094a255485948579296215c4534ba98e8234541f5c7432f0e34746ff8e3307d6379242bc683066e215ca9f8d0490af252ca48869712721a0c88f894b10ad2e9e5d98ba70a562ea24a5c68312960eaa64ccea515a1252e19b80130b9217eca9e919a8d2f3bec34b894b1ded312e7568c989297312c34b88a79df60b8c11087411a2a500c3a18dff1c2e38cc293894a8d2f1a0c63f8efb11aa341445388d51a0a1dec6e289a10d2d3416b2f8c8d84062bd2453cefb189634bc3a08d15280634145a9872b1152229c4388b492a3208d46464d2f9df6312c3a086db280634145a98c2f188a22344a54857821a24fc454874110e2215c5a98d2f20e25452697cd551c4e380a694c29729ca35b2652cca51a5e34a2652cca51aba2f2c7248da11c5e0a1c0c382fd213d34be17f8749173a34bc6cf8ec91b15312e6258efb1de63bde5a58b5714e22a345aa8ead846a0bfc6098eac9de71a0c2fd8ef318963bec341871b049a50c44a18bff06260eec6868c3b96ae37dc3a48c791b3e0bfc143915c97ff0c4c5f18c4917fe2d9c8e08c3b1d930a1c0c3909e98971a0c77b8efb0e3658f468e8b6d0e16469462588a9110a3b243a1874105c64b1c64b4efba23e1a0a77bc5fb066e3bce00988d51ddb17248cd4c4b98961caa446c52911193b8e3a08c2e9a0f1d0c6834b9f845a1d4c5cf835c9aa74a246a94bb38a52149c5d94ec98e821d0c6a84ec78e822d2275cc7411aa90aee06f8355047e0aea756c7471aa53a962d48acc9d3b304c56c45e18c121782646cc87285e323270ace151bf9312ebc3839d1a3930366068c4a9d2b2a0c2d48a80981b1d246064e7f87c606725dfcbcb0e8e2efa601cc03185d31fe19b8c7e9bcf38042158de68cdf1c6c337930c9cf3056c7b147fd8ef61c6c3fe43c19b2e26546798d731b0a34bc6c58d9f196e35fc38883c08ffb17cc7a087fc9ce3460c3edc7db20dd39a652787491475387629e94209bef3d2c6974dd9ac921b4a6c9cd932cbd36562128b0892b31ec4b9189589b1b36343a4874b1c6536366c687471b2937263a4874715c936ce797953f1abd36be2a092329b573f6c7e68004851f17e44e9819907a65bf41478d5e9b2706dc6c98f5a9b03065c37d86f51b01364e37997089b03064cb844d719b2636826b2c54124e134f66528d298e9231e267fc7491ae531d601c846b025e165a169d4ab00b20b4a238c0eb08e10b9e0e882e684af010412b4c5f85123f92618c05902bd04fe6f68e1d027e3812610c7410e8a1b6c6b891c68d3b0fc4a0685f307de516441340e58d3a039260fc6af239d2fce357941097b310ac997957697af1ce42b886fb06b52db63a091cc968734145ab41ed83da294244ed0391e051ec6afa932b1231195e5738adf15ba2274574464b956a2acc55e8ab115761ec455c44b58c66195ca44864a86bf19041af84b4960f5e4c163441da3861072578c5f3286907b65a181ed15dd25360f0894c94874c9c56d47f78fee3b3234bcb5514a22cbc59c8ad916962c4434b8a8c940b1944a46842b1bd911c623884a0922b14ac4e149038e3a4fb233dcbb11bf635246ec86911bed12d625a93ee8c4b190435643ab8e8657fa129c6f50df6019e2cb84930b39004e00980672a3a1b1caa5808d011e0eac1ad8021004a039c07586fb0dea05ec98693e10b39021e16282cd0d624f5a033c3df010e1a6c033825328c20dc448a802f002600c404387030d1641dc00f8d29248e1c5c4818a0484a7021c009868b248e019c3819077088619ec38b81e9006a009429f86851a7e11948b48d230a16261a0f4d3d1047e09049e240f38c72116a033c067010e1a2c3428f0703fa4f0c6e2406781e607a492f80870cf6004c381825306ae055412390b9043e1a2ca858df52f8a00ac033862513820d8c489cab90cfb1d1c560425381e60d44195824700b6497c37a86f9065a0ca4129933f160d0b0e5798af108562bea129c0870d161a149f982c327c907a6043867b252503ce33d808706aa1bec1ae80f327a2360400981e90d0a119452141e98dea1beca6384650d01021e33d80870026259c34540878cf6004c381868b0e2e495404396ef04a60c9c35e8c07244e52041c740878d0a19ec009868b0e2e49540f4870317ae021c1ab83550ce21af41208b6d1225021e0f4868b002619ec5eb86b306520cac043801f04823a5405e95d7059a0c3c27484b11a65021e00987170df6021c5eb92550cfa00c42248b6c8cfb0cac194867d0d9259d4a52944e97af49549dc86fb065a0f8c0bd8fcb20cd2db604d80a109d124b66d7892d206a09ec77f41e98cf6004c38181e92dda5bbc12983270e4a1a2c92a8c07244e0e3c330925a83d31a2c0f4868500261c5cbb54b079cc21cfa0f4c0130d1619ec58381e91e0e078c4a6926124aa110c01589c10c4a019c1d4836317ee1d1c5f941e9a4c2004c38b925503d20c3c15f82410d0a4e5c303853d0b3a4fec913944f0cf907a6009871724aa0b749dc86fb03d2560a583c68b0cf6004c1ae83550df6290e38b81e925061672507c74116c927e63a08be087530ea44e049cd941e3a724a8cb070e862c424a6d36b2c2a05ea4a4c949129a1214243917c929b3c3c2408f0892933bec788492392ae166a0e3d4b1038d246e5a48429163d0b6e16d8e6a92271c840af846b180e)) (q (ReplayFast.packedGroup 6 0x8841c98683053a5bb46cd8aeb1b225bb457894051ada0c9c38183ef0b624c0c337846b00b20b2c16287392ff618aa14ec6df086a1af4341839315d60a74176853d13890bb61c982210d060c9c17686f70e06549498649c584425bb43418393064e1c0c3378c3728090bb6110832705da0e441aa42ed886a088436f86830726271460e8aeb23ce1af414e868304425bb41c99405117a35942cf859b08c60bb25a1c65f2b812bae31d86c913892556b41868a92832f6c3a58bd092534e149ca46df84420e4cb76943c894b4a1427441418072050468b41a18bfa189a0a0c14107e2068221ac2212dde366a1c9c22107d20e4a115c22b0df90e4e25282210e3e0c9c38189550d060e4c02f8353180e489c33094fc87270e4c34182210cce50321c9c43504425bb434184a512aa1af419387030dbe4e1457582212dda364411096ed12aa25043818221064e12944aa8683086a1b7cb7683f11eea53f41c886bd270a059c45e940d0bfa209c25183932e1204d46068d3d1b2e08d449448bd86260e4c6528bfe8dbf40e445e91ff0dbd10d611096ed1b22088425289551df650141c896ed028654044a08c21230a365c5ab8b550e9210d2578c09f0136038c0778db895d71acc9af82cb02360fbc18c495584420f7c6c885fb12aa189a511c7032739255611083df12aa36424f8c02d0062151a115c22b155d274e74a8a8c92531adc110871f064e199c9bb83910726365c4948e490e922baa1c9c745127e22a443883930e8227c48e395351815269e2e4868893073bf4015494d8e922f4230ac6150c5d250665b87491685129611096ef18fd0a3e59c84a51621088611083db051d20be5b38c29014a2f8a236c7411bc90eae45f8ef504d23c2a147c2210652518438183ab08da38440cc85f913a60f4c91285051abe350c4d386a3051e20ba236cd91044251844a0846d04820eac11f8d4306521c0c5788f330d0525061108329129a08841d596b912821c6c341494d87764ee2441c2d31f3d0f0e31d83c28cf7493c6d0924f0cf50eae1d58d908dbf18ec364920725e90eae11083ab28c21b7c341443d84b21aa21d5c221087a0eac236805f0d061c0c38d94ef1106301c486c65d2aa1220e19494610e06037c0a9929a8b87220ca8c446dad72088221ed3bd044110d66b9846d1afd0f0619483d32f5635aa1d5c2210776481419494d329b2539a110c3c1044210d46c187bd0e3a0eac9968b9500261cfc2319472886b08841e08d790d061c6c1d58221078224342e188d5296e10f411684350e7e513c0fe974b05e2122c3a18b55151a3a745a54435802610d41f088d50bf2253467b969d0a0a07f49e18d62929b0d5c38d873f0d9e34cc1fe943a887b0eac1e086830b862354009890d04421c6c126843507c24f4421e86731c5a0d3c115877d0e7d10f6009835b0df633dc8b3969d017610f40fe84e9095e03fa3d4d2032825170e1d5822107820cdc1dd87a9129a170a486c22107821c0c98b42598d9a1b2c07f422187820eac5118c3b1762260c1d583c10bf2288c61d8c25172a004c12c8221121a582c5d9490d944630ec4c183ab078217e46128b95002609641108ba884b33f4c0ac890d087e10dc12c803898770eac1e087030d625622511c3c107563bec2fc8a229767380471a8e3b1c32379c6424bb18e3a52846c34b959b22260e1d5869b07560f041dd894d9b02364c1ab43c1929a2d5c4a683c12f190c6e02d831a929b1d0c1e09774914f1d049ba43c187821a6c1d548578e86325a1e0cd9107563bec19b83c11a1a0eec3818cbf12720934b74894c878336441d588a71df60cdc42b83c0929b30ec60648a787764f8c34547a987761ea46bd45c38baa08842e1485793064c422e1cc431a1a35c41dd83132a820bfc8ba45b19a224e121f5c22927090eae2d88c7f00261a0c23183eb27920eac00f802d27f6426c0af83570df6419a1d5c5b118fe004c34184630b860fac1d58b5716961de488f8b5510ae312c53843ab8b6231fc009868308c6170c1d548578d6634cc18794a5016e4a421f5c3eb16ae31fc2d883eb00261a0c23185c32f191a5ea2a97bb06b50fae63f868310ae16c400984630b861d049ba86db07d5170e00985c30d2e4fec2cd48578b621ff663f868327b6004a34bc0130b8633c4316894d237119ee17f8c788b63215c341867b0ca616c233dc6970d0624e488f867b2a7e34143fe467b972a229c42b86830d2e24e488f871b17622ecc5aa8cf3168618d488f877b1272130438d867b21422ce233dc9430cf52ec66ad8d491a9a35148508d56972b1a0c34b911f0ef624e426088a710ae46145ca8bb316aa33ccac28bb11c1533ce49c8b10976318d44a191852b0a19ee5d88dfb0cf6061c25286d521612ece42b8b4a972b46146ad8d491a8a56146ab48a78d061a5c49c85fb0e06252c453898f8b3e189a4a5c5371e5e53fa453c8570d2e24e4341911f0ef613044a188a7131e252c7178d271796388c7248df3030e14ac19287110c6a48d24c7c8570d2e24e43418943223e1dec26088a712961a0c4a18697223e1dec49c84c10e92263c55f8b951a32340c6798187094a004c2e490b2931f17ec3418697223e24e44c780130b92249c8cd498f864a33fc5ce8d851b3e362c3888635030e14ac91a494b8bf6263c6fb8eed0025229e7218d57178a) (q (ReplayFast.packedGroup 6 0x1dd42aa46e1900e4dca236c293236252941eb413f8e4e050409f411186520a4c4f781112f5600d40cf43978e8611b209fc6e1027e1ff41cb810d045a43cc18f87411ed637ba3fed11f0dc204fc3fe8397872e43ca3fec10d045a43cc18f89fd0e8237b2370cb67027f1d1419b839d1702043411697810e861d0409f8d1d2f0e0c7ca3a89fd0dc20b8a09fc10d045a1d0409f824518760f6c3fe88b11ed63162458c32120f104fe086822d0e82091436d8b85140a2b0418f954f1ed61f9c3f5887511621944395842b1c0e1b2498c813e940b38146908f2114092e163a089fd291a0c7c43b88791a16211c3f5842b17652e065c08b8717022e148ec810d045a28dc5d8831f1ed629325c2cb85170f0e5c51b4b85821a08b45c28b8b170d2e165c28b8baa9e1d043f388750ca210ac5d74b85971610ac3c183db17092ec60868c3b04892e063a08b8091030cd44404b658e0214dc79794fa957f17748ee410d821a0cda51cc31f24e91ca639487411a3a325c5f68e36821b0434b7680a5144f5e041d18eba942b2c2458c842515f50b0ea2982c2821b04340524a038ae248dcb98856e9103190c440445f8b7a117a4fcc3952999096e31f825a938b1c04b0c490b8a72408a391c7231215256624d8da89297044c8ef4615834e28e207ac5f5140651a2052c3df014a18541ed895912960c3ca708bff0d921b3c07a494b92b2185405287270282545c5ff86cf0772261a07ac3db07c634cc04e809b2ebe03d245ecb9b058232fa30ac0a517620f6c45e86b5281e1c9c0a08cd90c2a469245ec69b014918564a582370e86335430a95fd1ed61f9c6f18dfd10ea30922d7c2370e86335430a8f6b1a36353c45e87830b3e4bac2d7494b97de3ba43a19681187d03cea4f873e814b0f7c0529787014a46941ed80f3046e1d043a18d1d28ea335471c89fd0dc3447c71b40f3929602960528727028203cc63189f907b61d045fb8bfd16ca309c3708c3b28e21ff46238c35187218d429581872d323eba370cb65185e269421587e7138a21d4370864893f31c9c0a08bc281e703cc1ed8c4f046e1d044fc8c530bf62854454893f0b3e22bc55f8a27063e27f48cd8e46915f08dca3a88af1ed531665e38d5925a638aa50ac23710e21f8ca8c8a1498a708dc56094751c0e37bc3cd8d5893f3029407983db189e1d0411b8727028230ec14688a9127e27e409fcc3b261a316419092d713fa1f843f487fb108e4ed47ab813e851b08dc3f1828d25ae53346534a15a99a2afa079c0a50e4e05041ed89590d6e1d0475c8a151a3e314c72083e301e638fc3bd8d311a6a2432629c72713f31b243414959aaa22ffa052c3df12b202944a597870e4e08dc1ed87410e86476468e8de51aa2325c45e87832592167c210842b030e37fca3f8e2492971c9c0a08cd88b5f3854a3a85ae8c2b3184a3a8c94814b25641ed88d517fe313c6298c790e0217ec4a5894313f21ed411c88a90e8224fc5fe8b65184e30e42cf80a5030e18547b34c7993f208e43a08c2f17fa1e6c6134c5392b21d0462985fb151631563da88a9131e24fa629c9590e8208dc62987b5115224fc2cf8c5498b3352c2d28d4698ab1dec698862c98a7320c635879b190d313e39381412f012fbe18f832117dd312e6268c4f18b2315462983250c66310a5f6c2391f552f0e3a08bec92b30f7c4ac8bb10e4e05041ed8c631d721d0464f8e411bd22f0c68f89052b3e0a1c05293649887169429395ca9763447c5ff49598e4e05043a08cdc822304448d884bc8ffb17ec29b91650ffa25645d84c3b8e0230ea2d4cb3f0b522caa61dc6b10ff130963a1842b17d61942610c4270055264616a8990981b08dc7d54c0baf3236225ffc7270d052fa667d937e97c7042492447718ab61dc47a88a44976705143724bb18ffa4c2212dc33104b52ea640980390df611942ce4b9b840217fca0a8dbc972b1d045604b678e82332a511c741199d27c60a294d1254a1caa4e2c1452d665c024d2cc2f2e022d9249ec11f059924361dc840291871d0c63048bd8e165564acf439da2720e741d18a8e915f0c8467447fdabde4b5236fce1d07b60ce233dc1091c8919be3b8893d17d116c613697a88a0b1c9c0a0443583ba22ba1d2c09f1f521ce4a88429d94d20e945734141828258e4110414184420fa4110871f064e1c0c14e8939086a090411f8db302820a74341877b04420fc41f78cc326e2269221ac141053a1a0c3bd822107de0fc4b768af11256597c661429d8d061dec11083ef07e2050421a829d05ba1414a5b92568a0b17fc2829231048e00bc07f429d844205043818cbf0d0617fc193835506b6053c0aa829d0b622e6c345429daa7e34fc14e45b1844205041f8832706b6053c461871f0e061a0c21a877b07de514491880ff13e2243437e44358e0632fc88f86b48727026c0718cc885db19ec8e0429d8e3e50346af91d72701050611083e902821a0c1c986672619050614e868304420c9c21a814106a6489ca7e414187261a0c11096ef05da0a7411f824115d610d46c896ef0e060c9ca2283f107de24e42d895010282026c0718319040a5d6431544358ffa0e4a176c22107be36441c9868315d60a74a6a82dd05da08841ef83f1261a0674b3d94b3186e0e4445e859f294d0bb6110871f0a6a288c0ad8063143a16fc345429d8dbe) (ReplayFast.packedGroup 6 0xe442b8c5cd0e6504ae37d8331066648dc2b8812b02b91c1e1ef86852c12122a37bca79073e29ca36fd02714ce2b941cf8a9e8db728ec1cf8a348d271d2c52d46478d7a179e95191a126ed12b65338a6314d629742568a5e8bc72a9411c8bde8513001414482a9200109d6882827b1dbd09ae13582748bab297c2158a6084eb3b6495b8ed684d709d413582791ddd0b8e1718a53046e29ca2d9d5ef182116be19995c68b5716fc0958157087e5d52257c4af104d16a62e5924a8b4b1d1c5a745958e321bfc2c0c6f70df631c22a5c74915d114be0bb8d40895b109c4cd906a885b4ec42238572831f08e40c7441d883a38f4a5e8dd4877308a45834387a18e449219fd2bf07ba49bc5cd42e384725a12148c809128908be377907684430f7c1d041958bfa57246ba80fe82574d5469b40d98fe640f40b540bb817e1814a47852f039502d619b804f8a0a0e7409f82210c0a036438091ed027e1a6c09f80b503fa07e406c870104421f7446a8bf31a66013c38e94b5085a4cca027c13f016a07f406c870104421f7446a8af501b21c0409f822117e61f74117893f0e4e1a0421d804f0de623140a18194809f04fc05a822101b21c043ee88d50e4e1a0421d81fd1a664a5427480b5027e06e409f80d90e0208843ee8bf3016a07f446a8d330e0e1814117893f115207e40c083fd281e152426387270176070427284e10aea15dc6b385250bb20844239873f0a1a04ac1718635115a013c44d833f11ad04ae6e78fc4809f24fc454888510e218d4456951528ca226c027812b245610242039196816b04fc06c870104421f745f9872707c20f8c14893c900560e1c3bc85b31b8a2bf449f80b51152241c442814302a251446c3930d09461adc4b18aa50a961ed43858c64870f4f243404291844204fc06c8bf30e021f7411783e10e4e0ee42018315016a241c0a8927d070d08be3938c990b52274c6e9961c832b1d0445487e3095a5c9a06cc13f04421c9c0ca83db045e0364146c60507b6476c05f948f039604c44f29450845f0a341ff822e851b25d494792e2845f181435980bf291e072c098828c832b08bc09f82210c0a1c9c12283b9032a1cec93e8e5a832b1c9c09f8291044218140ca81fd045e1abcb5788a70b0234cc3bc86828b031c9c1dc82450c0a06540fe85d50d06513c1ff824d22c23aac42b454b954a1ed4b318c68885b05ec09c842c8a5b14b481b81dd215514b60ec81db20d10a46393890d027e0884148852d016a48bc92889070a5f04c491f452d87c20c52148c3db07c608bc09f82210e4e1cd435793fd016a48bc483813124ae058c91f802309d20ce42f382910b2a51ac36f4291a9220a44258d5252aa112b644287b5154a2a4455384ad154510b63bc8dae852324fc45482910f6a3362148c7072d5e1c9c5e685af18950366302819503f21a2c1488d3509620362148c6b3017e18144ba92e3052246ac1244397847628ba146d28102c6008c6be422f8d3604fa110c13f014a088411692df045e0f6c14687010c06503c97d86b1070e167c6f881570492087c10e89c516d90e1e301893f115a22a455288712b7a19440a184212612370a146c727014a08bc1ed822d19b21d043a183971bfe1e6c6a8422f8442029409f8727045e503c15f8dba845f04fc11080a50e4e08ba11dc037276508be10085ff07724a0415e92be83934c0c5b081c884430914052413f84420e7419b813f04431c9c110413f827e0e1c380860123da08bc146823b0e821d0c68e8553192d08ee66c822f827e0e1c380822f0d661fe2117c3db0e820a3411788b1115e5a045f0422f87b604fc146838728e21f3c0158741085a587c31a84c712e6316c6688c8f12e232cc49f88ad050e0c94454823b045e226c442852d0a5e14ac349969728b510b6b0f8c4d195216ac2d2438787b60a342168581070e178c3a1947518560c7c38586352e0227c43f387e110ea152c3a945e3a8ea4db21c3c581085a0a345c68d070c6a1c9c0a289f1070e2fc22c0ccd9085b04fc2f1828d0bfa10b42c08b9528ea47b4771978513e11606216828d0b0251d450745818e822e4a216c5e3027e17f4359828d0c6a191ca1f842d14461c2c3a08cb30b023342323c741195d178e14685e30c8e1b6c46194751dd11b6eb40874319a9191e66c85e3827e2d9c09f85fd11aa21043fe89a107c6209c2578d328b4b1cac4548be510e254d22c0c325188510b62fe86271d62167c6c187fc851b04fc2c086b3282216044f7828d05c604fc2fe87411c0e2f1c4c789f0851b0f6c09f82a1098e1c9c14687410e8634748ec8dff0db6281c6a889f1028a58b48e487e10fd21ef491e87ed0f46389462085290f42061c85d8fa311be075c2f19479085a13fc7a4428d827e3f0439487410db622c42d29491127e27c44548d0b0fc60a344d245a5975e2e5c5db85a51886191c49f446d8d6617f47e0873b0dd611b24f7caa519b227bc09f472992063ac22c0c581140a1ca41714a058b025e0439494710f9e00ac5028741194128163da87411152387c2d5893e8e532fcc09f4581940a2e0409f872705c61d043a191d91bfe1abc4f8872923921604b8e8aea97033364502c13f140a2d9e5b388410e82321c4f88b6e96cf04fc2fe8c54940b04fc55289ef81ca1ff4420c5fd131d1ff63a0893f199e334c45485291082)))) (q (q (ReplayFast.packedGroup 6 0xf0a2d3c5a7011e047431645a7861a055446c86fb00260eec34287150e06169c33695210cf2279c221864d84321e422d3c30d02aa236400986851f3e00ac2d383130ded169e00983bb0e2a0cac37d8703223e0fac81885639afa4fdc16344d7811e02340749578861b05541ad429b8b4e16c213cc313116a2f74349848a82ab004c1dd873100260eec342827902b2552c1a9834f0e2a1c0c1c886710ac600ac186802b02b21c54381867102aa053caa58013299222d45ee84d70c0a41dcb5793671f5219cc14d821889af135c32682668327064cbaf81fb271d1f7617e83031515158e13c815900260eec3428715069e1c0c338954b0ffa1b0414ac219005509e600987dd00260eec398801307761a14aa58353069e1c5438187e3143e056c69f86fd24e6505c2b285390ac600ac42094e729de0a5413c86b48b4f19bc10483090916169cb86427984324804234827909d1210638a8a1f02b634fc009954b0e061bf42b28539043211a407e80fb07e51f8e00983bb0d0a0d3c38a87030ce240e4aa587e290272e9c51f8a4917b229023fec0fd26351bde3378bdd0dee32f23f1c77b13051f76076946101de0fca3dad0e721d611e476a47a1914a28da3cdc69f0c891c2eb8e90cf0589071eaa59285011e1c2c7cf835b01ce04742fc81c68c7b008431e4771a50a24f40474573955e15ca394c01313611c2e942967f011d1c1e07480e707e51bde3a48b1f0b462cb236fc3ab220d16c610482e71e72455c89185b121d91b6e735846b08fa39d2337ca5b0c8f1d2453745e79d7a42a423e90a68b5b3eb473b847d1f611606a75873e878b369c78f433faee22a3219ec6f30b010a7689e8503228908fe809900d08ea403a110c08b23ca497206fc22101be2442110c33f067a0c9c38185e72d860e44337864700be08fc06f833d07be179c19f83270c8e088458c866f00be0a741c889670e060b7418993471a7e53f46fa867f2a962bec1e28b350b5a2cea1e2cc090e92311211fc23f102600e433083c48bcf179c19f80df0722552414e45e7867e0cf41c880132a621a0a19fc0df067a0f7c14e8391067e179a337c33d07225012323c33d064e0e441ab45e7867a0f7c06f839102a60a7614e8b4a82a70c9c38c825d249a054c3cd94048b5f173492545719bb253c2294cdab1cea11d4235cfdf21023f7c7b98fd0889336ac21184771ce90fbeaf7956287bb4ebc9ae43c98bee2b1a1e2c7250b5d0e7e3a38e1287271bfc83b43598bfa18aa19ec3df01be3b2a15dca8d1622058459080c724d2294213cc0eb2be509d62e6868482e3098499c817082c733ec27640df82c6037c0a0422182a639e20b6c18525b5058e11080df81be03bc076802d005e1c641c88163064e51840b6827504f2259c9bb825d0cce2da213cc275005a007c0179405048e49340af816d074909d692a802f064e03bc016871926ee4cdca78416d8ae25bba0b1c0df003e00c438c839102da058c39985cf0b96112447c83df057610a4bd080e3003e47cc0778af106321bdc49a827482c705b406f97a101c6007c8f980ed013600b404e833d02c60f7c10683930db63ddc13c8e6a867b037ca9383df08d605b4bd080ef01c6028404d809f15e23d0c18c86f7126a421c17f90fb0bbe443a0b6c8cf01bf037c0b683910e321ccc2e78685296e037c1c887190e6605b42e7868512ce5034a2f833c867f0c9ca06833d8e321bfc32e866718e10aee81d8ada84bb0c9c1ac924d0bce08fca02416d87221c6406f87330b9e259c342816d05760cf4193924d07ba053c9bb825d07e20fa41cf433d867a0f7c7a1433d81be0e444b3816d05760cf438c87330b9e1a142e5859f07be0cfc1f883e907de0e7e3bd8cc2867f0cfc01583e90852570c3b88845107e1d2443a87fb0c921944371823716ee2a946588fe107910cfe294852716450cf606f83910e321ccc2e583df073d0aee1c887190e66172c4b382bb07220c9c19e42bb87221c6439985cb0b9e167c4b382bb067e1bdc2358235073e14a40158db508522a6caa395ae873f2a641cf8ade857709141c887190e66172c2e7896702c20f7c37b8f4306261b6c11a82ff1fce0aec54c8a9b1b6a272215dc39f247105b606f83910e321ccc2e786850b96259c15d8013078a4934a02822d07ba5c7c601888d02da211443a86512a3210a460c43dd8e321ccc19385cb0dfe52cc91381352e660e3a1e2c7190e66172c1938967067b1ca49dc42bb81be0e4438c87330b96173c2cf864705765c7c19e846b14c2297429495c314d90cf637f83d507ba22f495f42bb81be0e4438c87330b9e172c2cf83df1e860aec5308a5d085219bc422883f10ea1fec3a4865117ce0cf41f48bfb16ba0f1219fc3d5067d191e1c887190e66172c2e7896707be3d0c530874900563144383446b94ca2a741cf8ae285771b6c51840df8722037c36f86470e324934a02823f064e0aea06fc3910c8e1b7c06f9405047e090492683270dfe47ac2e9846b1a2e1a1438c86ff1e661984ae34571864e1c6400982bbaa6219fc2f340df8e320e442b886df0722191c37f832701be0aec29c924d02a63ccc34246df87be1b7a383cdb51809178e55282370bc5191e1ef87070e1619fc1c887190dbe54c41acc3270e52191c1ac82dd0f37496c9bb4729864e50149268155029e4d1c9bb470b8e32) (q (ReplayFast.packedGroup 6 0x44ec89f920109225cb47784873a28a075c049914109f2084c08088ad10da537c41985dd0a3a131c2658872915b07ac10980691de2125c4d989b70b1618b2109d1410426450c240913b08f644f407594010cd205d439f4873a3ba44fa109c8bd08e6450407588bf02ea0624332857910e651ec8a2811f022e04746e5912d1f2e432c456876910c2084a45fc8bd01d6451c45f913b280219a439f48bfa28a450427d810109063bc408f8117023a44b47cb90cb0db2133c456861f190122f6239914100e644f423a94dd227522be2078446915b273c90f90f091533cf489548a793aa44aa452d6d9113715ec8a2488d99be3bc2443c0ab01520a940d394f3225522160eb914490e73bc48a080730906500489d46ebaed20502107c4f7021e147441b92bb0ec2607205dc939040202fc35985fd1ee202ec107436f864208e4a8c82872a0e21ba146c6b3051a47b4a1f81fd03f21bac12c836e90e319fc00948578e6222d45ee484199223afa327c64f0ab3211c2ac45af81be2b0a297c5350a5e5f0212ec3ad0e32004c409867f0b5e0972409c013076254c239bc10b2515065631385fd0bfe26f4316873723d6065496887e59e0200aa374c7170b2d14fe8ab918904e23ce21c0cd6f15e5064e0c98bdc832b0624730950b0e2e00d429f859703c20e040bd40e581ca1acc2fe86ed0dd217ac39f81e705de065405b90e32cbe048416447e38e922a9a144c28918bd1f7601193f48fa3025c9ec47bb8f761f44769847b1da91f4623e847f21d91eee8748ed1090e43aa3dac1fd01fd1e462ff92808eab491496e472982b25a3ca1b808706ad1bde30187de8dbf0eb404346db85fe0944856959e8d2f0bfc34b46a9846e58c43e887e510e657f437189ca87871ac4b01971d07851a5e11993628d2711f432b4679979e4174243847b1dc119ce1358a708caf39ec040464d81be583a1ecc17d07b205ea314c10b010916c608c947c8737037c1cd8d0c8b4f073c0e581312e31158e3be94f084d709ac4e3453b82820d741ad8713065a49c437d867f0e62165c04344d9838e19ba258c3ad14191296031805d1af9122e78c8f1f0bbe3af2155c28705562804b44444dacfa221ca9b44239ec25c8c9d080828833133c8f084aa848f016c97d82468783041c5fc43ab89ea132490943a7879a0ce21a7c4750f750c361e694b085fb1e2440885830a065eb418b42b180860204bbb810b21a509fe99c920284f31c0c9928696838f0bf43ee8a7883270f040c981c704d20eac2bf8ea2838f3b842bf8ea0832722fc13b8271207d035e398872f010e19fc1d88391069e0d4c06b819325b212744be805325e601e40a1870320721af48b58c0707a618c432289d10d461294337830d2a1e09e40e382b11481071e29383a7038e1d2432b41c7838e1684bc18ab904fe2cea186c813083229a45308a63061a297a20cc27908320ac658c8b0315be0ac453f44198a4e0e9c3a48ae717b22b721d3cb4917b22c3a14dd127231609a48ad4193869e035c398872f010e19fc38183eb2d5e5324250945d0bfa1af481c945d17aa4d9c32240d78e5e0ec406b92e1271d035e06b970706a60d3c398872f010e0ec40c984390cfe0a6c38183eb05d62f741d38393038e0bf41e08278874f1c0c1f583a685fb0bfc17e8aec87d710649cc419381ae1cc439783b10bfe064c31443c18dbe15fc821891d1d4d064e675814f0382064a14dc70306261ff483b9665074d035e1d880d7259e4b8407483f2838f071c54540d7810e19fc397903927325c1c1a9834f0e620ec41c883c101ae12820e3c7471505035e104903927321af4131870328ba2f54318864526ce1abc27184d907d6035c91686a90d6e19bc5ee8309038e0a6cb868b2487d74c1ca5d43c1810e19fc397903927321af41a787310e0639348ff86fd0c8a307c1d3d45d09410c362938bd8853739cc3aa857f117d09e6596825f8e922b820e3ca8714ea116c53b408782aa004c1dd8087038e180c38187310e7623ecb6692ed2df614e429d8063088e13946e189bd2d5d071e00983bb0d0a1c5438181c7069a536c00983bb0e621a140e386c7045f0a6c015420d857e0c4a0e3c155010e0d6c196832b0df6071c7cf801307761a1438a87030e6209e41d3844d0e7608bc9b396e909b613948398dc3039e33bc72688b5041a3e4c074825f17ba250213cc68504f21994aa8427980260eec3988087038e1932043c01307761cc40434241add65c220d1c74714dd021e043834d00260eec342815504f2090439494690026082436387150e060a6c0319325088e10b49d594110a763cf427283c103463f2c36d8e688483004c13c83bb0d0a021c1a68729116a004c10486c704824cfcac7848b1f961ed416ec7471e7d090636387150e0609049e0829b9f96086213cc013077626f400983bb0d0a021c1a687031c9a09e416e933f0a8e12c213cc7150e061dec360802b0d8e09049e08218810f05547cf801307761a1438a8703061a1bec19685a7041209e4942808f29ba03a4073811f28ee021c0ce88b51a52108c7c98b6f0e8e2daa13cc0130b4e0c3419586fb07761a140aa802b07d60c4c13c8bd728225d3414d427980261c54381938704f10fae7cf87150ac62f5cba683ea8ac7004c7cf8715116a5d341f586b30b610fae00987030ce60fac2b146738d92) (ReplayFast.packedGroup 6 0x2754a3391470d1a0b5436c89d7272220ea0c1c0e701d203ac8a0861f21962e847cb811d1de200f40348121225a18648a184f904260404449876d0ee64aec3b0883d198e147c17c88b70c16367422b913b0ca61264342406ba282187c8658121225a039c07480eb17423e5c08e8ef109f2084c20584cb00d640bc3b687692576201cb6c8609094d01ae8a084cb0426040407482a105520a94878912b28ce1a342548825100e1d844198cc705fe147a00dd141228a13e4109806b227a006c7cb8183219604740908ef1225a00f405b913f099621cc5f182f3145502de08e8ef1007a048489680b7228213e4109810100321474515883504d61dac44982a1054a229a00cc121225a0474049806f228213e4109810101d6039c0718e5d098e133c20d885b227644ac207955d05a212fc34680190f921f1c3e687610eee36640fb81db2096018c84a813707b1006615282d1081e01bc14594a3042200648788d390a8a06941e081db03ba425409b904a834b4aec22985790b062894ae9904a8307024c037914109f2084c08081d70306004495e883304ae147477884c70996133c89f913b00ae12744574183816e450427c821303063bc408f912d05a244ac20c8837106a4aec411876b043644fc20584cb2db214cc2538583212a177482583cf0349086e8a0810101d21a8420d89cf21e2086ca3382e505420f3c46280ac8837131c2679109081e44ea20cc2132282040472e851d098e132c20d913e8307075c8a084f9042604040758257106e219428e84c70996133c89f913b11aa557205bd14109f2084c0809147016e44b408f8ef1030644fc26586630a39060e8a380b7225a047c7788121219601bc10991410306106445c866384ae20da20cc0b7225a048486581d7023e3bc48a084f90426040407586bb083244ec12b883710ca147430884c7071b1774aae425784261d8466f41839de2432c0499141042600443ae8cde816f024c037914109f2084c08080eb01ce397417882d50db246ec4a58837106a20cc86587610ed621b4864811d03ee077484a8ef110e6412c01e913f026e221c26384cf02f6535c89d838d2ece480c69c401b80d644f403791450426450408d8119225a432c05b913f0132006c8a382d50db2252a00dd13f08160464865811b225a045c778806f2282451410986b70036060c89d401b89f2010c1d584c9145620dc41a801b04ee203441182d10862170c6ef4183a27e102c08c90cb03ae046c896806f228213e41098101030644ac5fc92bb08a615ec8a184990055060e02e913f0236045c7789141030607dc15c8f3c83ef3bc4135825721e1060e205914109f2084c07580e701d239743ae8811262a114c32985790b061b4c825873d0d3e3b3a05bc1192196075c08d912d00de450427c8213020202dc3ae87670ec2204441e8bf9030614748dd912b080a131c8849146816f046486581d7023644b4037914109f2084c0808e5d016e14748dd84c7228e106c8958bf903ee4aec0c1441ba21242343318d8883ef046486581171de2084c004837c8307084c8a0811b225a46ec8a384f902021474263885b0232432c0eb81171de203ac0738e5d08a622542bc85830ca6412c846912b1cb2219c30885dd083612f437e80350e3e060a05bc1192196045c778914104260404001811b225a03ac72e82d505a2451c89586a1016e12fc39e8d88816f046c89682d122560b548a381171de202dc8a0406ba282451427c877f115a44fc20a888d1f2e045c08d8ef1225a0b54168806b228e44ac41b91090ec202de05b84dd13aa44ec13581f6911b45143bf88ad227e450427c821311861db43b98761107a01ac896811f1119230e8a2877f115a44fc20a80e311863bc408f811d225a432c16a82d1228e44ac88486a1098e48644e788d10bee43c47fb975704364eea461c8ad227e036c8a084f904260404461875d0ece218441e851d098e477446ac5dd0c2123160d590949187084c66f48ada28213e410988c3106e20d43b0880d10461dac456912d0236047c4468f96915b450416a82d1228e44ac4628f97115a265c4d785dd0bbe069c7fa9094918b045c7789147042645040ba913b008613240fb84091bbe10c413b85c29187084c8a081010a3a132c2648f972276046c89682d511891dfe8a0914509f2084c0068f97022e046c08c8ef1225a1dfc8dd806b228e44fc0ba83ab22751dfe77890cb2282084c080800280d7084c8a081010a3a131c035400380d220dc41987610022000c040406ba3ba084c8a08e5d2376451c332885b1c3a5c5a006d141228a13e4109810101d6024c006904b00d60774436877f106621ac28e84c7099e132c89d913f23ba177430785790afa22fea269142801b45048a284f9020203ac07480e3001a432c08e934b1de244b403488c3219222fc84a48c582ea451a45fc1371de200f489682132282040466f875f0ece1dac41e88bf110d230e1099141020220cc28e88bfa376133c8a388ad82ea44ea439cef1007a01a4896914109f2084c08080e909962f8c28e8a2b05420a94419826b22564324a7283cf212900360499141228a13e410980e910e615e44568807002201a4000800d1de2047c89688bf227e132c5f184a905420aa4152868d21e2519c89548bf80d23bc424b9200915b084c8a081010eba20cc28e84cf0996))) (q (ReplayFast.packedGroup 6 0x1241e7815f103607043b38cdf1f2d0efe2bc82f5227a450c1e58ef108fe0efc263914109ee043c1e792bb106e0a4428e43cf85ea44f40248453080a3c0a1dfc2f5227a11fc02480012c52103c89f82972db23e5c40b83bf28961eb486581a713c645121e5c0610002022a195c0490c790bd60308049268508862be91448093012417a9143228200041958481090e44ec77885650ada0882195c2f52286450402482a9a28a186457c404985ea450c8a08049079644eca3f832b227a226c154432b892e3bc4bbb8767107a0a441d5913f2e2e477433284c7228e13ec90942a985ea0f2c89d8473228645042a4832b227a125c77882a92eed0cae1e5913b08e60bd48a191410a92367419588168797012423982f5228645042a4843b093a123c778913d072e3e5c1df90cb0c42226c59243979136337c154c32b0ec5012623982f5228645042a480010af20aa489e8049129e47941cb404985ea0aa489e93c90af211cc8a191410a9200041c58f97009244ec24e83979de227fc195c8510b6a0a4630c91448093367402484cf05210aa69e48473228215240008497091e3bc489d947f129e010cbbb91dd07161d7c89f8dc710160aa217ad1410a9200042b5913b06560bd4263839707834b3c7784397861a010cbbb875f10162514249913c865745042b5913b00560c360008475090644f40138ef085eb450417a85cd12a215ac89d8001099e3e5c1df80590716432c0d381bb212a0c348f98ef0861b074c08997770ec61eb431181f085e75ddc264840905e50bd6173914085e7564c3af42a9881210ba14bc47f266a337a12bc5db0c0636da113d2f3219508760b0815d026a15ba10dd02523da1eca109c051014d07ce00091e48307132c6e84117af9a3bc2070cef1007a01842bc84110826103c2068c1d227e44f40398c57242d02debd08396815b0cf490340ab92c2412a053c00123e5011e26787b6803700048f2913b29ae15e44ae849f243e24ec89e8d2d21e244b47cb82a921b900668a1800d893e023c000c0011f2e045c7788069023644b48a280192196075c8a0861f001a13e400d82130202039c053912b008e0ae413586290eba1d8c3b387ad107a0c340fa88b9212a0bec86440a780d2075c30f84f9012e0b4472c8bf912961eb43b081f5060618a2023c01b01d2089c1e582968003451400c90cb2282187c27c82130202024c053851d106a20cc41c876b0f5a02ac0f980a90002011c01e801121e23bc4910912d05ea02b2055c0ab1fee0064865800d01ce069c0d58182814f450426780a7227502ae8a091450032432c30f84f90426040402281af07b244ec05396bf0151029e006914101d6131c265955d227d00668a2801b01d6039c0748ba102423e5c89680191fee029c3cc80ab05420a9410d912b212a076c1138297035a04a49c440ab814e1db407380e901d62e847cb811d1de200f400691410202506481780ab227644fc263955c814f039c07480eb17423e5c08e82571de10066006914500360fdc84a81db0032029c10e83510491029e07380e901d62e847cb8093023a3bc401e8121225a45048a284f90426040413590f1198e1fd4154875f05aa0b443b59147225640bc055841b227d0066090912d01ce03a40758ba11f2e047477882132282017c030826b21e244ec66382a925f25062006c01b0df645042ee800d003242542f587390bee029c7cb81ab035a432c7fb811d024244b405b805f00c209ac87882cd22760aa42678bd2816f006c2ee800d003242540538f97035a3fdc76081a70df21bd472e8c06814f006c37d85dd003217ac2fb87391d8217c484a800d034e038c08c90cb03523fdc09980592ede05941a8832919ee0cac25d8928803300340d389a9003500368a0914509f2006c109810107823e5c1e790cb023a0484778912d001a186400c9143227a02dc06d904b014e5cfc1e89094814f00f403480930f324a743b0876f01c2331c17980a687a30484896811d1de2084c10d88a281b704e42c58960816f006489e9145228218648a1801b03b6077484a904b070a5272006c3cf2196048408e83c11f2e45141e880db001a21cc89e80b7227d0f4608091410426451427c83c11f2e0f3c865811d1de2048489683d107b244ec00d860f0af20fe4825813912c10f4601e886510c6219c3b0876b1072331c05382ff0a450f3e1e08f972282451427c801b04260404073861f03ae0f4482583d922760fe4307886b079d0fe68a280eb0af2160c2be88bf22790f6626796bf135d0f0600d80e707820f4609c94f8879f1ebc0f843c1a282451408c90cb0c3e046c89681171de2084c08080eb20961e3c3d587a70f5e1d8417e883d056244f48dd913b280219948a342e58936552a145ce6d2129086e00d86f90dea1bec0748e5d05420a941e8912a83ef49ac8a141a589ea44fa0c1c3f9212903e62bc8d9c803745040758e5d228a006c30c9143003244f4249806b031211bc6d6920680d7124c2c4858520c5006607380e901d645048a2861f21962e847cb811d1de200f4090912d0c32450c109806b227e060c2638517099e006489d9147081e0b540d292b304d6126407c41a5a282133c89d912d05420aa415290f12256018c79e418380d644fc07380e901d6450430f90cb17423e5c08e8ef1024244b427c818305420aa415290f12256) (q (ReplayFast.packedGroup 6 0x42540d291430092185c000857d1d0a1e4c90588530ec616d42a483c1004e01240008cdf1f2e57cc0b4838a838300240d2802703820fdca0e947f02bd07060d2862d0091057e0b0815f00be48120b7c2fd228905a649c8164825b00040d29143001244ec23b844f2ce200aa004c1a52286009c02486170002018400491b50ada17f42f98f97038244f40fd816f227e41fc8a091450c5a0a748a381090af60fdc8f790950a5a412c639812d02d226ac41986bb0a4507ee0e0913d034a450c23d91408383012400485fd0ada1034247962882df00041e08027000200248da8f97034a05bc8a14009801245020b7c89b052d0026004913d034a450c013800108f605bc41b8761038244fc0fd8f9719be0f020fdc4dd071505be004913d02de07ec0d2914308f613dc03080490c2e029c778810f0a3a131c22541fb804e40e20e0c1a5228611ec95d88a482df152489e81a5228611ec01380490c2e00040b78ef1038220dc3b0884f19be16ec7cb8727071610ec34541c1834a450c23d820f072e3e5a0b7d13d034a450c23d8117893a00aa004c0610002045c8a080091f2e05bc0308085098e132c89f8cfb091e4e82042c1a52286121c66f8767107a040c024861703f61472004c1a52286009c00095f3071613742639141227e13d40e08ef1021e121c1078837106a1d84411974901020214878800925820ae42548175125907060d2804909224ab4317416f834a450c0008125025e04c4825909503b207047cb848f044205bc3c9883d041e0244778420f804e4504000838b034a450c0248617021e121c08241c1891e04bc8258131212a076409281a52286012430b822102de1e3490587ab0ec6282486592ad1de2337c2439140834b06940e0820f227601842b59342841f450400092cf1de2062c0fdc4f92289070624981a5800201249678ef10c2e44f40d2914100e613dc087818b227615ac0e084c7041e147432988370ec2337c7cb84e50bfa4e5c34341c1831644ec08780270092185c000944b2c523e5c2078cdf227e1d9c265982a834b44f48a08001259e3bc427b832b0317009c024861707a25ddc9859212820b131c26e81a50a39009e0138f9703824f2c02440278092009c9e540e18206337c17a8762804f0414778803d004e44ec03081a7009206dc0fd8201212a062c825936b2ba659ec8a080e1038a070c26384cb292644fc05084c30a5e51520e2d1411de2121c039858b2285062e09681d91de2040c0348093228207143c4818b02de13dc27a8579227a44fc2479200838b4504778803d02061da43ae94c30152337c89f84c708e6121c039840f2286524c900418b83b21e243ca886d252e062c167938c820b089c024802722760b942ff81eb0c5d009e0138103020a089c7784027834e012430b8001038a450c17b80272c8a450489e847309ee0f6217bc1a707963bc20e2c1a70002071482582f7079726748a042f791223bc217ac7ad110a07c20e2c221034e07143b789af228107160d380490c2e482c3d689f30f1e42540db90ca8387337c08193f083770b3c07f4049809245120b4c8110f12114c00b816e809306ec89d82f5228645040e2800107f2069c0b4904b11223bc402490cb05ee15ec1df4049800201240b4904b11220fe417a9143228218640dd913b00c239740e081b703864dacae98f97212a520c0708b3108961cec2ef84db227d0bde4f187ad13fe0efa0b4d14105ea450c0dd913b038a05a417b8ef082d30bd48a1857d02d2450430c81bb22760f2c0e243f9a2820bd48a18619037644ec03081c5009247bc825857d05ee3bc41e5c4910b362c9217bc47305ee0efe247913c85ef043c0ee920f03df0bf4857400383ae044c41b883900061d843d68cdf010a5d247da8f9705ee43c4960912c83770bd48a19141038a11cc00091450c3213e40f790cb0376412c4488ef12eee16343b381a7107a0f4490941bb83ae044c27c86190afa0efc30785dd037642540968e8514161e4c0d3883d07a214720ddc1310376079c0cf41bb834e06ec1ec8f96877f044c433886b10721ebc28e83cb0f1d07be00083bf228a0bd48a1914103de412c2be81c51d0a0e24905913d0ec65ddc24b8ef083df00040f0889103dd0f3ea2189f283df3bc40f78206814f014c05343cb834e0f4217ad14100020bd41e583c087130e246ce43cb879644ec8658113038a11ccbbb8767107a0f3c1e891450c3e306a1e8c001098e133c1c58f96879f0f2c89d97770ec61eb48658113034e26747cb81bb212a074c0f8861f22890f2e24c81c485eb45040e282f50657126489d42f585ea4bcc77842f5800248740f7c1a7038207ba0e2c04900020bd489d832b2c8a3bc40e290cb0ba615e48a097770eba20443c48d9d227a162c82589f3077f42540db8e4a861b1d74408829d278d07161df81c5061a004c5218a3c861b07140248160838b000419596451de20bd489d81a7228207140f7c99d1f2d071618681a7000201640dd81c5212a02540e98aff0116044c0008e5d1de201a4021977703de1d743b183f50f5a07c4288886d059e0bec9e7912c877f0cac17a913b061a4502195d14300923774a859143009222d217ac32b00920bd445a914286570bd402485d285eb0efc1728ef122820bd489e847d0656432c8a2861f15f10cae17a913d0af211f427b832b00c2) (ReplayFast.packedGroup 6 0x7c43d7883d0f561e143d380a1094600247fb800109024e4c45c800b001e051c0dd8010819b032c07c8f970946450404891430c3200247fb902509ba137c89d8fdd0aa2189c5d540cb81f23e5c2519141012201448a1861909f202840048ff70002069c81284c709ba44ec02685510902032c28e883725761e34406884f19825b7c21784330b7644f48258405027e1424a168591198a0f92065d141228603e47cb81a70946024481284dd227612040048ff7009a131c3d9861909f2061406680cb02260454865912d02960ad4960904b225643c42be8215086a14c436e40919de2043c04840c580a2031401c82ef2351034e30d80091fee10142078415227644f42a884770af6034a07cc0f90292432a07cc4a3025e03e48a2412f825e062c89d8509228600247fb9141002e133c0d381ad212a052c8259145021213e42be81a483170004bf44057a28600247fb800103c2022c010805702fa44ec50e97a4825f44f48a180091fee450400b81a7035a42540a5904b228a186427b81dd025d052e0ef91f7026e5d6c313414980123fdc0d7801681f33bc40818091a28644fc05080091fee3bc401f80012282121c30c84f901025ecc3ae87630ece20443c4882110a220f4b6f851d2096131c0a380f92276154466085b5227a15e4a1191dd2e2e1a342ee86530cca02448a380ff059e5c2a0a3d13f0a161b548a340f9a286450430c8ef1090e13e40048ff7007e02043b3883d0a3a131caae85dd28d2110c77891432282121c0048ff7007e02043ae88610c3213e4247913d0af61832048c0091fee07840f2828b2195011e99a8080802f024489680f91de2005c0a3806300123fdc0238129212a049c825814911460a8415288a882930714a6b409181f200247fb8047024e412c00b8091054205242398073038a10349908468829303e404882a11de245048a2820f0315051e07c822103e6024677880091fee011c093904b0252425409280170146228c2398073038a1034234949b12c21ff41ea814b2541011e00b914100123fdc02280472286024407080f91de2070c66f88a3098e1d7c15092770292051c2a4833b269207ce15080a300020884a748ec482d3103c3e291dc81f307cc00b40e188f605a489e4091808e450c00b9141021200247fb8045000244fc26580a90eda1e140a480e11de203e4239809081f3005c0048ff7008a45048a1913f09960384778810901521dcc41e84f5000214742d095a12fd244f2070c4870385011e00b9141021200247fb8045008e3bc4070913f0996530c0e1876d08e601cc3c2878d029245140ba8549044e009ca7885d081c3011c7788017228204240048ff7008a028c0e08297227a01cc34981c30eba1d7c263878924ee05242a480e12196451418b904b12a62582070d1410c460382023d26b002f45040048ff7008a028c89d899d135e3bc43b692bb0f0a005c2398475090244f48a1829d008e48040a484e90a92009c0e84017a28244ec4d7876d0f0a4aec4ce8ef100123fdc02282b92286005c2a4854f008e051c07c913d092a0a7401385d281f326bc3b6880d25761da4267809300de101c6ce84ab08621d34386823106464b0a023c0091fee049c094904b212a2574a6b80f92279005e4d7876d0f0a04240228047002e052215cc9af0eda1e1408485512726005c023429d821200247fb8045092a162c8a2904b044e049c3c5876b24ee26bc05481492276131c2a4805727450a5e2469200844f00247fb85790b16335c82542219de243c4896826b133d070624c857900123fdc0e081690b16451482581dd2736482c3b18cdf24d63bc20e0c1c12281083e0048ff7035e187c07041c1838200aa0fdd20b03ef0c5c8a241c1a27a11ec0fb807282d311cc0009145038202440b441c188e6103c2849201038247742ee85e5228215e40048ff7000213e40fd904b086a146c30f8513034a432c7cb81b9289507ee23980090b16071450d80570889070623992010af2142400084c709ba45047cb810909f2069482580910389069604980091fee000409381dd102a4e6c167878b1ac61dac46890ca82d33bc423992010af200247fb803f212a05a426384dd228207147cb8109209606b41e780a882d3477476084428263076c8a2412f824e160c4ef831680ff3304b239392804f000401397e92282009c206848f240244fc097846909e63bc408780091fee00fc30b8e5d1eaa05a48fc8837106a1d843b5807f04d606940988f96834b00247fb867b11a20a840c5d409219505a60139141081a123cafc914708d203f40008e5d0db244b409884430bfa303c35983148263103402e94af239e1112097c4c70996111402e8f96825b123c8a08ef12286121c01540a7892a023a013c0272276185c8a0800d1de2012489f808589264802024d77726160eaa013c0091fee009c825913b228615441108b12804f009c0f0934103c244ec8a086171cba3bc4bbb8767107a0eac89f97170cd2197c767402792ee432c89d914300123fdc2a880091fee535c52081a9212900260248027034a002489d80a7209604bc8a083d1025a3edc778808518623e5a096c5fb1e9e4152053d141014e3bc40b48131212a04b489e8009227639740c5977709f61d748a387890cea15e44f94169801244ec0d29143000205a423984852c8a3bc20b4d1450382))))) (q (q (q (ReplayFast.packedGroup 6 0x1268a08003227e44f427e8ef100e6012200cc00f219600440f080010032081c02680190af2003c865801103c239740c0833d00a1012600790cb000644fc0048ff7007e043c024808122761d9c41e851d098e132c5ad8f9680a3002483a9143001e432c0f080031fee0004102818129ae0f5492596ef212a5a9c59094e3196a061c9ff404d803215e400790cb00220784001913f00123fdc000896100a2008409d8139040e42541ab91450be247d42ef807315ee29142e48f50803315e400790cb0022000c89f80091fee069c00c8ef1007e029c0289095228a450403981db0bbe043c1bf40198af2003c86597f3002344f4825804d003200440048ff72096049c001913f227a102c27e806f001e432c04c807f2db202143c588230ed637e425485dd0d1a45142ef90950146069c0dc8f97008a02a408380af0ea244b41508211050a581c89540a3801e432c0ef84732fe2067a042d13d209600247fb812703ed01fe0048ff7024e07ec40b4019a09644f4001913f00123fdc778803f00fe01cc00c96d880ff412c89e804d8b064512008d04b0022450200cc8171036482c3b380cf273500462638003227e003c86584cb09923e5c89d805d16b61f2c0d3909503b200247fb8127000644fc008878b0f2e06342ef9144802300247fb812703ee44f2007c001228a075c8a081490226187c7cb807f2276003c263944b034e07c43d5801902923e5c03f913b001e131c02e804d081a111a007c1491f2e01340088069001d00468a291410c3e044c001913f09fe075c04c808500221d5c3d39352810b01fc89d80852096028c00c8175228e0b54061912c803301340a48f97227a006469680728033000c89f840b0ec24aec8a0811300123fdc9828019222e3bc2051c1491f2e01fc89d805d013645148a0861f0226075c001913f00123fdc00087ab106e07c40fa91f9034e06a417d80c1236a425489682b5057a04dc9558be92ae617a2042d1452282187c08981d7010a44b405580c3228e028c3c687ab26a5028e0048ff7024e01fc89d804d01464512061c1491f2e01fc89d805d1cba0b64895915329e902ae0048ff7024e01fc89d804d02923e5c8a291410c3e044c001913f09fe075c2908837107620e43c688690f5a59b4b6f831703e215e48a1913d034e51344b689930a1a194c8a390350d7d02160048ff7024e01fc89d804d228a450430f8113000644fc27f81d7013226448a380850a4220dc3c680a3acda0c5c2bc9241227902160048ff7024e01fc89d91452282187c08981d705f607d40ba87ab227a1e3418b407f809a05247cb91452282187c001913f0092003a026d1452282187c0898003227e13fc0048ff708e601fc89e80852276013420484c9009214747788837092a2034b6a9142810b0efc03fc47302923e5c8a291410c3e044c0eb8003227e00042058085227612648a1857b260a205c95d87ad106e01fc9d64085800644fc20591452282187c08984ff0992012428e8ef1106e006495d9304803345142bd801880ff069c082944a801f34b4778400380fe432c00181491f2d000e00184e109be397439d400b812a074c0d48736800701fc86591410226003c89d914503ae187c00581f103ea069c8128ef10906000cc12400b801e44ec3d587612eee3bc4006800a80ff002c8a080a300fe0212048c5dd098901fe007913b01223bc4bbb8767107a1d744088761021e01a4051807f1f2e12ac055904b12c201440f08021212a025409884f7001e44ec0508001257a0b3c07f850b228e1f4435d82d522560d3c89684c729e902ae05180a7001e44ec0488ef12eee1d743c481f6814f00247fb8125024e02aa051c00f2276028c3ae977701223bc2051c579001e44ec00588110f12367489e82272289024603f82131f2d01fe007913b00123fdc03f85790122028c89e9141002e04242678d9d09ee11d40d381ad2576425441b80d10445028e0488001014e002a048c07f0af2028c049800b00123fdc0008ef10206005c0d690950122142420a858b1ac6451482582cf024e077440a850712b6451a048cef10af2003c89d8009227a21f4186865680ff00247fb807f212a06b400b407f80160144825914500123fdc093800f2276450403f8085810a44f203fc47509ee0c5c2c1879310364f1a007c00b00123fdc0078f9703820a5c89e9141002e04240d781ad219642548f88ef100e6195c3ae805102de412a028c13712c1003e005849913c1002e00480f91f2e0244028807f001644ec26e849102d1002e06181a70122002c84a914503b600247fb812901f23e5c8a193930f021e24b6f904b2282161c00740c380fe03e47cb809100a245140059095228600247fb8001018613747ee91412276120430c8551018a16d42dd85790afa1c9c013904b2f9247dc0d490ca818b00247fb8129109a212c93b878927265b7c0d480c480ff03e47cb809100a245148a180091fee000489e857b00fe030c26384dd228244ec6ce88092d2101fe8a29143227a02440048ff70016425409481a700fe44ec8a080e1022d02468a284a301224502062d04b001f4964865400ba28a450407c8f972286128c0048ff70c32024406580cd0372432c0eb80d3022607c43d587af0f1a20f4b6f904b03ca04dc005913b09ba038445c81470142000407f80c5097d002e089861903ae) (ReplayFast.packedGroup 6 0x3ce090965e81c3078cb2f40db810e0eca069d2391525033e135866e8033597ca9f85f30032033c0db97090bda1bcc94a8016819f17cc3138019019e03440a089a702c103462f9975701121c4c3139329113e173c0f1938f02c205540af40cf8be60064bab83f107d2059c1208ec12a86058402f88190281006600c8682815304241ec401980321c7ca0683e907e254fc2f980a90d96005c4138699272d02a62f980190e3e4df4a0683e90d3a1b4c0ff850b0bda06e4b6d85f3272e503438f937d0da6142c2f486fb07e2227c72683e90d3a065c0be84f30b9e23fc06f873126ee49e48729505058a1ad42f985e90df6069c2e793290dfe167c30b85dd098e13a4015895927820f142d6803b01521da440388610c2207744c28df920c1006606980890be6078c06780e901d604040ff8627023a0464383943502f600642e78684803302242f986170bba05041cd83b700324c3439f86f30de217a4b84971729325d9491480db28da1acc19b891901a1036e04480da81a301fc59080932026400c8038fc5202e403c80c84fb01a1006604481410da6469c00c40d185a2077498e40cf83c60224a9f80cf00520bbc28583f30d2a0812067c1e301a602242f994f10e7e050437986f10bd25c24a4c80cf01fa081406880e111d225d4162823b097d038604494f101b7050400c40cf8e7e1bccb8480892a7e033c07f40d3811254fc3fe89ac81a306e40c840cf81fa420c0cc8e64818f2c841769006811354fc06d965f0ef603ec07580cf07be0f6c2f98201095e209c0639625252a189c0a086f304820ff41ff80330042098c0688089230e043433940d18f9e127c8c3810d04d620bc03f40cf87b617cc067869b01a2034c2f480e101f612e4b12819d2cbe050401980210f960ffc9c292df05890386a9f80db9a62597a069c3db0be603948f640d18a8a39fa067c5f32e1217b407986ed0a86474c2858ce3097d03360a08cda80d301a42e685c92c75032e1a5834901be0c7c56140698e861d042e48b4080af012402b8b2516622b4459e8cab1229015e3a3834b165a2cdc5a788b10fd61b9a028c3fd23d50126bc080491551013631982510cb615fc1b540498092014454a804d152e2a9c03491eb0b9e015a034c3fd09a6015a028c47300d22a8c0288aa7009a2a5c02b8601137501a632984730d0901361ed8aa7154201a4026801b019a2a641ef8a8f019e2a542138a91064a131c0658a9b0e221d1c54f85fb1876172c6338a03154a1494a7b40cf819a033c54c40cd81a60332026c0d100d2013402886848197032c55340cd8a9203340288aa281a301a455080d11532034e066867f1545034603487131522295455083df0b9a19fc547873315460e44a46886f0fda41f2026c069009a26f454f40cf8b9a2a9c3a392a9153d0336319957710de03341ed8a90819b0f7c43d8633151e1c3c19287530a4e2a6c98686b70cb22952065c7410e8e2aa454f80c58b8a343c4b340ad81be31240568aa481870d4c7c240c18eba0ac2057c28f16a902b61ca8d2481572c44b958a5080370b8c00d40a792164992051c6ef07a50216b83964d02fd01fe590939e80e7037c1ce8aa9182e2b0a037c5fd113d01a6bc08aa880af1d1c54f405180a22a64550806900ae2a6a034ca950e2615e429385a300d22a5cac28db5154a0b8c36483df078501a637f85fd23da0b8c6da4057953223743bc8051113e3ac4b5d85f3152e2a9454e8dbf1541014654f804d8e8e2a9a024c7e31525011e9908d32807f1b1c3b84027891e25b200dca85154208cc5344019866e0c4c1768245067e0e848804017a6fa24aa008c26b0cfe215a007ceb7210a09c4844400daada5e64b324009a7fa100a001c02d00663582000c0010022000c247913a8007003c8a1800108e600247fb800d1de200fc001913f0aa20bcc8a0400f8002124c0084001a282000489d800d1de2001e241802a80030034008812d00221034000857908d257e44b6800f2196397400380db015a383a003d145001a3bc48a0810f228e194c0348003227e412c0ee8007225a1b6416a86c4800f003cbfe90ca800300247fb800d1de201a4008800f2196000c89f800102ea451c2809141021e005c003858b228a412c113812703ba1e2c3c694b90fa21dac16782d5225644b41ff831105420ad48178f96800f001c8a0800d1de2450c24382a8802f001c8a0801102ea0034778802b090e450ca7885d8800f00440ba840d001a000c72e8019002e25b40138469025a001c334865f0882157c07880fd0dfa2cac4209034802f003c865800300123fdca0f93e900363e5c00b81a7035a18f41f39094803700249f4801100ba4d0a00cd141001200640158b050a2a2cb200cd3e908850036008818b0022125c0048ff72276000c89f9141099200348a18551090200646d18d2d09d1006689d8003227e45040069143090200242648fdd241a0a446d24011917a006c00790cb034e005c7cb91410022006408780468033000c89f8019227a5b6440d87670036003c86581a7002e3e5c00880091fee445c023d2591de1006e00c8011227a003c8658003227e00247fb9141003647dc7788073007e043c023401ba282006400790cb002244f4001913f00123fdc72e8617009201347cb80170212132cbbc81ad08e6425400d8056809b409410d84e324fd)) (q (ReplayFast.packedGroup 6 0x3e0c2648f80836f1c0c193867129b612c20d4c1b70351070667e8c21084a34220ddc36320b106de0db8f0904e644ba0dbc26f14f506c60d783631d4e11e482d41af92fe3bba0d4ca11000209c478a41a5b002552c50e41978b821ca20c8cb7b2a662de20c6c473031a1b7c2e28948831b2524396818d0322442c738830b01be065c89a819984e604a20cbc66d218106463968f0f031b259c23987db061606240c88edb031a16020c8c0df08e6120c8828191218244bc139813e832306240c6c66d0cbe4cfc564418b858200220c0d535025105feb1284be82fb109401540e582fe03940be416f8b8a065498640e582522b4c0c5804902de060411b8acb15aa19fc0158db5159a2b5c06280e483170ec40098ad7119603920c0cad3009208dca4688790fd627e41ef8aaa82df2b4c0b7817f95b21d0456b416f809205f4094816f15a21d1c56b417d958a1d2456b416f846e239c2fd85cb113e005c2d48acd159e2aac295831f1386466c56a4169843a15da0b3cae11b6a2b7a0aac15502bf1acc9ac415588aa2a1c09481552532447c544415582520cec1718a8b10f205543f592d714ee1d241ed8a7882ab037c1ca8a7482a705140a5c2370696090c2ac87e882931d1c58b4147a8a6555a09bc26b025104c6af795e482533c340948a61014a04c4535867f14de29743a387490b46299c52d80c514c504c6052859f02621ccc1c8814714d204a42ea8a6114be04fc0248633101e21bc43b8879108e1fac372854d2ab6295c925866e8263051c53481290baa298409f80490e0a1c5438b871914d6298c52b86330a4e28e2094c1311e1902965378f0d014a051c52f874714ce26f400b8a650e2604fc5348a612f6a4284b3085ff14da114400d40a59e1a051c53480a50baa29842ad884510ea04a453485d514c2297c4078a6b0cfe29742218a6f0a2a406a052c129014a298c9f48438814b04dc1c88147027e01240988a71077a1c24052872b045a4a3209bc149026e298a0a4c12927d2299c92a88ba826f04a40a38149026e1a2c38a90f5087104de0a4857914d2052c34381372029052609f8069202a04c40394129827e0524039813114d204fc0a48073025219fc5358633028e297c8458a60825304fc0a4812900e60e440a38a5f009229a44678a5d084e052c9578a6f0e8e299c1ed877b0b96296453081611e52261c00d414b827e01cc52f8a6914d618cc845813114c1052675d8a71027e05240988160829319bc75d8a71028e04fc0248a69029229842ea952b06420c7c52c83d514ad0526537874714ce172c63341478cde3aec538814714a61acc9ac8438828f051c1ed8a58828f3aec5388147087204fc024832114d208e451885fd002e227c5328a630a56270c0c78a6b223e29b20a3c14710863c320a3ca69028e007452c813f14a629b41b78048828f29bc3a0839314e104fe537841f027e191c52d80130762232a09fc50514e104de2e585cd095904c64de8438825f0eb40a9412d8b92509201ec03d0385000e01080028253037c6764125872a1b6a08cc13d074d045e860870a822b1c043fc4113802e5142084c7211751041e0a280f2820b0ebc92a41039d6a3b7207dc5350b5503ce0c389f481cb1d1c56840e184a61a2206ec2570411036e69694dd09e1034617f8233212e57f2067c2370ca254e41a340c7a0261cc48154089884e08dc73389f880334084695401780325544067945f01a2005c0448336802f033c06d801702820064aa886b70da2447c3bd80892a7e031cb84818503ce03fc079965f03d62e841cd8b2101ba0384120824d0066008412580fb051231b462e81b1191103860448017003255441cd80cf28be036c0a083e9076e3954a9240dd819e005c0a080dd164202241cd80db0be603841f491ed076e3952070c0dd018e0064aa880cf28be0394a9240c7818e17cc06e86ed23d9031e07080cf01b6005c0a080192aa21b443bd80892a7e040c1f680ff01e60e6c06341038a7a033c00b814101120064726859f2aa21adc88f80fb1642266469e8df7020608e46cb4103864220c43f087fb2a8a38247918e2081f72e645ce8bcb17062f245e28b71060208e415540e1802e050404483bc81bb0374a0f953f00321decaa886d1223e55340f380ff01e602240679501066e526438d8b6501b6005c0a08e4d0c2e597c5d0811d07362c841db807f0bae40447469003200e404c2398e7b054a2f8a06ec0190ef6447caa6871b019e540404481e7271e0cdca4c8b651e5e517c06d8017028241ec1cd8b212706395206dc01702820064aa880cf28be0584068c7010a6e5492067d4b70031005e00c95510da239343bd871b2a7e17cc37f9329113e173c07080ff2cbe005c08e945f0d82033c06f802b01a222740b083ad1381034600c871b2aa21dec88f86ff265239342e7953f0da2038407f80f32cbe2e8400b945f019e540472f80db0056037c2f9889f0d82047406883ad0962536c4e040db8d660374a6d82cc81a3033c00c953f0e361decb2f8017223e54042f980e107d2209ca2f95510da203fc08e8ba10dfe0934122825b29da54940328d42819f006472685f30112554499485cf2a7e1dec36880e101fe03ccb2f871b002e0474a2f889f0dfe1b04068942901b61bfca6986672a4a00ac2a180fb2b1e033a07dc9c1075233b207cc7492471) (q (ReplayFast.packedGroup 6 0x30207bd2df0ca9035e166805518010306b45848f128d02d68f583b1009102c696f94be810f3fac7f984811fe102061288395000101f62d28b3c80f70e5448b406d84a20e54175800080d716cc234404d9d8e02d41ef833680975a1c341400b8282012c04396870282002c02587312992050400587130096021c040812900f601b41a68353045a01ac1d883ad0722005c03e80c109b202c406b8633291a21bc43d804d11da2ab45708add15c604b4128870f04f22b7c32d842b2cc215fc826404da91a21bc43d87ed06062cb44908b3715822c3c386812d163e0134b3040d795ce0c0c5a440c181020504005806d045a0ec405880c1291a5302060c12900da08b40a0800b07620eb41c888790f8609f412881db158101f6040804b0282002c3898731010e01f4094807b00da08b403583b1075a4c34b3b96490b3615c435b844f0c5a4bc42d88f5b234e136405880c10e1e094425a935b1f2903065588abb155a35a453a40b18a962d3a043c1410096002c1d6816f010d020603d800b02821cc41d6867f010e075c2cd407d801605041d88e6880f7002c036834d02821c4c1d883ad0e065c0c938813b261a00cc01a86fd2a4a1e6c61b406d8282012c036947100161f3c36f406d80da0ca403d814100160ec41d687131eb501ee0a0800b00961cc4316407780ee1a3c13b82711fc501be3a48ae280db050400583b1075a012c00b86170e261c9c381873100d601b42bc8ca3261a59241ad93030d7a40e4a9791fb0b3601c463a862700de2f5433294b51cc2477401d80590e721b4c23986ab0c5a31ec4b28101016204a45ee84d90b72079442890710ec61d24040867715b901b60058141075a035c1ad406b8282002c1d682eb0efa19fc98680868017002ca02804b0282002c19389670e0604bca78934f0b2a5492005c07d0216518403d800b00da0d4402f81410e261c0c025896721fa005c13f822d1196552c00981992e06053c71680f71a764cfc0158939025206a40e0806b01820c0c48d410b801601b40a087130e06012c4b390fd002e09fc46580131eb601f42ff814f0226091c0e5407d801601b402f804b0282232c38990fd0e06301c342865d29e101ee005806d06a2050402588cb0026005c3898313260e08341598ceb29ce4e3a036c04b0282232c0098713240a01b4983938e80db012c0a088cb0016552c0cc813680170d740a0804b1196004c8f590fd045a487c09f802b00160c4c0e388f30319002e0a0804b1196259c3899703002647aca698f5b243e00ac00b813f0e0643f413f822d0332167c30b893906ae110c342832d223e044c9c29627161a0304085800127d601b4a29951921b6417c78a9163231e4034852887703aa049c03e807b042e0b5c005881f09d613d4244410b80261d2408540c182ce2b9a035ca11035e06c40dd404b82820764398806b03b2050406088710cfe00ac087819903c2068c025814d09b23f2c1898a1111e609aa0a6c141018221c4035867f03b2012c2e98159029a1bac1c983a503d2110cb138465280d056602581a300d6050406088710332078400081d9021e19fc015820902b23b3413690bd23aa3d543fb41598282030443882dd03e1012e0d181e103b201ac0a080c1021e19fc43881f10e2607ac025820905ba06640008ecd04e2071486b404b9c1a05640cb82e70095068e0d181f083c301ac0a080c110e207c43a3810a8333158c0a0410f828219fc90f954b0a75042e5378ac107322bb2060c14100d607c40ec82eb2a921a14b81849f0182068c085810f03c24f740cc8e8b1d3d066630f819883c3078413782731d4d0786751827b2091066682982731d65043e08581d903e201ac0a086850182068caa49703093e126482f814105d60004aa497031d52395c830867d021e13dc12894388217050403582eb021600040ec81f10d0a17340d181e10282076434285cd00d60bac085800103e2068caa4859f03de0d9c1b48251168a2ca429381fb03322d120f7c06b0cfa07c2085c1d903e201ac0a086850b9a03040d1859f021619f40a0954906ca0d840f781f3040a145c5a481f5169d08161cc814103f62b9c5848a8507b60f241c980e51666178452441fb8b4a07d629381410c6659443a9888f107e21642aa814329a603943a3907115160f241c98b372d46293a0f7c1412a9207bc0f9c747165907be29396b5033308d496185a482171d1c58f40c182820764342849f093211cc03595492e06395c17581f10b3e07d40d181f703324f740f9810b03de3be48a8914b20a20bf406041ef84e63abc79683630b062ad2085c2671e3641948cc810b008607ba0fbc1f704de579a0fbc7d9000107d60ec8685093e01ac17581f10e8e29bc79d915904e6468a0f9d0e11da609cc86941999e1e44d40cc9172836f573c78d406b82820eb419380df03b21c4c381812f0cfe00ac0f981f5036e174c3bc806b138107d60a08327075a04bc39194f083e7487caa58a0c83e30504b2981f104ba2b92097c3ad2a9204ba0f8c1d90b3e0504b02801307620f6c40985cd15a22c5c59d978315722c94319870f064a149c5cf92c2838b050498381c483d7518419487030b821734043889883cb3c24897826d2209078658d82511565076e3a48aac83b305048f583b12d51075e7e5814083a756ec2118a1c838b1c4c9c741c39efa) (ReplayFast.packedGroup 6 0x1b6414040cf80f208dc8f5871527aa19fc1d886ff15fe033c29a81a50216050cadd8a1d27d210b403181d11dc9042e57f8237022e042c2138b0e822f14d4add8601128e48dc32f97428217069408588a102623b7a085c1d31d0d033e8f5839115fe0ec40854079846e1c5433f91eb07620e4492586ff00f22bfc5608921063e3dac0448b53161e033c085c775163e246c0a540cf8c764f5429a95bb0f72180491b87dd19ce324419c40798cfe00ac11b87150cfe47ac1c886ff00f214d408588f50286228418e80ce821714d411b93d50722287421085930ca2119c9048879063a51ba03cd1eb07620e44925823700f2194443c87eb0696553cbc4407988f210a42429453156651d458e86af00f2057c0a440798c7608dc1228a7f22421aa433286a680e3001433f91eb0722492c01580b500e22c9c11b8ab5063e0d0c04487e7160a21d4328842108523f745894071a49647ac1c880b5028601c42108ab502162c9a038d1eb007e0014450867f2a96050c05a802b0722492c03c8071156a2c9c18f80cf819e121406ac483224501e605a8237164d01c67738edf09023b92033c6ff0e5e01c2020c16100a60362002d1eb000a0ec41c8924b001f012455a8b29181a2c9a002c685007e001403c80d5249647ac3428717000a14d401f8079128e123cafd80670e720ec43ee8263092e22842a484730e4e0104200936b17ba0b342db801b1096214400787890ec627cc7508cdf1ebd03568f583b10fba57bc38b809b00b231d2060c0490eaa0392020c685000a4f2438b91eb249600fc03c8947091e51fc1d895ef08c212f43ee8263092e22842a484730722010406080d5218642fc26781c281ab045c06a8049149628dc6068a48818347ac1d8803f0d0a11cc002924b27921c5c03c8947092e123c3ee826328fe57bc23084bd0082228429a85490722030408b80d503222e245d18c0d1749045e7c68e6f1f1e3e4402182f281ab1b0c0d58eb721220354179908e81830fec18440418a921c9c02080b3809208dc58440418cee09b402080b30182566c1be40c1a19a3de426690d0816745347dc915680f314d438b812e800b04ec38b803f23d60ec492586ff02c20144002895701664a1403c96e7018101e634280b3092e47acc009285249600144ab8051076200fc0b0813b072201e2060c14d029e292a059d1eb2496001409d83b1007e05841fd816724e10016028924b23d60f6c84d83b1007e058409d868508e60e4439383f50182012407292dd06421f9c43a87c102b20a840b78005022e166c247846101662d1455d82511d123fe48778ffc8167001411b818d2a1a02cca468b1a831b0a041788dcc82df47ac1d881610dfe05bc11d805b25f6063425084e30895063637f871723d60ec402d8249240614f497d92ff08c218b430394a51a6505be8f5924b07f605ba0acc473048a006c7438ff31faa3f0c0ea8ff10c4216e4bbd8fb4818301448f583b1007e058409d86850722492c9429801092e248c03c8245029e2d647f58fed1fe23f1c1c48fc280f3001415081170182056403c825116e620a45c7416f80ee47141318265022e4d7c011936882cf00cc96f826300ed01e603c8bad17822e445bf82372b7a0c7c3df80b305022e9417886b301ae2b1a0acce751b564374235414f848a006c7bb406792ae019a0a6c005048a05347f18f770f4105365ac8a1904a23f2209dc03f23d60ec41c8924b028604ec50e861d2f16555c60680b4827700fc8f583b10722492c210813b0c3a5e2caab8c0d0c66192443787ed20fa0f6c30a8b7482771a1424793568273012411b96b6825f4dec50e411387f647aa05cd4dd2a9615da059c23708560d1c3f387e910ea193a01fc113016a02e401f839323d60ec41fe86ff0e2e18140e4812f272e02cc0c2839100364b2463780e4825f18142a09571240e5bc2059c6052cae5d7c272968a807f04e401f87170a82165a01fc0510cfe1bdc22191eb07620534633803f048a5abc0978d2d2a961e1a01fc67f00a2319c8f583b125721bdc2218391007e053c059802b0432119c1eb813a829f0fec3bc8dcc829b47ac1fd80510cfe1bdc221802b18ce0534696954b2d5e1e1a0a6c219129219b413489cc825f00ac0e8812e827347ac37f814d027249c20a6c65f256104fe7758ee50db23b6a09dc0e52d6e0b0c6724139827243fa097cee52232121489140b98172044c5a78ddb2496328a089c113017219fc5944113a3d60ec41c8924b0226210c0978605272d04be3598049156a2a0459385531655044e01591eb0762492c0248ab5160a0224593410b863e033a01fd3d30e7200fa05cc455016a47ac05c924b0722042c53a8c0d1509042e8f583912496042c089906d025b0f6c0724113824a1f9c43a951b1575042e560959f0fce21d4a8d8b4881833ff40028ffb21ba3fe205cc0b523d60e4492586ff0216030405c8b4920ee2b0411b870f063e09441b690712c7e1fba05cd1eb0216030405a839102263034128831f0e1e47ac1d8839107fa0fec1b687f110fe59f45a384510d624ae448183db1a6602cc8fe8c0125be52fc05c411398ce492c087410b965a02d48f5839124961bfc0858113181a32fc1cf41138dfe32fc087410ba496042c633810f8e8e2ae2085c6b1016a042c633839e821718cc4e5886f10f659f459540c18e2e)))) (q (q (ReplayFast.packedGroup 6 0x368f583fd001a01c430180470cfe02e41174047801a01c4943815723d60ec495c8d37028651fc028924b000a15e4301805b07220bac02384511102006c02b96b6808f016cb578051001a01c4ab2928702ae47ac1d892b91a6e492c1759573281e14e437980050af2180c0428129008e093415b9399032501c6925807100fa19fc175407da49601c401f93a12e9901c68f583fd249647ac002803f00fa19fc00680710e5e3d844da97230c061bfc04386fb246e31f4206980100a204a42bc8085017d021ea2493251b62073a038c00d00fa00fc33f8f61136a47ac397924b00b60ec41c886ff2e464e8419c842100e251243eb801a80fb47acc008051001a492c00285790c0602140948027017d01c602480e50f065ada028c00d23d6180c1d886ff25be091411d807125f600fc00686030dfe338ca3f84c3281e00341ed80511b825d7a03acf2b229e09c48c04071a3d60ec4bd0823b048a003430186ff00c6092410f872f00ea4becb0d400da3d60ec40068071250a01549108c01300205a2038c00d045a47ac1d8803f00e2018c11d807d088d01c6006822d00e201f633f91eb0762012402d83db01ca5adc1908f5d0c6601f2038d1eb07620fbc01594f100cf398410c40438dfe19b4021400d825200142bc91eb0762492c37f871329e20f6cb8183fb0efa00340c9980123d60fec002857924961c4cb81812929e21df437f83b107b600340c980670e7215dc029816880cf47ac1fd80050af2492c3899703025253c43be86ff07620f6c0068193250a03d44a1909b00a2016c01f82cd010e01c4af787dd00ce18c400d91eb07f600142bc924b0e265c0c09494f10efa1bfc1d883db001a1adc02880b501620e1c86390448163016c09491eb07620e44925804919aa2b4455c8f5d08b62d12038c193250a012400d80711eee02c2043c5792e0653c43be8193250a19fcaa5802b0892021a05ac29b208e160c8904087809228fc0438a36801b5314332800c81631d1c527408781122922041c44302c2012401580830162021c55940b18b464074a298d94810f2c0c0448b1881070124aab978b046e36d40448b0280b7343c8f5404384ca03f41ba403fa3d60ec402481a1007d01061b780e4807f47ac1d8805b048a044c041867f00b602c40218041249647ac1d880050252006c1c880b5007e5e2c043403f807e553c2d087e7163229fcae88b1a816b04a48f583b1249603141198a33201609a41758ffe8107016c0588043008204a4002857923d60ec445a8083016a006c062cff3221a28cc17f8774816b010402180b100b6020c002857923d622d41d89611264200ac00d8ee71fe6448c33c877509061b540c4829f2239020e8f583b10489016e05a80050af20f2437f804123d61cbc13f80830d660ec4124805b0d0a447c1ed83fb270a0b22041c6b3158e02d406283c9008200142bc91eb07621bfc397867f04fe5e8496f82490106016c9b084a0818b47ac1d892852442035a05ac6b323d602d494283fb059902d60588043008202d205fc3fb032502d609480050af247ac1d8924b0dfe02d4389970307b6447ca7883fb05d61b2c0068192816b04a48f583b10722492ca7883fb0efa01dcaab978b25d208dc8d640b1808647ac1d886052d5e02c4a4783c9017e10046e192df25c502c68f596af108604a41d883910036039419080b1150a3dac54440b181ca02c45a38697169102c66e9863680f31bfc38983ea808701048f583b10dfe05849ef88430c0a010c03c939700a202c4b2a84e5006604d409984a1240e1cbc3228ce6816301048f583b102c218141c881432d5e072c0c2807b93ea039203cc161250a4bcc2d34043808247ac1d88161016218140028579116a1d6caa58ac700363b9c88d80d5008501068f58601008202e41d88ac7048a00ac00d86851f9619e2020c601025200148f583b10722492c33f816b0fe6050c2928ac70082210c03c80870e220c7c03d87e70fc221d43a980b5168a54645a640b5863e46dc31c8b4680f308cc11b8a19193e32742268c9a8087010c88d4047a50a4bcc97094ad0395010e8f580050af2492cb839047034e0fd477380432e720ff48624041a3d60ec430087f3158e1bec37980050af205ac21d867f12160364020801f08e2011c03c40879576207455e4047a3d600142bc924b2e0e0ec412287dd04c602d4023801b010d02d609480050af247ac37f8401242259940c94087a3d6492c1d887dd04c604a41fd83090c3618848924047a3d60ec41228129008e2f7203cc67f0252492c038cab9007f2cf45a081251505001609480b500e200145a48747018a2cea002d24b23d6001438a80710cfe00fc1d8839100f2033c085808707025e2c18f80d1022e051c21481550291045e01f800500e2021c38a867f249647ac1d88079019e042c1c8978b063e08dc63b4087a3d60ec401f80050e2a19fc0388079019e042c0b08237022e537436380870055045e01f800500e2033c8f583910e2a08dc03c95bd0f7e0a0417c83050762492c33f810b02c24f547438e972b1e3a3c08b89231d223a0c3ac8e98822f47ac1d887150cfe01e4067810b02c208dc1c895bd0f7e0a0433286d71d35042e11b8391034a042c0a18947114256f433287bf05020bc409f410b8a6a4f5450e842d0842018c32885931dca21e433287c31dd6) (q (ReplayFast.packedGroup 6 0xab440087a3008e24bca3c81b32eba27aa023c00b12f20f6c4c682ad0ffe222441687d30126025c2fc8a17055e51944b48a29051a276ca318a2c8087010c00590d88087002c0d986ff2b12231c02185f5272d010e021814511ed010e04a8093036a1e7c3fd82ad07b6239201fc01f1eb100e69ed80390b7e14d424785930e2e1a0a01cd3db0b7e15e402880031fae00e401f93db0d0500feb3383532a6100e62df80030a6a00e4029803f2cce54c450f930702f6011a01fc00327b6435439c93c91fae253c01c938b0596471402994270b7e51fc1dd803f0b7e056c22e8354807f57bc02191dd097a163c01f859a80874e2c086804280a74f6c2df857900a300143414039a1aa1ce44a793c9021a3f5c0a1800327b614d47a785bf0af21c0416382cd05064714812838b01ce4a0c09b8391008e001401c82d3019a1d546a9403987b600e2023c6e9077500e638e803880870e841da8b511b8e30a466680811a0500fe0758890801b34d42014003801a000c341400da7b6003201cc047125100363458003807214d438087250086170400192372d2600fc016932524aa0034ba08af119f208a467a95e5091e4c0c2cc402d805a057201fc5c12929000e02185c1007200fc39285350e021ce4300860324aa26e499280030c8a1ea4023c0230771000e9038b43000649c2021c5c10072287492a8051137100e601c804306660cc41978327007e011c34585bf1fae253c029815c808f00e4021833306620cbc193803f0a6a17040299567143900e6021833306620cbc193803f008e180435984ef00aa27b401c815d082a3382023c043008e0ccc198832f064e1be401f85350c021acc277805513da00e40ae8d23213a12cc02b404386660cc402f8043013600e421b8059020a1a2a02cc05f06620ccc021809b0072103403e943c8087017c0238333065e0c9c01f8535008616f40bc93e908be26040ae40438e4a010c29a805f06620ccc02c8039081a16641bb843724aa1a2a02cc03f064e0cbc19883330086016c02f80471ec24ae40ae80592d05016e29a86010d66029cbd08d7c8087159c02f85bf0b82011c2b581cf06620ccc67d832f007e14d43b280431afa1acc086805a80bf011c1998331065e00fc29a8c8b00aa0184031843f00ba129402987390b82073c3d8810d0eca016e20e846b177d011e198832f007e011c645805b00c601749c281e3058a0ffc44b405b808e322c02d815707be082202dc03f065e0cc4023805500a617042df8c8b07be037202ac5350d6602f412a805f1af9014e29a92370e72180c2528a1d243624a2023c33306620c9c9d580470072014c2de93e90bf604acaf787df040250f2029c331008e4eac029820901f61bdca1e40538df2011c1998331020a1c041c2810901c1011e0298047020a0cc4193805900aa1a2a02cc7390492509a02ac5bf0a6a4354247909280a700c49d58333064e4fa47a795e500a6502c0ae405386660c9c39285350e0202dc57840479c1a082a01fc053007e0ccc358800b008e503c0ae4053808e1ac403080592dee00fc029837324a9014e023806100a601542df84a108c61a0a02ac03f008e018437c807100a60094015805523ba021202ac6b10e021a9439d856900cd011e358975d00aa00fc02386f90a6a095435891dd0d4a05d402a86b1007e1be429a804704aa4774352802512b6287202ac04700b6018c02a8a1d1fae00ac06f93a51381016e01f80470a6a095402d8083204a01747eb802b0e4a037c4e083770b39021606f88c106ee2702041c0470d620b3404180851fae584403240858a6a159c8494083807e01f44aa40718d625d7202dc6b1281d011e358940f008d015e199832f1442495a023c03f06620ccc3588047284e00e402d840d00fa33ec02b8d7727d204341ef8209005607b4038407d8e4a14d42e08f4524a901c6358807101be47543dd87311eda1a02038cd2d127a022a02dc03f06620ccc3588047284e00e402b86f90e0215cc2e0838502121a1a02bc4371fad011e01f80438662002c124403f807e17042df8042807f00fc4dc86410c861ee400586b1143a011c0bb9441284e00e421f8684808f47ec4dc40438f721a0201fc7b9007e16fc2e08680807f010c392800b1372190c01f87b90d62037c29a8701016e0b7ca13931f00c2014c02c8c8b02ae22cc16586a3008e4954028d30323f5011e0868209077a07b400090db217a3b3486f8f7b04da13346144043820a1ee4341403f82ee26e48fd87010ad2338a016c1770e4a00b401f848f2de100fe24c802d806a008401680330e4a22ac63a403d835a00f2008d24b008e19fc00884d7008e0044336803f0cfe00343f240118022011c33f86c7007e0034221822e8023010c02d80470cfe0144008808d011e27dc01080e700ae55bc9334057808e19fc8f5924b000a003401f81290762020a008d1eb001a04a402d80050af200440234051808e016c00680050af247ac09492850021010e8f583b1001a011c07b867f2a9600142bc805b0252010c008c3fb0021010e8f5800d008e19fc00285792a9600fc221924b00860a52023d1eb076201249258005025200fc02d800d00ae011c92591eb07620014094803f00b60034b5a805080af492c8f583b1000a04a401f805b001a1694028c049167a2cec023c579286621e43f589f90c95) (ReplayFast.packedGroup 6 0x10e06780cb058a010c63d862a8087033c0658627019e089406885cf005601a406780cb113e0b1400b805101aa07fca788ff500861cc40c483c50bce177c8cf8f1908fa465a06ac0d1019e048a021c6a10085034606780cb0116005c2e7808d019e032c06a802b13ee227c183954b29ba039cb178021033e14a42e580510d62034206ac6b301b503465268a49148236fc51f40cf81a21ce42fe85ff0bf60b1c81280cf01aa004406b8c2d00160124094807701f21dd206bc00b02c1035633f807c819f03442e285cf0bfe17f481285fb019d034605886270b9e34b42e5889f019f110c015806900b223fc398866d026d033658c95991635032e39c82cc819311cc03e4025a3d60044012407d832a53c2037c07d00dd031603e8c0a817f01f413f40bd80fa0faa05dc07d02e102e603e9588816f01f411540b580fa481a058c07d23d902be03e82e8815b01f436040ab80fa4e1a053c07d2e69029603e9076814701f4673409980fa4bea04bc07d2649025603e86fc812701f4671408b80fa1cea044c07d0e4a3d1437e40878bee0142042c42900550146028801c810714349d4407d8dfe0076026801c80db194c036404182c244440a38fe88073363c0418039008200442cf807d010600e401580850852002c552808716c64b9c0a5408780162a940a98a6e810b10a40058aa50e8e2eec0a98c3e808300ac214800b009a38ec5e4915f154a02b462480410c2500e6026801d0106363c0058aa5002201fc2cf85c725d20f7c01c808517765b4c5da4085ae021fa442385550a4e2caa01ccd1b17ea344c11b80388107398c58b407f872247ac2cf807d80be0292039ccad1b8e28fa007c3db00fa0044039800b07be59241fe82650d0a171c2e688cb02520124325805f0102003c5a28b4d167a2c6c22c8b0a80fb078c1f094f107be1b3ca7083fd00fa19fc101811d0cce04a4173805f03ee45ca03ec00b01fe545c6e24073a23e01ca027cf9b009e3e2c7d240738d060f6c1ef80110e62078ca78837104b207f408e86cd07fe5c143658ba10022002caa486851cae1264b8184730b9a0584094805f04d6000412292df0d620f74b75908d00e607dc13888ee80e745cc8bb8fa522e2428c8b790570b06060a038c26b087101be00593a680d3017c094401380262052033c14519720d2202fc00b00bd016e1d1805a80bf289c024805b80b60e5406f8abb0c9a017c0158685046e0e448f5859f072a037c56080671566172c087406781be0f6c555832111c60f8c1c88747085248ec55c8a37002e1dec95f8b9b023634ca02fc39123d60e5406f85cf1225016e1ca85ae80b31cc44e0405380160fc41d9405196662cdc3a4812900a2002c0248b1515c6014c06f8395156d014e029842919ca04b202bc5cb0021014659b806f0022172c0284055a4aa170400883b280a72cdc02987410039014e3a48af715c600442e780518e8e2cc2023c9f7008d013e7cd874f054e440a023d6110805010655282371c8500e6b68834a804b002c1d9401dac76013c0a08053003a010400b80af00722a3405580251642058415d807f01d203ac064811b0982008c8048fef05320a8c80240258282013c00e8041002e17ec0128039015602bc588805316aa2d2c19f863509aa3e3cbb780548073013c00e8017015e2ce4588804114a226545778b55124e011c2fd8b4b0c6a2d5c028803900d22cbc8cd8b510d721a4409640518056109c41584d0804b130c01b8035004a14e446d4047802e2ce40208a5102820124590807301e601440724041932a1a6c577401d932a2bbc0278b55028201240238057151a2d2c00e804080af02ec34540478bfa014c0a0804900ae2d2c02c91ed275605840234059809e2d545a5805702820124546833f01961f9c43a8180808f011c728405794a2013c5aa814100922c845a5805101ca063c9d58a8c80a708b40a0804900ae21e43f5805100a5015e5a5822d009e54645aa40558842109c9118b0080a7039403992d6809f013c5a54051932a0f6c577404fa23e0504024804f15860c7c5a8812900e65662027c99507be2bba023c23714e1004e009874500a2284c0058973008e08dc537404780a2004c0238a13009e002c4b980df012a025c8f183d5131101463a08012808f004c3a089a28027004c4758749123d010e00b96268027010c02380110b9e004c0288043008e00442e7801300a6012400885cf0026167c37f81b3269a231c4af890080a7010c02380110b9623da028c1b319d5011e50b8051008e28a402194651116014c08a89ea80a3002c0d9404780a20cec0d9805512d2015c023892f0086025404c80930e764d342fd89fb10aa27aa02bc093012e1c0c39a870112f227ac50b80530faa0aba02ac047125e010c049809718761ac44f58053100201544c6846d0526015c9a687030146393c4bc819b02ca0514729405793b624bc04a8099012627eca2b885f0f4a51e44bc8111110618c41168a170856135202ac095012e0f1a029c047125e010c04a809901261e8c42e947928ae25e44fd8703269901460058978808f1a6c021c043121224940058011012a24040d9804721b223dc2e085cd11fa00ac97b885f10060ab447283d5119a504447088f10112243a023c04901320254a2b885f10060ab4b5788e480870254049800b1212010c4bc83db131a))) (q (ReplayFast.packedGroup 6 0xac78a80c1231900ae01580071e2d008e359808709d9007e11680668033021c05484e680070074001800b00a900168c88f1b01864662001c00b003a1704002802d0bf6363400e85350e4a170400c85930a6a000c01687390146180400e85c124aa008c3dc8603003e17ec55f86850b8200141048003092e123c2308313143a5dbc1f88123182a10f2011c7250df20cbc0448abf015d006601685fb003a1704002800301be008c18e832f1b1e006404780488047008c016801d24aa170430187250a6a0254017864506f62d0a017c09707dd008e016801d0b82180c29a8725004600dc3ee812f0859007e01686010146180c001809d005e007c04d8fcf049600c4031950900e6013499d806e8063007c001802f049603bc04d8031013a00b430185fb0a6a1704002820b007e25bc216867f04c2010c16d88c8805b0074a38802d0b8200146c6402da8e20074afd85c101a600140168cbb00b61b8c069814301be00742e080030e4a14d43188059068a1f9c43a86352bf6108492a80d500c2022404f80a102ea1ab206ac5e30ca1016ea38801d0b82001402d8cba80c3054403080031a820d7c21b86f680b7034c00e95fb02860354210805a81ab57ec21085c1000a000c06f8a6f1f7a2532069d693003903460fc87b4818b03148cf40cf85862852065c0c122250326201808b0236062a062d1a30bbe42a2020c0a30081026604c8050805711d401540c388f200aa060c47d005502fe28c802a817b177492b40518bd6014205dc5ef00a102e62f88050815312dc02840a78bf20142051c5f500a1026629e8050811f017c11e402d80c200b2046c05f1e8d020e02f869680fb0054b5740058af2001202dc05b048501e602f95988033002c00c874b17a22f9c6e98bfa8033002c02480191ba62f6a01dc24500d200acc00803a80ef1c4c00580c502fd01d6289802a809b01344bd4073809a2772037c04d1261018e026896a80b30cbc04a40538f7a0142027d5d90491012e05c8050808317a4028403d9d820142019c5cf002100a60199040804f171c00840258cc219ac04a4017a326463c2ef90a4802b00942e2801529e2173c01585cb0052002c034801724d623cc01383b3031200ee00d8102804f005c01285cf0b96110c2fe862b137e323434240178016009403494f10b9e00ac2e285cb005209143988189138227dc31593cb003617f40204015804a1cc4b2494f1004a17142e580170e26009c00a86f907e200942e285cb0b9e1c4c1c788d31eea18f401d4015804a173c2e2871329e20f7cb2485cb0052005c00a873124d623cc1898137004f199c05d401580161c4c01285cf0b961714a7880df004e0624015801700b2005401d8373012a02340108546807700942e780df0056171438994f103120164696802907d2002c2e5823f243e24ec01d804f14662df49e5403b926616540534015804a173c06f802b0b8a53c40c4801500b1009e01593df014657e491f971900b10096012803d23d6012c01d8fcb004d011664f8c5b19ca31aa01dd1eb06f200f4025879d007600440149801062604a40c9825f0089012e986837b02ea166a01ec03b23d60044014800b007a04a41d983130096014c7a783790c4e17fc0b0874901a601da029d1eb001600441d9871300a601bc031858080df014c00891eb00160ecc33f837300f1012e8f5800b002204a41d9803d007600a4189804b1e9e0de431385ff02c21dd403b404ba3d6002c00883b30e26014c025867f00c71dec1b980ac8097014c014801123d6002c1d983910e2623fc9cc80bd082e0cbca42804b003601245a480e520e21e0a029c03d011d011618981931659010e5378749126d00f6008862d03c60474a65403b8052002c1224029808601bc8f580110016014c03194f12c9218b428697a11742018c037800b008647ac11d94f10a1a1994b2486d30d1a020c2bc807d08e605d43168965253e4aa496f801702be4774008805300e60e4415080510e4e185c31387390bfe5d6c01480c307ba3004080966707d20a0c01d803d008a01d406087752f6a1d2429f855115bd01d680d914b1e4e45f413897b4808b13e402280750bbe2f8c7b74075a35e02647924045817e01d404c8e931cfa011405440998b72533c32b407581323ee48aa8a2a807b00f403a80bf019246fa03ac0752f6a407a064c0bf216a3cdc8148fbb035a155a05fcddf09ea1324370403d9e7646cc8168fbf237a42dc266803c80c701bc064806f00e6023c0218063001608ec0159687137a112a04cce811d2e026479a4045835a01145f18ec2813301145f1408f843212840154073808601bc9a2862c80df010c2e786c70086173c2e2806f11fe1dec005823b08d101be021806f013217f42e7802b0b9601a4065406f8086005c2e287130b9602fc2e7802b019e110c031863d0bfa1acc0b14043808601bc0908359011e17142e585cf008601bc08d812101d6039c00580d1053e4804234803527be01cc2ff962e80e701a400b819f0e6201ca068c08f0b9e00ac021806f00d2172c08f80cb88860162047c043209e01be02182e100de004418c406f80861c4c2e785cb0056032c39c85fd29e20344998850d011e01a43fe96db00b20f6c03796350949034639c942705c234cc98380fe819f01a402c40cba7ba18aa021c0cf01964d44021877b0d09) (q (ReplayFast.packedGroup 6 0x5c01283db00120f7c4584009803a009400a8145002e004c1ed80110b3e4edc1a280850fc21fa43fd88472486522c04380251aaa002470d400f802e003400e8025002a005c0018dd7028a003c0098005001605847ec40078026001c00d80750041006e00e8017000e131c537805f000a002c0018011093205843ba90712019001e00e8017002a000c1ed80250022167c003809b014203b407780f113d227644c5802300360c8400f4007803a005c389802507be0f8c0138007001e34042018a6f1a6a01b4b1294c50a1e37b2013c01d0056005c01283db07be22c401380110b3e490c42487eb001a0d12015c027002e005400183db004a351c6eb800714de061c02f89f4804f005c001800500161dd2010c017000600140058775003a005c00180050022167c0058a6f00be0584063401980be005c5374015802a005e3a38012802b00145274013803a00540028a47003a005c02f8025002a000c1ed8ad106422c5c008859f028a58b43f488470aaa149c00980270cfe008403c8b288027007400a801700be0f6c56880190025008600e8015004e384a00cc01d002a000c58b80250022167c0838173084202140be8de10d5e006200bc01d0026005400183db15a200940028b170022167c5af814500d2041c0b9962d0fd2211c2aa85271866009c029817d1845004e00e8015000a005c5dd801300be30fa00bc017004201a40094021803a00540028b5e802f007400a83db15a20014012805f011a2ee4009c01d0026005400183db15a2009458b80110b3e0514083962d000e1fa4423855507be14944fa8077030a02e2009c01d002a0f6c5688005002600947198c931c62020c61e4013803a00941908003002a00e40478bdb050e08e40c78c130b861b5c5de4005803a0014100800f00fa0e4c421801315a22cec541802506de2cfa009c01d000a003c421839300fa1d1c01280e516a62a2c1b78b48800b0014201802d0636005c0348012802f002c00187908027007401680130022167c00180170886033c1334017805a004c1734005802600b400184430d36004c2018069005e00b41708005005600849368129002e0002017c013008d00ae012800305ce033c8c8901b06824462009c013005603240e5402b803a01a433f802d004a000c05383df07b60bac09480e506420334015802f168a020455d402f803a0094008859f100900ae012800b16162c2405989fc8027007400980332d5d004e0c28403004a01a4015811b005e0074201802b02360c3c08080eb00d219fc01383df05d6000400884991cae079ca6b802d004a167c0259397017a06f401a80132602372c5878b0b02522ac40928a7c8057007400884990cfe0f7c20182e105d6002c95c81e700d206140168025062a03fcb12802b011606fc6e38b0b02520204558402b8806009439c82c1005500be39c802b8056073a016c0292d5e029420182e1004a4c8418a930f00d22bf401f81850057050c03d4029802a0072012c00b0091008600596790007007400182750021006e35994271a6a4f9a006c05f14dd00260b68098800f021c05840038cfe01a400887310062000c7e580048007001c006867f10e200c4008873100d2015c00185670abe0024103921103be01ac028801b005a103c04896f90719006e03480c500364eac1c640098022157c2b3856b000e19fc018873100d2000ca0781f9001207340109201016a010409e83cd0179008600885670cfe015c43880690e6200c42108021158e5abc122801b004a032c76e402597d602fc53789050089006e12280690035008600885670cfe015c43880690e62157c9d0804f0042445409c8128804319fc173400989ca278402e81b90176111c206802e800f0044003855f0ace003433f80310e6201a402b871508064e5c0128009057e00049d58129002f0b9c0db4007801a19fc438803100221cc403480030e2a0014900840305c2005c2b48561019202d401089a9000d008695c81cb03ce531407f401780221cc400b86030192073a00bc0110e621c5433f887100ae00c4006800300d20014336865f0012100c9d580170aea01ac9cb80c90df603c415f82b700ca02da00bc0032402028c2ae80b513520b9c0624007800e0142006c67f10e200c4008873100d2000c07180e901ce03ac00b85690ad600140c4920108d201ac01b940f01a2003406484e903961ad4a4b8624802f03ac33f887100620044398806900061c5400b83d50042001490080ad08d2105c02083350232001a010c003002e004439883d52e06015c38a810101d619fc43880310b3e01a42b3855f053e0094000801300560f3404a863f009e01c4187803a8027466406391a320ca140c0ee8583024e04a4009824f1569005e33f88710062004439880690e2a005c2af80211e3604a4012800103ee09b48b99115061e0912012c025070602aa00dc01b2229008607580030cfe21c403480110e6200c400b829f0ace038c01e802100522b1c01d403f81d603a407180d1287500f6075800300d2005c14f856701ce03a4071802b033a0344b17803a8057000c2b3803d01d60a7c034802d081e0244049803a802f03ac0738003000a48042348417006a3044baa819d0146001e0628017000e122a002c02b000900c6008873113ee24ec201402f818a00b624580c1233a429c2ef91968057) (ReplayFast.packedGroup 2 0xa40008b410e96000a000c0011b91000e5768001803a00443988017001a005c0008009000a002c00181610eea404a000c01d000e005c00180050016004433f807f07be127c0b0877505d629bc1228e8d000209b47f44009802e004c03a800f003200240018b1e8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38558 : (runProg 6 (evenMask 217) (s38558,get4 s38558 0) p38558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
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
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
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
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h94 h95 h104 h111 h114 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38558 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,Z7107,(R u1 Z3 1)⟩,⟨Z800,Z4655,Z800,Z800⟩,⟨Z1649,(R Z5115 u84 84),Z1649,Z1649⟩,⟨(R u126 Z2391 126),Z5772,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R Z163 u12 12),Z3792,(R Z7302 u104 104),(R Z163 u12 12)⟩,⟨(R Z996 u52 52),(R (R Z4775 u12 12) u76 76),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1829,Z5256,Z1829,Z1829⟩,⟨(R (R u116 (R Z2713 u114 114) 116) u120 120),Z6727,(R (R u116 (R Z2713 u114 114) 116) u120 120),(R (R u116 (R Z2713 u114 114) 116) u120 120)⟩⟩,⟨⟨Z334,(R (R Z4019 u12 12) u76 76),Z7508,Z334⟩,⟨Z1197,(R (R Z4847 u12 12) u76 76),Z1197,Z1197⟩,⟨(R u7 Z1993 7),(R Z5461 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6818,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4360 u120 120),(R Z7709 u111 111),(R Z544 u76 76)⟩,⟨Z1377,(R Z4949 u120 120),Z1377,Z1377⟩,⟨Z2204,Z5617,Z2204,Z2204⟩,⟨Z3412,Z6940,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3661,(R Z7153 u104 104),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4703,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R Z5140 u84 84),Z1712,Z1712⟩,⟨Z2472,Z5812,Z2472,Z2472⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3840,Z7333,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,(R (R (R Z4793 u12 12) u76 76) u114 114),Z1076,Z1076⟩,⟨(R Z1866 u104 104),(R Z5307 u120 120),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2761,Z6750,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4040 u12 12) u76 76) u120 120),Z7548,(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),(R (R Z4866 u12 12) u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2054,(R Z5500 u120 120),Z2054,Z2054⟩,⟨(R u121 Z3058 121),Z6847,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z649,(R Z4458 u120 120),(R Z7759 u104 104),Z649⟩,⟨Z1407,Z4995,Z1407,Z1407⟩,⟨Z2243,(R Z5650 u120 120),Z2243,Z2243⟩,⟨Z3454,(R Z6977 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,Z7203,(R u1 Z38 1)⟩,⟨Z907,(R (R Z4741 u12 12) u76 76),Z907,Z907⟩,⟨Z1756,(R (R Z5175 u84 84) u120 120),Z1756,Z1756⟩,⟨(R u121 Z2550 121),(R (R Z5857 u114 114) u120 120),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z294,Z3947,Z7404,Z294⟩,⟨Z1118,(R (R (R Z4810 u12 12) u76 76) u120 120),Z1118,Z1118⟩,⟨Z1921,(R Z5349 u120 120),Z1921,Z1921⟩,⟨Z2848,Z6772,Z2848,Z2848⟩⟩,⟨⟨Z436,(R Z4162 u84 84),(R Z7592 u104 104),Z436⟩,⟨Z1302,(R (R (R Z4886 u12 12) u76 76) u120 120),Z1302,Z1302⟩,⟨(R u121 Z2125 121),(R Z5529 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6885,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z689,Z4499,Z689,Z689⟩,⟨Z1464,(R Z5042 u114 114),Z1464,Z1464⟩,⟨Z2271,(R Z5687 u114 114),Z2271,Z2271⟩,⟨Z3512,Z7037,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3750,Z7250,(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4758 u12 12) u76 76) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1796,Z5215,Z1796,Z1796⟩,⟨(R u116 Z2643 116),(R Z6550 u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3991 u12 12) u76 76),(R Z7448 u104 104),(R u7 Z317 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z4829 u12 12) u76 76),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z1960,Z5413,Z1960,Z1960⟩,⟨(R u57 Z2945 57),Z6799,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z489 u76 76),Z4239,Z7639,(R Z489 u76 76)⟩,⟨Z1344,(R (R Z4915 u84 84) u114 114),Z1344,Z1344⟩,⟨Z2166,Z5588,Z2166,Z2166⟩,⟨Z3353,Z6905,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z736 71),Z4563,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 (R u95 Z1588 95) 127),(R (R Z5070 u84 84) u120 120),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5732 u114 114),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3563,Z7078,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3632,Z7122,(R u1 Z7 1)⟩,⟨(R Z807 u76 76),(R Z4664 u120 120),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u1 Z1666 1),(R (R Z5121 u84 84) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2402,Z5784,Z2402,Z2402⟩⟩,⟨⟨(R Z189 u76 76),Z3806,Z7309,(R Z189 u76 76)⟩,⟨Z1044,(R (R Z4780 u12 12) u76 76),Z1044,Z1044⟩,⟨(R Z1839 u52 52),Z5275,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z6735,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4023 u12 12) u76 76),Z7516,(R u7 Z338 7)⟩,⟨Z1205,(R (R (R Z4853 u12 12) u76 76) u114 114),Z1205,Z1205⟩,⟨(R u71 Z2016 71),(R Z5467 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),Z6831,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z615,(R Z4411 u120 120),(R Z7723 u104 104),Z615⟩,⟨(R u95 Z1384 95),Z4955,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2223,(R Z5629 u120 120),Z2223,Z2223⟩,⟨Z3422,Z6947,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3670,(R Z7160 u111 111),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),Z4715,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1726,(R Z5146 u84 84),Z1726,Z1726⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z5826 u114 114),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨Z269,Z3859,(R Z7357 u104 104),Z269⟩,⟨Z1088,(R (R Z4797 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1894,Z5318,Z1894,Z1894⟩,⟨(R Z2769 u125 125),Z6754,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4083,Z7567,(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),(R (R Z4871 u12 12) u76 76),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2089 57),Z5509,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z3090 64),Z6859,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z653,Z4463,Z7799,Z653⟩,⟨(R Z1420 u12 12),Z5013,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2248,(R Z5660 u120 120),Z2248,Z2248⟩,⟨Z3470,Z6988,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,Z7216,(R u1 Z42 1)⟩,⟨(R (R Z914 u84 84) u114 114),(R (R (R Z4745 u12 12) u76 76) u114 114),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R Z1762 u114 114),(R Z5188 u84 84),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5869 u120 120),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z298,(R (R Z3976 u12 12) u76 76),Z7412,Z298⟩,⟨(R Z1126 u94 94),(R (R Z4815 u12 12) u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1925,Z5361,Z1925,Z1925⟩,⟨(R u127 Z2862 127),Z6780,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4171 u84 84),Z7605,(R Z462 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R (R (R Z4891 u12 12) u76 76) u114 114) u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2136,Z5549,Z2136,Z2136⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6889,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R Z701 u94 94),Z4508,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5052,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2279,Z5691,Z2279,Z2279⟩,⟨Z3521,Z7055,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,(R Z7254 u111 111),(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,(R (R (R (R Z4762 u12 12) u76 76) u84 84) u114 114),Z971,Z971⟩,⟨Z1813,Z5231,Z1813,Z1813⟩,⟨(R u116 Z2647 116),Z6713,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z3998 u12 12) u76 76),(R Z7469 u104 104),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R (R Z4833 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1972 u104 104),(R Z5428 u120 120),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2949 121),(R Z6803 u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z493,Z4247,(R Z7662 u104 104),Z493⟩,⟨Z1361,Z4921,Z1361,Z1361⟩,⟨Z2175,Z5593,Z2175,Z2175⟩,⟨Z3372,Z6919,Z3372,Z3372⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4580 u120 120),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5080 u84 84),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R (R Z2342 u111 111) u125 125),(R (R Z5740 u114 114) u120 120),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3569,Z7085,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,Z7131,(R u1 Z13 1)⟩,⟨Z811,(R Z4680 u114 114),Z811,Z811⟩,⟨(R u65 Z1694 65),(R Z5128 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2425 u63 63),Z5794,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3823,(R Z7315 u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨Z1056,(R (R Z4785 u12 12) u76 76),Z1056,Z1056⟩,⟨Z1848,Z5290,Z1848,Z1848⟩,⟨(R (R Z2740 u54 54) u61 61),Z6741,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4028 u12 12) u76 76) u114 114),Z7523,(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),(R (R Z4857 u12 12) u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2038,Z5476,Z2038,Z2038⟩,⟨(R u57 Z3034 57),Z6835,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z626,Z4422,(R Z7743 u104 104),Z626⟩,⟨Z1394,Z4961,Z1394,Z1394⟩,⟨Z2235,(R Z5635 u120 120),Z2235,Z2235⟩,⟨Z3428,(R Z6954 u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3679,Z7174,(R u65 Z30 65)⟩,⟨Z873,(R (R (R Z4733 u12 12) u76 76) u84 84),Z873,Z873⟩,⟨Z1735,(R Z5157 u84 84),Z1735,Z1735⟩,⟨Z2507,(R Z5839 u114 114),Z2507,Z2507⟩⟩,⟨⟨Z285,Z3864,(R Z7383 u104 104),Z285⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4802 u12 12) u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1900,Z5327,Z1900,Z1900⟩,⟨(R u126 Z2807 126),Z6760,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4116,Z7581,(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R (R Z4876 u12 12) u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2100 57),Z5521,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u116 Z3117 116),(R Z6866 u111 111),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4476,(R Z7808 u104 104),(R (R Z675 u30 30) u46 46)⟩,⟨Z1433,Z5019,Z1433,Z1433⟩,⟨Z2256,(R Z5669 u120 120),Z2256,Z2256⟩,⟨Z3489,(R Z6996 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3729,(R Z7222 u104 104),(R u65 Z62 65)⟩,⟨Z926,(R (R Z4749 u12 12) u76 76),Z926,Z926⟩,⟨Z1773,Z5195,Z1773,Z1773⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6114,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z3982 u12 12) u76 76),Z7417,(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R (R Z4819 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5387 u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 Z2869 127),Z6786,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z473,(R (R Z4178 u84 84) u120 120),(R Z7613 u104 104),Z473⟩,⟨Z1322,(R (R Z4896 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2151,(R Z5569 u120 120),Z2151,Z2151⟩,⟨Z3319,Z6894,Z3319,Z3319⟩⟩,⟨⟨Z705,(R Z4531 u114 114),Z705,Z705⟩,⟨Z1490,(R Z5060 u84 84),Z1490,Z1490⟩,⟨Z2289,(R Z5702 u120 120),Z2289,Z2289⟩,⟨Z3530,(R Z7063 u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3776,Z7274,(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,(R (R (R Z4766 u12 12) u76 76) u84 84),Z976,Z976⟩,⟨Z1817,Z5237,Z1817,Z1817⟩,⟨Z2652,Z6718,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4007 u12 12) u76 76),Z7491,(R u71 Z326 71)⟩,⟨Z1182,(R (R Z4838 u12 12) u76 76),Z1182,Z1182⟩,⟨(R Z1976 u104 104),(R Z5440 u120 120),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2955 121),Z6808,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4301 u120 120),Z7691,(R Z517 u12 12)⟩,⟨(R Z1367 u31 31),Z4935,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2185,(R Z5605 u120 120),Z2185,Z2185⟩,⟨Z3378,Z6925,Z3378,Z3378⟩⟩,⟨⟨(R Z780 u12 12),(R Z4610 u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5092 u84 84),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R (R Z2347 u111 111) u125 125),Z5748,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3577,(R Z7090 u104 104),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,Z7136,(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R Z4688 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),(R Z5134 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2459,Z5800,Z2459,Z2459⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3833,(R Z7327 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1072,(R (R Z4789 u12 12) u76 76),Z1072,Z1072⟩,⟨(R u116 Z1858 116),Z5296,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2748,(R Z6745 u111 111),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4035 u12 12) u76 76),(R Z7541 u104 104),(R u71 Z362 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z4862 u12 12) u76 76) u114 114),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2047,Z5486,Z2047,Z2047⟩,⟨(R u121 Z3048 121),Z6842,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z635,Z4434,(R Z7749 u104 104),Z635⟩,⟨Z1399,Z4977,Z1399,Z1399⟩,⟨Z2239,(R Z5644 u120 120),Z2239,Z2239⟩,⟨Z3445,(R Z6966 u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3692,Z7188,(R u65 Z34 65)⟩,⟨Z882,(R (R Z4737 u12 12) u76 76),Z882,Z882⟩,⟨Z1743,(R (R Z5169 u84 84) u120 120),Z1743,Z1743⟩,⟨(R u57 Z2518 57),(R Z5847 u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z290,Z3881,Z7398,Z290⟩,⟨Z1108,(R (R Z4806 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1911,Z5344,Z1911,Z1911⟩,⟨Z2826,Z6766,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z427 65),(R Z4143 u84 84),Z7587,(R u65 Z427 65)⟩,⟨Z1282,(R (R Z4881 u12 12) u76 76),Z1282,Z1282⟩,⟨(R u121 Z2117 121),Z5525,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3207 126),(R Z6874 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z680,Z4486,(R (R Z7824 u104 104) u111 111),Z680⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5036 u114 114),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2267 u12 12),Z5680,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3503,Z7023,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,Z7240,(R u65 Z66 65)⟩,⟨Z943,(R (R (R Z4754 u12 12) u76 76) u84 84),Z943,Z943⟩,⟨Z1791,Z5203,Z1791,Z1791⟩,⟨(R Z2635 u52 52),Z6322,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z3986 u12 12) u76 76),Z7437,(R u7 Z312 7)⟩,⟨(R u7 Z1145 7),(R (R Z4824 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1955,(R Z5400 u120 120),Z1955,Z1955⟩,⟨Z2888,Z6794,Z2888,Z2888⟩⟩,⟨⟨Z485,Z4211,(R (R Z7624 u104 104) u111 111),Z485⟩,⟨Z1338,(R Z4904 u84 84),Z1338,Z1338⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5581 u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3328,(R Z6898 u111 111),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z716 7),(R Z4544 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u95 Z1582 95),(R Z5065 u84 84),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R Z2293 u76 76),Z5715,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3545,Z7072,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3783,Z7294,Z141⟩,⟨Z984,(R (R Z4771 u12 12) u76 76),Z984,Z984⟩,⟨Z1822,Z5245,Z1822,Z1822⟩,⟨Z2658,Z6723,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4012 u12 12) u76 76),Z7497,(R u71 Z330 71)⟩,⟨Z1189,(R (R Z4842 u12 12) u76 76),Z1189,Z1189⟩,⟨(R u7 Z1986 7),Z5447,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),(R Z6813 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z538,Z4307,Z7696,Z538⟩,⟨(R u95 Z1372 95),Z4940,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2189,Z5612,Z2189,Z2189⟩,⟨Z3385,Z6933,Z3385,Z3385⟩⟩,⟨⟨Z787,(R Z4640 u120 120),Z787,Z787⟩,⟨(R u64 Z1626 64),(R Z5100 u84 84),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u126 Z2384 126),(R Z5765 u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3585,Z7099,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,Z7108,(R u1 Z4 1)⟩,⟨Z804,Z4659,Z804,Z804⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5117 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u126 Z2393 126),(R (R Z5776 u114 114) u120 120),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z164,Z3801,Z7303,Z164⟩,⟨Z1023,(R (R Z4777 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1831,(R Z5265 u120 120),Z1831,Z1831⟩,⟨(R (R u116 (R (R Z2714 u84 84) u114 114) 116) u120 120),Z6732,(R (R u116 (R (R Z2714 u84 84) u114 114) 116) u120 120),(R (R u116 (R (R Z2714 u84 84) u114 114) 116) u120 120)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4020 u12 12) u76 76),Z7512,(R u7 Z335 7)⟩,⟨Z1200,(R (R Z4849 u12 12) u76 76),Z1200,Z1200⟩,⟨(R u7 Z1995 7),Z5462,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6819,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z545,Z4362,(R Z7713 u104 104),Z545⟩,⟨(R u95 Z1378 95),Z4950,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2207,(R Z5622 u120 120),Z2207,Z2207⟩,⟨Z3413,(R Z6941 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3663,Z7154,(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z4710 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1713,(R Z5141 u84 84),Z1713,Z1713⟩,⟨(R u64 Z2474 64),(R Z5814 u120 120),(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z247,Z3841,Z7343,Z247⟩,⟨Z1077,(R (R Z4794 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1871,Z5308,Z1871,Z1871⟩,⟨Z2764,Z6751,Z2764,Z2764⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4042 u12 12) u76 76),(R Z7557 u104 104),(R Z386 u104 104)⟩,⟨(R u57 Z1244 57),(R (R Z4868 u12 12) u76 76),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2055,(R Z5503 u120 120),Z2055,Z2055⟩,⟨(R u121 Z3059 121),Z6856,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z650,(R Z4459 u120 120),(R (R Z7760 u104 104) u111 111),Z650⟩,⟨Z1409,(R Z5006 u114 114),Z1409,Z1409⟩,⟨Z2244,Z5653,Z2244,Z2244⟩,⟨Z3456,Z6978,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,Z7204,(R u1 Z39 1)⟩,⟨(R Z911 u84 84),(R (R Z4742 u12 12) u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1759 u114 114),(R Z5176 u84 84),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u121 Z2551 121),(R Z5858 u114 114),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z295,Z3955,(R Z7406 u104 104),Z295⟩,⟨Z1121,(R (R Z4811 u12 12) u76 76),Z1121,Z1121⟩,⟨Z1922,Z5350,Z1922,Z1922⟩,⟨(R Z2849 u63 63),Z6773,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z440,(R Z4163 u84 84),Z7593,Z440⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z4887 u12 12) u76 76),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z5530,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6886,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z691,(R Z4504 u120 120),Z691,Z691⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z5044 u114 114) u120 120),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2273,Z5688,Z2273,Z2273⟩,⟨Z3515,Z7039,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3752,Z7251,(R u65 Z71 65)⟩,⟨(R Z967 u84 84),(R (R (R Z4759 u12 12) u76 76) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1799,(R Z5216 u114 114),Z1799,Z1799⟩,⟨(R u116 Z2644 116),Z6602,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z3992 u12 12) u76 76),Z7461,(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R (R Z4830 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1968,(R Z5415 u120 120),Z1968,Z1968⟩,⟨(R u57 Z2946 57),Z6800,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4242 u120 120),Z7644,(R Z490 u76 76)⟩,⟨Z1349,(R Z4917 u84 84),Z1349,Z1349⟩,⟨Z2169,Z5589,Z2169,Z2169⟩,⟨Z3355,Z6906,Z3355,Z3355⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4567 u114 114),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z5071 u84 84),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5734,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3564,Z7082,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,Z7124,(R u1 Z9 1)⟩,⟨Z808,Z4667,Z808,Z808⟩,⟨(R u1 Z1672 1),(R (R Z5124 u84 84) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2408,(R Z5786 u120 120),Z2408,Z2408⟩⟩,⟨⟨(R Z190 u84 84),Z3808,Z7312,(R Z190 u84 84)⟩,⟨Z1046,(R (R (R Z4781 u12 12) u76 76) u120 120),Z1046,Z1046⟩,⟨(R Z1844 u52 52),Z5277,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R u116 (R (R Z2718 u84 84) u114 114) 116) u120 120),Z6737,(R (R u116 (R (R Z2718 u84 84) u114 114) 116) u120 120),(R (R u116 (R (R Z2718 u84 84) u114 114) 116) u120 120)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4024 u12 12) u76 76),(R Z7517 u104 104),(R u7 Z339 7)⟩,⟨Z1207,(R (R Z4854 u12 12) u76 76),Z1207,Z1207⟩,⟨(R u71 Z2019 71),(R Z5470 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),Z6832,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z620,(R Z4412 u120 120),(R Z7727 u111 111),Z620⟩,⟨(R u95 Z1385 95),Z4956,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2224,Z5630,Z2224,Z2224⟩,⟨Z3424,Z6949,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3674,(R Z7163 u104 104),(R u65 Z27 65)⟩,⟨Z859,Z4716,Z859,Z859⟩,⟨Z1729,(R Z5150 u84 84),Z1729,Z1729⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),(R Z5832 u120 120),(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩⟩,⟨⟨Z270,Z3861,(R Z7359 u111 111),Z270⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4799 u12 12) u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1895,Z5320,Z1895,Z1895⟩,⟨(R Z2770 u125 125),Z6756,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z395 1),Z4103,Z7568,(R u1 Z395 1)⟩,⟨(R u121 Z1270 121),(R (R Z4872 u12 12) u76 76),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),Z5514,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z6860 u111 111),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z654,Z4464,(R Z7800 u111 111),Z654⟩,⟨Z1421,Z5014,Z1421,Z1421⟩,⟨Z2250,Z5661,Z2250,Z2250⟩,⟨Z3471,Z6993,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3725,Z7217,(R u1 Z43 1)⟩,⟨(R Z915 u114 114),(R (R Z4746 u12 12) u76 76),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1763 u114 114),(R (R Z5190 u84 84) u120 120),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6002,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z3978 u12 12) u76 76) u84 84),Z7413,(R u7 Z302 7)⟩,⟨(R Z1127 u94 94),(R (R Z4816 u12 12) u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1928,(R Z5370 u120 120),Z1928,Z1928⟩,⟨(R u127 Z2865 127),Z6782,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4172 u84 84),(R Z7607 u104 104),(R Z464 u12 12)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R (R Z4892 u12 12) u76 76) u114 114),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2138,(R Z5556 u120 120),Z2138,Z2138⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6890,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z702 u94 94),Z4515,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u95 Z1484 95),(R Z5054 u120 120),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2280,(R (R Z5695 u114 114) u120 120),Z2280,Z2280⟩,⟨Z3522,Z7058,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3757,Z7265,(R u7 (R u1 Z99 1) 7)⟩,⟨Z972,(R (R (R Z4763 u12 12) u76 76) u84 84),Z972,Z972⟩,⟨Z1814,(R Z5232 u120 120),Z1814,Z1814⟩,⟨(R u116 Z2648 116),Z6715,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z3999 u12 12) u76 76),Z7470,(R u71 Z322 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z4834 u12 12) u76 76),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R Z1973 u104 104),Z5431,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2951 121),Z6805,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z512,Z4248,(R Z7668 u104 104),Z512⟩,⟨(R Z1362 u31 31),Z4930,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2177,Z5594,Z2177,Z2177⟩,⟨Z3373,Z6920,Z3373,Z3373⟩⟩,⟨⟨Z758,Z4583,Z758,Z758⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5081 u84 84),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z5741 u114 114),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3570,Z7087,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,(R Z7132 u104 104),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R (R Z4683 u114 114) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),(R Z5130 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2426 u63 63),(R Z5796 u114 114),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3824,Z7320,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1058,(R (R Z4786 u12 12) u76 76),Z1058,Z1058⟩,⟨(R u116 Z1852 116),(R Z5292 u114 114),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6742,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4030 u12 12) u76 76),Z7524,(R u7 Z343 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z4859 u12 12) u76 76),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2041,Z5477,Z2041,Z2041⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6838,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z629,Z4423,(R Z7745 u111 111),Z629⟩,⟨Z1395,(R Z4963 u120 120),Z1395,Z1395⟩,⟨(R Z2236 u111 111),Z5636,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3430,Z6955,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,Z7175,(R u65 Z31 65)⟩,⟨Z875,(R (R Z4734 u12 12) u76 76),Z875,Z875⟩,⟨Z1738,(R Z5158 u84 84),Z1738,Z1738⟩,⟨(R u57 Z2509 57),(R (R Z5840 u114 114) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z287,Z3866,Z7384,Z287⟩,⟨Z1103,(R (R Z4803 u12 12) u76 76),Z1103,Z1103⟩,⟨Z1902,(R Z5337 u120 120),Z1902,Z1902⟩,⟨(R u126 Z2818 126),(R Z6761 u111 111),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4123 u84 84),Z7582,(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z4877 u12 12) u76 76) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2102 57),Z5522,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3120 u128 128),(R Z6869 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4477,(R (R Z7809 u104 104) u111 111),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5021,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2259,Z5670,Z2259,Z2259⟩,⟨Z3498,(R Z7011 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3732,(R Z7224 u111 111),(R u65 Z63 65)⟩,⟨Z938,(R (R (R Z4751 u12 12) u76 76) u84 84),Z938,Z938⟩,⟨Z1787,Z5198,Z1787,Z1787⟩,⟨Z2613,Z6122,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3983 u12 12) u76 76),(R Z7418 u104 104),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z4820 u12 12) u76 76) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5394 u120 120),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2874 u120 120),(R Z6788 u104 104),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z476,(R (R Z4180 u84 84) u120 120),Z7614,Z476⟩,⟨Z1328,(R (R (R Z4898 u12 12) u76 76) u120 120),Z1328,Z1328⟩,⟨(R (R Z2157 u46 46) u58 58),Z5570,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3321,Z6895,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z707 7),Z4535,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5062 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2290 u76 76),Z5703,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3531,Z7064,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3778,Z7279,(R u71 (R u65 Z125 65) 71)⟩,⟨Z978,(R (R Z4768 u12 12) u76 76),Z978,Z978⟩,⟨Z1818,Z5239,Z1818,Z1818⟩,⟨Z2655,Z6719,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4008 u12 12) u76 76),Z7493,(R u71 Z327 71)⟩,⟨Z1183,(R (R Z4839 u12 12) u76 76),Z1183,Z1183⟩,⟨Z1977,Z5441,Z1977,Z1977⟩,⟨(R u121 Z2956 121),Z6810,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4303 u120 120),(R Z7692 u104 104),(R Z518 u12 12)⟩,⟨(R u95 Z1368 95),Z4937,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2186,Z5606,Z2186,Z2186⟩,⟨Z3380,(R Z6927 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z782,(R Z4612 u120 120),Z782,Z782⟩,⟨(R u95 Z1600 95),(R Z5095 u84 84),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u126 Z2377 126),(R Z5750 u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3579,Z7091,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R Z7147 u104 104),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z4695,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R (R Z5135 u84 84) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2461,(R (R Z5804 u114 114) u120 120),Z2461,Z2461⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3835,Z7328,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1073,(R (R Z4790 u12 12) u76 76),Z1073,Z1073⟩,⟨Z1859,(R Z5298 u114 114),Z1859,Z1859⟩,⟨Z2749,Z6747,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4036 u12 12) u76 76),Z7542,(R u71 Z363 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z4863 u12 12) u76 76),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2048,Z5490,Z2048,Z2048⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6843 u104 104),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z644,Z4443,Z7750,Z644⟩,⟨Z1401,(R Z4988 u120 120),Z1401,Z1401⟩,⟨(R Z2240 u111 111),Z5645,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3446,Z6972,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3694,Z7189,Z35⟩,⟨Z883,(R (R Z4738 u12 12) u76 76),Z883,Z883⟩,⟨Z1749,(R Z5170 u84 84),Z1749,Z1749⟩,⟨(R u121 Z2544 121),Z5848,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z291,(R (R Z3895 u12 12) u76 76),Z7400,Z291⟩,⟨Z1109,(R (R (R Z4807 u12 12) u76 76) u114 114),Z1109,Z1109⟩,⟨Z1914,Z5345,Z1914,Z1914⟩,⟨Z2832,Z6767,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z428 65),(R Z4146 u84 84),Z7589,(R u65 Z428 65)⟩,⟨Z1288,(R (R (R Z4883 u12 12) u76 76) u114 114),Z1288,Z1288⟩,⟨(R u121 Z2119 121),(R Z5526 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z6875 u104 104) u111 111),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z683,Z4487,(R Z7827 u111 111),Z683⟩,⟨(R (R Z1445 u76 76) u84 84),Z5038,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2268 u12 12),Z5683,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3505,(R Z7024 u111 111),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3738,Z7241,(R u65 Z67 65)⟩,⟨Z958,(R (R (R Z4755 u12 12) u76 76) u84 84),Z958,Z958⟩,⟨Z1792,(R Z5205 u120 120),Z1792,Z1792⟩,⟨(R Z2637 u52 52),Z6362,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z3987 u12 12) u76 76),Z7445,(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R (R Z4826 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1956,Z5401,Z1956,Z1956⟩,⟨(R u57 Z2939 57),Z6795,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z486,Z4215,(R Z7627 u111 111),Z486⟩,⟨(R Z1339 u94 94),(R Z4905 u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5582,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3339,Z6900,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z720 7),Z4547,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5066 u84 84),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R Z2294 u76 76),Z5721,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3546,Z7074,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z157,Z3784,Z7297,Z157⟩,⟨Z987,(R (R Z4772 u12 12) u76 76),Z987,Z987⟩,⟨Z1823,Z5250,Z1823,Z1823⟩,⟨Z2659,Z6724,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4014 u12 12) u76 76),Z7502,(R u71 Z331 71)⟩,⟨Z1191,(R (R (R Z4843 u12 12) u76 76) u114 114),Z1191,Z1191⟩,⟨(R u7 Z1987 7),(R Z5451 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),Z6814,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4308,Z7705,(R Z540 u76 76)⟩,⟨(R u95 Z1373 95),Z4941,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2194,Z5613,Z2194,Z2194⟩,⟨Z3386,Z6936,Z3386,Z3386⟩⟩,⟨⟨Z788,Z4643,Z788,Z788⟩,⟨(R u95 Z1637 95),(R Z5102 u84 84),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u126 Z2386 126),Z5766,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3589,Z7100,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,Z7112,(R u1 Z5 1)⟩,⟨(R Z805 u76 76),Z4660,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1659,(R Z5118 u84 84),Z1659,Z1659⟩,⟨(R u126 Z2394 126),(R Z5780 u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R Z166 u12 12),Z3803,Z7307,(R Z166 u12 12)⟩,⟨Z1030,(R (R (R Z4778 u12 12) u76 76) u114 114),Z1030,Z1030⟩,⟨Z1833,Z5266,Z1833,Z1833⟩,⟨(R (R u116 (R (R Z2715 u84 84) u114 114) 116) u120 120),Z6733,(R (R u116 (R (R Z2715 u84 84) u114 114) 116) u120 120),(R (R u116 (R (R Z2715 u84 84) u114 114) 116) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4021 u12 12) u76 76),Z7514,(R u7 Z336 7)⟩,⟨Z1201,(R (R Z4850 u12 12) u76 76),Z1201,Z1201⟩,⟨(R u7 Z1996 7),Z5464,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,(R Z6824 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z599,Z4376,Z7714,Z599⟩,⟨(R u95 Z1379 95),Z4952,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2217,Z5623,Z2217,Z2217⟩,⟨Z3415,Z6942,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3665,(R Z7155 u111 111),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R Z4711 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1723,(R (R Z5142 u84 84) u114 114),Z1723,Z1723⟩,⟨Z2493,(R Z5820 u120 120),Z2493,Z2493⟩⟩,⟨⟨Z267,Z3854,Z7354,Z267⟩,⟨Z1079,(R (R Z4795 u12 12) u76 76),Z1079,Z1079⟩,⟨Z1879,(R Z5310 u120 120),Z1879,Z1879⟩,⟨(R Z2766 u125 125),Z6752,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z387,(R (R Z4043 u12 12) u76 76),(R (R Z7558 u104 104) u111 111),Z387⟩,⟨(R u57 Z1248 57),(R (R Z4869 u12 12) u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z5504,Z2083,Z2083⟩,⟨(R u121 Z3060 121),Z6857,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z651,(R Z4460 u120 120),Z7765,Z651⟩,⟨Z1412,Z5007,Z1412,Z1412⟩,⟨Z2245,Z5656,Z2245,Z2245⟩,⟨Z3458,Z6982,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3712,(R Z7210 u104 104),(R u1 Z40 1)⟩,⟨(R (R Z912 u84 84) u114 114),(R (R Z4743 u12 12) u76 76),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z1760,(R (R (R Z5180 u84 84) u114 114) u120 120),Z1760,Z1760⟩,⟨(R Z2556 u114 114),(R (R Z5860 u114 114) u120 120),(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨Z296,(R (R Z3974 u12 12) u76 76),Z7407,Z296⟩,⟨(R Z1123 u94 94),(R (R Z4813 u12 12) u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1923,Z5356,Z1923,Z1923⟩,⟨(R Z2850 u63 63),(R Z6774 u104 104),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z459,(R (R Z4167 u84 84) u114 114),(R Z7594 u111 111),Z459⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R (R Z4889 u12 12) u76 76) u114 114),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z5540,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6887,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z696,Z4506,Z696,Z696⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5045 u114 114),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2274,Z5689,Z2274,Z2274⟩,⟨Z3517,Z7043,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z87,Z3753,(R Z7252 u104 104),Z87⟩,⟨(R Z968 u84 84),(R (R (R Z4760 u12 12) u76 76) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1805,Z5218,Z1805,Z1805⟩,⟨(R u116 Z2645 116),(R Z6634 u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z3995 u12 12) u76 76),(R Z7463 u104 104),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R (R Z4831 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1969,Z5421,Z1969,Z1969⟩,⟨(R u57 Z2947 57),(R Z6801 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z491,(R Z4243 u120 120),(R Z7647 u104 104),Z491⟩,⟨Z1351,(R (R Z4918 u84 84) u120 120),Z1351,Z1351⟩,⟨Z2171,Z5591,Z2171,Z2171⟩,⟨Z3357,Z6909,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z742 71),Z4571,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u95 Z1590 95),(R Z5073 u84 84),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨Z2330,(R Z5735 u120 120),Z2330,Z2330⟩,⟨Z3566,Z7083,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3635,Z7129,(R u1 Z11 1)⟩,⟨(R Z809 u76 76),(R Z4675 u114 114),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1689 65),(R Z5125 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2422 u63 63),Z5792,(R Z2422 u63 63),(R Z2422 u63 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3809,Z7313,(R (R Z191 u76 76) u84 84)⟩,⟨Z1049,(R (R Z4782 u12 12) u76 76),Z1049,Z1049⟩,⟨Z1846,(R Z5282 u120 120),Z1846,Z1846⟩,⟨Z2719,Z6738,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4026 u12 12) u76 76) u114 114),Z7518,(R u7 Z340 7)⟩,⟨Z1210,(R (R Z4855 u12 12) u76 76),Z1210,Z1210⟩,⟨(R u71 Z2022 71),Z5471,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),Z6833,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z621,Z4415,Z7741,Z621⟩,⟨(R u95 Z1386 95),Z4959,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2225,(R Z5632 u114 114),Z2225,Z2225⟩,⟨Z3425,Z6951,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,(R (R Z7164 u104 104) u111 111),(R u65 Z28 65)⟩,⟨Z864,(R Z4723 u120 120),Z864,Z864⟩,⟨Z1732,(R (R Z5151 u84 84) u114 114),Z1732,Z1732⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z5833,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩⟩,⟨⟨Z271,Z3862,Z7370,Z271⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4800 u12 12) u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1897,(R Z5321 u114 114),Z1897,Z1897⟩,⟨(R Z2771 u125 125),Z6757,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4112 u120 120),Z7578,(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),(R (R (R Z4873 u12 12) u76 76) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2097 57),(R Z5518 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u116 Z3105 116),(R Z6864 u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z657,Z4471,(R Z7803 u104 104),Z657⟩,⟨Z1424,Z5016,Z1424,Z1424⟩,⟨Z2253,Z5663,Z2253,Z2253⟩,⟨Z3472,Z6994,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3726,Z7219,(R u1 Z44 1)⟩,⟨(R (R Z916 u84 84) u114 114),(R (R Z4747 u12 12) u76 76),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨(R Z1764 u114 114),Z5193,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6030,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z3979 u12 12) u76 76) u84 84),Z7415,(R u7 Z303 7)⟩,⟨(R Z1128 u94 94),(R (R Z4817 u12 12) u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1931,Z5371,Z1931,Z1931⟩,⟨(R u127 Z2866 127),Z6783,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z466 u12 12),(R Z4175 u84 84),Z7608,(R Z466 u12 12)⟩,⟨Z1316,(R (R Z4894 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2140,Z5564,Z2140,Z2140⟩,⟨Z3317,Z6891,Z3317,Z3317⟩⟩,⟨⟨(R Z703 u94 94),Z4523,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u95 Z1485 95),(R Z5058 u84 84),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2282,(R Z5696 u114 114),Z2282,Z2282⟩,⟨Z3524,Z7060,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,(R Z7267 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,(R (R (R Z4764 u12 12) u76 76) u84 84),Z973,Z973⟩,⟨Z1815,Z5233,Z1815,Z1815⟩,⟨(R u116 Z2649 116),Z6716,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4000 u12 12) u76 76),(R Z7479 u104 104),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z4835 u12 12) u76 76) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1974 u104 104),Z5433,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2952 121),Z6806,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4262,Z7689,(R Z514 u12 12)⟩,⟨(R Z1363 u31 31),(R Z4931 u114 114),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2180,(R Z5595 u120 120),Z2180,Z2180⟩,⟨Z3375,Z6922,Z3375,Z3375⟩⟩,⟨⟨Z774,Z4594,Z774,Z774⟩,⟨(R u127 (R u95 Z1595 95) 127),(R (R Z5085 u84 84) u120 120),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z5744 u120 120),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3572,Z7088,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,Z7133,(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R (R Z4684 u114 114) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),(R Z5131 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2427 u63 63),Z5798,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3825,Z7322,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1067,(R (R Z4787 u12 12) u76 76),Z1067,Z1067⟩,⟨Z1853,Z5294,Z1853,Z1853⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6743 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4032 u12 12) u76 76),(R Z7526 u104 104),(R u7 Z344 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4860 u12 12) u76 76),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2042,(R Z5478 u120 120),Z2042,Z2042⟩,⟨(R u121 Z3046 121),Z6840,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z631,Z4430,Z7747,Z631⟩,⟨Z1396,Z4964,Z1396,Z1396⟩,⟨(R Z2237 u111 111),(R (R Z5640 u114 114) u120 120),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3441,Z6960,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,Z7176,(R u65 Z32 65)⟩,⟨Z877,(R (R Z4735 u12 12) u76 76),Z877,Z877⟩,⟨Z1739,(R (R Z5162 u84 84) u120 120),Z1739,Z1739⟩,⟨(R u57 Z2512 57),(R Z5841 u114 114),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z288,Z3868,(R Z7385 u111 111),Z288⟩,⟨Z1105,(R (R Z4804 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1903,Z5340,Z1903,Z1903⟩,⟨(R (R Z2821 u114 114) u120 120),Z6764,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4128 u84 84),(R Z7583 u104 104),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R (R Z4879 u12 12) u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2112 121),Z5523,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3204 126),Z6870,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4478,(R Z7812 u111 111),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1442 u84 84),Z5025,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2264 u12 12),Z5676,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3500,(R Z7017 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,Z7227,(R u65 Z64 65)⟩,⟨Z940,(R (R (R Z4752 u12 12) u76 76) u84 84),Z940,Z940⟩,⟨Z1788,Z5199,Z1788,Z1788⟩,⟨Z2632,Z6130,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z3984 u12 12) u76 76),Z7427,(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),(R (R Z4821 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5395,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u64 Z2886 64),Z6789,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z483,Z4202,Z7619,Z483⟩,⟨(R Z1336 u94 94),(R (R Z4899 u12 12) u76 76),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5574 u114 114) u120 120),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3322,(R Z6896 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z710 7),Z4539,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u95 Z1580 95),(R Z5063 u84 84),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R Z2291 u76 76),(R Z5705 u120 120),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3533,Z7068,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3780,(R Z7283 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z981,(R (R Z4769 u12 12) u76 76),Z981,Z981⟩,⟨Z1819,Z5243,Z1819,Z1819⟩,⟨Z2656,Z6720,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4010 u12 12) u76 76),Z7494,(R u71 Z328 71)⟩,⟨Z1184,(R (R Z4840 u12 12) u76 76),Z1184,Z1184⟩,⟨(R u7 Z1981 7),Z5444,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),Z6811,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z519,(R Z4304 u120 120),Z7693,Z519⟩,⟨Z1369,Z4938,Z1369,Z1369⟩,⟨Z2187,Z5608,Z2187,Z2187⟩,⟨Z3382,Z6928,Z3382,Z3382⟩⟩,⟨⟨(R Z783 u12 12),Z4631,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1606,(R Z5098 u84 84),Z1606,Z1606⟩,⟨(R u126 Z2380 126),(R Z5758 u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3581,Z7096,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,Z7148,(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z4699 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),(R Z5138 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u64 Z2462 64),(R Z5808 u120 120),(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3837,(R Z7329 u111 111),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1074,(R (R Z4791 u12 12) u76 76),Z1074,Z1074⟩,⟨(R u116 Z1860 116),(R Z5299 u114 114),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2757,Z6748,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4038 u12 12) u76 76) u120 120),Z7545,(R u71 Z365 71)⟩,⟨Z1235,(R (R Z4864 u12 12) u76 76),Z1235,Z1235⟩,⟨Z2052,(R Z5491 u120 120),Z2052,Z2052⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6844,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z646,(R Z4447 u114 114),(R Z7751 u111 111),Z646⟩,⟨Z1403,Z4989,Z1403,Z1403⟩,⟨(R Z2241 u111 111),(R Z5647 u120 120),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3449,Z6974,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,Z7195,(R u1 Z36 1)⟩,⟨Z885,(R (R Z4739 u12 12) u76 76),Z885,Z885⟩,⟨Z1751,(R (R Z5172 u84 84) u114 114),Z1751,Z1751⟩,⟨(R u121 Z2547 121),(R Z5850 u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z292,(R Z3903 u84 84),Z7401,Z292⟩,⟨Z1114,(R (R Z4808 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1919,Z5347,Z1919,Z1919⟩,⟨Z2838,Z6769,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z430 65),(R Z4147 u84 84),Z7590,(R u65 Z430 65)⟩,⟨Z1290,(R (R Z4884 u12 12) u76 76),Z1290,Z1290⟩,⟨(R u121 Z2121 121),Z5527,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R u95 Z3255 95) 127),(R Z6878 u111 111),(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩,⟨⟨Z685,(R Z4491 u114 114),(R (R Z7834 u104 104) u111 111),Z685⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5039 u120 120),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2269,(R Z5684 u120 120),Z2269,Z2269⟩,⟨Z3506,(R Z7027 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R Z7243 u104 104),(R u65 Z68 65)⟩,⟨Z961,(R (R (R Z4756 u12 12) u76 76) u84 84),Z961,Z961⟩,⟨Z1793,Z5206,Z1793,Z1793⟩,⟨(R u116 Z2640 116),Z6410,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z3988 u12 12) u76 76),Z7446,(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R (R Z4827 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1957,(R (R Z5405 u114 114) u120 120),Z1957,Z1957⟩,⟨(R u57 Z2940 57),Z6796,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4231 u114 114),Z7633,(R Z487 u76 76)⟩,⟨(R Z1340 u94 94),(R Z4908 u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2163,(R Z5584 u120 120),Z2163,Z2163⟩,⟨Z3351,Z6901,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z723 7),Z4548,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u95 Z1585 95),(R Z5068 u84 84),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2295,Z5723,Z2295,Z2295⟩,⟨Z3547,Z7075,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z160,Z3786,Z7299,Z160⟩,⟨(R Z992 u52 52),(R (R Z4773 u12 12) u76 76),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1825,Z5251,Z1825,Z1825⟩,⟨Z2665,Z6725,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4015 u12 12) u76 76),Z7505,(R u71 Z332 71)⟩,⟨Z1193,(R (R Z4845 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u7 Z1990 7),Z5454,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6815 u111 111),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z541 u76 76),Z4318,(R Z7707 u104 104),(R Z541 u76 76)⟩,⟨Z1375,(R Z4946 u114 114),Z1375,Z1375⟩,⟨Z2196,(R Z5614 u120 120),Z2196,Z2196⟩,⟨Z3388,Z6938,Z3388,Z3388⟩⟩,⟨⟨Z798,Z4644,Z798,Z798⟩,⟨(R u95 Z1638 95),(R (R Z5112 u84 84) u120 120),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u126 Z2388 126),Z5770,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3593,(R Z7102 u104 104),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,Z7118,(R u1 Z6 1)⟩,⟨(R Z806 u76 76),(R Z4661 u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u1 Z1663 1),(R Z5119 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2396,(R Z5783 u120 120),Z2396,Z2396⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3805,Z7308,(R (R Z188 u76 76) u84 84)⟩,⟨Z1032,(R (R Z4779 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1836,(R Z5274 u120 120),Z1836,Z1836⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),Z6734,(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4022 u12 12) u76 76),Z7515,(R u7 Z337 7)⟩,⟨Z1203,(R (R Z4852 u12 12) u76 76),Z1203,Z1203⟩,⟨(R u7 Z1997 7),Z5466,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),Z6829,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z609,Z4408,Z7719,Z609⟩,⟨Z1381,Z4953,Z1381,Z1381⟩,⟨Z2219,Z5628,Z2219,Z2219⟩,⟨Z3417,Z6946,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3666,(R Z7158 u104 104),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z4712 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,(R (R Z5145 u84 84) u120 120),Z1724,Z1724⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R Z5825 u114 114) u120 120),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩⟩,⟨⟨Z268,Z3858,Z7355,Z268⟩,⟨Z1082,(R (R (R Z4796 u12 12) u76 76) u120 120),Z1082,Z1082⟩,⟨Z1893,Z5313,Z1893,Z1893⟩,⟨(R Z2767 u125 125),Z6753,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4044 u12 12) u76 76),(R Z7561 u111 111),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),(R (R (R Z4870 u12 12) u76 76) u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2086 57),(R Z5506 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,(R Z6858 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z652,Z4462,(R Z7798 u104 104),Z652⟩,⟨(R Z1415 u12 12),Z5012,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2247,Z5659,Z2247,Z2247⟩,⟨Z3469,(R Z6987 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,Z7211,(R u1 Z41 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z4744 u12 12) u76 76),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1761 u114 114),(R (R Z5187 u84 84) u120 120),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2570,(R Z5863 u120 120),Z2570,Z2570⟩⟩,⟨⟨Z297,(R (R Z3975 u12 12) u76 76),(R Z7408 u111 111),Z297⟩,⟨(R Z1124 u94 94),(R (R Z4814 u12 12) u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1924,(R Z5360 u120 120),Z1924,Z1924⟩,⟨(R Z2851 u63 63),Z6779,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4168 u84 84) u114 114),Z7596,(R Z461 u12 12)⟩,⟨(R Z1312 u58 58),(R (R (R Z4890 u12 12) u76 76) u114 114),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2131,(R Z5548 u120 120),Z2131,Z2131⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6888,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R Z699 u94 94),Z4507,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5051 u120 120),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2276,(R Z5690 u120 120),Z2276,Z2276⟩,⟨Z3519,Z7054,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z88,Z3754,Z7253,Z88⟩,⟨Z969,(R (R (R Z4761 u12 12) u76 76) u84 84),Z969,Z969⟩,⟨Z1808,(R Z5219 u120 120),Z1808,Z1808⟩,⟨(R u116 Z2646 116),(R Z6674 u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z3996 u12 12) u76 76),Z7464,(R u71 Z320 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R (R Z4832 u12 12) u76 76) u114 114),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R Z1971 u104 104),Z5424,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6802,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4244 u120 120),Z7648,(R Z492 u76 76)⟩,⟨Z1355,(R Z4919 u84 84),Z1355,Z1355⟩,⟨Z2173,(R Z5592 u114 114),Z2173,Z2173⟩,⟨Z3359,Z6918,Z3359,Z3359⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4575,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u95 Z1591 95),(R Z5075 u84 84),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨Z2339,Z5736,Z2339,Z2339⟩,⟨Z3568,Z7084,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,Z7130,(R u1 Z12 1)⟩,⟨(R Z810 u76 76),(R Z4679 u114 114),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1692 65),(R Z5127 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2423,(R Z5793 u120 120),Z2423,Z2423⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3818,Z7314,(R (R Z192 u76 76) u84 84)⟩,⟨Z1054,(R (R Z4784 u12 12) u76 76),Z1054,Z1054⟩,⟨(R u116 Z1847 116),(R Z5289 u120 120),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2735,Z6740,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4027 u12 12) u76 76) u114 114),(R Z7519 u111 111),(R u7 Z341 7)⟩,⟨Z1222,(R (R (R Z4856 u12 12) u76 76) u120 120),Z1222,Z1222⟩,⟨(R (R Z2024 u104 104) u111 111),Z5474,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u57 Z3033 57),(R Z6834 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z625,Z4416,Z7742,Z625⟩,⟨Z1391,(R Z4960 u114 114),Z1391,Z1391⟩,⟨Z2230,Z5634,Z2230,Z2230⟩,⟨Z3427,Z6953,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,Z7173,(R u65 Z29 65)⟩,⟨Z871,(R Z4724 u120 120),Z871,Z871⟩,⟨Z1734,(R (R Z5154 u84 84) u120 120),Z1734,Z1734⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z5835 u120 120),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩⟩,⟨⟨Z272,Z3863,(R Z7378 u104 104),Z272⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4801 u12 12) u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1899,(R Z5324 u120 120),Z1899,Z1899⟩,⟨(R u126 Z2806 126),(R Z6759 u104 104),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4115,Z7580,(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),(R (R Z4874 u12 12) u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2099 57),Z5519,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u116 Z3106 116),Z6865,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z663,Z4475,Z7804,Z663⟩,⟨Z1427,(R Z5018 u120 120),Z1427,Z1427⟩,⟨Z2254,Z5665,Z2254,Z2254⟩,⟨Z3475,Z6995,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3727,Z7220,(R u1 Z45 1)⟩,⟨Z922,(R (R (R Z4748 u12 12) u76 76) u120 120),Z922,Z922⟩,⟨Z1765,Z5194,Z1765,Z1765⟩,⟨(R (R Z2585 u54 54) u58 58),Z6054,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z3980 u12 12) u76 76) u84 84),Z7416,(R u7 Z304 7)⟩,⟨Z1129,(R (R Z4818 u12 12) u76 76),Z1129,Z1129⟩,⟨Z1937,(R Z5379 u120 120),Z1937,Z1937⟩,⟨(R u127 Z2868 127),Z6785,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z472,(R Z4176 u84 84),(R Z7609 u111 111),Z472⟩,⟨Z1317,(R (R (R Z4895 u12 12) u76 76) u120 120),Z1317,Z1317⟩,⟨Z2145,Z5568,Z2145,Z2145⟩,⟨Z3318,Z6893,Z3318,Z3318⟩⟩,⟨⟨(R Z704 u94 94),Z4527,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u95 Z1487 95),(R Z5059 u84 84),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2285,(R Z5699 u120 120),Z2285,Z2285⟩,⟨Z3527,Z7061,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3775,(R Z7273 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z975,(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),Z975,Z975⟩,⟨Z1816,Z5235,Z1816,Z1816⟩,⟨Z2651,Z6717,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4002 u12 12) u76 76),Z7490,(R u71 Z325 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z4836 u12 12) u76 76),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z1975,Z5435,Z1975,Z1975⟩,⟨(R u121 Z2953 121),Z6807,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4292 u114 114),Z7690,(R Z515 u12 12)⟩,⟨(R Z1366 u31 31),(R Z4934 u120 120),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2183,Z5596,Z2183,Z2183⟩,⟨Z3376,Z6924,Z3376,Z3376⟩⟩,⟨⟨(R Z779 u12 12),Z4603,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5088 u84 84),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R Z2346 u125 125),(R Z5747 u120 120),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3574,Z7089,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,(R Z7134 u111 111),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R Z4687 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),(R (R Z5132 u84 84) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,(R Z5799 u120 120),Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3830,Z7324,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,(R (R Z4788 u12 12) u76 76),Z1070,Z1070⟩,⟨(R u116 Z1854 116),(R Z5295 u120 120),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6744,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4034 u12 12) u76 76),Z7527,(R u71 Z361 71)⟩,⟨(R Z1232 u120 120),(R (R Z4861 u12 12) u76 76),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2044,(R Z5485 u120 120),Z2044,Z2044⟩,⟨(R u121 Z3047 121),Z6841,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z632,Z4431,Z7748,Z632⟩,⟨Z1398,(R Z4976 u120 120),Z1398,Z1398⟩,⟨(R Z2238 u111 111),(R Z5641 u114 114),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3443,Z6961,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,Z7178,(R u65 Z33 65)⟩,⟨Z879,(R (R Z4736 u12 12) u76 76),Z879,Z879⟩,⟨Z1740,(R Z5168 u84 84),Z1740,Z1740⟩,⟨(R u57 Z2516 57),(R Z5844 u120 120),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z289,Z3875,(R (R Z7389 u104 104) u111 111),Z289⟩,⟨Z1106,(R (R Z4805 u12 12) u76 76),Z1106,Z1106⟩,⟨Z1905,Z5342,Z1905,Z1905⟩,⟨Z2825,Z6765,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),(R Z4140 u84 84),Z7584,(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z4880 u12 12) u76 76) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),Z5524,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3205 126),(R Z6871 u111 111),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z679,Z4485,(R Z7823 u104 104),Z679⟩,⟨(R Z1443 u76 76),(R Z5026 u120 120),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2266 u12 12),(R Z5677 u120 120),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3501,Z7018,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,Z7238,(R u65 Z65 65)⟩,⟨Z942,(R (R (R Z4753 u12 12) u76 76) u84 84),Z942,Z942⟩,⟨Z1790,Z5201,Z1790,Z1790⟩,⟨(R Z2634 u52 52),Z6266,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z3985 u12 12) u76 76),Z7434,(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z4823 u12 12) u76 76) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5397 u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u64 Z2887 64),Z6793,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z484,Z4203,(R Z7623 u104 104),Z484⟩,⟨(R Z1337 u94 94),(R (R (R Z4901 u12 12) u76 76) u120 120),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2160 u58 58),(R Z5575 u114 114),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3326,Z6897,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z714 7),(R Z4543 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u95 Z1581 95),(R Z5064 u84 84),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R Z2292 u76 76),(R Z5714 u120 120),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3534,Z7069,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3782,Z7293,(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,(R (R Z4770 u12 12) u76 76),Z982,Z982⟩,⟨Z1820,(R Z5244 u120 120),Z1820,Z1820⟩,⟨Z2657,Z6721,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4011 u12 12) u76 76),(R Z7496 u104 104),(R u71 Z329 71)⟩,⟨Z1187,(R (R Z4841 u12 12) u76 76),Z1187,Z1187⟩,⟨(R u7 Z1984 7),Z5446,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),Z6812,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z535,Z4306,(R Z7694 u111 111),Z535⟩,⟨Z1370,Z4939,Z1370,Z1370⟩,⟨Z2188,Z5609,Z2188,Z2188⟩,⟨Z3384,Z6932,Z3384,Z3384⟩⟩,⟨⟨(R Z784 u12 12),Z4635,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1623,(R (R Z5099 u84 84) u120 120),Z1623,Z1623⟩,⟨(R u126 Z2382 126),Z5759,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3583,Z7097,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3658,(R Z7149 u111 111),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R Z4700 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,(R Z5139 u84 84),Z1706,Z1706⟩,⟨Z2463,(R Z5811 u120 120),Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3839,Z7332,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1075,(R (R Z4792 u12 12) u76 76),Z1075,Z1075⟩,⟨(R u116 Z1864 116),(R (R Z5300 u114 114) u120 120),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2758,Z6749,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4039 u12 12) u76 76) u120 120),(R Z7547 u104 104),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z4865 u12 12) u76 76) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2053,(R (R Z5496 u114 114) u120 120),Z2053,Z2053⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z6845 u111 111),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z647,Z4454,(R Z7754 u104 104),Z647⟩,⟨Z1405,Z4992,Z1405,Z1405⟩,⟨Z2242,Z5648,Z2242,Z2242⟩,⟨Z3451,Z6976,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,Z7202,(R u1 Z37 1)⟩,⟨Z895,(R (R Z4740 u12 12) u76 76),Z895,Z895⟩,⟨Z1753,(R Z5174 u84 84),Z1753,Z1753⟩,⟨(R u121 Z2548 121),(R (R Z5854 u114 114) u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z293,Z3939,Z7403,Z293⟩,⟨Z1115,(R (R Z4809 u12 12) u76 76),Z1115,Z1115⟩,⟨Z1920,Z5348,Z1920,Z1920⟩,⟨(R Z2846 u63 63),Z6771,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4154 u84 84),Z7591,(R u65 Z431 65)⟩,⟨Z1296,(R (R Z4885 u12 12) u76 76),Z1296,Z1296⟩,⟨(R u121 Z2123 121),Z5528,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z6884,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z687,Z4495,(R Z7837 u111 111),Z687⟩,⟨Z1447,Z5040,Z1447,Z1447⟩,⟨Z2270,Z5685,Z2270,Z2270⟩,⟨Z3509,(R (R Z7028 u104 104) u111 111),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,Z7249,(R u65 Z69 65)⟩,⟨(R Z964 u84 84),(R (R (R Z4757 u12 12) u76 76) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1794,Z5214,Z1794,Z1794⟩,⟨(R u116 Z2642 116),Z6542,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z3990 u12 12) u76 76),Z7447,(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R (R Z4828 u12 12) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1959,(R Z5412 u120 120),Z1959,Z1959⟩,⟨(R u57 Z2941 57),Z6798,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4235,Z7636,(R Z488 u76 76)⟩,⟨Z1341,(R Z4914 u84 84),Z1341,Z1341⟩,⟨Z2164,Z5587,Z2164,Z2164⟩,⟨Z3352,Z6903,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z733 71),Z4554,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z5069 u84 84),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2310,Z5730,Z2310,Z2310⟩,⟨Z3550,(R Z7077 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3789,Z7300,(R Z162 u12 12)⟩,⟨(R Z994 u52 52),(R (R Z4774 u12 12) u76 76),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1827,(R Z5255 u120 120),Z1827,Z1827⟩,⟨(R u116 Z2700 116),(R Z6726 u104 104),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4016 u12 12) u76 76),Z7506,(R u71 Z333 71)⟩,⟨Z1195,(R (R (R Z4846 u12 12) u76 76) u120 120),Z1195,Z1195⟩,⟨(R u7 Z1992 7),(R Z5458 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6817,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4358 u120 120),Z7708,(R Z543 u76 76)⟩,⟨Z1376,Z4947,Z1376,Z1376⟩,⟨Z2198,Z5615,Z2198,Z2198⟩,⟨Z3390,Z6939,Z3390,Z3390⟩⟩,⟨⟨Z799,(R Z4651 u114 114),Z799,Z799⟩,⟨(R u95 Z1640 95),(R Z5113 u84 84),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u126 Z2390 126),(R Z5771 u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3594,Z7103,Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38558 ok38558)
