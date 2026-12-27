import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s27794 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15033794604) (lf 90117) (lf 90117)) (node (lf 125906229436549) (lf 1130504672680280102) (lf 125906229436549) (lf 125906229436549)) (lf 40136939708425) (lf 1728691)) (node (node (lf 112710479093893) (lf 1035930175990972474) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 1130525565549002822) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 16040714439) (lf 3375389)) (node (node (lf 117110136316053) (lf 126458467762266) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424645268) (lf 7010483400919983849484) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1794139) (lf 3539285)) (node (node (lf 88521223397517) (lf 1103478675124649996) (lf 88521223397517) (lf 88521223397517)) (node (lf 3825606689) (lf 7231952430489609371686) (lf 3825606689) (lf 3825606689)) (lf 1892455) (lf 116558433779736))) (node (node (node (lf 1597603) (lf 1117009267900710964) (lf 1597603) (lf 1597603)) (node (lf 12416589991) (lf 1130507971483648042) (lf 12416589991) (lf 12416589991)) (lf 58829979623499) (lf 16712122612)) (node (node (lf 1433745) (lf 1117012567777820744) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 134706147213416) (lf 11745452199) (lf 11745452199)) (lf 16175079569) (lf 3195179)) (node (node (lf 14362542226) (lf 15301689444) (lf 14362542226) (lf 14362542226)) (node (lf 3825639449) (lf 7010456383720266088468) (lf 3825639449) (lf 3825639449)) (lf 14832853197) (lf 3457381)) (node (node (lf 8117414157133615890572) (lf 1103483073708097556) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8338874188302428700867) (lf 882802289893998640) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1108016365720617126) (lf 1116991674103791644))) (node (node (node (lf 10000375941) (lf 1117004869988352054) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 1130525564072607792) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 182524098199620) (lf 1126034063100707004)) (node (node (lf 11879456905) (lf 125358016593996) (lf 11879456905) (lf 11879456905)) (node (lf 16174686353) (lf 8191183105831576469512) (lf 16174686353) (lf 16174686353)) (lf 14430134467) (lf 3359035)) (node (node (lf 10805780617) (lf 1103472077786349576) (lf 10805780617) (lf 10805780617)) (node (lf 1414164371814629402) (lf 7305793440084505690132) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 122610245099727) (lf 3342703)) (node (node (lf 123156108116120) (lf 1130512368456482842) (lf 123156108116120) (lf 123156108116120)) (node (lf 125908377215173) (lf 101162049798200) (lf 125908377215173) (lf 125908377215173)) (lf 15906480301) (lf 1117010365801742364))) (node (node (node (lf 10268844169) (lf 1117002671233499194) (lf 10268844169) (lf 10268844169)) (node (lf 1351106279510409228) (lf 1130514569895690302) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 8707854107422429315212) (lf 3293453)) (node (node (lf 29139004497941) (lf 136353669791828) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 6124985642184786214924) (lf 1482805) (lf 1482805)) (lf 9003002017000365523092) (lf 3260743)) (node (node (lf 120409073885339) (lf 134699301928968) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685058205) (lf 855771896036704288) (lf 12685058205) (lf 12685058205)) (lf 15369789603) (lf 7822194189957278826520)) (node (node (lf 1351717) (lf 137999447556128) (lf 1351717) (lf 1351717)) (lf 98531217785703672605851654) (lf 679987) (lf 8043618180232095678508)))) (node (node (node (node (lf 155655) (lf 126455380754476) (lf 155655) (lf 155655)) (node (lf 10847144912193109417990) (lf 1130512369261789222) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 57730333745221) (lf 2007253)) (node (node (lf 918820095555379332) (lf 16107651130) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4228259887) (lf 1130534361642156102) (lf 4228259887) (lf 4228259887)) (lf 16174932173) (lf 3522845)) (node (node (lf 117110136283269) (lf 16107913306) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639155) (lf 6789149493632830849036) (lf 12416639155) (lf 12416639155)) (lf 121510733439179) (lf 3359067)) (node (node (lf 88521223348365) (lf 1130512367516958732) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 8191183122324250886182) (lf 4765294659) (lf 4765294659)) (lf 61029808136231) (lf 119856968712216))) (node (node (node (lf 1409359877) (lf 119858847760436) (lf 1409359877) (lf 1409359877)) (node (lf 11879620745) (lf 138000118513706) (lf 11879620745) (lf 11879620745)) (lf 99740291179273090748661770) (lf 16712106168)) (node (node (lf 1187857) (lf 125357748158536) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 7453151213295266594824) (lf 16040452263) (lf 16040452263)) (lf 1080987069697327248) (lf 3522861)) (node (node (lf 1253401) (lf 136354877751398) (lf 1253401) (lf 1253401)) (node (lf 136901614297269) (lf 7453205263087864905748) (lf 136901614297269) (lf 136901614297269)) (lf 15101304989) (lf 3228009)) (node (node (lf 4228112411) (lf 1130525562193559572) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 96764003287088) (lf 55531042054213) (lf 55531042054213)) (lf 1621353597059760200) (lf 8043618171436002656284))) (node (node (node (lf 13221666949) (lf 1117012566569861174) (lf 13221666949) (lf 13221666949)) (node (lf 102816082649251) (lf 1130507972423172152) (lf 102816082649251) (lf 102816082649251)) (lf 13758980293) (lf 3252619)) (node (node (lf 1450129) (lf 136355549642828) (lf 1450129) (lf 1450129)) (node (lf 3959857203) (lf 7305766411889671651336) (lf 3959857203) (lf 3959857203)) (lf 1744981) (lf 3244351)) (node (node (lf 101715631349897) (lf 1103475376321282056) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916399648923) (lf 6789122479731647971354) (lf 103916399648923) (lf 103916399648923)) (lf 123160269340878) (lf 3506547)) (node (node (lf 2617548835) (lf 1130534358689366042) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 882809986475393086) (lf 117111747289221) (lf 117111747289221)) (lf 1648378493358686254) (lf 136354475507740))) (node (node (node (lf 221195) (lf 112162668904506) (lf 221195) (lf 221195)) (node (lf 103915460059301) (lf 1130534361105285182) (lf 103915460059301) (lf 103915460059301)) (lf 7449731147) (lf 3244303)) (node (node (lf 83418980732527781374738436) (lf 8486484176279750525014) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1387137825643986964) (lf 7010429357724455305228) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 14430134471) (lf 3195211)) (node (node (lf 119859250954395) (lf 137997836943368) (lf 119859250954395) (lf 119859250954395)) (node (lf 4228341815) (lf 891800694129475616) (lf 4228341815) (lf 4228341815)) (lf 1876069) (lf 98966247473176)) (node (node (lf 12148056227) (lf 1130496975964553252) (lf 12148056227) (lf 12148056227)) (lf 118211393167559) (lf 2007267) (lf 8486403088396713525292)))) (node (node (node (node (lf 548883) (lf 16644407340) (lf 548883) (lf 548883)) (node (lf 12282355879) (lf 1130525563401519142) (lf 12282355879) (lf 12282355879)) (lf 13490512069) (lf 7986667575)) (node (node (lf 139275) (lf 1008922878185996360) (lf 139275) (lf 139275)) (node (lf 7449468971) (lf 138002266128458) (lf 7449468971) (lf 7449468971)) (lf 15101173961) (lf 3277089)) (node (node (lf 7822230218758660702340) (lf 15436873830) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819292339) (lf 7305739392490930634764) (lf 12819292339) (lf 12819292339)) (lf 122610245001371) (lf 3162463)) (node (node (lf 121506840682637) (lf 134699570495500) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624713411) (lf 828755795830571050) (lf 13624713411) (lf 13624713411)) (lf 135805726941383) (lf 136349643259928))) (node (node (node (lf 2483134469) (lf 1117019163505508404) (lf 2483134469) (lf 2483134469)) (node (lf 101166882275492) (lf 1130504673351368752) (lf 101166882275492) (lf 101166882275492)) (lf 120410282221763) (lf 2056413)) (node (node (lf 2214731785) (lf 16644636744) (lf 2214731785) (lf 2214731785)) (node (lf 3288702993) (lf 7231844327605877866504) (lf 3288702993) (lf 3288702993)) (lf 5839167571) (lf 3309873)) (node (node (lf 48929945329673) (lf 1966186) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416622745) (lf 738671708655091732) (lf 12416622745) (lf 12416622745)) (lf 1826911) (lf 3441003)) (node (node (lf 2214830105) (lf 1130491477735243802) (lf 2214830105) (lf 2214830105)) (node (lf 97926681115941660810297348) (lf 855785091249979448) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1630363545429098570) (lf 8043681221830785957916))) (node (node (node (lf 581639) (lf 1117019163639726134) (lf 581639) (lf 581639)) (node (lf 102266125508770) (lf 1130514569493037112) (lf 102266125508770) (lf 102266125508770)) (lf 112713566560397) (lf 3227913)) (node (node (lf 10403094675) (lf 117661971955796) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 882780299661443080) (lf 12148170915) (lf 12148170915)) (lf 1531270608053633044) (lf 3178821)) (node (node (lf 50031738724379) (lf 1103483072902791176) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150620029082) (lf 7453313352777456877594) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15101304993) (lf 3219847)) (node (node (lf 11476967587) (lf 1130500274231050272) (lf 11476967587) (lf 11476967587)) (node (lf 7822338331541218279556) (lf 909831584239665214) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 131957436235950) (lf 1035913683316555804))) (node (node (node (lf 42334217805837) (lf 1117009268303364154) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 134703328460868) (lf 130304007577741) (lf 130304007577741)) (lf 1695947) (lf 3195157)) (node (node (lf 99516339626131) (lf 15034138710) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517816152213) (lf 666609716570521612) (lf 99517816152213) (lf 99517816152213)) (lf 1108007568553951430) (lf 3440973)) (node (node (lf 18143888236557) (lf 1130484879725854732) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819316910) (lf 7231979450987862016036) (lf 12819316910) (lf 12819316910)) (lf 1603336999258325028) (lf 1008916277894905880)) (node (node (lf 12148121765) (lf 1130512369127571492) (lf 12148121765) (lf 12148121765)) (lf 963883583378350274) (lf 2023651) (lf 8412670155297269645356)))) (node (node (node (node (lf 1335429) (lf 109963242962996) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652258) (lf 1130534359494672422) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 110514207752328) (lf 16577781975)) (node (node (lf 385055) (lf 116561655005256) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 16845176920) (lf 11879702699) (lf 11879702699)) (lf 16174915729) (lf 3227943)) (node (node (lf 14429659283) (lf 2031840) (lf 14429659283) (lf 14429659283)) (node (lf 9076653869361651925158) (lf 855760901994168332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9224362949183415074970) (lf 3318163)) (node (node (lf 8117288054694580748428) (lf 1130491477332590612) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14161600707) (lf 882798991359115306) (lf 14161600707) (lf 14161600707)) (lf 1108016365720846534) (lf 7379472334386467536924))) (node (node (node (lf 9463472261) (lf 16107601972) (lf 9463472261) (lf 9463472261)) (node (lf 101166882259080) (lf 1130512369932877872) (lf 101166882259080) (lf 101166882259080)) (lf 119860459299010) (lf 2007229)) (node (node (lf 10805715085) (lf 119860458373196) (lf 10805715085) (lf 10805715085)) (node (lf 16174686383) (lf 792708307113869320) (lf 16174686383) (lf 16174686383)) (lf 14698586323) (lf 3506485)) (node (node (lf 48932092846089) (lf 1130480481410842632) (lf 48932092846089) (lf 48932092846089)) (node (lf 1116994424628740248) (lf 828743701202665492) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 12913148743045081579550) (lf 3244399)) (node (node (lf 123705863938201) (lf 1130500273828397082) (lf 123705863938201) (lf 123705863938201)) (node (lf 125907840311491) (lf 891813888269008952) (lf 125907840311491) (lf 125907840311491)) (lf 16175177933) (lf 112160655638556))) (node (node (node (lf 9740205138888510980100) (lf 16644489270) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 138001058168888) (lf 26941055131661) (lf 26941055131661)) (lf 13758931085) (lf 3178765)) (node (node (lf 1466515) (lf 15034122324) (lf 1466515) (lf 1466515)) (node (lf 12282388627) (lf 74773770731528) (lf 12282388627) (lf 12282388627)) (lf 121510330671253) (lf 3342661)) (node (node (lf 85232590957989897477251082) (lf 1103490769484300296) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685107381) (lf 792721501253402656) (lf 12685107381) (lf 12685107381)) (lf 7181475939) (lf 15435874315)) (node (node (lf 12013854883) (lf 1130511269347491872) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167501956) (lf 107759119564868) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 16175194289) (lf 16107405340))) (node (node (node (lf 81000834017453136398098442) (lf 1117012566838296634) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8707709976289488486564) (lf 1130534361507938372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13893198023) (lf 3195163)) (node (node (lf 99516339658901) (lf 16644751446) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759972) (lf 6789095450437302304780) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 48933972287513) (lf 3375445)) (node (node (lf 1279039888305635340) (lf 1130493675819008012) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4228325409) (lf 6789194543922755797030) (lf 4228325409) (lf 4228325409)) (lf 1099008066820260004) (lf 7896161310237346398232)) (node (node (lf 15369412773) (lf 1130534359360454692) (lf 15369412773) (lf 15369412773)) (lf 1035945575865442498) (lf 2056403) (lf 8412697176895033917484))))) (node (node (node (node (node (lf 155653) (lf 1117018063456993324) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 1130507971215212582) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 57730333745223) (lf 9224480056518695862450)) (node (node (lf 112711552835717) (lf 1080990366889197626) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 134703462809670) (lf 1433647) (lf 1433647)) (lf 16040845519) (lf 3440925)) (node (node (lf 99516339626117) (lf 131956025933914) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 7305649320498383061004) (lf 1499191) (lf 1499191)) (lf 52232909840411) (lf 3178841)) (node (node (lf 103914654638235) (lf 1130500272888872972) (lf 103914654638235) (lf 103914654638235)) (node (lf 466977) (lf 7305739406784581795878) (lf 466977) (lf 466977)) (lf 61029942616135) (lf 1008923974476415000))) (node (node (node (lf 106663500726404) (lf 116560312827956) (lf 106663500726404) (lf 106663500726404)) (node (lf 11879637129) (lf 1130511270018580522) (lf 11879637129) (lf 11879637129)) (lf 58829979639883) (lf 136905708437688)) (node (node (lf 1695889) (lf 136354475868232) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 138004682096744) (lf 12819226795) (lf 12819226795)) (lf 1080987069697327304) (lf 3244331)) (node (node (lf 117659959230610) (lf 136355549839460) (lf 117659959230610) (lf 117659959230610)) (node (lf 1405154423445291032) (lf 6493974571253223391252) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 14832853149) (lf 3506533)) (node (node (lf 2214846491) (lf 1103489670777962516) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 891809489148756016) (lf 1613893) (lf 1613893)) (lf 9076870067985174806694) (lf 98966515908636))) (node (node (node (lf 11074117765) (lf 112162400469046) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 138000521297968) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 182524098199564) (lf 3187075)) (node (node (lf 1187977) (lf 1117019165116121164) (lf 1187977) (lf 1187977)) (node (lf 1080961229026328720) (lf 828737105206640648) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14430134419) (lf 3440955)) (node (node (lf 12416458905) (lf 1130493675550572552) (lf 12416458905) (lf 12416458905)) (node (lf 1414162721943142426) (lf 8191237155624174780436) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1008928926708973774) (lf 3482023)) (node (node (lf 123156108116112) (lf 1130514567479771162) (lf 123156108116112) (lf 123156108116112)) (node (lf 117111478853765) (lf 999900279326097464) (lf 117111478853765) (lf 117111478853765)) (lf 1080994217999302828) (lf 117658213859356))) (node (node (node (lf 13490135177) (lf 109963645616186) (lf 13490135177) (lf 13490135177)) (node (lf 97318390292645) (lf 138001460691006) (lf 97318390292645) (lf 97318390292645)) (lf 1695823) (lf 3326221)) (node (node (lf 46731190542357) (lf 14227947604) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638579237) (lf 6272559594774731063308) (lf 31339638579237) (lf 31339638579237)) (lf 1098999269653250196) (lf 3293511)) (node (node (lf 120409073868947) (lf 1103503963624030216) (lf 120409073868947) (lf 120409073868947)) (node (lf 12684992669) (lf 7305793446681575456800) (lf 12684992669) (lf 12684992669)) (lf 15504007363) (lf 1116987275788779544)) (node (node (lf 55528894341157) (lf 1130534359092019232) (lf 55528894341157) (lf 55528894341157)) (lf 98531217821732469624815622) (lf 1666396739890462770) (lf 837764095804915756)))) (node (node (node (node (lf 286731) (lf 131952938926124) (lf 286731) (lf 286731)) (node (lf 88859811120685952352403462) (lf 1130514568285077542) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 48933166948361) (lf 2007221)) (node (node (lf 918828891648401540) (lf 16644522042) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449485359) (lf 134703731114058) (lf 7449485359) (lf 7449485359)) (lf 15101190345) (lf 3178785)) (node (node (lf 6641530511650192507012) (lf 16644784218) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819308727) (lf 7010528436916257636364) (lf 12819308727) (lf 12819308727)) (lf 121510733373595) (lf 3440987)) (node (node (lf 103914654638229) (lf 1130514566540247052) (lf 103914654638229) (lf 103914654638229)) (node (lf 5033730115) (lf 828753597881057318) (lf 5033730115) (lf 5033730115)) (lf 131407143526599) (lf 136354475474968))) (node (node (node (lf 2483101701) (lf 136354475704372) (lf 2483101701) (lf 2483101701)) (node (lf 12416491657) (lf 1130525563669954602) (lf 12416491657) (lf 12416491657)) (lf 99740291233317385855918090) (lf 2056411)) (node (node (lf 1140957193) (lf 1035937872572366920) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 666607517547266056) (lf 16040583343) (lf 16040583343)) (lf 1080987069697294480) (lf 3178801)) (node (node (lf 18143619751945) (lf 136355549855846) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639129) (lf 720657310145576980) (lf 12416639129) (lf 12416639129)) (lf 14832804045) (lf 3309929)) (node (node (lf 6375596059) (lf 134700107366420) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 7231979461982978293816) (lf 55531042086981) (lf 55531042086981)) (lf 197919140266056) (lf 837755299711893532))) (node (node (node (lf 13221798021) (lf 119858981978166) (lf 13221798021) (lf 13221798021)) (node (lf 837765199746654370) (lf 1103489673193881656) (lf 837765199746654370) (lf 837765199746654370)) (lf 14832738507) (lf 3318163)) (node (node (lf 1204243) (lf 16644669516) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 855758701897170952) (lf 3959873587) (lf 3959873587)) (lf 48933972254741) (lf 3277119)) (node (node (lf 828750302635262088) (lf 1130496974085505032) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105015911276715) (lf 7010483408616565243930) (lf 105015911276715) (lf 105015911276715)) (lf 122610177982670) (lf 3252619)) (node (node (lf 2885984291) (lf 1130493677161185312) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 882809987549134910) (lf 125907840311429) (lf 125907840311429)) (lf 132507192058063) (lf 15033663516))) (node (node (node (lf 352267) (lf 8043735281518988918842) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 1103490773510832196) (lf 95119232770189) (lf 95119232770189)) (lf 6375989319) (lf 3260687)) (node (node (lf 86321931657363) (lf 1117012568717344854) (lf 86321931657363) (lf 86321931657363)) (node (lf 1387139475112755220) (lf 7231790286609372577804) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 14967038151) (lf 3260747)) (node (node (lf 119859250946194) (lf 1103512759717183496) (lf 119859250946194) (lf 119859250946194)) (node (lf 11732412989545260630046) (lf 6789149506826970382372) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 57731139018789) (lf 1116992773347000344)) (node (node (lf 15369281699) (lf 1103478676735262756) (lf 15369281699) (lf 15369281699)) (lf 127008023060679) (lf 2007251) (lf 109962706092076)))) (node (node (node (node (lf 548899) (lf 1116992775226048564) (lf 548899) (lf 548899)) (node (lf 15503581351) (lf 134701315325990) (lf 15503581351) (lf 15503581351)) (lf 110514274869385) (lf 16712130791)) (node (node (lf 253969) (lf 8412670170690432434248) (lf 253969) (lf 253969)) (node (lf 4228243495) (lf 1130534361910591562) (lf 4228243495) (lf 4228243495)) (lf 16174915785) (lf 3227941)) (node (node (lf 7822230220957683957892) (lf 1835114) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819292327) (lf 828739303156154380) (lf 12819292327) (lf 12819292327)) (lf 9224371956933029675210) (lf 3211615)) (node (node (lf 103914386137229) (lf 137998105378828) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161584323) (lf 7231979454286396899370) (lf 14161584323) (lf 14161584323)) (lf 135805726941351) (lf 10201415704))) (node (node (node (lf 4630618117) (lf 126455917625396) (lf 4630618117) (lf 4630618117)) (node (lf 96768164659336) (lf 1130507971886301232) (lf 96768164659336) (lf 96768164659336)) (lf 981897982156300482) (lf 2056381)) (node (node (lf 3288473609) (lf 1117009269511323724) (lf 3288473609) (lf 3288473609)) (node (lf 1369121227842879504) (lf 7305631303900850290696) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 6107603027) (lf 3375413)) (node (node (lf 48932092846101) (lf 2031722) (lf 48932092846101) (lf 48932092846101)) (node (lf 16711622837) (lf 8191093040436098662420) (lf 16711622837) (lf 16711622837)) (lf 12913148743045081579550) (lf 3457387)) (node (node (lf 2214797329) (lf 1130493676758532122) (lf 2214797329) (lf 2214797329)) (node (lf 117111478853827) (lf 882806687940509752) (lf 117111478853827) (lf 117111478853827)) (lf 1630363545429098538) (lf 8412616103305648078876))) (node (node (node (lf 1122313) (lf 136351656525878) (lf 1122313) (lf 1122313)) (node (lf 102266259726498) (lf 134702523154488) (lf 102266259726498) (lf 102266259726498)) (lf 121509793849485) (lf 3260681)) (node (node (lf 12013707411) (lf 1117012568583127124) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 882780300735184904) (lf 12148170899) (lf 12148170899)) (lf 1531272257522401300) (lf 3195205)) (node (node (lf 50031738740763) (lf 1130504670667014152) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150619963546) (lf 828746999737548826) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 123709958095008) (lf 3383707)) (node (node (lf 12013838499) (lf 1130504672277626912) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 104460584681534) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 131957436039342) (lf 1117019161894895644))) (node (node (node (lf 80999653353768227677749252) (lf 8412697184591615311930) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 1130525565414785092) (lf 103915460010125) (lf 103915460010125)) (lf 1695943) (lf 3227925)) (node (node (lf 117108525670547) (lf 1117018066275565654) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447573) (lf 8191020978444014092300) (lf 103916265447573) (lf 103916265447573)) (lf 48934106603593) (lf 3457357)) (node (node (lf 15944730714125) (lf 1130488178260787212) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819284142) (lf 7305793448880598712356) (lf 12819284142) (lf 12819284142)) (lf 1603338648727093284) (lf 109961363914776)) (node (node (lf 11611185285) (lf 1130514568150859812) (lf 11611185285) (lf 11611185285)) (lf 1035941177416278210) (lf 2023635) (lf 1117009267363840044)))) (node (node (node (node (lf 1597573) (lf 1117004869854134324) (lf 1597573) (lf 1597573)) (node (lf 11879637157) (lf 1103478677137915946) (lf 11879637157) (lf 11879637157)) (lf 1663051) (lf 16577781943)) (node (node (lf 647199) (lf 1008923977697640520) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 138004682096728) (lf 11879702695) (lf 11879702695)) (lf 16175079625) (lf 3260711)) (node (node (lf 14429905049) (lf 1080990369707769956) (lf 14429905049) (lf 14429905049)) (node (lf 1515577) (lf 7305793435686459179020) (lf 1515577) (lf 1515577)) (lf 9224371956382669815962) (lf 3514795)) (node (node (lf 8117414157133615939732) (lf 1103472078591655956) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15235342531) (lf 7305739412282139934768) (lf 15235342531) (lf 15235342531)) (lf 1108016365720846502) (lf 94568469331996))) (node (node (node (lf 10000343173) (lf 16644472884) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 1130514568956166192) (lf 1400875) (lf 1400875)) (lf 119860593516738) (lf 1941725)) (node (node (lf 11879456909) (lf 136354475901004) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 7305739390291907379208) (lf 11879686289) (lf 11879686289)) (lf 14295916739) (lf 3522869)) (node (node (lf 10805780629) (lf 1103463281693196296) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 828743702276407316) (lf 1531963) (lf 1531963)) (lf 123710025195735) (lf 3260783)) (node (node (lf 123705863938193) (lf 1130504671874973722) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377182403) (lf 8781541992974418231352) (lf 125908377182403) (lf 125908377182403)) (lf 16175177901) (lf 1080980469271134236))) (node (node (node (lf 9740205143286557491204) (lf 8043681238323460374586) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 24741897609229) (lf 1130534360702631992) (lf 24741897609229) (lf 24741897609229)) (lf 14832738445) (lf 3195149)) (node (node (lf 1728659) (lf 1117018066141347924) (lf 1728659) (lf 1728659)) (node (lf 12550824099) (lf 5682263784414951669772) (lf 12550824099) (lf 12550824099)) (lf 1098999269653364932) (lf 3162439)) (node (node (lf 85232590957989897410068490) (lf 1130512367248523272) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107373) (lf 7305739403486046912544) (lf 12685107373) (lf 12685107373)) (lf 7181492323) (lf 16106995719)) (node (node (lf 15235080355) (lf 1130512368859136032) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 108858631192646) (lf 1630279) (lf 1630279)) (lf 16175177905) (lf 16644276252))) (node (node (node (lf 81000834017453136196747268) (lf 119859250413626) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8707655931444491223180) (lf 1130514570432561222) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14966972619) (lf 3244315)) (node (node (lf 117108525703317) (lf 1035951074228093018) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424759956) (lf 7010456379322219577356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1549287205854937160) (lf 3424597)) (node (node (lf 1279038238836817932) (lf 1130494775330652172) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4228259873) (lf 792724799788285990) (lf 4228259873) (lf 4228259873)) (lf 1099004218327990436) (lf 1008922874964770840)) (node (node (lf 15369281669) (lf 1130496976098770982) (lf 15369281669) (lf 15369281669)) (lf 1646665) (lf 2056371) (lf 1117012565898772524))))) (node (node (node (node (node (lf 286725) (lf 125355869110316) (lf 286725) (lf 286725)) (node (lf 10846928735012479320070) (lf 1130511269750145062) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 48933166964745) (lf 2040053)) (node (node (lf 112711552966797) (lf 126456320278586) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 138001997692998) (lf 3288719403) (lf 3288719403)) (lf 13893214409) (lf 3473693)) (node (node (lf 117108525670533) (lf 136354072445018) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638441930791) (lf 738667310608580620) (lf 34638441930791) (lf 34638441930791)) (lf 1558297154224275482) (lf 3227993)) (node (node (lf 86322065875085) (lf 1130507969470382092) (lf 86322065875085) (lf 86322065875085)) (node (lf 401441) (lf 7453313359374526644262) (lf 401441) (lf 401441)) (lf 61029942616103) (lf 117657945423896))) (node (node (node (lf 1089541) (lf 1117010367412355124) (lf 1089541) (lf 1089541)) (node (lf 12416508041) (lf 1130512369530224682) (lf 12416508041) (lf 12416508041)) (lf 58829979607107) (lf 136905708437688)) (node (node (lf 1695919) (lf 15034024008) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 5460866824533992112136) (lf 16040452267) (lf 16040452267)) (lf 1008919579920498832) (lf 3260715)) (node (node (lf 14362787992) (lf 16107995236) (lf 14362787992) (lf 14362787992)) (node (lf 12416639157) (lf 6789122476433113088020) (lf 12416639157) (lf 12416639157)) (lf 15101305045) (lf 3539301)) (node (node (lf 4228128799) (lf 1103490770289606676) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 909823887658270768) (lf 46734412161093) (lf 46734412161093)) (lf 57731273498697) (lf 1116992773615435804))) (node (node (node (lf 13221601413) (lf 1117009268034928694) (lf 13221601413) (lf 13221601413)) (node (lf 102816082665643) (lf 1130534360165761072) (lf 102816082665643) (lf 102816082665643)) (lf 1495237412451287052) (lf 3195139)) (node (node (lf 11879587985) (lf 136353132920908) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 8781478916191355863048) (lf 1466419) (lf 1466419)) (lf 14698569923) (lf 3473723)) (node (node (lf 12416393353) (lf 1103473177297993736) (lf 12416393353) (lf 12416393353)) (node (lf 105016045559979) (lf 909808494495481876) (lf 105016045559979) (lf 105016045559979)) (lf 123160269373654) (lf 3359091)) (node (node (lf 123156108083344) (lf 1130525562596212762) (lf 123156108083344) (lf 123156108083344)) (node (lf 125907571875973) (lf 1071957873766760504) (lf 125907571875973) (lf 125907571875973)) (lf 1957999) (lf 981870487788011548))) (node (node (node (lf 900803498022609028) (lf 8486421110491804434490) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 103915728511147) (lf 1130525565012131902) (lf 103915728511147) (lf 103915728511147)) (lf 5302214727) (lf 3162383)) (node (node (lf 46732801155093) (lf 16107864148) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387139475112869924) (lf 6493920523659648335884) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 1761367) (lf 3342663)) (node (node (lf 102265051635858) (lf 1130525561388253192) (lf 102265051635858) (lf 102265051635858)) (node (lf 851282596235411612) (lf 882793493800976416) (lf 851282596235411612) (lf 851282596235411612)) (lf 15504007331) (lf 7822230218754297856024)) (node (node (lf 10773348923200854310916) (lf 1130494776941264932) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 98531217821735768226848774) (lf 2023669) (lf 102266124582956)))) (node (node (node (node (lf 548875) (lf 136350985437228) (lf 548875) (lf 548875)) (node (lf 12282290339) (lf 134701315194918) (lf 12282290339) (lf 12282290339)) (lf 57729259970569) (lf 7986798679)) (node (node (lf 918828892453732493) (lf 1117004871196311624) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3154468903) (lf 138002265997386) (lf 3154468903) (lf 3154468903)) (lf 16174932169) (lf 3211553)) (node (node (lf 7822122132367603810436) (lf 136354744500324) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639143) (lf 7305676342096147333132) (lf 12416639143) (lf 12416639143)) (lf 122610245066955) (lf 3473755)) (node (node (lf 121506840682645) (lf 134699570364428) (lf 121506840682645) (lf 121506840682645)) (node (lf 5033746499) (lf 8781478932684030279718) (lf 5033746499) (lf 5033746499)) (lf 131407143526567) (lf 15033630744))) (node (node (node (lf 4630585349) (lf 15033860148) (lf 4630585349) (lf 4630585349)) (node (lf 12416589961) (lf 138000118644778) (lf 12416589961) (lf 12416589961)) (lf 99740291233317385788735498) (lf 2056379)) (node (node (lf 2214731789) (lf 136355549610056) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 8191020976244990836744) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1080987069563076752) (lf 3211569)) (node (node (lf 48930482233365) (lf 16108011622) (lf 48930482233365) (lf 48930482233365)) (node (lf 16711622839) (lf 8191075026037589147668) (lf 16711622839) (lf 16711622839)) (lf 14832803997) (lf 3342697)) (node (node (lf 6375858207) (lf 137998642249748) (lf 6375858207) (lf 6375858207)) (node (lf 97926090784102505085681668) (lf 7453340390867895566392) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 197919140249672) (lf 1080966175619760156))) (node (node (node (lf 73735) (lf 136354475720758) (lf 73735) (lf 73735)) (node (lf 95669055742114) (lf 1103490772705525816) (lf 95669055742114) (lf 95669055742114)) (lf 15906480331) (lf 3178761)) (node (node (lf 1812111379) (lf 1008923978502946900) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 855758702970912776) (lf 12282405043) (lf 12282405043)) (lf 1531272257522516036) (lf 3350935)) (node (node (lf 1269787) (lf 1103478674856214536) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 6789149501329412243482) (lf 105015911211163) (lf 105015911211163)) (lf 15101321437) (lf 3449251)) (node (node (lf 2886000675) (lf 1130494776672829472) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 891817185730150462) (lf 125908377182341) (lf 125908377182341)) (lf 132507192058031) (lf 1117018062383251484))) (node (node (node (lf 614411) (lf 8412670162993851039802) (lf 614411) (lf 614411)) (node (lf 130303739125901) (lf 1130512371275055172) (lf 130303739125901) (lf 130303739125901)) (lf 7449731143) (lf 3293455)) (node (node (lf 99516071190675) (lf 119861129461846) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996995749) (lf 7305577262904345001996) (lf 103915996995749) (lf 103915996995749)) (lf 16577716439) (lf 3293515)) (node (node (lf 1286173) (lf 1130534357481406472) (lf 1286173) (lf 1286173)) (node (lf 105015911309487) (lf 828752497295687716) (lf 105015911309487) (lf 105015911309487)) (lf 1603338648727339076) (lf 102264782405656)) (node (node (lf 125905692565667) (lf 1130500274499485732) (lf 125905692565667) (lf 125905692565667)) (lf 127008023044291) (lf 2007219) (lf 1117004869317263404)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116994974249336884) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 137999850209318) (lf 15503646887) (lf 15503646887)) (lf 13490512009) (lf 16712130775)) (node (node (lf 385041) (lf 954873079279550536) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 138003608223832) (lf 7449468967) (lf 7449468967)) (lf 13758963857) (lf 3162407)) (node (node (lf 7822230220957885309060) (lf 16644964576) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16577454263) (lf 828739304229896204) (lf 16577454263) (lf 16577454263)) (lf 9224371956933029675162) (lf 3277151)) (node (node (lf 121506572181645) (lf 1130534357749841932) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235326147) (lf 855777393594843178) (lf 15235326147) (lf 15235326147)) (lf 131407143297191) (lf 16644243480))) (node (node (node (lf 4630683653) (lf 136351522308148) (lf 4630683653) (lf 4630683653)) (node (lf 101166211170440) (lf 1103489672657010736) (lf 101166211170440) (lf 101166211170440)) (lf 113263389532354) (lf 2007277)) (node (node (lf 3288604689) (lf 116561923440716) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 720650714149552136) (lf 11879702701) (lf 11879702701)) (lf 6107619411) (lf 3424565)) (node (node (lf 31338296188937) (lf 2031856) (lf 31338296188937) (lf 31338296188937)) (node (lf 136901614280857) (lf 6789149498030877360148) (lf 136901614280857) (lf 136901614280857)) (lf 1576312102422429726) (lf 3506539)) (node (node (lf 10625473221738958618640) (lf 1130494776270176282) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125907571876035) (lf 7453376419664914595896) (lf 125907571876035) (lf 125907571876035)) (lf 1630361895557480490) (lf 1117002669220233244))) (node (node (node (lf 9739988966106397196292) (lf 12214681654) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 1130525564609478712) (lf 1417261) (lf 1417261)) (lf 14832738501) (lf 3293449)) (node (node (lf 14161191059) (lf 119860995244116) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 891787498916200456) (lf 12550856883) (lf 12550856883)) (lf 121510330785941) (lf 3227973)) (node (node (lf 85231410240267290920763402) (lf 1130507969201946632) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224218816401005428890) (lf 828747000811290650) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1859683) (lf 837764092583575559)) (node (node (lf 15235063971) (lf 1130507970812559392) (lf 15235063971) (lf 15235063971)) (node (lf 8412670170696942895236) (lf 891820484265033796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 131407076245678) (lf 136349911695388))) (node (node (node (lf 81000833945388945089052676) (lf 8486484160886587736122) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 134703328591940) (lf 130303739076749) (lf 130303739076749)) (lf 1827023) (lf 3277077)) (node (node (lf 117110136283283) (lf 1117019165787209814) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973625493) (lf 666609717644263436) (lf 101716973625493) (lf 101716973625493)) (lf 48934106603545) (lf 3490125)) (node (node (lf 18143888187405) (lf 1130491476795719692) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015844192430) (lf 8191237164420267802660) (lf 105015844192430) (lf 105015844192430)) (lf 125909316706469) (lf 7822338305145354944536)) (node (node (lf 15369347237) (lf 134701180977188) (lf 15369347237) (lf 15369347237)) (lf 1035945575462789314) (lf 2023603) (lf 116559775957036)))) (node (node (node (node (lf 1335443) (lf 112162266251316) (lf 1335443) (lf 1335443)) (node (lf 12416508069) (lf 1130500274902138922) (lf 12416508069) (lf 12416508069)) (lf 50033081294923) (lf 16577650871)) (node (node (lf 647215) (lf 117661166649416) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 138003608305758) (lf 12819243183) (lf 12819243183)) (lf 15101141137) (lf 3309863)) (node (node (lf 14429905043) (lf 1117019166726733924) (lf 14429905043) (lf 14429905043)) (node (lf 3825655861) (lf 5903651739295679725588) (lf 3825655861) (lf 3825655861)) (lf 15101305051) (lf 3375461)) (node (node (lf 8117414157133615939724) (lf 1103478675661520916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161633475) (lf 828759094365454384) (lf 14161633475) (lf 14161633475)) (lf 1071983720075411622) (lf 7379508363183486566428))) (node (node (node (lf 11074084997) (lf 1116994974383554614) (lf 11074084997) (lf 11074084997)) (node (lf 58827831877675) (lf 134701986283568) (lf 58827831877675) (lf 58827831877675)) (lf 1679437) (lf 1941693)) (node (node (lf 1187981) (lf 15034056780) (lf 1187981) (lf 1187981)) (node (lf 16174686381) (lf 7453313342881852227592) (lf 16174686381) (lf 16174686381)) (lf 14295916691) (lf 3424567)) (node (node (lf 10268876937) (lf 1130488177992351752) (lf 10268876937) (lf 10268876937)) (node (lf 34638576050203) (lf 7231979442191768993812) (lf 34638576050203) (lf 34638576050203)) (lf 123710025195727) (lf 3285391)) (node (node (lf 88521156264080) (lf 1130507970409906202) (lf 88521156264080) (lf 88521156264080)) (node (lf 117111747322053) (lf 909828285704781880) (lf 117111747322053) (lf 117111747322053)) (lf 15906676941) (lf 1117009266290098204))) (node (node (node (lf 9740205143287027277830) (lf 8486403096093294919738) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055082509) (lf 1130511271360757822) (lf 26941055082509) (lf 26941055082509)) (lf 15906480269) (lf 3244301)) (node (node (lf 14161240211) (lf 125358553464916) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 5903624713299868942348) (lf 12550824083) (lf 12550824083)) (lf 1098999269653364884) (lf 3211591)) (node (node (lf 102814874558611) (lf 1103492968507588616) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107357) (lf 828750298272432160) (lf 12685107357) (lf 12685107357)) (lf 15504023779) (lf 7822122132363240767512)) (node (node (lf 12013887651) (lf 1130514567882424352) (lf 12013887651) (lf 12013887651)) (lf 56630687899719) (lf 132507124990128) (lf 1116991675177533484))) (node (node (node (lf 112710479126669) (lf 15033909306) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486540) (lf 134703462678598) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 16040714443) (lf 3277083)) (node (node (lf 99516071190661) (lf 15034171482) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 6493974566855176880140) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 12691760790363645214744) (lf 3473749)) (node (node (lf 1279039888305586188) (lf 1103475376589717516) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 516145) (lf 8781442903887011250214) (lf 516145) (lf 516145)) (lf 9003074083391570215076) (lf 8412670144302153367576)) (node (node (lf 125906229502117) (lf 1130500274633703462) (lf 125906229502117) (lf 125906229502117)) (lf 48933166964805) (lf 1859795) (lf 119858310889516))))) (node (node (node (node (node (lf 548869) (lf 1117019162968637484) (lf 548869) (lf 548869)) (node (lf 10847144907794593103878) (lf 1103490771497566246) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 57729259986953) (lf 2007269)) (node (node (lf 774704907479523460) (lf 12483117114) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288719399) (lf 1103512763877933126) (lf 3288719399) (lf 3288719399)) (lf 15101190349) (lf 3490077)) (node (node (lf 117110136348821) (lf 14630600794) (lf 117110136348821) (lf 117110136348821)) (node (lf 11437512784544570728498) (lf 8191093036038052151308) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 1558295504352788506) (lf 3277145)) (node (node (lf 103914386186389) (lf 1103490769752735756) (lf 103914386186389) (lf 103914386186389)) (node (lf 1597507) (lf 828753596807315494) (lf 1597507) (lf 1597507)) (lf 57731273252903) (lf 1117012564556595224))) (node (node (node (lf 872488965) (lf 1117012566435643444) (lf 872488965) (lf 872488965)) (node (lf 12416589989) (lf 1130514568553513002) (lf 12416589989) (lf 12416589989)) (lf 99739700883462732043010058) (lf 136905708437688)) (node (node (lf 13825851536) (lf 1117018065336041544) (lf 13825851536) (lf 13825851536)) (node (lf 12819226791) (lf 5682263782215928414216) (lf 12819226791) (lf 12819226791)) (lf 1080977173958426768) (lf 3309867)) (node (node (lf 14362787986) (lf 16644866148) (lf 14362787986) (lf 14362787986)) (node (lf 101717107974297) (lf 7010483405318030360596) (lf 101717107974297) (lf 101717107974297)) (lf 15101305037) (lf 3178857)) (node (node (lf 6375612447) (lf 1130514567077117972) (lf 6375612447) (lf 6375612447)) (node (lf 55530505183301) (lf 999895880608448560) (lf 55530505183301) (lf 55530505183301)) (lf 1621353597059760200) (lf 7527109337371195686940))) (node (node (node (lf 11074183301) (lf 1117010367546572854) (lf 11074183301) (lf 11074183301)) (node (lf 102815948431523) (lf 1103486374658949176) (lf 102815948431523) (lf 102815948431523)) (lf 182524098150412) (lf 3219847)) (node (node (lf 1319057) (lf 13691076684) (lf 1319057) (lf 1319057)) (node (lf 3691421747) (lf 7231979435594699227144) (lf 3691421747) (lf 3691421747)) (lf 14698569875) (lf 3506491)) (node (node (lf 88520954912905) (lf 1130494775062216712) (lf 88520954912905) (lf 88520954912905)) (node (lf 105016045559963) (lf 6493974574551758274586) (lf 105016045559963) (lf 105016045559963)) (lf 123160269373646) (lf 3424627)) (node (node (lf 1335331) (lf 137999044902938) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 7305793463174249873470) (lf 125908377247941) (lf 125908377247941)) (lf 13503516619794991923246) (lf 1117012564825030684))) (node (node (node (lf 106507) (lf 918836585679126586) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 138001460822078) (lf 97318390292621) (lf 97318390292621)) (lf 6375989323) (lf 3211535)) (node (node (lf 46732801187861) (lf 16644735060) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387139475112869908) (lf 6789068428839538032652) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 52232775721031) (lf 3162443)) (node (node (lf 119857237680274) (lf 134699302060040) (lf 119857237680274) (lf 119857237680274)) (node (lf 1564735) (lf 882793494874718240) (lf 1564735) (lf 1564735)) (lf 1035953273856082082) (lf 1116991673835356184)) (node (node (lf 11611185315) (lf 1103475378200330276) (lf 11611185315) (lf 11611185315)) (lf 98531217821735768159698950) (lf 2056437) (lf 8412616112101741101100)))) (node (node (node (node (lf 286739) (lf 11543593004) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 137999850078246) (lf 15503515811) (lf 15503515811)) (lf 57730333745161) (lf 7986798647)) (node (node (lf 918828892453707908) (lf 112163608428616) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228243499) (lf 1130525565817438282) (lf 4228243499) (lf 4228243499)) (lf 16175079631) (lf 3244321)) (node (node (lf 7822230220957885309074) (lf 15302656100) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16577405111) (lf 792710506137124876) (lf 16577405111) (lf 16577405111)) (lf 122610245066907) (lf 3490139)) (node (node (lf 103914654638221) (lf 1130525561656688652) (lf 103914654638221) (lf 103914654638221)) (node (lf 13356277955) (lf 7453313361573549899818) (lf 13356277955) (lf 13356277955)) (lf 127008828350631) (lf 1117018062114816024))) (node (node (node (lf 1409392645) (lf 125356405981236) (lf 1409392645) (lf 1409392645)) (node (lf 828759099600830600) (lf 1130534359763107882) (lf 828759099600830600) (lf 828759099600830600)) (lf 120410416455883) (lf 2056429)) (node (node (lf 3288473613) (lf 16107765832) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 6789095448238279049224) (lf 1450033) (lf 1450033)) (lf 1728595) (lf 3244337)) (node (node (lf 31337759285257) (lf 16644882534) (lf 31337759285257) (lf 31337759285257)) (node (lf 136901614297241) (lf 7305649324896429572116) (lf 136901614297241) (lf 136901614297241)) (lf 14832738461) (lf 3359083)) (node (node (lf 1318945) (lf 1130534358286712852) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 855785090176237624) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 61030076604459) (lf 1116994972638724124))) (node (node (node (lf 319495) (lf 15033876534) (lf 319495) (lf 319495)) (node (lf 102266259734699) (lf 1130512370469748792) (lf 102266259734699) (lf 102266259734699)) (lf 13758980237) (lf 3211529)) (node (node (lf 1220755) (lf 1117010369559838804) (lf 1220755) (lf 1220755)) (node (lf 12550840499) (lf 7305793433487435923464) (lf 12550840499) (lf 12550840499)) (lf 1531272257522515988) (lf 3547567)) (node (node (lf 50029725442067) (lf 1130500272620437512) (lf 50029725442067) (lf 50029725442067)) (node (lf 9224227824150620029098) (lf 7305739400187512029210) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15101321377) (lf 3187075)) (node (node (lf 11208532131) (lf 1130496975696117792) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167502018) (lf 891817186803892286) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 131957436235982) (lf 125354795368476))) (node (node (node (lf 1155085) (lf 954865382698156090) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 1130514570298343492) (lf 97318390243469) (lf 97318390243469)) (lf 7449862223) (lf 3178773)) (node (node (lf 117108257235091) (lf 136354475982934) (lf 117108257235091) (lf 117108257235091)) (node (lf 103915996995733) (lf 7453151215494289850380) (lf 103915996995733) (lf 103915996995733)) (lf 16577650887) (lf 3375437)) (node (node (lf 18143888236565) (lf 1103463281961631756) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819316918) (lf 828752498369429540) (lf 12819316918) (lf 12819316918)) (lf 1603338648727339044) (lf 7822320290746845429784)) (node (node (lf 125906229436579) (lf 1130507971080994852) (lf 125906229436579) (lf 125906229436579)) (lf 127008023109831) (lf 2056439) (lf 112161729380396)))) (node (node (node (node (lf 1204357) (lf 1117002670830846004) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 1103512761730449446) (lf 127005875298467) (lf 127005875298467)) (lf 13490495625) (lf 16712130743)) (node (node (lf 647185) (lf 1117009269242888264) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 16442523736) (lf 7449600047) (lf 7449600047)) (lf 16175079629) (lf 3211559)) (node (node (lf 12282175635) (lf 1966304) (lf 12282175635) (lf 12282175635)) (node (lf 16577388711) (lf 7231979437793722482700) (lf 16577388711) (lf 16577388711)) (lf 9224371956933029609626) (lf 3293535)) (node (node (lf 6936696433977169445004) (lf 1130488178797658132) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13624729795) (lf 7453367404769078444074) (lf 13624729795) (lf 13624729795)) (lf 135805189808295) (lf 6862963500321660567580))) (node (node (node (lf 4630814725) (lf 12080463924) (lf 4630814725) (lf 4630814725)) (node (lf 101166882275464) (lf 1130511270421233712) (lf 101166882275464) (lf 101166882275464)) (lf 119860593524939) (lf 2007261)) (node (node (lf 9731940489) (lf 117661435084876) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849709) (lf 6789149491433807593480) (lf 132503030849709) (lf 132503030849709)) (lf 14430150867) (lf 3473717)) (node (node (lf 48930482233353) (lf 1103458883646619656) (lf 48930482233353) (lf 48930482233353)) (node (lf 16711622809) (lf 6789194534027151147028) (lf 16711622809) (lf 16711622809)) (lf 1576312102153994270) (lf 3539307)) (node (node (lf 88521223381137) (lf 1130496975293464602) (lf 88521223381137) (lf 88521223381137)) (node (lf 117111747289283) (lf 891813887195267128) (lf 117111747289283) (lf 117111747289283)) (lf 16175177957) (lf 1117004868243521564))) (node (node (node (lf 79791760533807327459983364) (lf 16107618358) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 134702523285560) (lf 26941055131685) (lf 26941055131685)) (lf 15906480325) (lf 3326217)) (node (node (lf 1269907) (lf 136354475966548) (lf 1269907) (lf 1269907)) (node (lf 12282388643) (lf 891787499989942280) (lf 12282388643) (lf 12282388643)) (lf 117112149942421) (lf 3260741)) (node (node (lf 85232590831888008332066826) (lf 1103489669972656136) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224227823600260169882) (lf 6789149504627947126816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 6913040483) (lf 954873077803057159)) (node (node (lf 11476983971) (lf 1103489671583268896) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 891820485338775620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16175194349) (lf 10469851164))) (node (node (node (lf 81000834017446539126980612) (lf 981886980462428218) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 138001863475268) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1958095) (lf 3162395)) (node (node (lf 86321931657349) (lf 16107880534) (lf 86321931657349) (lf 86321931657349)) (node (lf 103915996881045) (lf 8781316788803793485836) (lf 103915996881045) (lf 103915996881045)) (lf 48934106505241) (lf 3539277)) (node (node (lf 1279039888305635348) (lf 1103472078054785036) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4228325425) (lf 6789167522324991524902) (lf 4228325425) (lf 4228325425)) (lf 1099008066820260036) (lf 1117004867975086104)) (node (node (lf 12148056197) (lf 137999715991588) (lf 12148056197) (lf 12148056197)) (lf 1035945575865450695) (lf 2056419) (lf 117659287601196)))) (node (node (node (node (lf 1597587) (lf 1080980470881746996) (lf 1597587) (lf 1597587)) (node (lf 11208532105) (lf 1130504672948715562) (lf 11208532105) (lf 11208532105)) (lf 50032947060803) (lf 1117028512710705334)) (node (node (lf 81605370723245044590002182) (lf 8486484168583169130568) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 1130534363252768862) (lf 16040468655) (lf 16040468655)) (lf 16174882961) (lf 3326247)) (node (node (lf 12215058578) (lf 136354743533668) (lf 12215058578) (lf 12215058578)) (node (lf 3825655833) (lf 6789095454835348815892) (lf 3825655833) (lf 3825655833)) (lf 14832853205) (lf 3424613)) (node (node (lf 8117414155484147122316) (lf 1130500273425743892) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235375299) (lf 855780692129726512) (lf 15235375299) (lf 15235375299)) (lf 1108012517094375590) (lf 1080962877084827676))) (node (node (node (lf 13221568645) (lf 1117002670965063734) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 138000521166896) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 42336231399437) (lf 1810621)) (node (node (lf 10805715081) (lf 1117018065604477004) (lf 10805715081) (lf 10805715081)) (node (lf 132503030833297) (lf 828737104132898824) (lf 132503030833297) (lf 132503030833297)) (lf 14698602707) (lf 3277113)) (node (node (lf 12416393365) (lf 1130491476527284232) (lf 12416393365) (lf 12416393365)) (node (lf 1414164371814629418) (lf 855765300040679444) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 123710025162959) (lf 3309935)) (node (node (lf 1008894837687255184) (lf 1130511268944838682) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 125907840344261) (lf 909828286778523704) (lf 125907840344261) (lf 125907840344261)) (lf 15906676909) (lf 116558702215196))) (node (node (node (lf 10268778629) (lf 1080973874214535226) (lf 10268778629) (lf 10268778629)) (node (lf 1351106279510458404) (lf 1130512370872401982) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 121509793800333) (lf 3260685)) (node (node (lf 1220629) (lf 1117019165652992084) (lf 1220629) (lf 1220629)) (node (lf 6863008549520194945170) (lf 6051198665889813790732) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1098995421161226388) (lf 3227975)) (node (node (lf 120407060603027) (lf 1130514566271811592) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685058221) (lf 828750299346173984) (lf 12685058221) (lf 12685058221)) (lf 15369789635) (lf 1116978479695626264)) (node (node (lf 15235113123) (lf 1130525562998865952) (lf 15235113123) (lf 15235113123)) (lf 98530627489893313900199942) (lf 811059) (lf 98967589650476))) (node (node (node (lf 95118293049477) (lf 1117018064396517434) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 138001997561926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14966972615) (lf 3293467)) (node (node (lf 117108257235077) (lf 1035947768177016922) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857884217955877012) (lf 6789122472035066576908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1549287205854838808) (lf 3490133)) (node (node (lf 88521223397525) (lf 1130496974353940492) (lf 88521223397525) (lf 88521223397525)) (node (lf 516129) (lf 7010591501604692099110) (lf 516129) (lf 516129)) (lf 1099008066820014244) (lf 1117009266021662744)) (node (node (lf 125905692565637) (lf 1103483074916057126) (lf 125905692565637) (lf 125905692565637)) (lf 57729259987013) (lf 1859763) (lf 136354475638828))))))
set_option maxRecDepth 524288 in
private def p27794 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32de6498cb699a3027c1f08669199f1d2c36f4ccd84d6093a65cc30b046132de2f785f70b4618bc2f385dd0c4224aa65ac69d0e321b8a637c207038e094a607c1cd040d024664986eb13fa303c65a8091015231dc50e8c6f0072073463989b9052a32dc34b869d0c8e192c65c86e31482332e23a8cbb009e18ac6628a3b1993152c66184e51472331e2c4838d07cd32de14a804f196d31be6378236997332ec35086e91972331451d85af0a0609042158255087a022a662c62b18f533060c481bc996b324c4fe86eb198231dc50e81cd052a013c65a8cb6998718ac65e4cb598e626e465d8295009e18ac34c86490cd232d404f4cc18c5a01a403589b9143a31741518cbf803a094a607c62d181e0dba65ec4eb0a9532de1038c7f8b0a290a63ec5f70bde166a607cc930dd627f46078c7d143a073414a804f0606081434c86490cd2260c0338cbb196e027c0568c7f13a132ee315846908da28ec6168a3898ff260c033862b17fa2904237809f0156253c0a0862b17fa31cc31986310bf217bc60d819f019e00ec6118c7f024132e6237847108e628ec51c85af071a140c2164cb78c5631cc4dc8cb58356068c5208cb397fa2742658cc2d150132be4e08c2d138532b632d86ad8ea21ab2655c471014d293e4ed8381149d32a63a586688d63192c3584ca3800e0f82650c06900d626da649c2a7190d323e0c48c6498cf027c633864c8cfb1cf433e4c8388220f4a4d7c6db0d151bae64789af0dd618cc31782af04f231de1518c8698330a1c027862d013e19a4324836f0d320c0c1024a5b86060dba4d7c62d191626bc65489e2935f328c375826f148a296c4b680b304d628bc50c81cd135e0a14649862d18320dbc50c804f0606081463b8c6b99061a5260cc16d0379296e4d7816d1926306465589e2935f328c644830318d625b402686eb04de29141358a2f050a26bc321869518da0c4c50c49af935e328c375826f148a31ac4b680b31952278c3268c76935f32241818ca30dd609bc5228c6b12da013465489e304d628bc1428c930c5a0dc41538a1918da1a5432189af0616296a4d7c0b3009a19340de8189135e00a4097805498ef0134094813b00aa00a44d74c6b8c5a0dbc65186eb04de291465489e30456087c50c826b145e0734027828500d60954317862b0bde179c1818c73040a272434b86470c46177433c86a1048231dc60d8189010a26bc21b88c9019a2a4c210815718d6328263bc62d18ed32a6316836f19461bac1378a45061632a2655cca30dd609bc522822b19530e0452d4ca78e9e1a52652c7510cf1328e3758c99181f18cc317862d04fa0a041518c0e99230a04607c1d104a51bae63e8a2f181e324464c8a4504b2265405c8c7d145e324464c8a45181e09644ca825713f2010c0438181139205b46078c7d145e324464c8a4504b2265412b89f90086021c045862b0dd6113c549850319432ff454f46db8e9e1b6a375ca4504b22654375844f1525327e04f8c9d8cf2326e3a886668dd7291412c8995031226bc066806b087a18ac5fe8459153e29e463181ab0dd532663168c97853a0dc2375c38b02ae109c33e873d0dd5325634581b4992718b462f4c9198de278c52d8381191f321c14e8a44991b04f40324c8b854e0dc20b4c62d0c5605a2644c62d06dd321e3168370990b033c08f4c838e9e1932640c7510ce131fe20a84f0981f18b42f785e706de0c2c6074c7d8c5a31c263dc44f086d31e6325869c98ef02941b84c758d3a027c325866c98e718b43158c6898e30a8c1274c6f8c5a0c2c1b74c6d839a0812635c62d0c5606ac4e48c6981ae05aa633c74f0cc93196020808698c718ac235846718c32a246168a9298bf02841b84c5d8c5a18ac0b54c5b8c5a0aac1b84c598c120ef429584da989f313c36041db8c1218920ecc1d903b6180a62bc15102ed315630582cd05f5314e0e98022866b0d7407c8605059e0cd417d4c518c1212dc29680fb09b9313e3a986b2989b1824167810105f51d1e3a385e298971a0c37dc74d0df5312630286228d8f1c3c38d86c6988f1be4384c7530e1131163028620988718b41a8835305b60932620c6830d6b1d3435a4c3f803a007c2b34c3d8a5e01f40dd819c84970a8c1254c3b85420932256c5f10bd21882251c4a3014612b261cc4f3186f12c42664c35802e007c1e84c3386a20d540e88c3185460932134c1d104d2092a617c2f101a6042a605c397181530b623c8397087530ae067810a98530acc34a874f0d550d563168354984f028c2a34c2587e618641f84c23817e051c0324c2186b20b3c17c41d383a607543014c1f88f20fc260ec47b0875306e05f8c19828206f260bc483014d305623a85428c4f184c31341bf817e05040df4c138a022ff460247118e9e1c42608c0cf021918a63028628981f188c4084c0d8c5a221a605c479086530262a88640980f15343204c0592be140c4b24c038c1607e42bf4bf587222fd2600c47308222ffe1c783f297fb153c5fdc4750a8d2fe6239841507e52fde061841700c92fd62248bf388e210ca5f8c473082a0fc20f7c20103de008a5f7c5c10bf217ac29783630c812fb6297864097d7075c1254be98a4e19025f3c4210a0d1276245849d014d2f962f985eb065e18925f1c0dd02cd2f8625d84bd00452f7e1658369067d2f760eb82a10431) (q (ReplayFast.packedGroup 6 0x36164ed869502e2308a6c1c66b0e7a1c5429a8a2a9b030cf4316888698c32a7c2818c609af7350c6bd4c618c5631826bfc62b14be2994616850314c135f66798503145535ee510829114d135e604f86650e9e193402c49f7887a10da09ac407009a086c11089f714b204d44f04d778dda341c4e44d758b5e10b26a1c28f1a8535ce332874f0c9a01346b8c02d08020162443c5af110d1096147833d0022004c0ad8425048535be2038cd3809a334a6a8cc2d151d04d609a8d508d2b1a545448465152535b6332809e9ad7328c5304d699a920a245104d678c860dec510825713dd32be315846708d632ba6b2c62b08ce11ac5308d63985a297a6b0c2bd049d357e6af8295052e280a6afca19052629a2658ccb1151d35763158a270a0624026adc069140a25ec016817100e934fe2c48d3e98eb31d41034d598b5e241a6abc7190d3a081a69ec62b08d211b469e4d558b8a0242689c74b1a25212e315862d10960da443d4d53809a354202ec04d00b9354601580549a9f16042ea4d4d945e34b44fc4d4b9946289a6a4c28f050a28ca6a3c5950ba93516026802d081a015a6a1c297145d350631785dd0b2a28e44ed837b14bd34fe20083e098c711bc631475b8eb60822425c62b109534f64ee8c2d13b534ee39e86ca8d4f19b411f87190d4d34e669c89c89a5b07446964d39867a28ba36ac74b0da91b9636686e49a6f18b4133824e9a6b1c6433f4ce199c2027a699c667013d327619e809f193a0552698ca1d067a28ca697c3b503dd34b6316826304a134ae02680ab00e6015c694c6510cb934962e585f70bde3492693cc5d01a20682692c4730b31348e14c82529a4318b468f4087817609bc0434d1f83ae0a841294d1d8e7a19aa68dc5d90ba5346623a854a9a2f0b2417346ed98e61bb242ac85518191bb63768c871a2a26f24d8c37b136134561be89b893770ddc4dd4d138d320812376c6ed101e0af4498485586d22152376cc0d190e1bb2688c2c905c91bb63768d0a9a1b29842348a688ddb0da46868c7304aa18b44db86ed038e0942376c2550c5618b44db8251049e006401081d103ae0284052828305320a9421d89b3136a26e44e489c304ba013c102806d08d225cc34e808b0e3210f43768429071611644df4d0d98e60da46864d0f881a00b402c4d0d8bce17dc31788551a1e26cc68883251a19344631985e70bf617dc31782f91a19343e1b385fb0bde343c18c89bb04360ddc4dc4d0f84aa089c19589b904b20dec4b98931136202e4021808b092e0712686c83703c615e44904d0b98e626f2643cc871a130aac14e8090991f02e464746718ce21d443274d07936e16bc4e14c05980a24f2682c62b17f9340e2fb85ef1a03167c2ea4cff88ee029a67ec2af046d33ee62d809099f318b41858374933302dc66d49979332265c4b8816f12e5265e0ba8171132d26664cc89b102e625d265cc151197133de62d82af012133d6185811e99d702fc0de4cb9859232e264dc09f19361a8252dcceb14b625fa679c62b144e30b45124cf18c5610dc611843d004e01d2677c04f18da08242c48a2499db1d2c34c4ceb84ba09644f44ce98d1e19463a5865099730b9462783408d831d4c3604ca9880a2a32611c62b185a10dc22789889833072410346ad8d421ab41594a5b84ae25e250ac03b18450246649862d1832024239cca0b0b1229ea048c7391926024450a8a5b1415196e3a8865a94b7324c375862b185a191a50ac6eb0e7202443158585142a30b45484a158dd61aae2c485851509192631589b51386162461689c08c8f28242c18a1481231bac04885af0c5e1774498409198e6328439c86eb01220a2c649862d0c5627ec4db804f0b1228946168cc31952289c51584690356140c04f86670cd2191c32486790dd21a643558cb914b6081265cc2550c5616245128c2d144e11a400780130392055c21389e902da01c44bf8cb7817a021e02180868d57013c234828b0c87027c33286430d560aca39ccc730dd602441458c930c5632dc6168cc30e7232e44fd8a2b136e289c237806d1952013c6618a2b0c5a06ac04f86690c920dbc34c8303041132a605480b5016602bc4e7894b195225fa672c41519b132e63168c198546093c129837503ce32e239cccb7198631cc37580910516324c39c8c190b5e33a44da8ce5142133a6035804f039a303c120869719cf1d443504ce58dd6324c0488cb7183216bc31585f70bde140c2cd88fe983301ac661862b185a31cc4e18a0b151e06ac0e6846f183202a405a80b3015e27744af898b1953050401c841500c91d6e65486988e73330c639828b19ca11a42d785c70e72192434c875b1422240e0278c0e8eb718bc2ee862b0eb6240c60785031369339612c825704aa01ac661862b185a0a2c4c58a0b13e62a3c0278c0f008611bc34b86990c8e192433c86690e72171c11e8ce4998711fc6614ce58c5630b463989c3051602f42398087198605b4547846f0356027c0aa80b5019a277464789a699c7068c0b8809f00ea3386332874f0cb1337e05e8459008a022a66ec4051451336e01c808699b318cc3188cc500ca050409e819a998b18cc31880390076067a651c47119891a56234846d14f5192e34a869d0c86192c32686e31945335e3248cd58cd2027a669c09f0cca19a432186490c9a1b7c651cca300b1) (ReplayFast.packedGroup 6 0x13404f86650cd21d3c3a5864d0dbe34fc14e8cef1b7616246b88a049a7f218c375804d1afe280c69f8a5c99af08ec1b3833d055a18b415c888899171db46458cd7015635ac64c887c99af01e44318c8b0dd60a44315876d185a318c0d58069009a027c33286690e9e1d2c32c8cd719de328c5fa8471086e10ec21e8387014e36dc06385891ab62732677c09114bd335e511876c99171db403c833d14df18b444484711b35288e23889a78192029a03cc62d00f2269c6908c8b1441269e43180790dd61db463181ab00d218ac4d38a23014a0a0c1518299087635fc5018a33072216240598da914b9288e4d38a230ed929a61b88d5e944718ac3168d128dd71bac53449a780f218ac3b68c2d10c6318c0d58069009a28bc4fd8a21052a288c6928cd7134d288e4318a2f13f60a543b6862b014a10ec1c88dac934f1a6414a862d06ea0c0c67740798eda218c63181ab00d2013431589a7014a0a0c21d839100f2348414d8d7d144628740168401016635e203cc76d0c56269c052843b00420a0c3168a6f0532094403c887d994636e203cc25510c618ac3b68c2d08760e4421b8c63035601a4026862d013e19943a7864d1a96328c03c8889092e21f203cc069009a027c332874f0cb218ac21b843d02a201e4678897b0b1219b26a5c04d151235c453c4a6f90c628bc53780ab1a95269e3b6886318c606ac034804d0c5634944d38d211afa350c04f8bf51ae6288a692c0a91955269e43183671abe18ac3b68c63035601a4026862d013e19943a78659134e29bc689c25300423386238843a951b009c03b4a6f90c6318c03481ab06ce357c026809f0cca1d3c32c85ef0c561db461685f70b4618b46be89fb0b1222140a88d4b08e2009c4fb8074934f01a4315862d145e093c12982550042074421c89f9087a113c015807713291db62818ce11b7e140c670876d053636ca3b6c8630a0629bc513833d19c20a0c63181ab00d201343168a0b039a1b2c04f80b113ba344c181830514a2050c3b6811f019e2a3409889a69a2701341b58d130d911b2e2818a0b067a06ac335873d0d961c541b5837f06060c144ee8a51028614dc272812494df218c631806903563384141804d0a060a6451d80b3013e19943a7864d1a422a4c33685810e723004537802d00b2102c546466d813e19b438c873f0b91338643185031526318c0d58069009a338451382911a4a36d45308dab013e19a43a58699192636c26d5c0b31b553496431850315263384513829118c606ac034804d1b86027c0598a3b1932298419e8daf08e629ec3168d251522160c4424dc390c6140c6708a270cda1c6439f8a930522318c2398a7b152617246e0c583152136f654985f70bde18b46de4ce18a06338405980ab147634dc4c54dbf9a1229826dec5a30e7222126d8c2910c5a282c6da8a6106ea0c0c6d84db586fe277405380c51b6536c60268c6c99c3218c2818a9318c606ac034804d0c5a34841298a0b003a071c0e8829513e6027c01586650cd21d3c3a5864d0d3201541028129181b0c0c08f486380d201343158ce110c63034616847d1b2e10ec5408a2b072229cc01684011946263c0558da305060a7c1548a41142209640e6823f00b219443514da388fa33e66cd85d2981b218c6708069009a2a3c67c8283053e0aa415582a5148228445328a2b016607340d48da3150236c42118c0c9b63013404f8c750cca16043a78c010c9a29cc6878a9c9b47119463a8587153933e623b8863151e338403480530c5a174c2ec8a411b322a745158da30352299467c8375062608da6d1c285016617542c0804d150a2a046a38a11039a303c63a869908461d2c3518242950b02cc2328d6e90c701a40d58da305060a7c15482ab10c635fc5198a031b62299a431cda3014a140c670862b1b6a30b421b84491b5e124c4318a7714da10345424a77880e100453b4dbb809a11ac66b8db69b7302cc05589829b6f013436f869907c210046078a049b5b140c0d58069009a352c6798a230156009c2358dac9b6b0a7c6d9c37d147536c6059846b0b0e35ba6d7c62d111136b62008d789b5310046694da38a0618b46d484770ba6366c6d148638c5a218a6d5cc99147536a628184770ba6366c6d3c4770ba617640538a3b018e36961bd89dc9b3718ac6d34d998c6618bc316824f04a6029c0e88d9899c71394094812099c3338467182ab1b362992671c62d1b360dc45324ce182a2054c034804d19c63694141829f05560a946b58a211aca28cc055802704b233840394da588ee18ac2e98da51b4f367421b4da599c6140c3168da386e229826cdc6330c5e18b419e8a2b054a093c12981d108ee366a6d0c4770bee17bc31682ab06ea17546cfc3130b3d367624c80a699c7140c319862f0c5a0cf46718d7d054a093c12981d11b2e29ec2398d9b8ba6029c2ec8d99817a0a026cbc62d054a094c010862b08fa10ea6cac58118e9338e19e850302a2054c034804d0c560f6c2358ce3018e11dc6c98a271a9610dc0558027014e10f403a828319c1338e23583db0a0601a4026862b08ee364c51389cf1a9610dc0588027087a338c14182891b12174a6c9c4770bee17bc6908d91854a34026c7c5d31a8e176451c4d8d9946263a6c5cca3132935ae53289850a0635aa6a5ca2b12fe140c6a54d898bb228726c3cd5914c1))) (q (q (ReplayFast.packedGroup 6 0x35c46a682a912f135c62318d7d10d235324bcc4970ba521a62fb85ef053e17544bc859e8edb18ac1ed84650d2a2ff46d389dd053e0dec51d42af883e01e43b682af1b023502157c76d06ce01e46b88d4d055e21a46a0ccc314f50abe15485d30baa0abc6828d40855f0a6c1578d8e90d318ac03c8d710a8e107c14780690352013404f86670ea21a8419e862d1412073412184211a9a35cc2e7849710d135ce0268d949ae311fc2418a888edb107c14780690352013404f86690e961b7c03c862b0eda36046a5854b09ca32a46e083e49a9711d403c4a99809a29e600380588edb1db46d9841f051e01a40d4804d013e19a43a586df0cce1d44350867900f218ac21284750a9613941ef8407080a2a623b6ca7905361db46d38a928edb107c14780690352013404f86690e961b7c33387510d4219e403c84250ed929e61ed80790bee17bc53c8a930906350e14f8d0094f3107c14780690352013404f86690e961b7c33387510d4219e403c862b084a11d43b6854b053e139466683de8edb013431584750a9613941ef83e7080a16042ea8a9a883f06a403c80690c5618b420f8c2d08f610dc21d843d00420e443b68c771b2e094c128829904aa34943158c2d08da29e46c58d4b005a34a403b4c778c56106c679846d145e368c5fe829f140b273c1bd8a1c8edb18ac23d854b09ca10ec1c88387004230b41b3804d0c5a1db46908d9704a6357c14c809f0cca19a43a7874b0c9a1b7c6a58d25009a0f7c1f384010b1228123b6c62b08f610ec1c3841b009a33cc3b686df0e9619a404f82831b46350a20fc07918de35c463b8297035201e4034804d013e19a43a586df083e34845138d791a420e3423a876d809a18ac2a584e519ba0f7a20fcc77052e06a403c8d73083e1db46be80789413330c5044d7d998634966928a389ab704a408f4d258c560dec5fe89da8edb0a5c03481a9009a027c334874b0d321b7c332874f0c9a0f6c3b68a0b0e72081c1048013000a0c0c1f3805509ca34923b6c069009a027c334874b0dbe18ac1c6876d1afa02942a584e51ab60f7a6bec6650e9e1934026862d04a607444f2802b00b2356e2028a0e8edb0e34026809f0cd21d2c36f862b0c5a16241f384e50a96029412981c718e9107e034804d013e01e431682991a5a322c127825304aa071c3b68979083e29ea4bcc47f134d107e33387510c8a19943a7865900d201344f889890056107a3b6c069009a027c33387510c8a19943a7865912f200ac4f98a0b12f60e343b649f3809a356a4bcc6670ea21914332874f0cb201a402689f312f20e34013876d8eda01ca6b9c29700d206a4026809f0cd21d2c36f8a2713f635cc6bcccc3144935ce026862b071a16241f384e51a3131de03c8c6f152631dc6b8ccc30d2931de5178d2106ce357c0d48069009a027c33286690e9e1d2c32686df18ee35366618a8898ef0e3463b8ccd880a2a6a63bc04d0c5618b41ef805909ca009c015854b132a27e40528ccc981b19a43a586990cca1d3c3268a2f1a4228641b38d5f009a18b46a682990392354c1298205025200746064c6f835201a4026848318de34841548d470ba628946b88c770dbe1d2c334809f05123622637c87d1a9e31bc6618d7194de364c5124a6f87b611945374d4f85120a4c4fe4c6f890606a4034804d013e19a43a586df0d3231dc6618a2518de0a946a74d6b854a3662637c04d0c5a282451282a518dd31de31584830a9613940268c77071a0f9c1ef8581080a17541528a2898ef0f6c537cd93144d21f62418863853e346a03cc86300f221f463b8d3f14de29926adc58918e934fe6ad8069035234fa6adc0ab1b1934fe54f82910c5630b4540846d009a027c332874f0cb234fc5208ca308e227dc4c74d3f8c5630b469f8a9f150211b4148804d013e19943a7864d0cd21d2c36f869919ae2a7c1488a8108da013450881cd0b12082c1f083e50606001c27280571a4b04a40924c7790c601e454f862b10fa30b4540846d00d228ac6908a11052a16246928c7714ca06a46ad4d2580f228ac43e80b31a4a0a645204d5b9a7e18ac6168cd3150134fe3158c2d150210045fa8a7290fb218c03c8a9f00d217dc2f7862d151e21f405480b3015629044c78c9914ca322c51585af067a34fc14d80a708e62a042cc8a9d0b06220269fc0b3148202ac4c78c8b1456025454f8a11039a090c351874b0d3234fc2c28a9c9a7f02540268c0e9a6f284454f85f70bde18b454085a319df16244404c8b853234da43ec079151e21f4532886314df3264048487d90c601e454f887d1a423604515487d90c601e454f846900d206a40268297013e199c3a886a1142221f451585af067a0734121487d80f2218c54f846900d206a40268297013e21f41be8a4090fb199c3a886450cca1d3c32c807900d2013431682991a6e093c129898f04aa071c013841f951a01cc20f876d829e005203cc8630eda01e443e8a6f191602ac6498d6a991701e4431876d10fa29bc375829118c606ac034804d0c56027c332874f0cb233bc6498a33191635aa4fbc25913ed33be3b6887d19af0a6c5114a6f867a29bc14d862d0c5e17744444c8b84b211c44fbc9f7151921f603c876d10c6322c66b8cef015635ac14e887c99df218c3b680791916335c375862b014a10ec1c88387050630b463181ab00d2) (ReplayFast.packedGroup 6 0x303400a8069009a027c33387510cf21a846498a03067a056c0ac800f02da08fc12a825904ae25ec65b89e4992719a43a58699009a31b460783030b0e212c5334c2387b611dc6c98c23144206a466e8002981b021c43d809118b621ee043887b14ff005431785dd10f921ee0438477002a18ac3168d6b1a6221ea001c069009a027c334874b0d32199c3a886790cca1d3c326801513f6288402c8003000a056c1b4820490fb18ac4844087810e0a6c43e8463134d21f6043829b10fa06a468d8c991a0a1eb243ec087053618b41b8887d010e0a6c6908015134e29e64bc8a6d08e6297a536c62b0c5a34924f8c47708e62a224bcc473144921f664c80870536269c0438d2100d201344bc84771af6027c43e847514c921f633387510dd211dc0438d2108ea21f24bcc0871a4211dc6bd8069009a027c335873d0e2a303243ec01500d22a7c5158d3f151e216e1c68d748f5b06a40d58a64810f18b464b80868eb71d6c04f4135851a31b2043c0150c56021c09a846310c634343458d62826b021c00a813514ca11d4431868b0f5904d604380c9002a18ac0d5813510c61bac3458a5f185a2984053829914f11a2e3758a030c5617dc2f783db0b12168c4804135810e280c034804d08e211cc23b8a6114be357c375838d0b12027c334874b0dbe0f842038a66810f0054043813510fa1a2c39cccc30c56118c2a38015029a18cc3188695086e328c5fa8bfd092206745368d8514fe102c3d8468b8c56118c2a38015029a18b41ed846d0d2a10dc5118bf509220a6453b8d3910b504d6231862b026a318c54f846d08d23544649413588c6218a043c13508ea06a4034804d10fa357c04f86690e961b7c39c89790cca1d3c345864d0c562ff466189db14fe04dc0da8d5302da05c44f8808713111ce6315854b09ca01346a68ccd0e7104d60d48069009a04d44318d5f013e19ac39e8715002a18ac3168d251a8628ac6a5c0c919e1350e0d48c0d802a14d209ac4771abe04d42398a62826b06a4034804d013e19ac39e8715002a17dc2f783db0b46303450881350a71303600a862b181a35062c48900981b06a4034804d013e0054315862d181a349619e887a9a031b7467cc7510dd133c614c80a699af03140534c938c5618b443d833d1212289414c8c929967013404f86650e9e193402c800518e9324e316824f057f0afc0534a799ab22882531c0a5002a18ac316887b067a28946b08908941f27ec645897a8e730f6c1ef83e5070e0e345348739152519164c28c8b144104d62738a0e80f3028c0e240158c5a01e400a8135016202cc5048c970c8904d653181351aaa326409a4a63802a04d462d86ea826b04d403c80150f5b330c52f413580f218ac6a5854b09ca0054034804d026a1eb453c86eb192611b45198a6314120a2c20281a3026e32a604f86650cd21d3c3a5864d0dbe015c00383de94f30f6c03c801500d20aa42ea8cf10b0234146d18d1b1b4228cc6a48a67150a29823d6c1351a96005403c8069009a29e4375846d12f21eb436f874b0cd2027c0d18091141318ac5044a7987b6352c00a8c2314f2119465984051952298c1558cf89967352c1ed8135184629e423280790c56151c00a814d0c6618c43178cb305560a945198a611442328c5fe8437130a09f40ce89d5092205c412c879899670f6c6814c238bee17bc1418d0094f30f6c6a580150bee17bc53c840514c60aac6804a7987b601e43158d4b0a961394034804d1846027c33286690e9e1d2c32686df14f20f7a611c01500f218ac0d18d03055628265fe89d4826b0f6c31580791a96152c00a8069009a18b45048cd70536341461186eb0d2a33c41488d1b013e04d46598a609a3718b40d18cb313a904d61c684e5009a1994334874f0e96193436f813507bd33c6690862d144232ce189837498470a6c68d4a0987b6352c00a807900d201340a786eb08da28244bc86df0e9619a404f81a31a0a32644ea497988da0f6c315854b09ca01344bc8387071a29a439c8ca907c929a6315843a941318b41418a6892f311b4315854b09ca01341ef83e7080a162450748838c5a220a3d6c28b052a27f200ac0790c56005405887ad17fa217e66189da8f5b01e400a80b10156217c0598645083e0cf40548d4b10d2328c3d648698536029a42fc62b17fa25d23d6c3db0c5617dc2f7862d029e168c5fe89dd13c627342d78cee8c8b18ac659441f8c562ff44e78c8b12e90abe5178c8b1329053e2fb85ef1a85005603c862b083e0cf41578c2d002a053c3228cd71a491916315807908f630b42a3823b029a18cc318862f0c5a19144348a39184601bc12c8bfd04fa276c0ce81710f2d1916315847b086e30b40a686330c6218b4611806f17fa125c6c2819d0f59053e03c82af083e01de315847b08760e442a38437067a18b424b849114ee217a00ac62b00f20abc23d854b09ca10ec1c88387086e10f4616841f051e06a4034804d013e1994334874f0e96196436f897914da00b400a8a0919ae28e4611825900ed0056157862b00f211ec21d8391185a0e1c2a584e5083e0a3c03481a9009a027c332874f0cd21d2c36f897914da00b433387510c8a19640e68015029e33c24bcc04d14ee0f7a157c079055e1db44bc8d409a8f0aa46a3497980f2107c157876d0c56118c2a3833d0c5a11a420e842310ce)) (q (ReplayFast.packedGroup 6 0x336443187a902e22652323c7b10c5617bc2fc86470eda2ff427846478bde17dc2d187b1018218cc318862b0c5a191c5308a0314be1bac34585890b5e140c4408a65014e05442a387d1198a336443d819c8c8f17bc2fb85a301820cf43238a0b14f62a4c2c488830d570ae40534647867a17bc2fb85a30c5618b4443854710ba16bc44086ab0c8d21762f785f70b4618ac3168a1915122a6c55184030b0e21d4440885d084212444324887867a18b44438a9f0a0629b243bc0870c8a11d4239887714c20cf46de487790ee299454f833d0b5e34da43bc50314da107c2d786ea8f63000c31585f70bde18b44a3895512be25b419e85af10ee301466185a319de256a3b6c1410bf617bc092822d06311bb628180030c5618b469289548c8b10ac001862b1296289c4db89fb009e021c51784690eda1ec43768cc30a962894272838d0c8a0f9c371871904521a7460c89e88ddb000c4a589b7144e288451585030bf617bc37647b18c562ff451584730bee17bc51285a30c8a35723b6ca27010e28bc23489fb009e000c4a580c1136e10ac650862b0bee17bc4e7876d0f62027c056897f0072029c43184150b361aac6ae8a2b0a8e21ee24882b50115218e0608cd9056a336a3d8ca2f08d227ec027862b0cd21d2c36f87b11986152c51284e5071a19141f347b1945e11a451585031b051db62fb85ef12f211d423986451456168c6ae46ed845a0562215c42b051e0a34501442b8856288233ac23f001e07340ad8a0b0a0628420a7c73d0ce901de241814e8007000c684862d06e2000e00180771a151ba623184651a8e297a03bc07718e6000c68a4649817a06820b4cd491ad2287203bc0030dda18ac316808702d226f4375816b003e01dc2d78ce114c101de0b48077053228820b4c0870dd21924690829b02d21db2324c6e9000618ac316864910c630b421d89c1003e05aa15dc2bb014d19260438d5f0dd2000c026862b0c5a21ec2a584e50f62106c21d8021003e0e1c62e89c9136a192423683e70dc61c6434e8d230006013460789b68f631ba4315887b0a9613940438d5f18e60f6c34a8003009a27244da89c30f6216241c68d2d07ce26cc37181c91aad21ee2f780870bee0f6c2d18d5f0dd2000c026862b002a218c20d843b003e0e1c1c88c5d137e2724324840108da0f843ac86df0e9619a404f80ab194625ca431c0870dd231cc6a587b082d318cc318862b0c5a05a23d8c0031aed1ba637480a5010e3484639876d80061bb44e48a231a0d1ba60018475014a1bb4315862d0dd227c43b6816b003a094c4bc85af144611cc53d476d88e62702374c0a51446000c00a80871abe31cc23180a500061bb431689c9136a270c683806d1916094c4b981c7015627ca322ca2f0b1227ea215c29313f505a60b4816b01a2029c05d80c503410abe36d864c810f11dc4314077800618ac31689bd144232fc0b54015835a31cc4e24003800633ec64c8003810e005400180ab00ee18ac15789850dd6328c6c3441f94061bac31585f70bde168c52f858911fd0abe316862b002a349404341598632212a043c015000602cc03b862b010e291450e8d2113fa056463f890082b3000c059808700ee28746908c7c810f005400180ab00ee02c42fb85ef055e107c32280871a420a6c5158a23134e11cc53c8a2d0b32160c6ae4087800602ac5078077055e0054054862b010e029c15c8908810f005403b862b0bee17bc23985a31a82298a03bc0030166005423b88631466212c23b8863000602cc2158a33067a005405480a7055227f405889d101260254034804d0bf617bc181831918da050c0ac869c8007021c001809118b6000e00184630c5601dc3748d6514ca32f452f46e998461ba20acc719037a19fc0b6815880ef21ec374800308c600540a686330c6218ac232846b00ee2994530854714122ff46518bf5086e12440ce898514ee05c43d84077800611ac2328087002a0cf44f280770ed9279611d86330c5618bc3168a8f194609f44c7873984b21f82374c003010e1ba4631885b13ca11b4234873914df18ac65849e58c561bac54f8bfd13270dec4f1498986560c6242dccbb14891ba600180870dd2288442d8cf30836119c6378a2a90b711ac5378c7714551ba62318d6a885735ac50e4003810e000c0488c5b00073034043801500d2013431589e5000634846b4809f0cce1d4433c86a10dd226244c9885b14da1bac52f8c2d14c216bc6ba842b0022004c21e8157048205b412a8259130a27de05e808c90b7264c4c489e500d201346068087000634846b4809f0cce1d4437486650e9e196400a862b14fe1bac42d8a61194611c44fb898494ff308c4c9cc0d000634844c98a21143f0ddc50f4993800634845108015061a212a4c4c9e500d201346068087000634846b4809f0cce1d443508679055229fc4c484770baa351c2c08a5f1ade299a4c4c2a9002a01a419e815b001e08fc12c84771b4617540538da70b0202f44c98d47150a262253fc2a91a4211dc2ea8d470b0228946b78a2c8007000c0438a7e92f71774484400393ca021c034804d12f6000c6a4809f0cca1d3c3268c2314be280c0e68d73180229746878a6698470054536400388ee021c0018d6b1441000e4f28477181a021c1448d6b000628b42078a2893cb06a40d18a090f5925ee61180871a92) (ReplayFast.packedGroup 6 0x88c4aa41538446257a03bc4811a8d005631581b317fa06cc0a989c300da01dc4de89b9002a26ec001893d0bce17dc3178149045610944d985dd138e15e44df856b124900564dc89bd137626d44dc8477138a32bc00a8003127a353c0a4822b1366108c0578973007208fa211c1c9009e31d4321858104ae175415289b68367054c03b89bd136226e20a9c0770c56054c530842317fa06cc3158bfd14ca140c3338a490bf617bc18c8503000625542f3862b0c4a212418f81410f0d199e0018955017e179c2fb862f0c5a0524115842514ba15f433382a51b26094c20a866980320192333c9ef146618cc315862f144209e412b87f90ad6299a212c03f17ed108e0a9807713aa0e1451941b3884629920acc2a50ba9054e31581b317fa056403b81531526282c2fb85ef0c5e199a0a9c1b302b201dc0a98423142217dc2f7862f0bba166c2128a9c884718bc21141539a9e06a4034800312da286454f804f18c6140c0a9884b029208ac18189f9183607240b682050d3a1c6433f871702ae14cc06584e50241199e2ee859b152210962c2892c88471774281887c855b095c3f041b380ee0ac403b81590c560ab40d98423084a0dec1bb89d308ea151c6618003127e02dc01c89e3139a179c2fb85ef0c5e168c4ed8589028a01945fb822b093615dc4ec89e1139615ac48d44259a9e06a4034862b083a02942a584e506f627344f18d3d12ea013c057809f0cd21d2c66186df198e276a211c07702b20dec315862f13be140c4bd41b39a9e000c4a789fd13a2216c522804f036629042118425198628e42c48ccb196a081a212c62d038e0724128826b13d9081e02782068847013c0d480690c56260c056809f0cd21d2c36f841d014a332220ec6330c5e18b4648824e8367353c0d480690c56140c0a981450f1206cc29a809f1a3a1c52156c07702b20ab420e87c50f5a108c05b841e884701dc0ac841d084a01dc6a78796883b28746c08a4482b301dc319862f0c5a0564152824f04a60744140841d017233fa20ec07702b218bc31982a50c5a093c12981d10502108c20e87ac8847000c4a7841d816e33fa0acc07702b2289c19e82b1083a000c4af8039028208fe23b80bf00ca08fc0e2441d944e28ec319862f0c5a09f44c582590fc90ac66d28a3a847f17dc2f7841509361db20acc0770c6618ac2fb85ef0c5e11dc11f8bfd018e19ac43181590d4e00e4158815302922172158c863067a031c3158bfd1a9e06a403486330c5e18b42818a11009e19d43a88667083a027c1bb82b110be295220ec62b17fa2a5431885e70c5a17e42328423083a2a04433841508b2285453984e11352132c437467580d219e435086cb0ce91a9e3158bfd00061bb44b24159867a01dc6a781a900d218cc315862f0c5a09f439c815904b202bc3f087550fc6140c2118a11013e07343534739800618ac3168c050e7224e2431c33d018e18ac5fe80030c6618bc31685f9129e29042818153029208ac13c89ed0fc2096c4c180390116323c0328bf718b2267c51b8a3f099621aa335c0c70c562ff423b8d4f0352000c31985f70bde18bc4a58a1d13f628ac02784670a06054c0a4866b00722176032822b082a09e42cf808b0926173a335c003129605243158bfd145601a44bf80af013e19ac39e87150a6628a427284e7144a048400f8bf0847f01dc11f89fd084b0dec4e6423f8c6601dc23b8d4f0c5618bc31687c50a9613943cb80bd140a0cf421287ad06f6217411f83770562274c42fc7e5045609e242ec46510bd08fe0e6833d009e06a4034809f0cce19a43a8874b198619e435086df047e276a212c0770f8a353c31984770c56151c3cb80bd000618bc4a789d100720de4518814500ca08ac2488279011508fe212823f07be09541fd87d199b2336a3cbc04f035201a431986310c5e18b413e819d140a0cf40e687970fa20dec4ba8259015e1f8c11f842319351eb600187ac8f2f0cf4001862d129e27444c181710f2e096c1bc89ed045628c242ac66b013d1f1603b87b10f8a281419e886310aa00e42f3862b0bee18bc316815306f605145fb822b0afa27644e5885d13c1218e01c85e70c5617dc317862d1482140c0a9814517ee08ac51b857d13da290c42ec56b10e51f1631986310c5e09f40ce8a05067a1f143e888558a060dec4ef47d18c5618b43f0837b04b225d23e2c62b0c5a27444c18a4102e2140c3d447b18006253c3d6c37b127d1db62cf85ce8d97095466d8c8f02da26a4066815482b318cc317827d0c5618b44c1898f0a061f8452d822b02a717ec2f7815880ef01dc14c81530d170324323c473014d054e03b829902a610ae064841f88ea029a0a9c0870c5a01dc14c825302a617bc2fb85a3000618ac4a3896d12b630146a04153803a17ec2f785f9045a0c64278812680ef17dc2f7862d085601dc6bb81a90f5a29845018a210dd6330c2d785a314be107c2c48153110101de32389bd00ee0052323c7ad00ef330c03b46458b5e2152215c645010e35dc3d888770182191c2158ce5183510ae32280871aee21dc3238cc307b61ec4060842b0c561a2c53089d51afe1bac2d780a7082a336443187c502e22612345ccc307b635dc650868b1b02282c4ee8a6f009e318c53686cb1b6a105404f8863015a262a345c33d19860f6c060862b0c5a278c63080a7082a)))) (q (q (ReplayFast.packedGroup 6 0x267e2908518932f0114044486b818e21aa4cac65b0db9264e1c68407131f0f8415780589317031c20f498582ea01ca4c1c02d0166103402c497f8a5206824bdc2af00ad25e601c808892eb035c0b249738b8211824b6c13f023d25a630181d30046157c10149658656049a4afc4bf0a3a14ec289495b8296047a4aac0d102fe05923f1c38f0d5b13ac3f1459184ae072c356458b8b161644301495384aa0b0a4a7c5670c05252e2968640928f0e6c1cc8602928701ac1478c9c927f0d8417c493d9812070249ccc6b040d246e39c83d0920311cc1f948ff896e136a3a4c2710e91221e16682f89107015c440cd2900e90bd602380cf05ea04fc085487d828606f243dc13b198121e62ec82c290ef176c32048758156009c02a487385223352437c0a5094921ae2a781c28d470a7421541e58396090435181e490cf12dc62c4865819e049a431c121003e0fc242fc1b500ea196c346485d8606082242dc3150622180a425c2870b0a171a405c2ab182d1fe623f84eb07ed1f96339865c8fc711fc1f847e18a5613723e8c47307e11f1623984a48f63064c32047ad81420dca0cac0bd032a116c04447ab871e0f423d4c02107a51e9e30286408f2f0a1c2c28c29040d1db63738c948eb715ac0f2475581e207a40114753899603a23a8c38f07f11d3e29586408e9b074c10146998d321aca3a5c47307f11d2622e808a8e8f11d41fc4745855609ee24080a684ef09ec31e82768d5b0a1435682408e870aac0534741871e0f4a39fc38f07a91cf60c781910c811ce61ca83930c0509ce13a82728d471a4c3514733818e1292396c72d02411cbe2a781c48e5b187418c472b996a0f82394c04f18e91c86027875a8c9701443254153809e054a38fc06d1ae914e623785388e37019c69547198c5a30ca38bc06715190166026805880ab013402a405b809a016a02bc04d00ad05560348154840b013c102407b80ce01ea120c06b0481055e034815682b701a40ad43e380a20f8a1f0c05107c101ce0338072885301b421443df80a20f7a1f3c05107cd0f9602883e48417013c1054209809e0822213c06d084d01d60338074848701ac121442d80da10b2158c605056108fe0a1823e8e2b1d343a346bd8e9a1af2387c74d0e3d1c1e3a587288e0b1d2c38246938e961a4a339c74b0ce51b9e3a78d6c8d9f1d3c37346bb8d9e1aea354c6cf0d511a2636786888dff1c6c38746f58e361bfa379c71b0de91a1e38d86868ddb1d0c39946eb8e861bca374c7430e411a663a986988dbf1d4c39746cd8d9a1d0236cc6cd0e591b4e36686d88d971c6439f46c98e321caa35fc73d0e291a9e39e87068d431cf435f46918e7a1a4234ec7510da5178e3a485e28d331d142f14135809e04d22f3c1a30bcd076e30a81da8d2b0d6462646278c0a189a33fc047185d15e6303857885fb182c17e42ff8c160bfa1a8c62d06a1137630484dc8a2b18ac28a45178c56145a28cc62b0a31144e31585128aef181c2bb457f8c0e15fa2bdc6070af515f6303857c89c7182427144df8c12137a26dc60909b5138630484e085f7182c17d43018c160c0217cc60b05f10d5e316835686a718b41a9434f8c5a0d3a28dc62b0a3519e620d809e8cef184c62246758c163082335c397183d000e001895e8ccf000c4a946658006253a322c003127d1896001896884e709cc3204623855633fa310c137036917be09d8c848bcf01a4066816f02a9108e22e8c088333050408f4197833218fc0cb42b18c2a1882156c54f182906ce2a38549097e14620b4cd350d39054e14981a9067a31b41b586990e961b2204fcc99002901de3a78676802b31cc00a4031803e005c20b83d4802b000c00a8031137a24f403b89b9044a26ea03bc031002a000c111893c8063005469080030c66179c31585ef0c5e00c403b895514c2288404f8a33044a087c31189ef04f2095c3fd85031a0a299204fc003036501de01880150bce18ac2f78153013e05a41128623055a2ff403b42ad94760ddc5284077867a0ab403b837714a90ab652080778a0601da0b4c09f067a054c01880151a42000c4a78169055a08741bb8952855b000c4a786330c5618bc316894304f20ab211fc30d023d05a60018c12813f005469081530006252c50e8225143d01de315862d10f100c600a8d21194208fc0188a61144201dc37585af1a422884519800312aa18cc317821f0bba27bc13c8257101501de51989d5016a068c00189551a4205a403b86e914be014410f8d66806308fc1588633047e0054690862f0f62108c061866500621054239821f0bba09e425387d10c6218bc33384610c8a08546004031802a08fc31987b10846199419e8625018634840b486310bce17ec31785f90d2a00c4112821f05f209e40458cdb08b2066c04f806309b6033c088409f8c66005411f8d2102d21ec421186650d2a00c4061862f043e09e43e84031835234846508225043e027c018466793262912332cd211409108e00a823f08461ec2018c0310cca274405789748ccb02d40568982813f01445278a388063027c332874f0cb2199c4e889ed130605c4018825b00e5199e52d86428c4b18c4315862f0c5a00ec01c8cc5007e265c23087a90f5610843d34423855211dc06180a6847f005400181b302a700540018153010e00541118d21000625b46c0894a8367) (q (ReplayFast.packedGroup 6 0x30e269fc913092e24c269ec31b189134e62908d378a2a17ac31589c094ef0c7453b4d35879607fc2be4d318e2a1cc2625c0e709a6312c0bb4bd797ae134a692cd2512e92c9e15285dc96472c8c1bb8b269a5b03440894d25889e10bc218835b02c6091c6928023019234ae0f982809a4b09140534d218c0e190268ec2a50ba530162948c048eab07dc3aa49438352250a64dc0b519352a6e1d38a9a8c4302c43104c9388ea1522062c0c503892f560668c9295b32b645ea4c1b8356306a5fbc60917ed289605e8a249a3706e45044a4188da290268ac29d19ad261601789848e3f11a438f4539835a14e238dc0270e35342e2918d0a99e7147c6794a0586c22812522c0bd1489272629189c88e9302f43a4471781561c5a654c2cf195109a61518268954703e45514195808206525f5c2a117d53406680808b0032006c687c24d014a10d2686c5890c95342e0b085169a1311c421a4d078c7a18ec682c1610a2a18041aa4d018142028c1268021086933ee15280a699e705846624cef85aa0c62672c5f3188932a61ac834e92f732a4000800d12f533762ff859e99b70b3c1ac835099b30e241f1498f824a21940a5464b931e192a105c1cd04153336023811299970eac5194cc981ce1d9a287c52509b9037606e850e92f302dc4bc4cc78076033c09e810c998b12e428a4cc38c061ce4660c565004530ee1c787d083af075c61d4cbf85260c14390487b817221ea65ec47b0a22151a56ac52906c62b52617c01b072230641668c2e92db033c184896c8ba3073c10c45cf8b9e02942e84cbb89ea235a619c5891865326e0ba8c9a996b14ac2704cb1896613321a2c51102cd09a61a28268995f113c0444cad90ee08da650c44917ea32764ef83d0993709740394c99844e15e2535c40d14d5325626480e8992700bc0b980e897bf19cc33d47e5805e02b43f24bdb847a2f7a5ebc7010d760baa567c40308122b3a5eacbdb17aa103c5eb4bdb881610345ed4bd995b229f42058a6a95b31004203840517b12b5e0e6872892070a344814ad395ae0ff45694ad58b761902568cad515a20ffc56c467992c2100c4ac40038cf2000a179c2f30c8132464ef854a8b4315742bc459d8b4217c42ce47e582ea1f92631c1c918c5323e1c684268fcb01d43f280e8991716e421a498f802600144c74c7f8b6e15da1d7c02d00ae0ebc63ec69d0c9d31de30b832f189131d619b862898e70d643204c6f8a461902537c0e51a2e1ae437a8a6e98db15742cf4c63850e1ca2325c64b040d318616a8c5d86b60d4262cc38907fa0f7a626c1c918670a541034c2f8222042c29684da985300e405b80649847006c0108be109bd308624083f2983f028c05085d48a1f143c0b54bed86ba2fb260dc50302b50dae0d6829706d530662608c17873e180a60ac13b0241304e2888c0a84170a341054c0f8536099c0eb824c981b036c2748126980b0d8c0ce897f01a205aa5fec6ed0e1905f6038817c97ef12dc5a5c61d0c052c8625d83d2963f185c1968c4896030ea457dc5590ad92a8e1938a10953f18f431d819d033601040454a9d8aba15da54dc5a50aae15b454ac44115271bcc39149e58af215dc02589e4952318742784a8f86c61704042827c876b0ed41e2802282fb05f462584d0951b011404749e196ee2e142d78b8c8adf15642b789e10e4924e649c80589513178c542c6f509992a0637a85e294ff16dc3204a7b964a2c7c0b88ae694c7298c35c4a798dd21ada53bc2c705cd29ce29289d28cdb11a433643078c220c1a537c4b109ea133a536c559047a299e21085b494cb1aec3804a5b8dda1b124c9c4651325295652d8a55164e05cc5804a5b94b62d2a531c6f5099d298601380571a521c5a52dcb2102ea2bea52ac16f02e22ba2528c615189107760ee81df0c05293e30181df06a929164f48363011110b6232838d07ce34042164a4388d20e342c483e6948316241f24a3f886a10ec29089f8947702ec133808a947312041fb4a37807a01924e4c4bf139126a629484b7135128ce2ac857094631bec398497b92f60f7a517c503084d28b60238110945716bc2144753806a1d4a514c2a3014d289e26584fc8ce3102c26580570ce203a2512c45d011616ec2544a238096008a510c5630c36180a50fc46d0b060f8250eccad0565286606b812693db11e44f64a11859a0d8417d4685869a092a223c617065231220bdc071088e1a140bd427184e2283e05d808a9417155c2b74a098a52154a502c0f905f5280e292864093fb149426d49fb8c2e31224fcc4bf0a2904560688164821f045400b810e93e70a8c1b949f18a7a10d24f7c4b909b527b61cb83f293970ccc31441ed8ac207b42bc43d9939611121e7c3cf00360f624f4c0bd011527961c883d093c731142f8857893c31aec17249df8a3e12e426e41fd83fa0bfa4eec1f905f9276e1e089d9896e137a4eac5fd0af215dc025839307a1274e25b84dc93a30b3417e49cf8df61b0a4e6c5231391272e36f86ee9393058428a49c78ac2008a4e2c5610abe008a4e1c4b90a250afe15b82be93830d6c32041bb8376029a4dfc10705fd26f607d84dc9377039c0bd49b98d821a021a1c2c9068526de0e8824c936b11d44d9c4a1014d26c62ac85b49353041c26e45078966141a342c6eb0d09269e02786e3199e31e466a800b040d) (ReplayFast.packedGroup 6 0x20242dd841b1002126c54d87ea8de316e42dd87ee8ddf16dc2dd8804888b01f42dd85b90d8e1e8c20d807d0b7616dc2dc86c70fbe1bc441788330756156403884450dde1b7c2d885c50b72222441d8d631a391bc641988a90f460eac0388445105a1bc424d870f0fed22a62db882e906716e440e47df80fa16ec3ef46c78c7620e4683437f858e1a6453b42478afe15e41e589c680fb01f447b8246848b29e4175407d848e0914363883311520d742908d55085e05841bf85150bfa180438c83510afa0f2c03e8a28937717fc38c4833848e125c1238493123220b415888a501ce23c458f84b109e6298c62746c7848e148441986c71153125c3e546c78c5a0d740b08d5680fb01f40ce86c7033d20ce1238833092e244a419c245048e350c35bc8a913762a4c0f1849701ce313c35b86e914660ea44194a93892e20024ddcb1f0b6922a624b890e9067124c45247f7906620642d28b008f870b04355479b858e0c74172456d858e0c740f182e48a171114549857088870eac0388688848f351c1bf82470f7e2c6c22144cd8086023a221c247048a351c411837f116a239c3fa88dd00e2078c4448471086a008400d839d011e080c6928b07160623442738b04848f351c1bf82470fae2c6c1228d4706fe091c3d1879b0f7222243ed87cf08e2078c1d584351996008400d839d07221c8c1018d2516e62dd437a87c30962139c266437f8a460d7468242479636091412388370836231c407807112420eac344851d12250d1e1ce8c16848f2c6c1a3841b1a8e15b4073837f0c7e14742858355058a17d445e8071048e1fdc17386b70dd6110a3fbc31b1a010dfe1a3841b048a15b4073816d1aaa0dfc03882470d120e9437bc8a90936243a1bfc889119623040f18471086a008400d839d1a4a044c10188b7165e2ccc2738b30868f106c1228d470ada039c3f783470c7e142c1aa82c50bea204440283ab1a7a0b9c35b86eb08810d1e2b68d55048a1fbc073816d111218b440888050f4e0eac238843500360e741c881130a2a34945a08b43029a0d1c3fb84e7167a0dfc625468981ce111437886f70df61a2426889bb095e053428a424783c60eac1234d019892249a2b6c56d16373534684456d848a05b4444841b107620b44178559103a0eac3ef8071088a1bc4377870f0dbe15b42d885c508e227dc24d8435079e0e7c58d8d1d0b0620ca41cc8391a020d740b089c9033a30540cf4d578a2a17ac3204d53837204426a3c24508e210d40108d0f9a8e093241cc01d003e343a229c043011109161ad862d1072114c1228d570f4e142c1a9835505aa354c1b94d5791ce20e4122893308a6355a6b3ca7905d1355e1ad89191076355c3038d671ad7039c3ed4d679196249c1d58d67199635a639187250d761bd439b82e89acf07846b2c2bd04f1354e05080a5056e10d413e801b01111cde2f084d08a131bd4269424799962a4c2224245848a239c3028d5711b10916123883908a60d6c31687370c0a1e9c6ab85090a16354c489882d0f9619dc073841b0476243c4d887310d6a091c6ae8245189f29dc4274245848a0b546274d5d873e159a39bc7370c0e355c48c4737926608ec41c84530836246428e8d570bd614540a6883b11961f6c073892713620eac39887370d6a1bec34484d102ee17841c182e69aa735746a982630af2358e1cf8d089ac317c42bb4d5f847225e41404d5d9aba007c6844d5d8aba15e42bb81ff1ab30e440114d578a3a27026aac4c702c614526a9c5dd08e205626a8c6190b3134de31682d5144122261cb84790869114e29181611a6d0996132835b08a60d6c444445388a6354241cc35b0c5a148441c4d51857a09f24e0c62d1381348e5f084db09ba0e44689c0f3004524461c884da8a0f25542a9426584ca141c2978363010a24446a8816b033e067469181b91a26245a488c3630a5e18b43208605126a14bc1b188898c5a20e632087d98c0a16d624b89188a0f244447289110b6a08ec20d88390fb2242428388889223344c2dac5b506b618b446c85270f4e239a2dac35b0c5a16d449a86050c82149c48b45b586b608ec6a984971226246420d82b111fa23c425986771222156c30685b50e621c541638b1f109d354e316882d0a4e1e9c41d4d23945a044414080191a45354600e801f04a6029421d4d39803e006c0884495892a029a363c1b70221141e0a885070d8e0d0a689cd390bba0a646894d4f8dea1c8a69cc47d054a34e26a6c39f072215da6a3c299164d34fe0ef81d10af134e61298021087534d62fe85f109e134c606b81669a5707d42bf4d258c2a13c268ec6130b31313e302862d0c06317430b83729873008c16e8a818986180a15fc4b30a0e311c26642658c5614841328363057e1904492c60512690afe15f852112490afe218842f150202141b1815f057e094c01182991a552fbe1a18c4f1a210afe0e882bf05012a062908161124b2fbc28a426584ca239447bc49711b109966928d391a3e148428a84c70bfa17cc2f584af13f210bc218841b1a7e351c1328d1d124a34d401181d10afa0e8c1df83f10b4623dc44488af125a0b2461c855b0c1a2a02492c23b111223dc49282c90b36156449685b50c1a34c26a4c7150e6216d2132c62b0a42347c21784310c82099424983f11b2217726a3c8391a87125c4164d418752))) (q (q (ReplayFast.packedGroup 6 0xdb461e8908966302041ae85290c5a2cc46188908987b0d740408161187a029c217853d1a1522361d4888c836718440d9856c8faf0ea42d287d6998312cc25a88ce8f73040c3dc4bfd8a5a137230acbfd17cd0b9630a82e496e7078c6b38a32965f0fb42cc4a9d8bfa29e625d8a94949f18643018a058ac63302490c565041e167a48bca630045244e5f083b709c1243e2f0850491fb0c843ca4849863a2122478c1e903ee008a040c081123122f61d58509199520b62608a2090031b3c32c47b983ee0bfa3cdc331140915ee2dc87b88863248451943359aaa1aca040c57b121e0ac419a88010102244c58f84308c2b29e4519433585620b3c1ae882d12260cd4167880106ba1e6c3c688f111b213d430a484f9a9e28ca416c10715391e6e1ae81610f351f2e3e58cca90030d74316852f1862245a3cdc2cf066635a2040c08116e51a6642a86bf0a65185647e88bd057e2362218c8fd086220022a0c35d003a2cba218c559109e23c441681e3058e12d430886990f3506ce1638698810327241ae8605097e058430a8a4f05ba0b542a085230c5a06cc62180a1023e27242a0835d0c0a12fc0b08615149e148c040843500363414045813b03390206291816106ba10c40408b068e2b0b1c3088714989f14b447f4c318b721e9a5b9c52302c20d745b98601098e271c1aa80191a0a20e42a480a3011630540ce4a4f8c5a293c4e348398a46058441c851696e7148c0b089cd16e614625bac6a90e49020607b8081033d2cc60b08afb86ba27ca24ac48509292a7619982fa9417169450544458842110215fc421075632c415f86fd029a1bb42228354937714b408384e305fe012c39c83d292431c2438e470d928e0fe22b9cd4f0ae515ee2bd89188dd7006400e8d628af7248457d835d0c5a244c48b88d9153a148c47e84b3117a10844dd857b029a2f9c38686eb186211022bdc57b1376245c1ae8b310bea312419b8b748af726ec489862d06ba245c54e852311fa248445e84210b6e2bec46c8335189e15ec3c1814d057e31141d18d609377244c316835d122e2a7429188fd124222f458f8afb11b226ec6b7814d09662f9c38586b5105a245c2db89e303c21e6c4274d6f966234be2fa8c4496eb16dc4908afb06ba2dd4598857905ba28b40fd82270bba27a423b84a5018e065a66dc04102212a2630684b11511226e4f4898b03391e0e3c1889b09ea1dc2627ccdb06ba0b3c1aa82a30e3219d41948372966316dc62749bb86ba0b3c1008b310b6e26ec63f857902ba34ba6b6cc810db935a638c82f89aab1c24282478389e613e43c1457b86ba0b3c1008afb1aaa05745988d6907a207bc2bd4d698982181c31686151662180a100c10304020bfa6b1c1111a09355e6828045033d35565ba89c70e32006401083d10af5351e2fa8c4893e70d544f9835098870dcc6214d4388f610d24ddc5b7189e26ec16d82dd0769341e30c8d069a7f15742bd4d258b6e168268ec5b70afd341e1f5859e9a0b066c0cf80b90115340600c802107a133be69f824c99c300fc1194c4f96ea1c642bc4c4b83f615fa618c8bd074a2292451c8a30f15305e2b081eb0af92fb661684f0914713e44514b318ac2157c5984b758bfe15844e347678ed61d9a5b9c47b0a912d065a088d696870fc42ce4b41914613cc4774b33960e0d42598c35d160e008c597c15d138d2c1e16d82dd00451dae18e83210ed52c160cd819f01720712426c31d109929fe3038a7e96070e4421a4b018c0e18b416d85610c052bee296835d0c0e18b432085b7122d2a762db87a6937715dc4dd857e952b167c2cd848107e1248630385bd0f710cbe30b82d506ba0d3c1a881d702ba0cba463c9210756231a549c391087124462dd89c080fb01f454986770a5611c421d839d12212a4e03e84b90a3e2a4c4888d08952701f422489ef8a3e27ba197ccef065e0482542c3c709b5298e30d85650c05271e1aa8c3106a123de28f84b909b6277c475c39100920f4a46ec56103d615e2460c5b7153922a630c8602848b0914519488f8c36330a419c51f097220be025804709c109962db8d4c80fb099403e86c711b12026302862d05aa185c30148058b6e353421c47f785aa0d5a3efc2bd05011f5e57d87cb950a1c8a3dfc4b3096223aa37bc0e702f91ade2db86b68d970c843b1426580fa09942dc86768d131b2c371426580fa1b1c37b860504ca1a243e587b98c5a2fb237bc07d0d8e2462377c04b07a90996132807d12261b1e2388497086d099603e82650d6f353467042658d12099435b86c684cb01f413286768d8f350c344c07d0cef11c421b44438bca17a42cc407d8886238c03e85bb0b721b1c22187bf0cee01f4221841b0d12156437781e30dee01c428583a70f711f3e18d86288f7323643d1c49b11311bde2dc88b48ddf16ec3fa46898b6e237233bc4431045111611d89b0888701f42dc85bb08361b1c22287d70b7218ec41b86770d12110c46346898b6e248233bc5bb101d111620d84450cee1bbc34481e307562a54665468980fa16ec2dc86c70b6e1a243e746f18d921b8a344c07d0c76111433b86ef083601c434483a50b6e1bda377c07d0b7616e436387b9088a19dc03e85b90b6e23040f186ef0752223c24d88bc8ddf039c6b48a328a131424391467780fa1bbc2dd867710211bbe37786f10b76) (ReplayFast.packedGroup 6 0x30d44ea86b90fda24242a78a9105b5242629481970aa605ac29d82da8fdb2f5c0e787f5123216dc24785dd0f5617541088cdf0d72109411981e1074625ea35cc32b037208c40cb81e1029a22343f641cf923216dc5eb848f0bba1fd41328c3513aa181c35c842506de0ce400a82370472073c154857505be17542c9c5930c051ae648c85b719be1fd413285290746181c4848be501be01244e583d10abe15e40f0883b05d61ae437a890b11ce12cc2684be5837214a42a98c35032e05ac29d8126977b0ae45de4b6d85722db24bdc83b11ce25ec072879497af0ae448c8bbd973a123c0dd4b9d8a522dce215855296db14a40dc89b5936a154a5aec48f014d2d6610885d48f5716dc2d0855d042a2d0c0fd87aa96972f045db8b9116262afc5de8b8708ca101c2c380ab051a192a5a1c61b0b3d1fd630385b70fe92cce25c84bd02d52cc62e682528a5f0d8c2db852f1a412bee05081c4953f01240884a8185b205aa484c1b9121129a621b801494cb008c0ae8b3293f309fc14082b704a527c607d81b90aa6065c06e84dc939b0b3451049cb8092061c1e883930a31097e11e825e939314ec4dd81830aa526ee29d89f892f720ec5eb88e68ccb33dc33249738cee0052498c62d06ba15ea496c3dd11f124ae30c8a808d6f16dc2bc42658d6e09946a185b713aa170c483c471120d244e25f8b4a85d30ba45a1490991a21902483c2650869203e4078c1f0bb92416025857691fb074412848e5859e0bea471c0d7023d2346693819c8fdf1fbc46542418b5e0902463ca69002922e61ce8432916f125c4f448b585561752446c88d1021148e445836910b1057e29184c702be22d46a18518916b148c28a815f00451fd6316835d0fe9228e30d88350c05226e06d8602911b24cc11e888a90a715e42ff82f885ff15e42ff855f0ac20bfc427c0f10045210e16882d3004520d616b8834907312fc2e1483585b2008a414c475094920762ee881398b60052407c4a508ee1772406c8a311ad20261b883188ffb041c18044c38c3a130c16c86028ff714b45f0802301e613723fac6410a5224623f7c8b1074a239a3f6c88b17de20ea3e5ca910c3a1ee630083188f4723f441d4793975e2e741bd8b5c8f0b0ddc1bc8b588ed701444bd470b80920f4408882cd0e711bf606980d50c051bae0db80a68dd314bc4b945df82d6065a2e1c5230a2515ee294864085b7170c2bd84f905b5170e468878109ee22622bdc89d09ea1dca2a0cb1f126912be226864086531e5427c88b085d318642cd42db89e61e120d9c32903661824040852905d215ec2578601058a17d416d82d509ba136c06f80fb020a0e8c6228203067214145b685df1a462ef42a085c3101a078c41a45c38842209c5b987fa8a83058428c44af8366182404082e90af614a431684af14e612dc08284db0a82187439c87a28a8306cc2578c510a82047a257c1b30c120204174857b0dfa0ca43b58793126620ec37585c30f72143c37484af029a126c38547b981020d740bf83510f4f0db42b645c3810218242bd86fd0ed606e429485c30672141428784e316da12ec02587a389360f4a3c9c08105d206cc38786090af61bf43b58b1f0b851dae04085290ecf154c247854a85d30ba449a46fd81020d7425c8161138e008437e45c386ba05fc4f942e99a5e0ba2243c5190a950ba658f808106ba14a431687a70b8606cc174845711fd0ba604081b306ba14a431687a70b862bec1748161090d1c3e672850e8e17242c45888cb074e10c62188be68dfb14a467989f10a311bae0f188108dd30204294835d138e006468242e98a520ba40bf85528bbf1fb40f1881a8adb123c4d945058ed6141229ec237146e08c2282c767063e204a197c5a512550ca60d983290c1202042bd835d059e041c316850f0be6126c4dd432983660d7404086090a5218b432085c3059e0d7408382ff0a82020429487b903d2244c47842e988ae138a15fc8f105f106ce0d98d2f057e0ca216ec3ab11190afe31680810a5217b41ae86410af60b5416782dd11ce20ec15f890b1022078c174832d8756232a15fc80d118a241442983ab057d0ca60d98d2f12690b7616a82cf05ba1804040852906ba05844e685190a7a310c21a80a100362a7c6a98d04857f15b45328cb0836706cc1588933065e06cc19482b101020cb41ae82be865f06cc15888e6865b14ec4e4432983660ac43eb42e9909e32c20efc32d14a106ce19781b303bd0afe15f890a83bf0d7447381df121624cc15fc2bf1195077e1ae80810a5205844e3801906a20d54151889b107106ce04081df029a05840d989cb120e238c25988c7101e20dc65881e30dfa1be438086e90e121aec2b885050bbe14c41748d1b01ca1e4a0d9c1df02c202041ae85290c5a1e9c2e189cb0dd606cc46882bf116d06ce25a855903be0534040835d06520afc3f7881d03662c7c42146eb91da22e43fe88d510520eac25881e30f950ca63fa88b512122f9c385870f14660e9c3d141df81020d742948719138e0d5457d81df10122f94375832905f10cbe19787d78102184e24b8934890f121c2a5432f8c5a0d740408529186224c4197862d06ba02042948c3111ca12cc6228613092222bc3eb892c91cb18b41ae80810a5230c4472490983c2078c411833305f10cbe316835d010214a46188b31065e)) (q (ReplayFast.packedGroup 6 0x362636d8702836f36240db8d9901ca36826d1c05b055f0abc5d14da18c0a1e526cdc44f017a11c42534d998c0a182c41d4d898c0a18244734d55855e016a404c459132d06de4928d93036e18dc24780a71012154c0a08d98908b208418e8844901336246c9880901be18146aa87db0c0a1824305883b01ce239a6aac53b037231a46aa4b278c6a1772404cd891012364c0db85ed0c7218d41a8834f1b3614fc0538cf1164d366e31b860b0bd6154c08c81b902ce01f428948099b3618d46d0880906e136863d38d929b3718d41b98809857220226ccc635057217741548143046d06de25081b69b2f182c302882b0c0e1ffc0f1890c836f037c30586050c1220ac46b80e7036e1f226cac6070c121cfa324c0a70b9a0ae42ee41b78c6e18e40db86489b27181448c4d918f7a03943d04d8f823e007410c4d8d8822255a6c5c47509e1362630288f89b0f0ae410882369b0b173445b4d838b9a17721a2c0d106893606304836312951ea600c87a89aff07d42df8578950b14ac5424d7d897e22e25bec291051a0a145be4d7b809a02cc14288549af31824315851f0c8135de28e852902cd35d62968bbc816f00e405b4d73808627a26b8c8c7072200526a9ca730a4a2d2602484da95f3354c57c8173169135be2de857e9ad3034406a85149acf14b42704887864a221a6b1c3051aa1358615288b69aab18e431b819a9aa705d457c4d51852608223dcc5f30f71353e30c892117de008a686c46d1a1934be15282529a4f11cc1fb4aff818e154a57ccaff02de2be244cc3fd1131348e01580569a43009c0394d1b8a4a154a689c4111875342e1c6846507c133de013805699e7036c0934b0388e22c0a665c01719950d06165834099cb15d460b4ccb803e0f4a16fc021003e0b7c39c4cc588b225e2331c6d30cc532c606b8120985700ec6154c9b8076044262dc0bf0389316623c839707f1169e2c28c4d0d3e1b642d34c43934e0f84006c00d00261ca261ec3911a851a2634485c6985f04fc60fc0cf0245127e24f80a6982f012c1014bed86622fb260ac1f90aba0be431e857897df158c1f6859e97db16dc0fc88dd180615e417e8395009203b40114be58bfa145428c839f1a85273630589cc97af14cc0ab8ca50e252ef65f084da976718fc26e4baf983a2fb2418c851063a20c25d4c98b08e613c2484c029019a05bc05881571212015a5d3c46b18b1107e061841e974b0a840534ba388ca0e341ef4ba188221f8a5cfc0cd0346055a441c40b087e220a5cec1a70c412e4606b83448ce300a43384b7b8a3e33125b9c0b300b11cae23681c90e552db61e08c7e96c3147c2894b5d81120a025acc02f19351ba604286e8937b14b44de420186c208025a9c5bf1a5526160568984937714744dd41ed8b7e07b2472c35911c92d2e0678c14873b0e74617466d80da19b2395c5890e5630ca59cc03d18a52c4e4988080961f012461a810c95a300ec0324ab986be07c417c49cb8aee23741da49c981ce345a4c4c35f0c8125ee02483d092d30b4c17d48b7818e33fa0c1c5b703060d840fc85790bfe080417f41838b6a060a407cad915a1202615585dc87df0fbc2e58d50879716dc1e58c4a830716dc46e860703060d8c0fa82bd0afe15e414085f70bfe17c42af80450ff6246a0c1c5b711ba060c3f682650ff51fbe30d821515291eae42c831d107502de05b808a84cb157c1dd85768307060c2db826511821eac48c88090bba172c282c5cd136509962db81830636181c3f789190a52099440785050c5615ec4e4884d91f222c427988e68a0b181c2db8931177a1412407c5b71232060c18d8265101e177c2ee8c1f091e2d6429e480f923216dc0c181b90bbe177424788b50f0b1e145cf838116c1177e16082b916b914164f485dd183e123c2ea8211046e14f408b8141027a177a132c6070b6e246429489310fde060c18d85050372203c4f485dd091e1754154823704ca154c2a5813d032e04640b542658b6e099429489d512be286428c480f9232060c404cb6d0a092016426882a8feb15fc2bc855f07a11fbe2db8183063607ec625803f17ae08e20c1c1830fda14b42db88dd0fde15dc2fe855f1a2613823f7c18307761fb42db88dd0ff51fb62db83cd1895073e5398124830716dc30389d5039e305c62588c10afe15dc2fb85ff0be2157c0c1826512021fb44f487f50bba307c24785d5116a0a0c10889691312057c08e80650a960b6c402837d0fde2f22402cb0f17422dec5d48ba517462e9c5cf8ab900ce11941ff8587035a02ac65947f58b6e073c4608183101d1fb62fb85f10bfe24642ee8c1f091e22dc2ea82a912d21ae40dc80eb01ae065a35cc3390a79060e2db81cf0aee17c42ff857f0fea0ae410d82271012060c2db81cf0aee2754460855f12321ae415c85f1173a0b6c480854f09e1060e2db81cf0aee17dc30387f5182e312c460857f0abe24642bd86b90582022c113821b045209440c1811102be20144808b4a83070dbc0b687ed03062ecc55f8bc117222c4c5d78b3916a602ac013840d00b20cf406681a902aa2426652864e8fdb238c0cb46b98572246429481b916e5073e2db8607186a24642948bd704ca177424781cf0f5622d400a857b0d720124088818b1396154c08d854a8d7324642db87f517ae123c2ee81cf0f5617541088c0119be) (ReplayFast.packedGroup 6 0x36400e82190b1a2bdc236858101ae2b6c03483e50de2171c66946f1814e164e0d1841e87cb00744b8896f05060f943788af70b26086406c80db0b19164e1f2859315ca0a2463546f1852e2ba41418373052e2ba418983e48b271bc457a458d8b1a164a1f2cae1051b0a5457b84770519085e23e8a3e83b317142b281d90c36085c2cd41d98aca171400e897112de049c606861903b2166a0e4cae103922bb4619869f0dca0f94009879687cb11b42c485c907c9355614f8cfe974b02c409b80568ff317141ed859c8fd31a7c65386e50c9a0f84003805a8483088c2ce405985220902009caf108ea1fe4576800b15ba2bd42018d5515ca004c02c837b15d1004e57a8aed15ee160c57280c3014e004c5d2821f04262b8c13b8adf04ae1fa2009caed15ee004c5704d5580162b743518ae9045a372a3fcc6ad0732006c00f800b15ba25c44b780c300ca1fe42758145024e2b9c510837906222ba26a8c5d90955352e14a800099b307741294a87816a02cc56e800b1549212e35f86e08e8b149427046cd881e2bc229bc0a714520a0c153829d15c62b8457281cd0e8a081c34f86cd109616bc29b8aee9317160c2038d5507c91c9e24083f88de3025414180c910d21a2c23b847115da2bdc577858304462a9410d8a8715bd10a61c584288017002c378822315c91bc600586f115d208942d3c37715cd002e578800b017e11dc2d38cfb15c5169e5708af50b4e2bb42c3820915d6102405f814112061a7c3728cd909ce1cbc57945a7882a002c24080bf12e225bc0a080a710c628dc032829f09d2005c00d823103323084184858a8017002c104c1410849002e57a8ae115ee161414a8aeb15e210242d3822904562b9457385ab0e4e329c6b182070412002c57445a795be36ac2d346f1854e02fc57a8d4b014e2bb423b8af70b06262c2388af315e22bbc20184e717461bc42d54d4b817e0a9c3234d4587f610341f9838f15d51d162c3858515da1d1457b4209812a02a44818209040e2b8c0e48adf04562b9c1828ae91452188c2398af700262bb2635c31315d12fc60618aa48ea30fec05480c701862b745528af1026e0172394cda90a95107e0638adc861f161457a420b84562b9a102c0c1014d0276094830308c60c3c5528af11b9a0274576846d040a2bdc3948ae0813b046c1878dcd154a025c23181290606027462c875115de2bac57a84691a8a029c57b864d05520a946538ae1026a2b8a04ec30f1aa22bc4552809702520c0c1058af708d20274577420b8b0235842ca8ae315c22bd4105840f1b9d027602983030252046c04e8af308c62a646a8409d812e0274237846b15ee2bb41cb8c590cd62fc42c0859508222a945708af515d635146358208851b0a1c1468ae51a962b8a187c11b12e225bc0a0830f15d20c4418a8dd115da11b420f82ab15ed37464a38bf09b9b031c0618d5182960c2c574830f8236045c18780c312c90c3e08d81290606025c2318af112e225bc6e68aa502960c34187830915c20814576870d128e16043e8841115d62bd46a2864d194e3542102c097013a118c202846d15ee029c1528ae3039a08146e7cc6b00b9373656e81451b970de45734dc9872e2fc2511c73914452c0e09c8af095af161c57a4a878056264a20fc46b083e2bca3cbc64315e51ca615480a68d0b095c159442d8b0616bc216864389ce2bc20e3c06b15ad004e57a81c715ea162423685ab0e4e1b6c6538012869716242368ccf19da004e1f080131865092e2248b02838f100c57840598186202a005c585050e071c0058005039a2b8c151824d04a609541a682b315b61abc3288059154a0d2c579846f0356092a1a5c2a3083d09a62c2824b00d601a40058ae315b61e5c1a682a304aa093a125c287009e1ca46318643038e073456f825515c609a4342824b0696271a000c58500022a1a29bc39708f216142e28a2915c6240c653864d1112112457589830a6e2a9249cc1ad03522bcc2888ada8003000400589389533153c2a4473b8dc6195454c8a1e8b932bc42018af48b8f1014578453795ee2fc45fc84e509d61604579846f0b8e2ba414b81ad0b921cec35f85368b8f2bdc061847314522b8c1488bf109d62bcc2378af117f216042748415184a25c44b78af5014e0a9c57081cd040e1a7c36685c70b5e2bbc51f888901ae112459c8aeb15be36ac20485a69b8f09bc66f4b7589ba26f408a42c18582030c11c4af98eee0c8440d4a7b8b760af45ba479395f229ea2e8c5d104711e163c28792964b2be45924b3786f20dec57c8b369b8b126c48c4dc38712287a6e0c04b07ad29860558a609b7f01040894dbd8092044a543c2951965285e3028609091a123c5a04a07940e16142c38a86940f285c2c18a069b77113c4444d95808a36526dcc0bd08b620a26dbc0c315a136d626583fd0edd224e2b588929b6723c417e49e593ca0f3a6d8c02107a922a625b88a892cb25940a54daf842a08da267c4b301c6133a6d6c1f91a492d1e199862695fb2bf40b98b4699bb17d466e4dab95be15ac5754da98a92369e28e85189b4b05c40da42478b7a091a398c5bd0aed19a610a82bd0b7608c4119832b185209dc2ee80c30cd22cc238ac4b508421c5439885b09a5309fc05d808896eb0d7c0f8827884cf099c4cc426184c22dd42b847179a521c5a6ccc31d107d))))) (q (q (q (ReplayFast.packedGroup 6 0x4e4207805b064616a43f48025005a0b842b48aed15d6080c0ec8c00841702a45438ae51aaa2bdc34580a715da11c40ad838d15dd07365438ae501520a6c10d822310d235543458adf154a11c457b8aed00562bbc203838d02b61b9432b8b0300b505a60b58ada82b7101c50f400d95ae269c00683e681b70f94065801f01ae2b6c034824d085a056c57b829f05560a941548ae515d22b8c5708a87067a013c06d816915da165c579821715de306c2338c9e82d309340ad8af705522b840b482a515c607341f28ad7040d05a6126815b15ee0aa4570804f01ae2b6c1558ae9054a2b8c19e829f15ca2a1c21680a500d20f94065801f0d2e33b465286f119a9036e126815b15ee0aa457082a515c6073414f8ae5150e0aac57480a501ae2b6c06d80d907ca25c44b785810b162bb43938169040d056e126820b15ca0a6414d8ae315c2056c34b82430b02240a121c24d04162b9414d8ae101ae2b6c14e8ae905322b8c19e80d906ae2bd42c2888482b7035c56d824d04162b9414e8ae905322b8c19e829b15c2073421680a507ca032c00f8ce7194a090c0ad85af0d59082e1878aed04162b841348aa5009a035c56d824d054e2ba41508ae3150e10b405280a100d20f94065801f042614d41fc83f319aa250c08c83fb0ca205b4578805d026e06f456e430f84162b841348aa5009a035c56d824d054e2ba41508ae3150e0284065846d128605b41bd837715ba21f45734269849a082c57082a708fa2ba2105ca87085a093406b8adb00d20f941348af308de146c552830f150e318c0e38adf15c60a8c5748cbf0415146e21684950d9a2bd224acd4b15e909a600f826908da11a429a8aed15de160427587d1174237241fd8aeb154a2bd44c1865506971b242d54269950e10b41348ae906962a9423ec00b08770dec56e434b885a013c06b8adb00d20f9466a824d014a007c21d8aed0b8e0d2a21dc4eb07f20fc42c083fb196509a6543826915e910b612680a50142035c56d83e50126026c0d581a303522bcc56e8ae91016002c1538af7154a2b8420f8aed0b8e343220fc53715e9093623e80a7083e146c576858f15ee007c126846f15e613ac3e8849d1925093606b8adb034610b4570858f15ee0c3c2168ae1009e035c56d806907ca11f405380a910aa19f424a8aef049a2ba4065801f0e420c0c1ba833b02b6140421d451b8b1e2bdc23e80a7015210b457080d715b60f942c4846d0a3512562c78af708d211f405380a9049a2ba42168ae1009e035c56d806907ca032c2c68aed092a0474275837515e60cec0d58c9f183512562c68aed0b1e2bdc234841b08fa029c054824d15d210b457080d715b6036c1f280cb003e0fe42c084950e522bca2c6c58f15ee10b457085890b19163e23e80a7049a2ba406d80d9003e25c44b788b50ba616042c58aed0b1a2bbc24c84348b1b11f405380a9085a2b8406b8adb07ca119428dc5930b92310a24ac04f00d206ac3908855060619f41ba833b183511f624a847d15c6118c051824d15d210b457080d715b60f94239862308ea2bb457b8af30b1206ac0e34495885a2b8406b8adb01b6163457b847308ea11c45768af30a362bbc2c48503092a2a9405980b115ca2b7457884e7080a1fe4474889f0232122c062449595b611c4577847515e6140c2398af70b3a002c56e80b515ca2b842398aed0b1208a447d8adf0916072223ec0d715b6303423880d715b601a41f28463085a2b8402788550cfa11f457b8cd5199e032c00e8aef04a60cec60d8af308fe2bb42c4838d0b920f8223ec0cb003a120c23e8af3147e2bba126c0d715b60364065801d06ce12542c7867d049a120c23e86a515e509362c7867d092a163406b8adb06ce10b457080db01b200744b8896f0baa16042c58aed049a1c9e0d483e50196007c19e81c70de3056c23286ad8a0210ec57745d58baa1252352caef18360cf41264217842e1c9a276c4ed0a91165e27587268b1f007c06c80db092a194c06b8adb035201a41f2842d15c2013c2c6885508c6029c2c78af3018e10ac56e837b15c9163e4b8896f08d62bb42c58751184116360548cfe892b035c56d842d15c22bdc24a80a9014e11cc23a847115da2bcc57785030c861632126c24d15c51636521884b0a71125657b842d15c20c3c24a453588de11b42348af315da2bbc2758c58892b035c56d81a906ce10b4570804f01b20f9400e824d15c6073419e8535048616bc57781c7003e118c237846d086a2bcc57684950d5914d603483e501961a94673867d1a66056c23684690a022bb46168aee849b094c62e824c885b1634576842d023a035c56d80db0a6a02a4053847108ea2bbc28d8af30a06190c476453581ae2b6c216831315d20c34573858d15da14d457b88b706f22b7229ac051035201a41f2846d10aa1afc29a80a7018e032456e838115c914d623681a908e211d45778af30a0614d22c6c42d01b2036c4b8896f062e180c08e801f0b1e1d2a216c0db01b200744b8896f043210b4576858f0b2e180a216c96f12e2036c06c801d0432163457b858101ae2b6c3788797085a2a92606c1ab17e311d4579442d88da032c00e847108ea2bbc5798af5071a140c20383e1085a1b745718ca5147f306c19d82528f2f0f6c0058241044a2b74572838115cd1bc60538bf1014e02a44b7897101b6) (q (ReplayFast.packedGroup 6 0x13c22cbc9ef0496270a2c9c5c11381146e28d8a728b230aa411b458f8c12280a0bec3ab0962038c0be458d95fe129a24ac49517ba0d3a2c5cdb10405160607381768ac7242c0a887da8a7311dc6a845378e5a047a29ac28104ee0d6c69744f78f0622443bd84f7119914ae29584da8a67092c4af451b8bde154a26acb77067a2dfa24ac2a7043111f60a881b106d2315c4dc834088df351c17c42f38c0a17cc2fc84d505e6312221dc4210c2a16c2216c4b713a6136c02483d3003e0e541c8813f19ea047c4b6801517ed107e01983ad0cc601d2006c00d0b350fce096875287cf04ac48443e583b2159c61f801902150efe1df8d6e800f11a400343e3928e0fc21efc019003a0432123c01d0042340412383d4812f13f438187050db61a3c1ef809b012e06d21f0c46b09ce0f7c1bccd8909f90dae2b5805b18fa0ec21a5c4670a650d0e2058b9d19d22e92197c0cd0ce10c9e2338a2e833f011c021819e86470cc4292810106271374187c601097612f46d943058b66296c19f42a182b222d41a74295859a273448b428d81720a1e020808884f722b4197892284d316e45f4424d8b7607cc3ef4243896e12ec3f7423f939623744e283b51895085e1e48cb481fb0b3419380fd05f9082e1b1819a840f158c59741fd86be07c444341d9803e006c08541cd839a038c072879e839b1eec070881e839311c463d41c7997623ba0d6c0d102cd05a616a8a8082a716ec2e084a6826b0d7c16980f103f9036e305898881530d844df409d829a0d0a012c2bd0bb9004e1ae862d0c12252a006c5ff0be20c62005c29f10f1001e1c58a2a800300040648ae50002031c56e838115ce0dec574830b0f5900161c783f0800300340038aed000a02a4570828700162a94543804d08e6000457a80a7054a2b8c035801319aa071c32885811306300457540138002001c5768473014e0aac009400195ea00045778af7000e2bb4239800d000a02a4570828700162a94543804d0b0a14dc336801395d211cc0d681a515e62b742758a98800302a40038aed000a2bdc0098ae9001a2b840058aa5150e00041fd8495127230b2000c0a9000e2bb40028af700262ba40068ae1050e002c5528a870cd613ac5788af3035a2bd420780008027001c5768473083e00360038aed00162a9400280a915c2036c4b8896f001a047c090830309d213ac5788af308de119c57b8aef15ea0e5c655840f054a2b8c09a8ca70c9a2dcc4c1802515d620d44478c00801b001c576800b154a00140548ae1150e036c094809d024e13ac5788af308de119c57b8aef15ea32ac207805d0c460a943268ae915c6329c09a830515ce050c21d400781b6003404d800709ca048404e8126801b02a45708ad7000a0a1c0058aa5150e004a003c00d08ca001c577400d800a02a45708287150e0032003c00b154a32ac2e3800501522b84143800b154a2a1c6868af715ea0a942c38ae312061a7c65386e50c9a0f8c0038b728153054c1508ae305522bdc0028a8700162a9457a816915be164405485af0d5e2bbc328824b13062baa0b4c00502a60a9c574821d0b4d054e3238aed00162a942e38af5000a2a1c0058aa5014e11dc57b858306961cea054c2850d0900160028ae4809f112425340138b8e192a002caf5000a004c57080a908e62bb42c1804e802700142c2858715ee2bb414f827a800b021c57b800b154a00140e48ae10b3a004c67880a715c605a414e890315d21a6c6538d3b0d7e19340a9800b0d9a2a920e4c005010e2bdc0058aa501b621a40e48aed080e11c4577838d02b61b9432b821504362b7c0158d5b00b5072614d868a800b072457080a90536086c56f8005040e0762002c00b154a036c0588add000a08fc0948ae71b1e0c4c0e68ae8840f002c552802b132611c457741c9810e2bdc0058aa5052a004c67880a715c605a414e890315d21a6c6538d3b0d7e19341038aed08da0722103c00b154a35140058aa502a70174094815280270a540058aa5014a118c00981c903b31a2c57641c9880e192a009c00b154a036c10580050dc604a463c885d023d002e0058add03b22b941168ae700260724345401383b22b941168ae700162b74009820503930a741bc8ae880272bb40ec8ae504522b7c1118ae115ea004c0438af70b0a313434f86e5012e11c4577838d07c20fec0e4401383b22b941118ae1051a07645728013009f021c57b401395ea07645728013040a118c1118ae1009e08a456f800b15ba16146268ced040e33540d38bf0840f2bd457085850b8a01b43ac8aef08f21672009c1d915ca088c5708af500162b74141829f053a0a6457b8ae915c616140d281c708da11bc5768af3082a004a0ecc00b15ba036c1bd838115d22b9c0a28cf481530324434400580a62a1c5728097012a02a40b48d550d1610ac1058af715da2bcc371858318f2190c4c580050056081c56f821b15c105a65528a8715ca025c06d829f05360a6457b8ae115c61614481869f0dca05a457684071482338c3f44169954a2a1c572829b15c20a7c57b858505322b8c481869b0d7e34ec14e8ae901622b740a98143039a2b9a0a9c0db0242047c27284eb06062bcc1b5853902a60cec2808168839b2a9418d81cd046a2b841828a8715ca025c0548d5515ee16146b1869b0d3e329c35086e50db2193410582b515e2) (ReplayFast.packedGroup 6 0x5e2521c0cf029524862f9892117c1243e316890e849b0f0468e407f86c601fc126485d90ba08ca427c01903ce2d7228bc07d0a2d17462e8823685ff07e417f43b5876a31fa421c84303ee07a4427484386c224fc18081031085213e1b0884f10860bea4dbc373069f0b3c1ac8675136e0d3a520c35f0b7629ec0f882bd17ba0a041198231066230a22c0c5bb0b01272e4e58278817302e413e4a3f8cca277a518c5c10e9d28be2018ac8921318244844a2b985208ca49cc51d0ef503e6198860b0f360d8407c85fb1271287605082130a791cc6502859a87730ee43984a118aba31b41c78a948b87170c4ba4a0383f2221a4fcc1fb03d6008a4f8c5a111ba07ec01149cd97c227324e7c3610af5273607f850e8007000c00a49cb88a609f24e1c61d096e127a4e0c0a3038526fe69389f7162106ce31681b29373149430480fb037202ec435835d1222337c0d048858c5a2212261cc3f0985269e3e1823293270ecc3fd498b8a3a19024c4cb7b08f6199625c851f0c071dec0688518893f1824301863109b9000e0018664891b123424f49838c7a1772263c31906db0db405344c5898a131c21a81650a2d0c2e166830b0242033c17d494b8212252a2e3c52d0bfa171c26e4971969213724b7c63b0bb925b60258ce0906712e4419495b80be08d24a5c0f50045003630d829d053e0032419c6090c5620cc3a6484b81e6212a350c6a1024103f60fb80fc89831304527494381a2043249cc2d31271146e292851a927306e44bf8ad504d202dc4ad49238b760d8c6b240db8a4e036a48bc1dd04a1244e665884a921f16c404048fb86ba23ea484c4b7149d0aee15a82ba86d321841b4883e920702840e148fb81f614b40dc81a119be21aa083c1070d6502a62968107015221ac287804b164123b616f83d2810b0d8c0424243846a090c1184697846a08c401f8243818201920cbc5fd048502ee2968697137a03ec0dc886b0aa6011422c80dd032d023605d808c910b182c44241b395aa06ca474ca3109a1235616783311571036e2e080da899f054426789cf068102162e0808504fd1ece4ea851285bb225c16e88a68f3b1e740f187b2857f03b415f48d18202277a466c17f037922e61db852a909f040c42748b7819e0482456c389075902a608380a90c021372454c6010a1d1cde2808156832f066c522819685cf1cdc173489f86c609e244dc5c10501223e2dd80da910b0d64134487d89722f8a43cc4891b3921ae29684e290d3181c3168b0118711d5600f86b30eaa221a42ecd1f04f1215664480148fd329543f48b3716491436286847b1171212e5f084e0838f071c3c5446d80a211b4668484989960f82420c0ff09bd0ec626580350761208e31586031043131c410420b837214a41054821898a008a22fc45f132d1fa659b836706ee2bf4591478997d631c418c474f8c121d3a371c07d0dc51e0606484aa83ff16fc0ff81ed07691ace1928a10887712d40a8843a8ac718f401245358c7a0af42ee83630c7a07d429a8d2a82ef0ac448c836306be0ac40bb80df14e60b2e41d8d6b11cd05de0bb882106d20b2c15887e906c60d7c41d831d05ce1acc3608563068116060fa82bd1a3a177429ac1ed0d9214d20bbc177056221620bbc63f06be0d8c08d811d108229cc3fc88210fd2160415881768b030d7c1b1811b023a210453985808ed321ac3fc4581856221220ffc1ff0aed0cd6158893482ef14c43d187db02ee1e243c083350ed105de0d881771216160441d4177904605dc46a484986c60d7c3f7482185622082420c10f0db2042a413c01f0036044a410c35b1115207e1b18cea90370d8c3ed46998c7218cc692855d07761bf4325458182a22724620858083ff27140ff857e866b054425983351a2d05de0a8817680d301a428184670d3120260f381f300451c2661a8dbc88570ad42154681896e27f20bbc1770d061a0435a8709121e0b9a3fccaff037a154a3f7c7ef1b22038c07088208fdf1dfc664875e8fd30d6c3dd836312ea26ea3efc49b12691eee15889188f5b160447343218f420c843af429390360c74420428f85260a3c5bb4507937614ec283479f8bea17b42fd860119b11e5e06c81268f0717fc2fa85fb0c02077468f8d2f0b351dee0b285188eb3184442c40ff81de03fc01146438346190a2cbc51f0b2d0f9e0d183e6868700b41a147518c1222a20afc06b1af50176059805c803b00740af41b38ad206ca3a5c465191d14e60648538840f1864103473b8a9a36e2005c0c900151ca609e8c2a83ab07546724727815633da390c14118b51c2e30c8bee8e0b139c5d346f182de2e7a371c51f13850a360c4828c8db312dc6a946cd818e188a364c0bd10111afe52f862b185a0052357c52509c51ab661a870a873b18741ce42ff86c20bfa352c35d14c91a8616c889a8d3f16ec4fc415f802e057a34dc63311a11a5e29489f08d0b18ac489467d85ae298a336c4110f89198e42488268cab12dc6288b6102cd192e0238c528c8702b46d2461584b234822fcc045072211441e9404f88e2013a1c9c03f082e1094662845919be07d41e983cf072626f22eac5111839174e0578a1d00e517261ff8dc28b8f04140798a048b670e3c641442d885a076a2d8c5bb1b010c1e16583068b57048463b81268b5333cc43284dc87d70fac2d3c619096e))) (q (q (ReplayFast.packedGroup 6 0x18cc66582ed1446073c48c8a730c3d08660fc87ed058104be314812e826717742c885d0825f2bdc6e28af7139e18a410c81cf02d62bdc054835906be0d8448c84971162148c1b7812f13320b443e988a917562cf45e481330f1d0b464cc88b106de2f4c5e58b3f17622c64579875f099604cc0388774825f22c4291836f025d08660e780a90c7e138a0e7caf7039e07c63148dc4839f18a40548361039e18f457b816b05ee0124160821903e202a431e8af702d60bdc0e780490582246424b87a905350b0646e82c100ca0a6a10cc10d15d1073e57b8af5093602a417b8af7039e00ec1608064839f02a417b8361039e0f7c0b5829a839f02a417b8af702d6042457a849b04321a0445882c100ca0a6c01083f5101d05ae57b816b09362c820b5c0a9168e2bdc31e816b1232073c16981f905a10b4e2d082d1892e0f3a0e7c0a906b20d841af8af7168e05ac48c852306de273c45881cf05a2266424b82d305df128451b42d38a460dbc4548b3d17560bf439788e705a6038c18f42d1939e2d1c24b812f91521e545638bab025e2cf20e7c9cf06be0d645a3836107be094424b88a9166505ae590816b05a2073a0b5cb21015218fc0b58681183d0b4e3b1878f0eee0e9c40342d1815218cc177804901ea242460f42bf902224cc4458bdb10b109a60848bbc820709a40818aca84d32f1c56384051791086631e82f313f907c60808db682d70c3c270410388160ff456440f990fe08f440140a98c160afc57a852915ee02a448889b709360b3c33a82b9014207a407c8ad3143902a657a8af7092e2bd457b849b15ea0afc57b810303f207c407c816b11fa18a41b78523015208620b5caf515ee126c57a8af7092e2bd4528810303f222c415f852915ee148c4d481f111fa07dc0f0836f01f20f3c4548b93092a05ac17d80df01e209a428388a9124e231439186f509a2134c25984f90f0d09a652e860b098105ae0fb81f10a5218042fa82d305e214ec0b58d0482070afc57a8af70a52182c1b782f90bf609a453f85f51892148c08180f90ffa2b543008917093608661e788b105b61fc2081c2bf15ea14a457b82f90bf629fc2fa860b04d2180407c853b159e126c17c860105a217fc18081030ffa0f3c10c83a107da210a403cb9316e2096c58b42198536090c10c8ad28a77257c29d8843072e13c21b9c0a506e512564708ae310e10e861d0884288df006c0108823086d0afe15f846f165e221457b42bf965e2c0c597896908de0afc00f8a990d2a12541cb8629100e22c447280df0cea078447388bd09e623e2403c2cf12be2b6224ac96908de239409e846f12d20afc01082cf11aa2bdc5978807092a123c3e18236900f201c2ce8213136d201e2e689b688df201c0f8846f100e2ae42fd891901b6201c0f88afd1269230e694827891532c8c59288da900f2bdc314880703f22baa403caf715ea125c4b48af511522bdc24d88b1079e0dbc49385231646201c47e8b32900f2c8c52e860b05f218042fa891716651f4e2d28b23162e230c40380710fa52cce4468b9291530404454429b84720a6c11a4b2f92d2282e63a89188fe32f243f88b94918b2c8c5058a3312511fc64628b230fe22c961d283a9117d2c8e1d383a911652c865a3891896232bd4581c6290fbd2c065f0894a95fb0af42dd8d5e95ef18a449a4a1d846e287424a4969990a25a24c5c62b131522a645482fa8ccb23dc3324af58c52246210cc0a104312b660b389f2863f0c7c3d24acb959610045e644cf9216216426788e6827304dc09c8b5e82fb23e4465892711ce05f43ed44cf8fb6133c44548bd9266232c47388bd124d2b4e51b806500760c02260c4c110850a9e153837492d325a408f4acf823e007c21c4743819219b224cc5dd093212243a1480f901e2b645678ad292e718ac4b9475f8ebe13e43de4af38fe613e43b14af1803e0f52577c4db0c7615f2576c9c50d6d271e0d689c68b0b2bb42c2858717752bb65c1858317192bae2db885295d301241ea45958b2a28e2573cb6b1612096c5bb48c591c20e94462410d803e006c086478188e61e02572c08901423362569cad915a521b61e384a28fe321b411e87f095c708f43f94ae182e22d3a56fc2f905f6011c6084573875215cc6a04835938a20d45fb45338a661a02515ca211147281445143778b760af410a8a2b0501097e1bb825e95bb126c0c14adb92222b5e1b78014954b18ac63749dd8662277254cc33103f219d254acbed03f217fc35b4a8795aa24d2540c10501e62712447c62b0a3a223a53dc68112310a6e14d8218939f16dc60148838c16273a09ac13503fd163e2dd81f1057a0d7c14086090a4a163c488836f194600523cbc0a517511e0e0558882857f0b3c15f40f9954603e2006c29b00191d561b087548e5f17b43c146158156185234dc0c70e5d007600f801c877318c434d439d8abe0ee2188c3110f2d0dae00f839c805700ac1b542958c160a52441c033110529960d58bd6848f0064123434b834e0d2a197c131065d298e5998b748ce304c43384a5f8a961fe215ac5bb0b1d09fe140827f056a094a4c4c665086a04544c44a5b87520e9c3ba494b929627f23fec3610ff920b6166860b023a20b4478494b87860ecc4a58a0f97c2143a137c26f141d12f60918c1f097a143a15fc33106b20afc4724179829a) (ReplayFast.packedGroup 6 0x16d404740a9925a22c2047c13501da04d405480f5059e2ae404788e501e21e6c04081510f4e24d207ac135015227ec07a40f9843e0bc403240f59232182c09a80a903fa0b34047836114062a8c08386b301be221c0f081e911fa1f7c16e80f501f2094448c40f98742249a07ac3cf05b60b745cc849501f21424189408f826a023c1ac82cf0cea239455c81f7015204cc38c80f50236250a07ac08f0c5a04d405481330c3a182c167867503d207e42618a2301ea147c47f4133826a02a4099817d963e2462099c08f026a239409980a9066612842478201014d04ce09a808f11ca1a5445b410d93f624d207ac08f026a19d40f482cf157223941ac89c6811f04d404780ed963e02a2047c2fb026a02a458f8135021a023c0768919022a26ea076c60b01520b3434284bf0c5631544e8863f03d207e42618d5d0ef5023e0868135015207f407a80fd011e04cc0e782dd05ee03b40be81e103d223f412181d7104224e20ebc2dd16820ca4493417d81ea0bdc0998135015204340e781fd01fa0b3430588870c7e08bc106817d12ea2f94411417d83ae18fc04785f30c06106c62c817d04d108fe11f892e82fb24bc0be88ca845f04d405488870c7e043407a8133126a0bdc0b585f30c0625d46638515045e11ec3e142f7826a02a40fe810d01ea04cc0e782dd01fa023c62a89d10c7e07840f488fd048620844ba85188487106c62c826906261c7436f82431265073e07e862b059a182c0fc8a0313ba03b419882f9123504ce468810c81eb04d405481fd01ea073c09942d1919e237c1ee8896839f03d4086862b026a02a416681f914060bf431e8b0f0afa17c418f40f5821a073c07a866484d322fc3e6880311e6247407c88a700e20f74586423f924e1694458417d953622c207ac10901ea043409a80a903f2280c4c483bb0661043609a80a9047e05f458f810c82fb046c054410d826a02a411f861d02fa0b441348211021a127448c42d182fa04d4054823f0c3a07f4166860b18aa274431981e903f21e2449384c305a2288c60c8317068109a605482cd02d60bdc56f410d847e04d45288135015208fc08d826902fa0f3c16e8135015207f411f861d059a1e24196810d08720d02196c135047e294409a80a903fa27440be8269069e24d2134c135015208fc08d8135015208fc30e817d03f20b3417e8a030c660c7a0bec23f026a076c0be423f826a02a4223835f026a02a40fe817d047e07e41344317865a239a134c0df04d108fe0be8135015207f41af80df047e09a613482fb9b8a24d2134c927062e239c13487bf11d108fe09a80a9110e18f41af82fb019e08fa17dc1350152221c31e817d06be24d417d89ce82fb0d7c084817d03d20efc5808918877f05f40fc8927026a02a40fe81e1062e0e86189871d0dbe09a6499890b11961084121c88d136105f649a8dc5026a02a41af817d110e18fc121820d04d1090e1af8101021204d41214317924e232c1d388b082fb04d405488870c660d7c07a8109126a2bb43d4863f059a04040be831704850d7e09a80a9088e04d405481fd13a207e449a81cf1b8a0d3e47e83cf05ba2464363834085bb22a416e43419266242c4658421111a2e5a199c13515ed073e09a81cf01510cc631e89c50af90be62f985f50be20be431e863f0afa180c6808d5886530c4c39188d70dea30dc47740f981f2247a18fca030c7a182c3568c02862715c4519855712510c3e5f085251296244a183c7a90e72159a180c63f0aa50bfe067802285f701243fa42f389b21902178cc5f06310b463058c5513a218cc26188f0839f0c3c0e742bf990e0052128c6851aba257a100ccc71b0d05ae166893f02d5073e5d98c5482fb03d4084860b00461ce4134416b859a0c644e88675192e331c1174151859a0d3c108872c826b0c94071c15101c607e40be86b70bee36b40b5813514810546054833302d605f407181f90a461adc2ff85b711ba34741b7825102a2073c24b8a8d10221f6c44688cb00e22c2a0a8c20105fd038e054816b01c60ccc29140e3839e05ac1b7817d01520cc419980e30b76223c2c7849b05e20b4419488e681c705f40e7816b06de02a4199831b1116249c42c881101c60bc42dc888d057e24cc46586c30d8a1af43768307136229b447c841b02a1038e054833310b20cc43ca816b11160c6c3ed888d057e24cc36186c50d7a1bb418389b111f2106c071815192be242a071c47d01be11f40a880e30682239c3618a730d7a0c1c47c42f18c160d844418aa50d8e0052176c68111cd0b4e47b8a3e85a3133c3ca42c183621f2210cc425046507c629289fd12e21d020b5c2cf06b202a4198816a839f02a4199891882fb02a41998934826b07e41df860b06be16fc09a8b531afe07b41e285fd0be209fc57288c282d7238c4f941338f2a1f6c40881b102f904be15d8232820713744e985f3153902a6588812f15ee2a540e780a906b20d841af8af702d62bd4314852311620dbc24b83cf0206266445489270fa62f2a081c3cf116218f4081813308e6128435541cf81520d641b78af7025e05ac57a86290a4622c431e849711520f3c5e48bcb081e2b1c030848f0c9105ae0978101015218fc189412f8c522bdc2da8af703e204bc0b58425039e0f3c68081f90535073e314812f015218f457b816b043210943d4829b0c16)) (q (ReplayFast.packedGroup 6 0x2cd42658271025a2d5c2a78b8907f610545c184e70e0a1b8435384fa819705b40968b5704e2153c5c48551170e04a42128b811b6e05fc20a8491011e2d345c181ab0e0a12bc36e8c9b1a7232940658d6917e612cc0ab44bb819e326a257c12d16ae313c5a54423821e042c06a84da84e304b43908b56831f054411a416b82d604b45ab84af030206240c7819102522c120b5c12d16ae12bc0c48b35031e06440c089ff1402108c6048b8702d604c455b803904e208c2257c12d16ae12bc0968b57025230a44bc8491037d12ce2818b84895f12bc43d8b34895f12bc55b444b818606f2096c44b166a04b45c3444b8252112c55b8425019e04a42258ab70076023c0858c9b189e22da258c08f021d04460478110895f04c45c3449596f22d5c23ec37b16fd03260ba80c888b72e1c094813111c62cd416a89548193032459a41ad82e214040d68b4c868b139c5c34237970e103c5c540c982da05c41a28b4c8187030c0648236889704dc5c3434d869a2dda223c9ad1356190204ec23b013910e62fb8d7e883b0694373437f8966039c1bf43f594d21902100c20103050f7e058876c87b7183c42c43cb80be21121dac4e707690f1602f8825063a211a1dfc045084a105c22c86c919be03ac07d83cf138a35fa1dac3fd0e0a1b8435384fe87570e2c21f83270743200403a43718b76227a1b0c08f107501ae035887286bf0f6c1af8223045216145b78b8b0e562f121afcac50b062b0a1acc0cd0a0629921a7c17116290d063ed87ad1075093e02f8d98834314b4216419d883a2a3a068c1a1033a034464d40f1809603c2040c081049d0cfe5608503155d0cce3ed807111950c8602f883084eb0c841ff840d1565097e0e8808f040508f60f182c9047a28cc172871d0e4a1b04354825f067d010e0218a451ae609d4603427389d628620b5c27302d50cc622584ae86432d8c2038ab08633005c57840a1814221ba168c5f3063109be5c1846b1711017e047805e83d31ef4168849503d22c32100c3c104de15da05cc1d91845023605c89ca80bf1504046817d00be07d429a82010b010b4e29289cd17c20eec26d410d90fa06b4287408d82fa043424d805f021a0b4c0be8b1f0306094c24b811b01190b4e086817d0936017c086833102fa2c7c24b883b11f2060c4738383102222c425888cb0fb60e9437b408d95f20b4c18d8321021e1fbc046433180be05f418d89fb021a16dc46e87ed04ca27343d1410d8636043202fc05f163e249a046c0710002266404684cd04710cb62db88dd07960e740114329823a27e218bc60105ae0b644b884dd062e042a192c317063f04141e18d66863317f4350405f80be185c69e405f80be0b8e04787a285a71b2c3ee40618fc20f4c26f405f82fa017c63b87de80bf046c63b88b100be018418f8c77011e0ea4497883b11f20b4c2ab82e309e62a22030c31906360c942dd82bd0bba36bc2e585cd00c10c6602f817d06320c9218fcc7711cd0c6663b808f0236125c41d856905ba239c49988f91022078c51987230dea350445842d3916223e449785a50ae509f63f581e31031051e3358c3b08c1017e18f8325092e0c6c18f8325093626e429286090ad2046c0a3891105a6123c02f82110661017e15e8319046e017c1968a0e828f0c7c19285250636046c1948211028e12e42478330828f0c6c18f8325065208442b48525011e143c4fe830f04fa051c4da43318a962bfc05343298ad2046c0478329065a0cc44fe830f04690cc629284b902761d9a196c9b9011e1ca2194c569011e149428784e309760c3c4ad83d2864b31dc49a432383ba230a054c0a9125d0c7e63b8918863308340f38230862f264c6ba431383ce07cc4258808861f1ea460b430b82ee0d920fcc1f904fd0bf61d584d080c3018405342f980c6030c25342f789ba25c426d8ccb02150bc625d88b8859f1a6446042b7811e1d32034c1ab00d100ae206802a822f045c4e240bb91f602ea151c58106c907e602081f8852b12dc42042538236094a13ec5df047109be2fe8a811acd09a61e683bb1069094e53986d904a304740854243829a355a117c47702b108062db86070af617dc35b40c181820a020fec71710e907e646182870142094a0fbc51d0a2907a645980710fe5075e39c819e839f1e1c2108776833f074c4a7416b833e34120a8c04304dd04d603881338842142a084c5bb01420adc15189cb08b609f2083c6ff17cd03f607e88470c1a214207ec60f0c2223d207ac9c50769038e2488bf2811f023c07a862d06b20b3c07181fd064a315444380cf03d207dc4168121052a2a8c41089c681eb038c07e80f5011e0b3430c8325042a0c64643811d105a05ac084890881fb023c07a861901c60b3419282150632321c41689d081eb023c5a38919026a023c30580e3059a186c10a8319190e03d4083813301fa045c0b581e9104228aa099c1070a3a023c071861b059a04d410a8319190e182c350830b19622f9431e8c97093224d2083c0f5011e038c30d82cd026a085418c8c870c16041c07e811702d60dc44788a050556251c2d14107811e038c30d82cd026a085418c812106161d5431f8371014a297a07ac32301c6023c30d82cd026a085418c8c87182a182c3508121116e159400b8613061d03c6022827e811f038c58f808e81db16d449a408f926a) (ReplayFast.packedGroup 6 0x1044689847314a216cc0c184a681ef009c05589ff140210f422b8075180e197c5c48691173903760348b57018a2adc00686430d1e194411b872680d3031455b805d1702001c0bf8b4d169613944dd80ab009a00342a78bf517122e1c5c2812d00d22e0c14184730375032e5fa8b84818b01740b58b8080bb001c006805d015602b455b8b570a9e28545c38b89082a0ed45c1405d970e0e8c003852902da27fc500805d00662adc01d813d0d0212f416884da80672d340198007001a102c0c687830e4e10f45c2865308e21a443218b570a9e17bc5a5861d1afa26ec60584f080bb0e8c0b6800702fe2d5c02e8b8307fa0e24062843d087e2e140658ab706862e242888676819700ec09e868119610316019800d031a107c55b809b899200ea02ec17f16ae033c019816d001a030c4ff8a0100ba10f403a865f0d2206d40d381a517122dfc275847f04e622dc188831506da03dc386894701ba228a02ec17f16ae00cc0b6800d0186017403a86590cbe1b3c34881b50136069c0d28b8916fe11fc6098a2910162e144f0842880bb10fc4448b84800f003402e80c507f6032c5c08007039a05b40c5843d089e2c24019818d032b00ec55b418d8e4e02ac440418b800e073402e819516ae06340c5803b08e2030c2548a0113fe32b20cac0cb170201740628007039a06541b5803b08310dae584816d07f6003420a8b87156e1c9c1a1865317121a446098643169906560e6800708e206520e6c1cd156e0174258806301890736067805d039a0bc60478ccc839b014c11a4007800e2c2402e81cd00ba00ec06580c5083211cc0038b09032b0104512819513fe28043d841cd819e023c6df40079716017401d80cb018a106455b8b81170a0e2c1fd800d0e4e02ac21f864d14c20ebc36782550ad215ac5b5804704be2ddc12c800716f22e340b8c29f0d15044614180a682032adc006805a8197012402e80c3019611241c884710952241c1eb40cb80ba03140888b5708222e0c20b8ab7170e0fec0068b8502e207340b6818502022c245c482f10195073600686c9161207140654171970a0174062811116ae10445c18417156e0fec0068b4d06d61b2458480cb02e213940e687c886d7030c02e80c502222d5c5a681a308222e0c5c28465082e2adc0588b8707f600340b68101171211d4053828306d61daa080c4e702022e72088c0cf009204ec088436b89ca152201dc0cf007604f40884271850e2c22062c271018a0cc65c38b81051b10245c54271916229445c3805d04e1031602e80c5170e2d04138cc7509ed07364fd898e818b13940628b83170e073455b8271001a11642248b09025a2e12138c0c51706101402e800d018625ec1c88b85025a2e8c58486e1051a265c3488b5702da2e744148b88839b01240618a0b00c904064d78ba2818b017406280cf01d7023c6de40c580ba012439f838f13fe280406280eb0aea1bf42398c2481d7030c0758ad10469031602e80490e7e0e3c1e885bd13e2240202ec0c3018a01745c081cd170a0e2c08087c510522e245c184c9001a2e1c1fe83e0820301745c081cd170a0e2c06284c9001a030c1fd8271020203ec1438b09006610fc1d686d30cae1c9c3948ab684e300343c641cd818a01744f7867680bb092c02e41c589ca139c0e2405d839a105c55b83fb018a030c3368b83170e136402484c9170a09c45c4847509520174178c4e51925017600689ff14022e8c09686e51612195c522805d10ee2de2138c38d001a0f820e6c0c5018619b42528477171618a42ce8585125d03164ff8a0105e203145c18473039a0ef402484d708ae0f1c6008d13184a1d3c0bb82b7046a109407782310a721cc20e6c52b0be6312448c40c585e22e1c264800d039a2e0429589ef07fa0e2425b83e1018a2e242428542839b2e1c264800d08b211245848b85071a05ac55b8405025a0f8427281c599262e220b5c13d084904b620280ca81c7100c5c540cb855e1c9a062c7d117060ff444e84e70a8a2e22006c0c3025204b45ab81c5011e28040968b57001a2adc5c38131166a2d2c2f7861d018a030c09480cf037a062c4ff8c09019605b446689bb0a9e2e245a6816b1612009c0558d39153e2e041d58b8506622fca065c5510a9e1a0425b84570f2e13c42c68a7f03e103160968b57001a2adc5c38131166a17bc06780c3039a122c06580c502fe0db40b240c5818a2de40968b57001a2adc0e6848b0186032c5148b77050a153c5c48b8702622cd45a584e50bde05ac58480ab009a04a44ff8a01169a26ec0348b8506d6038a065c12d16ae07342a78b89092203145bc800d156e2e1c0988b35169613942f780cf02d62c24055804d02522dfc29b87b90f960a2406541cd818604a409681c516ad03160968b5701860314248848b19e234540968b570a9e2e240068ab7170e04c459a8b4b09ca17bc067816b161202ac026812916fe14dc3dc87cb051e032e22d81f718162d340348b84818b04b45ab8129018900360948425025a2d5c1388551001a032c271803b011e108a065c00d04e2032c24d808f0252043c0e68b348197003409480c31b6e019459a8017011e048452887ee801b04b45ab8271025210945c080c301962cd435784af00ca005c00d811f09662fe423981bb001a14f2259cb87099622645c144af970e04a42128b810196)))) (q (q (q (ReplayFast.packedGroup 6 0x30c03a8299009e176c24b8053046a1a5c4dc803f0fea0f3a027c29912a500c60038b35005e00445b58b8d00622de4037804f00e601d620b823480e72b9c14c825501860b0c14c825516d6176c040805384aa023c677879c809f001c59a802f00222dac5c6803116f2003438d8ab7082e013c15e82b900a61e64148808116ed013e006871b156e105c0038b35005e00445b58b8d00622de406187810946013c5c18585087a2e14685899500f5014e006871b156e023c20b8b6b000e2cd401782bd05721e640408b7700a615a40f2824b13c1014e13e87e68063097414585d28023001c59a802f1402012c0088ab7082e08a45bc8031171a0a2c2e988af04aa09644c1896f16ee29fc12f403180222adc1148b79015e001c59a802f018611dc018865900e6096467d8b76806311dc0088ab70452109420b80c300a600c40fa80750956129406b832c80eb11dc5bc80c3014e0a941558b7716fe09643cc837b03722d5a018c477082e030c04c8075079e115c01840758186105c04c800700e9026622a84a50a4a0f3a018c417000e27fc5008641006201d64e98d13113a2e0c1a28c91171100c6047841700960f3c01883d50042305c2c9836302c9014e03b847700222adc1148b79015e105c0038b35005e2d34066805304aa079c0398661115e1ac41598099050a05545bb833b16620562029c007166a2d3436d8011156e08a45bc80af011e105c025802f001a014c21e80750cba19cc3838bd50992162c2b485ac80a7023c0ea84770452109420b804b01860be418784a50b6e07ac16989d507a227941c78b851b4e2e0c5d184e5068a2e24156880b092900460038b35005e0034029818d0e4e10f4326864f0db6320467e8b790096001c59a800d02262e3408a85b31706056c1c38011192a370208acb8d0aea092c5c28115170610441c7847305d2300208ac38d02b5044e0618d5481ef0e4464e8c0a81d7112444440dd800e2cd40b980cd0c9a193c03b865b02ae001c59a8173018606ac0d48b8916fe11ec5148d150375019e0038b3502de03340068b8700ce1d4c55b80db80d22e0206ac0c3195611c40038b350cf6179c06a8b7919e20a7426a40d58346003405a81b481170a7c155847d16f101a61c8803f082e3282033c007166a02c45ce832f17122e045d08bf51706140420283e6806f14045fa4033800e2cd4066846b001a139c532850117ea2e04016c7051ada1d4a003c0331706019c5c0800713fe2804239808b006e149434084db0be618046e883e3156e0fec0168100806f033c0338b81170e00dc6638ab7081601a2045c033170611cc0678067006e001c4ff8a0101aa022c1f88c250d0213a466380da811700cc5c18067006e001c1cc89fd011503560198b8300ce2e0401b80070186124424d82870c522c2406a8397170a10fc46440d580662e0c20a80cf13fe280406a86010bea036e325823481ab00cc5c180c3006e001c24882871612194c3488473001a03545ab8643169a25d406d84eb04e61d1c30d84c681b7001c0678d77006e154c06ac13b0a9e15443fc40cb851a2e1a064c08f021501a601b8007001a030c5008727161231940348286813700b45d24033800e00cc292806709b603544f7868109922e045c383fd006e00340618b4b1a622d5c5a68121027a2adc01680b100ae193c329869d0d2222b4321843d04e101a606d8dbe806700cc003849100ce125c5c38b8107fa22ba019cb8700ce2e041fe8037001a030c1438b0900662e1421f8cc7156e1e0c393812d0c9a13943678b4b0e9606b45ab4033818600dc1438b09170e019c5c083fd006e001c0068cc7156e1c9c32686db0e0a2e242a78b9116ae03240194067800e019c28e809b170601a4065409b800e019c29384d90c7e18ec0248037071e033c1eb8dbd0136214a034c06709b2065401b80c300ce117c5848b87000e003409684e70a9a2e22033cb87006e001c00680c300d22e0c02886c91612019c1258b8508ca03740b58ab70e4e02ac096864d0ca613942738691171211d42a78b57131e190c5a68115014e0db4141841d16fd03760348b8301c62e1a04dc1ef0225022e047882680d301a455b84130092030c646406980d22c240678049006e00344ff8a0100a6344c600861901d6135c045843d150a07f412a82b70469022e0678037082203ac26b8c011a2618642398049018628042d984a7059e29fa034c0370d9101763648b08806f01a45c0805d161206245ab8185169a068c0b6800d006e2adc01680b1036a1a3c32880570087102c5c3403780ba2c2402080c3006e1054646403780ba2c24020800701862e0c01b8491191900de0348b8107122e1c1fe805d161206245ab8185169a068c0c9804102da001c00680c313fe280404580370e92301c5c4809b07c100de12a800d13fe28045bc80b5036a1a3c66786930e0a2e240218c0716d609b401b8b771716072c3ad406980ba2c240c48b57030a2d340d1804102da001c0618459031601a41df8ab680d32e0c00680b1036a1a3c348865100d22dac69180c5880a2e1a034ccdf08b227fc5008dc704d6010c5bc8b7704de057a02ec0dd169a061c0348b57018a2adc02e8b810092001c5c380ab02da003406180f703162e0c20287270c9e194c32d8691036a2e740d28b8916fe11d451486a303772ddc30a8b788317) (ReplayFast.packedGroup 6 0x5b40ba8267161100be0618289051600465bf86231719003e017800f156e00445c3403181860a0c0538477171a0a5c148834d16fd0046058804d00662e140048467034e01b400680c300a604441ef400f805e00cc5c2800908ce001c59a8b870022003c1ac8b4c801f109401f800f07f60024298803313fe280406b8031170611cc1c78d13184a008c32a84e91672091a018cb8701c6003a008c4e509ce344c5c1400f970e00bc00481a7000e2cd40068039156e00fc20b800f036a02b458484590726004466f400f8d1a196c0078459000e2cd400481a7005e00e455b841719be00fc1c9801180662e2c1188087057628ec23989e104821614455400f805e2c240088007166a26140178b6b00622d64007403980522e946748620805f001c59a816d02ea0172004c033170a00242348b8d08c6030c04580a6801f021c5bc4009971200245c6848300aa2dfc06180a7053e0162004c05516fe06945c38b8900662e140368007166a171414b80091702003c584802f015a00e40288ba117060e34236835f00b30dec5bc4051809a014201cc00917022e1c5c48ba101c62e0a007c00917022e2406189ff140200e41fd847519be1b2422c800e807301545bf8297034a2e1c0198b8500da001c59a8039156e013401480b100a3319c5d2403980122e045c480c313fe280423a8cdf0d92116420b800f86c6054c60384a4801301545bf8297034a2e1c0198b8500da001c59a800d0746132c0338ab7001e00240288b8300722c240658059087a25e443584150ead01660198b850716001c59a8035001a0eb436886d70d9e053c21380e90a0205b40b78d31169900e621f87e4801f2e1c1468033170a01b45c3805516fe069414b8067156e001c59a84cb07462e2400780ad016a2c245bc80390e922e2c02c86d10db617245c1841504521cec5b5857f09c6224a02cc033170a0e2c0038b35099600d41d883ad0ad610f40a88b6a801f00cc5c2806d034a0a5c0338ab70716001c59a84cb006a003466a8d330ce61b5467383ad087a10fc584803912f202dc0b6825506f61d4c5bc800f147601645bb4067809a102c0588c67013501565c38b89035e00cc5c28007018611d45148b7700aa2e041c58067156e052c026840b0162026c32686510d9e202c5c6806b0e3e068c2808b4d18d2035c1b6811e80cf2e24061806710162e32034c0cd1699019e02a8b89018611d451486a316ee0a440198b850b5e17140038b35170e2e042658b8b0812019c5c18415115e25bc271889480cf17242c1868880ab2e24061847514522ddc5c38033170a2e845c1838d1716100c40586a3171a27845be85850d12287a008c011171500de4bc8ad5016d00ce0038037161200cc01c805500ce2e04228841301ed019e039816d00aa0e5c23c8067169a01a45c481ab000e2cd4066803716122e1c00687530cde01dc0ab8501089e10ca039c037161200cc01c80c3195d015601b8b09006600e40618caf00d22e245c38b830066001c59a8067169a0334006816d005a036a019c0691712019c5a6803716122e1c20d8ab700aa01d45c1840500e605b4019407389ce001c59a800d0d922e0426580ae80d301a401b844f161101a6034801b1a8501a661e8b810a1a11ec0038b3500ce2d34066803716122e1c00680c313fe2804044816d0ea619bc03b806916ae064421b801d17ca14040ab8093035219c45bf8ab710b60662034c007166a2e1c0338b4d019a00343a9867300d1019e01b8b09018611c4227806702da01ca033c0c3006e2c24227847100ce01ce044801b0869019e01b8b0900ce2e242278471170e06045ab8435000e2cd4006838707220e5c5c08b8309960ff4273809680cf14440e44037800e01bc01b8b5700e62e240338b4d0a222e44634835d12fe32f2033c03716ae001c59a8175170e03340d180690ce60fcc0338b810d1a2fd4652873680d31a3c06a4037970e001c59a800d00d22adc055808117061014393807b169a05cc19780dd006e2e0203dc069156e00345c380811706101439386530d4e106c03d8b89000e2cd42888bf5055a2e042728a268103106c034807b17122adc5c38081169a153c65e40818156001c59a8173065e03ac5c0406980d210540404069970601a45c38007166a0034061814100ca005c01f8121170227646da406997062e1c0038b35001a0fec0348b81099602645c484e7015f0de4382409982821a6a040c141170e001c59a800d018627fc500866b13da019451b84e9007e2dac0478d3f0c4e137c5c0880d09961dbc3b2877d14b6078c2268761103e3022039c41b00f6001c59a802f170e003405681a702ea217c0da843d00d21a3c5c08ccf00e501ee55b80ab00a901d603a8b57018627fc500844f00f6105455b80b3031e2de203dc44f18160e5c23c866b1b361294645898b0e7a05dc4fb4075815a36ec5844055970a2e1c0038b35156e00a400680c308e2015403d84a507f6015c32686db049601d45c3407b800e2cd4014800d018610f4227844916122e04205818d02da05d40e18b5680ab2e1c55b80550922112424b8b81081622ba02acb87000e2cd455b8029001a015432686db049601d65c080738e0a22245c14053800e2cd4014800d08e211cc5c28b83080a139c1578056809f103c5c34031809e00c45c5404f96d609745bc806f15ce)) (q (ReplayFast.packedGroup 6 0x16dc114808f006608ac314802f005a154c2928add03ea125c05b88dd1a1e17742e2821f199a209c06989c70e1234b44608c7f1202155408c8117125e07a401c800f0cc60a4c1e28037106e10ec40a4037849e0e94279838316c9003e01b800e80731f543e087a10f8e1edc38a87a4806f00dc2c389bf15c22d6a01bcb55069e2d7a019c49b05de109468e402f893634642db88dd011e125c30382b10a7e060c2c08d0f005e1774250854d10160fd4019811d02ce010c1854033805e14fc2db84a10bba029c2e682b103062374047892f07b600cc01b883b1266242c3ed885911ce156c1bf40378db20b4a019c2b10b6e00bc2ee84a10a7e029c154808f0d7100be29f87c2805b153c2db8497163600b42db8607181200bc366809f0bb900b62db848f005a1f0c2ee402d9b0a125c31f849b0b6e00dc016808f006a00ca016c02d03ea00e424d804d011e0d92026c035030500e625085b70c0e24c40de40378b2e013201acc450562185c63a8124805b16dc4f1808f092e00b40dc854f093606bc01a814d006e165c01c404f8abe15f2026cb1b0f6500e641d88cb0fb622c41a088e70d06039c1d286b50df629dc173805f10b100de2db802d037200d424b849b021a059c00b87f4806b00b469281b9006a00ce019883a806b15442a7848f092e145c26281f6806724bc2a8854f0936125c0dc86c7121624cc46587db0842156c01983db10b20dfc473851b0b5100ce02f811b1a4e02a40a18bb4805f181c2db898b092e123c2a883f4805b126c0c184a1037900ae3da8861102e32e445040118022103c2028bce802328bc5664009805616e401680090a4218ac0b0835d0c8217b438c4009806e00d4016802b0c5614842dc802f006600242ea842f00720042021c36d0fed00e60e88d0e806b00dc0158033005a18ac29085b9005e002424b8489006a13b44194037805a00ac31585210b7200bc019800900fa1b8c01ac5b909261bbc65b8460806716e4015802d03d6343c0fd8821073a00b40fd85b9160e0cb40b1899f06ae10bc3e18498806317b41a48640805b00b415c8878805b00ac2dc802d0066148401884970bba21e41548231046626642308219066e2462019c16100662c4a018c02d0c5614842dc802f085e01f42888011806201f42dc85f506ae1f0c01a80110bb900d62dc88790f86360a019c6390bda0d52018cc450b6900be3058c72805b00ac2dc8d0f049221e2015c52106b618ac61885b4805304a4010c7cf05c5003661480d08013008400d8202800f003c016800708222e02003c00f07f6001c59a802f156e00a400680090c9e016a004c007166a2e1c265800d005e2adc0198b850716003c01483fb171600ac5b5800916ae030c34e8c81075a10f421f8b0908a605b40c080690ea5003e0178ab700622e04021800f00622e040168007166a2e1c4ec84cb09de312444b400f80122d5c01a800f1712153c649403580620cc2007c007166a00bc55b8029020200cc5c28467001e00b401a83f1003e00c45c0838b00122d5c006864d0d9e109c1938501169a059c45281b90ee5003e016803507e2006c0188b8100662e1406189ff140210f421f800f161100d6239802c806300b46898b8b005e2adc0278a51116100be0048b5704122e1c016841508e600245ab8033000e2cd40068b81099600bc0a081bf10c630a4357895f16121d746988173169900be0048b570282001c4358b35170e2e04265802d082a0034146876e805b00245ab8007166a0034016802f006205042128b81170e21ac265877914a21dfa018cb83156e03140038b35005200b40198b85170600346d1402f805a2e0c0048b5700662e140038b35001a2e1c0178141156e04b42028b0917461b243708b810d4e289a017c00908962d5a016cb83170e139c5c4802d170607145c3402d8012153c5ab4011890622d2007c473001e1f140448a450af5003e22e815313d100260198b85001e2e040048007166a2e1c265802f169a00b4280801101ae34c4435828d001214c40d788911aee154a008c033170a01b40078b810012119c0d3801100ce2adc0038b3509960e2c00683fb082a0f845c1402d80662e14036800f1702002423381a700222e1c0338ab7000e2cd4265800d006a1c0c01883fb005a13f2018cb87006a1c0c0038b3500662e14004800f170200bc5a6806d08ce069c0088067156e132c1c5800d018627fc5008037069613f438983fd19f22e0c2138473087a10fc01840378a6200cc4ff8a0109ca139c50c8b8308e61f441fb8399144234dc2e18168806b00cc5c2806d001e2e040048467034e00440338ab70716030c4ff8a010db61b3c3888705084e0d2c5c1843d087e00b423980318f8a129c01b8b08805f03340b7850307e62f7c378402d882a00ba008c01105060024016802f868a2e0a016c0c30c8d004604a800f00222adc0168ab7170206bc0038b35001a2e1c0a584cb08161dc4357876e805b001c59a800f170200d400683fb00ae194c3538a27170d00460198b85001e2e041c58009000e2cd4006801107f610545c18849170d00460178b790506003c5c080090a6200cc0038b35002203345a680310d1631a44ba8b83107222741fe8b868023030c0168b77051e0a44008402d805e2de4141800f170200240038b35001a1a2c5c18039005a2e1a01cc007166a) (ReplayFast.packedGroup 6 0x6c30e84b70c12074c08e8a2280372764627804700e5006601e8019002a01b40ef80410c3a017c25b8609003a01a4113807b03ae18bc00d83b904f617e440e4069803a006400a806d03be010430e805f096e182403481d70c5e006c113827b0bba092c4094069803a00f4296811b002a010430e84b70c121a046b38afb00f20624189822700d20d1c1cf819d08dd01a63748732803b00f400a806d096e14b441786090c3a010408d801d03a600640eb8d74807b006408d801500da077c020861d096e182401e819f03ae023c05c403d8c3a023c12981c1003a08ac02e8644803b18b402f803d0ccd006e52c822b0c49006600a81f3003205dc518801b0c1200640ef817700ea190200dc11b0a5a01cc25b80410c120064510806d07a6276200cc05f002a046c25b8631105e006400d801f003a199c10e801502360064385801a803b087c6a7401b8bee187400d85f70c3a017c0518a370cce0c342cf401b9b3e231a00cc3ed096e0054318882f0bee010430e849f03ce0bfa00ac11b002a006c62783b3096e0c7c00c80f30046083425b80150036313c00e8a9107d2104c097401d885612dc00a801b03be219c00c8c4f07660c7c07980230c12187461e82bf03ba0dc449a401b802a006425b801b12e201ca00dc015003201b402086310a4a147c5fb801b011e0f9200dcbfb07d50066433806d008218740bb84b70c12274c03489d913862ff431d8631078604744848018802b00540ef817706ee24d200ac177003628c400a84b70036085c03681df02ee18b403b807c803705dc020801514e601b40ef861d096e182404085bb0106359c270863111622fdc00c801b073624f4035805d0039020e04085bb002a01b40ef804102ee1ea4041862d00fa03c403b40838c3a18241838bf68103005453984a280fb05dc25b862f0c621894270803f00d5005600a81df00e900560bb806d0082187402f84b70c12047403d804900d6005439c83d3004607740428072802b18ac00a8391175d01de03b827a802b199c67a801480f71a040ef891880e70474064406d8b7e10e40fa811d04d215fa00cc567033e0064191404183be046c0208073020a0b5c0368d7480ef16ec15e806b10b9010603982cd05b20b5c16a8177021619fc020869f126901ce4ec806d8bf605dc304806d0b760bcc03685bb02ee35e4039817702d201dc296819a80ef01dc03d82d705b201f4011838f076e12dc044861d184e13c2036c06d126901de03d82d705b2008c1d9811b076e17ec13482cd096e1824292807705ed01f603982d5059a05f42998c0504a501ee16b82d500f501ce16b82d500e601ee03d8177096e17040418217008e09fa03dc01b02ee12dc4b8863b0a5a03c414a89d90cfe07e2039c2d905ae0b342fd81770c1228c4011807314e61a04292811b062e07641348077885a2a1a039c2d70bf605dc51880730b7616fc08d81c1005e068449a40758b7624d2039c5fb02ee28c416a8d81120627043cf8cd7011901b618481da80d730a4060806480d30ecc4ec406794e6246202ec2c10f15016e3ac88f8808b0f3c1ea80451135016606c892a80af003c49a40558c7a18cc6c081c10c7e1da2029c9df0f8d01460478338803b09d400e404d80be1eaa01ec03d01f1010e131822f0bb900e62db8200806f017c402402f896e0c92016c9671506100453a402b8ec61f7407287f2803b2da45b38401156900462938592801f126c00785b7092e00bc0088da712be007450c40118b6e3534008401d801e16dc24b801d0c0e262c016808f11ba14d458f802b1a1e27dc250848f1636010c1b6895f02c6029c3e18211006e25b40118265104e204401c87ef065621343c240398666000201bc57f0aee157c4fc4033963e060a00ec00f092e007424d8033030500be25c89d48023125c684400f805e00b468d849b001e004424b8c3500670ac42d54011801e16dc2568576801f00bc0168a09006e00b4017849b0022014424b8039011e043c3f7800f006601340d887ef021e2caa019c033026e34c459685031639003e008808f0fde043c028800f093600bc5568aab006634c42818aa680a316dc24b8b1b011e0044007802f005a014468d810f0fde2aa2028c5b7092e2c6c0478011005e00b40288d1b021e1fbc5944051892e00bc008808f0b6e2c6c3ca802d025604dc68d810f168901363ea87c708421eda01cc1cf0f2100de017802d1a3500ce3c388d309f22282015c08f054500462db8011005600bc24d801b0aba240469a802d0aa6005c292800f092e00cc68e897b12c900ce0fd8010805724142bc40118b6e00cc2bb8497005e00b42a9852509360f441c78d010fea07842508529011218fc58d800f011e07d463a87091a1e052c698831b19320cac2ee862306a600ac2918a5500221f543e387b708422f42015c369005500ce017802d0aa614a424b85250b6e126c3fa800f0aaa17c42af855d0aea3114480880f1a6a00cc047832b107e225c45087b5102e03f41bf403394860bc40a5400f893600bc24b802d0b6e181c00785791a3a17dc2ff85f1007e346c48d400f805e00b418085b70452128446e81f51a1e125c05b822b0c52023c2ee8677005a2b740078d3100661e4c69887d50f8e1edc311842106a62d445c78bad067a1eba019cd3100be188c3f487a1063a1e92007c49b007a))) (q (q (ReplayFast.packedGroup 6 0xf62015c5bb00560d6c01381090ad901a625c800a80cf144c00540658a52009c49a406389e6011202cc2e10099001600289188087078c1754001800223b201ec00100b100ee000898a806f00040d9402f8002293a016c00105bd00ae0008930804f00044884019800219f2008c00119850036000882f056d002e01a890a80130e9c033400787520112002c0110003021400280070456001c002800d000208940054001801200040028063036e1394302807b126900360008415000900260008007000a002411284150017283454b85e90bca18140168a7c8013181400c87950002001c00286070bd21824112800d00160024013899b0ad6236c48684f5093623cc68385ce804f0014304803a8013001431b86390c1218d4004400d884a0012005c0050c1200ec4d14001800a001c0a28027000e001400586370c721814304860b045630a400687ef0106089410c8000804f001c002800b0c72181430486350c1602fc0a4822b142a0194614803f050200040158d610079000631a800b0c720a0431b86070c0a111c4cd899d134600042b5825d1005006600381450009002601d8446800f002400380190c0a184c0134019800a182c30286090796011400c8607079e00bc4eb8a1500fd00be00583811469009e00386050c1600da004c007004e01d2003c007001200140318a53000a1814304860b038e139425d802e804f018c0024007800a17a42f286050012105452b8a4d004e001c016c59f00e5009e00482a909390026002804514ae0024525803f00d229342018a528013295c022840914a50016492806b000a00b40138925092e01b2002c009008a0014013402d8012010c0228027080a00b2002c40f000900b604086090c0a20345a0860b09d6269409f80371499009e00489250c0a182c03e8027092e020449d813f006e2542013c0450c0e181430483cf1152255a004c9610086002401387e314e1009e01680448013011430386090012009a036c0450c0e1824013c3cf17b100260228bd914fa181c3048319087a010c492800b0c6e17ac51e8497089211640598a8b131a009c5fd850100121dec3a5816d0741010e49286070c1201e403b804500862f643ec83ce808701dc0228079124a181c3048043092e0f3c036404380ee011403c806d00ee002c30386390c120e3c57486ef0086365c4fa8081133502160058b271249020e304860b027e043a040c6050c122d0427281b680ff29c44d184f3036d006630386050c12182c00c407980f2258403ec00b129a249431c86050c1218d4305807b09ca06dc49d80cf19b628b449b8281128209743ff8af300cd01ee3028609038e126c16d407980f2258c31b86050c12050c09f89610aa624ec0db88d909ca139c2658b411b1a256203cc6370c0a182c4a8807500f213940db893b0276154c01b407992a2017c4b1807910ca24ea03cc92512c2285c4a8805f00ea002c31a80df036e052c09384e7018e007c4ac80a71b060fe201ec00b007a26044bb825712f9001623986370c7218d4022807d000a01a42728049036e111a039c587125d01a6303860908221cfa005c06902e2002c03c806900ee181c2f485e50c0a167c2ec827a801701e4034800b00ee01140398595044619e203cc0790016088c4b3407980d2002c03b807300f228e44b38a83045a295c03b804500e61814305807b078901e6034829f001617a42f2859f12ce120410240698102002c03b80450c1201a410d8223044201fc4b3895100f2017c123829a80d3020403b80731a4e02043028069140e24ba034c069045a0204302860b15062a845098a570b120c82034c081001601dc0398605125e349c03440818bd217942cd844300ff18d40398077001618dc30386050c12088c10d896b12ce250403f8147079e0b744ab407f801601cc03b866b12ba181c3028d95181e255c4a4856b0b5e247a005c081001611cc15d400b810201dc03986350c6e01fc0a3806f001501fe303860900ee0f3c03f408180ee01140408a83080a2a5a040c077008a103c2038a7c801701dc039800b1a2601fe022806d80da01f6207840b14e901b6538802d881a2a5a005c00b00ee01140368cdf005a01e603c8a6b12b101e61ff840712ad01b64c88987080e24da005c223001617942f4859f00ee181c302806d00ee01144c88a8319be01e2005c22300ee01cc2f485e51a4e002c2cd407b87ba0c8203cca7507fa2a5a036c27b00da24ba03bcd930936249203ac0291b4101ce30289350bca17ac15c87c30d16362a036c2bd0016281a035c49b1b2501a64a289590b1225aa033c49b0089014e291836f00a2291c5248ad4808b00d445840438dde0112019c2b1163e30ba012cd7f0b0200942af81ed00fe1a92012c02506e61604021801703fe00ca021c025001e1604487862d0a5e1574052835b0bfe16fc4e2815d06aa010c24687f4804b15741ad85ff054216fc01240419396213c697403d807a096c12e8a1a807b279c12c89ea805f06dc4d04019924e0ea41e5401580ce006453d84d911d6246449a801502ee182456d82b4803b007453987ba803b314400a8c8480330ac400c81770f760ad449a401b81be03845fe80528033219c00a862d0c5618c447f8a9315ad005625b861d0082005408d80190036012c00e85f7093e023c0f3802f04a1007602080150236) (ReplayFast.packedGroup 6 0x2c00980030022001c493800d003224d402986131196002424d800f0151006629680fb14c6082a00ac00b0006222a009c00b0006222c17d83610592249c40881e3002224cc17280830add0046047804c8017002c49a85bb000e003448c82bd0936123c05485050bb9003e33481e10031002e07689350fb620444658071000e249c48c806d0a4a0024007806912661564519850b04c21c8c20d83850d0e05e4005400f924e2464004801d1265001e49a8007011e20ec48c88e7002a003c02686f90e02249c36086bb0026222c00280031022004402140139232003c493801311f229bc4e48d171a221e543ed80df03c2078c4088923013a082a00ac919002623e400a8c36800f239c48c800f124e126c00340158936018a002c935000a246403d8026800b008c0a68933126a00ac00d892706b618b400a8ca904760014465855914ce246401d8735056a330408340158046053400d8927126624d400a8021059600140098cc111ce232c17e8c4717cd008649a835b0c5a0082011c93500560d6c1a9823b06a20b14630801b124e24cc2ac862d123200ec00282b500b6330446584211a91008615a89188037009449a40138076004c48c400d856201d4158800d004200344ec802d001a29cc2db8265079a006c1588029004604642db826513f1008e35b85610232008a014c18300a200a2006c02d056212dc0178037007200340c1800f09b60bd4014c7950052070402e800116bd003601882b1007200b400d800d008900e601788ff077603bc4fc8037866a033c01883cd15d900c647f802f803612dc31d84d9005e2bbc027856101fe3212017c0cf09b218ec02389c50aed00b619a802d13b62db41268561008e033c07a402d856201d2010ca731229006e58f801b003f015c48c401b83be01d200cc2e51265000e0018918802f0cac3ca4003811e0064493883b00b224d400b81e3119600541ae8037000600ec24d884c800714a449980bb00121e5412282e501be000c2f086af048610c200cc0150fad005e408801580ca2462009c00f124d00466b5883a801b014400c400380d2006a000c935001a000400b8127011e00041e689270792000c1d186d9002a021425b807d12e100060068dc5011e00842da80110c32004c00f85f70aba000200fcdc5001a16d400880130042186404783ef003e0f4c000870b054e35c200fc01100420fbc6e2800d0b6a004c00783bb1a4a02844fc83751ae200f2009c0210c3212dc00983bb0aba21a2009c62d096e008466587a907a616cc5028d59005e081c1f785cd0bae26cc009807f0b4d004e316807d0062002a008c919001e00846e285b50f52332c6ac8933091e1494689892100060e8c008850f01be004c0b284868027003c49380271022232c3ed801d010205ea008c0211b8a16d448c800f0f52332c6ac8933124e1494689892100060e8c0088013004e00762ac881100da232c09a87da8027008468989211b8a16d448c800f0f52332c6ac8011124e24cc2ac808f001a0e8c02d883b00e623e446584b5088a1bcc2f1401180fa019a006c0031b8a023c0108197001a00441e383b70026046c0248060802700846e28197001a004410a8d130b3a173443c4011842a186c0098d131422167466e8ccb08ee173468180108027085438583d306523492006c215032e0f241e6896d003a07c43a140039b8a008400183c9001a065c10a808712da344c36c8742801b000c010800d1a26004c00ec59d0bb225b2009c003007e00840068d130096041400b8213002617cc2fe859908ee176411c80510dd62592006c01718a2047a001c021000608541078be1001a18643fd801f002726f4091400d8042000c10a8213007237140478013001a21e41e9400d801a081a009c0210006083c10a808f1a261fec00683950b3100362eb824b0026215401640039b8a008400185f30bfa12dc53c4003807214b46e2808708e60e3c6898c250b6600746288449084a000c00689a6810f3714010859d08ee1734681802119ba14b42e38103137a2d0c3a880f302450216499855910561f6c40888bb00e2078c0994081829a002a010c03500422462022c3c110d900ce06f806900fa1372010c0210066126c49a82b10e1e0c0c61786288067008424d85410936215a010c0210c5200cc387402180ae08fa00cc021084a199c0228019157e021c5db8473071e344c5ff808909d6346a00cc021084a199c02285250102021455d8473071e344c5ff8a730db212dc27582ff049600640338abd11c60cfa044c4b70db229cc2a7851b00320bfa022c6290f2a1494010842515862f04022813902622ee42a78b3b1a26146c5e184d7011e0124125817f177e019c2818b54808b10140224087880e0112042c4030089020e1ff80448103103c022407f8a02151a005c519001501f628f800a80f7147400540798c56002a024c04904a100e601a803880ef0e9c02240758076249a039c2c9058e20f2037c92f001e249c54d804480d7206c15a403b926a00ec035893314661c8c379806f001616d422288ca80df246424b891912be106c035803b126628cc39186f30882232a035c91905f601141d183a905d900ee49a893303c2246417d804500da20442dd81770076002c15e8279050208ec037806b092e232a036c1e306c100ae015891880d715642108a67074e)) (q (ReplayFast.packedGroup 3 0x2044499800306c203b449388cb111601dc11e4005811e20ec00880ed124e232c03b8009126a001449380ed119601dc00882c9000e26e417180030b62014c4998079001e108403740118006222a002c003011e20ec445808f009a03b449388cb00ee0014004c811047a24ca002c9350006001449380ed119601dc3ed8007001a23e416489330ab20b940f080090b8a158a004c2bd060a10ec11d806904ee02f414389970e89001615e85bb000e03b400582b50d7e024462f80408007023c41d804d0022001400180ed0012232a008c005102100260038927126a00240f180ed126600740198244801724641b080150592) (ReplayFast.packedGroup 2 0x1a801f123224d424d891901da002c4938007001a24d4001800506ce148c1b0805f00120af44b9806b056a123c00080110592232c03b837d001e0fdc00980171735000600380050006148c292823f032e000426d4013825206c402a8b688013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27794 : (runProg 6 (evenMask 217) (s27794,get4 s27794 0) p27794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h32 h64 h69 h75 h79 h84 h96 h104 h108 h116 h117 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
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
  have u63 := (R u64 (R u62 (R u32 Z3268 32) 62) 64)
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have u56 := (R u64 (R u62 (R u32 Z3279 32) 62) 64)
  have u48 := (R u64 (R u62 (R u32 Z3280 32) 62) 64)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s27794 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5297 u48 48) u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z910,Z6412,Z910,Z910⟩,Z1822,(R u121 Z2963 121)⟩,⟨⟨Z291,(R Z5577 u117 117),Z291,Z291⟩,⟨Z1128,Z6644,Z1128,Z1128⟩,(R u71 Z2022 71),Z3451⟩,⟨⟨Z482,(R (R Z5831 u63 63) u127 127),Z482,Z482⟩,⟨Z1340,Z6937,Z1340,Z1340⟩,Z2295,Z3715⟩,⟨⟨Z680,Z6058,Z680,Z680⟩,⟨(R u32 Z1623 32),Z7589,(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2613,(R (R Z4867 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5380 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1001 84),Z6460,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1879,(R (R (R Z3118 u108 108) u116 116) u128 128)⟩,⟨⟨(R u71 Z321 71),(R Z5685 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R Z6710 u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u104 Z2076 104),Z3519⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u79 79),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R u75 (R Z541 u67 67) 75) u79 79),(R (R u75 (R Z541 u67 67) 75) u79 79)⟩,⟨(R u32 Z1406 32),Z7059,(R u32 Z1406 32),(R u32 Z1406 32)⟩,(R u126 Z2382 126),Z3780⟩,⟨⟨Z704,Z6130,Z704,Z704⟩,⟨Z1706,(R Z7708 u108 108),Z1706,Z1706⟩,(R Z2664 u116 116),(R Z4950 u60 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5462 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,Z6524,Z1046,Z1046⟩,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R u71 Z366 71),(R (R Z5742 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1227 84),Z6845,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u121 Z2123 121),Z3589⟩,⟨⟨(R u75 Z577 75),Z5974,(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7145,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2438,Z3825⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z6268,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1752,(R (R Z7764 u108 108) u116 116),Z1752,Z1752⟩,(R u126 Z2818 126),(R Z5027 u60 60)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5530 u60 60),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6580,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z1975,Z3378⟩,⟨⟨Z452,(R (R Z5784 u60 60) u117 117),Z452,Z452⟩,⟨Z1288,Z6888,Z1288,Z1288⟩,Z2187,Z3647⟩,⟨⟨Z635,(R Z6014 u108 108),Z635,Z635⟩,⟨(R u126 Z1545 126),(R Z7457 u108 108),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 Z2542 121),Z4774⟩,⟨⟨Z864,(R Z6344 u116 116),Z864,Z864⟩,Z1788,(R u57 Z2947 57),Z5227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5306 u63 63) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z942 u20 20),Z6424,(R Z942 u20 20),(R Z942 u20 20)⟩,Z1832,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z295 u69 69),(R (R (R Z5585 u56 56) u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1137 7),Z6652,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u104 Z2059 104),Z3458⟩,⟨⟨Z486,(R (R (R Z5836 u56 56) u63 63) u127 127),Z486,Z486⟩,⟨(R u75 Z1370 75),Z6961,(R u75 Z1370 75),(R u75 Z1370 75)⟩,Z2326,Z3733⟩,⟨⟨Z689,Z6076,Z689,Z689⟩,⟨(R u1 Z1663 1),Z7594,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2632,(R (R Z4882 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5396 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1008 84),(R Z6480 u108 108),(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z1894,(R (R (R Z3123 u108 108) u116 116) u128 128)⟩,⟨⟨Z334,(R (R Z5697 u63 63) u127 127),Z334,Z334⟩,⟨(R u71 Z1174 71),Z6742,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u104 Z2080 104),Z3534⟩,⟨⟨Z546,(R (R Z5864 u60 60) u117 117),Z546,Z546⟩,⟨Z1424,Z7076,Z1424,Z1424⟩,(R u126 Z2390 126),Z3795⟩,⟨⟨(R u7 Z719 7),Z6160,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,(R (R Z7728 u108 108) u116 116),Z1726,Z1726⟩,(R (R Z2690 u20 20) u60 60),Z4971⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5486 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1060,Z6536,Z1060,Z1060⟩,(R u104 Z1951 104),Z3322⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5750 u56 56) u60 60),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u57 Z1242 57),Z6849,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2136,Z3609⟩,⟨⟨Z589,Z5982,Z589,Z589⟩,⟨Z1479,Z7297,Z1479,Z1479⟩,(R (R Z2452 u79 79) u127 127),Z3840⟩,⟨⟨(R u1 Z814 1),Z6292,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,(R Z7772 u108 108),Z1756,Z1756⟩,(R (R Z2850 u56 56) u63 63),(R (R Z5040 u48 48) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5541 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,Z6600,Z1107,Z1107⟩,(R u7 Z1993 7),Z3385⟩,⟨⟨Z462,Z5791,Z462,Z462⟩,⟨(R (R Z1313 u30 30) u58 58),Z6892,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u75 Z2230 75),Z3663⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z6024 u116 116),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u32 Z1554 32),(R Z7472 u116 116),(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2560,(R (R Z4798 u63 63) u127 127)⟩,⟨⟨(R u84 Z892 84),Z6356,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1796,(R u121 Z2951 121),Z5253⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5312 u60 60) u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z948 84),Z6440,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u104 Z1845 104),(R u57 Z3034 57)⟩,⟨⟨(R u7 Z302 7),(R Z5665 u48 48),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1145 7),(R Z6668 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u104 Z2067 104),Z3472⟩,⟨⟨Z490,(R (R (R Z5846 u48 48) u63 63) u127 127),Z490,Z490⟩,⟨(R u75 Z1379 75),Z6994,(R u75 Z1379 75),(R u75 Z1379 75)⟩,Z2336,Z3750⟩,⟨⟨Z693,(R Z6094 u116 116),Z693,Z693⟩,⟨(R u65 Z1692 65),(R Z7648 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2656,(R (R Z4899 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5410 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z6496,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,Z1902,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5707 u60 60) u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u32 Z1196 32),Z6785,(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R u57 Z2086 57),Z3550⟩,⟨⟨Z561,(R (R (R (R Z5870 u56 56) u63 63) u117 117) u127 127),Z561,Z561⟩,⟨(R u84 Z1434 84),(R Z7091 u108 108),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2401,Z3805⟩,⟨⟨(R u32 Z770 32),Z6236,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1736,(R Z7739 u116 116),Z1736,Z1736⟩,(R (R Z2740 u54 54) u61 61),Z4994⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5501 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1074 u69 69) u117 117),Z6548,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z1957,Z3353⟩,⟨⟨(R u65 Z418 65),(R (R Z5760 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R Z6859 u108 108),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2161 u46 46) u58 58),Z3632⟩,⟨⟨Z609,Z5990,Z609,Z609⟩,⟨Z1496,Z7356,Z1496,Z1496⟩,(R u104 Z2495 104),Z3868⟩,⟨⟨(R u65 Z843 65),Z6308,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1760,(R Z7783 u108 108),Z1760,Z1760⟩,(R (R Z2873 u117 117) u127 127),(R Z5047 u117 117)⟩⟩,⟨⟨⟨Z267,(R Z5549 u60 60),Z267,Z267⟩,⟨Z1118,(R Z6614 u108 108),Z1118,Z1118⟩,(R u104 (R u71 Z2007 71) 104),Z3413⟩,⟨⟨Z472,(R (R (R Z5801 u48 48) u63 63) u127 127),Z472,Z472⟩,⟨Z1322,(R Z6897 u108 108),Z1322,Z1322⟩,(R Z2236 u108 108),Z3674⟩,⟨⟨Z654,Z6032,Z654,Z654⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z7531,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,(R (R Z2585 u54 54) u58 58),(R Z4842 u48 48)⟩,⟨⟨(R u84 Z901 84),Z6376,(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z1813 u67 67),(R u121 Z2955 121),Z5271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5362 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z969 u67 67),Z6448,(R Z969 u67 67),(R Z969 u67 67)⟩,(R (R Z1868 u108 108) u116 116),(R u121 Z3058 121)⟩,⟨⟨(R u7 Z314 7),(R (R Z5671 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R (R Z6696 u108 108) u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u104 Z2072 104),Z3501⟩,⟨⟨(R u75 Z523 75),(R (R (R (R Z5852 u48 48) u60 60) u63 63) u127 127),(R u75 Z523 75),(R u75 Z523 75)⟩,⟨Z1389,(R Z7007 u116 116),Z1389,Z1389⟩,Z2346,Z3756⟩,⟨⟨Z700,Z6112,Z700,Z700⟩,⟨(R u65 Z1700 65),(R Z7663 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2660 u116 116),Z4925⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5416 u56 56) u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z6508,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R (R Z1922 u69 69) u117 117),(R u126 Z3206 126)⟩,⟨⟨(R u71 Z362 71),(R (R Z5731 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1215 84),(R Z6835 u108 108),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u121 Z2115 121),Z3569⟩,⟨⟨Z566,Z5956,Z566,Z566⟩,⟨(R Z1443 u96 96),(R Z7133 u108 108),(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R Z2427 u63 63),Z3821⟩,⟨⟨Z797,Z6252,Z797,Z797⟩,⟨Z1744,(R Z7752 u116 116),Z1744,Z1744⟩,(R u126 Z2812 126),(R (R Z5011 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5508 u60 60) u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1079,(R Z6564 u116 116),Z1079,Z1079⟩,(R u104 Z1963 104),Z3372⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R (R Z5773 u48 48) u63 63) u127 127),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u121 Z1277 121),(R (R Z6879 u108 108) u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2180,Z3641⟩,⟨⟨Z623,Z6002,Z623,Z623⟩,⟨(R u126 Z1533 126),(R Z7440 u108 108),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u57 Z2512 57),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u65 Z851 65),Z6320,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1764,(R (R Z7813 u108 108) u116 116),Z1764,Z1764⟩,(R u104 Z2914 104),(R (R (R Z5055 u56 56) u63 63) u127 127)⟩⟩,⟨⟨⟨Z271,(R Z5564 u60 60),Z271,Z271⟩,⟨Z1124,Z6628,Z1124,Z1124⟩,(R u71 Z2016 71),Z3443⟩,⟨⟨Z478,(R (R (R Z5816 u60 60) u63 63) u127 127),Z478,Z478⟩,⟨Z1336,Z6922,Z1336,Z1336⟩,Z2257,Z3707⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6048,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u32 Z1612 32),Z7578,(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R Z2608 u116 116),Z4859⟩,⟨⟨(R u84 Z905 84),Z6400,(R u84 Z905 84),(R u84 Z905 84)⟩,(R Z1817 u67 67),(R u121 Z2959 121),Z5286⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5301 u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z915,Z6416,Z915,Z915⟩,Z1826,(R u121 Z2964 121)⟩,⟨⟨Z292,(R Z5578 u56 56),Z292,Z292⟩,⟨Z1129,(R Z6646 u116 116),Z1129,Z1129⟩,(R u71 Z2023 71),Z3454⟩,⟨⟨Z483,(R (R Z5832 u56 56) u117 117),Z483,Z483⟩,⟨Z1341,Z6952,Z1341,Z1341⟩,Z2310,Z3725⟩,⟨⟨Z681,Z6060,Z681,Z681⟩,⟨(R u64 (R u32 Z1625 32) 64),Z7590,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,Z2619,(R Z4869 u48 48)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5381 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z1002 84),Z6464,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1885,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u71 Z322 71),(R (R Z5691 u48 48) u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R Z6712 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u104 Z2077 104),Z3521⟩,⟨⟨(R u75 (R Z543 u67 67) 75),(R (R Z5860 u56 56) u60 60),(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R (R Z1418 u20 20) u60 60),Z7071,(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,(R u126 Z2384 126),Z3782⟩,⟨⟨(R u7 Z707 7),Z6138,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R Z7714 u108 108),Z1712,Z1712⟩,Z2665,(R (R Z4951 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5463 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,(R Z6528 u116 116),Z1049,Z1049⟩,(R (R (R Z1948 u40 40) u46 46) u54 54),Z3318⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5745 u60 60),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1232 u96 96),(R Z6846 u116 116),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u121 Z2125 121),Z3593⟩,⟨⟨(R u75 Z578 75),Z5976,(R u75 Z578 75),(R u75 Z578 75)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7149,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2449 u79 79),Z3830⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z6272,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1753,(R Z7766 u116 116),Z1753,Z1753⟩,(R Z2821 u117 117),(R (R Z5028 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5531 u63 63) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1103,(R Z6588 u108 108),Z1103,Z1103⟩,Z1977,Z3380⟩,⟨⟨Z453,(R (R (R Z5785 u63 63) u117 117) u127 127),Z453,Z453⟩,⟨Z1290,Z6889,Z1290,Z1290⟩,(R Z2188 u108 108),Z3649⟩,⟨⟨Z644,Z6018,Z644,Z644⟩,⟨(R u126 Z1546 126),Z7461,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2547 121),(R Z4782 u60 60)⟩,⟨⟨Z882,Z6348,Z882,Z882⟩,Z1789,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5231 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5307 u56 56) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z943,Z6428,Z943,Z943⟩,Z1833,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z296 u69 69),(R (R (R Z5586 u60 60) u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1139 7),(R Z6658 u108 108),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u104 Z2061 104),Z3469⟩,⟨⟨Z487,(R (R (R Z5837 u60 60) u63 63) u127 127),Z487,Z487⟩,⟨(R u75 Z1373 75),Z6973,(R u75 Z1373 75),(R u75 Z1373 75)⟩,Z2330,Z3737⟩,⟨⟨Z690,Z6080,Z690,Z690⟩,⟨(R u1 Z1666 1),(R Z7595 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2651,(R (R Z4887 u48 48) u60 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5401 u48 48) u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1010 84),Z6484,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z1895,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u7 Z335 7),(R Z5698 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R Z6744 u108 108),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u104 Z2081 104),Z3545⟩,⟨⟨Z557,(R (R Z5866 u56 56) u60 60),Z557,Z557⟩,⟨(R u84 Z1428 84),(R Z7078 u108 108),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u126 Z2391 126),Z3799⟩,⟨⟨(R u7 Z720 7),(R Z6162 u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,Z7733,Z1729,Z1729⟩,(R (R (R Z2691 u20 20) u56 56) u60 60),(R Z4975 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5487 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1070 u69 69),Z6538,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u104 Z1952 104),Z3326⟩,⟨⟨Z387,(R (R (R Z5752 u60 60) u63 63) u127 127),Z387,Z387⟩,⟨(R u57 Z1248 57),(R Z6852 u108 108),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2151,Z3610⟩,⟨⟨(R Z598 u108 108),Z5984,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1484,Z7298,Z1484,Z1484⟩,(R (R Z2453 u79 79) u127 127),Z3854⟩,⟨⟨(R u1 Z817 1),Z6296,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,(R Z7774 u116 116),Z1757,Z1757⟩,Z2857,(R (R (R Z5041 u48 48) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5543,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z6602,Z1108,Z1108⟩,(R u7 Z1995 7),Z3386⟩,⟨⟨Z467,(R Z5794 u60 60),Z467,Z467⟩,⟨(R (R Z1314 u30 30) u58 58),Z6893,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R u75 Z2233 75),Z3666⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z6026,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R Z1579 u63 63),Z7491,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2576,(R Z4811 u60 60)⟩,⟨⟨(R u84 Z894 84),Z6358,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1799,(R u121 Z2952 121),(R (R Z5257 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5325 u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z950 84),(R Z6442 u116 116),(R u84 Z950 84),(R u84 Z950 84)⟩,Z1848,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z304 7),Z5666,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),Z6672,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u104 Z2068 104),Z3491⟩,⟨⟨Z491,(R (R (R (R Z5849 u48 48) u63 63) u117 117) u127 127),Z491,Z491⟩,⟨(R u75 Z1384 75),(R Z6997 u108 108),(R u75 Z1384 75),(R u75 Z1384 75)⟩,Z2342,Z3752⟩,⟨⟨Z695,(R Z6096 u116 116),Z695,Z695⟩,⟨(R u65 Z1694 65),Z7652,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2657,(R (R (R Z4900 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5411 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6500,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R Z1919 u69 69),(R u126 Z3199 126)⟩,⟨⟨(R u7 Z340 7),(R Z5715 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6786,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R u57 Z2089 57),Z3563⟩,⟨⟨Z562,(R (R (R (R Z5871 u60 60) u63 63) u117 117) u127 127),Z562,Z562⟩,⟨(R u84 Z1435 84),Z7092,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2423 u48 48),Z3806⟩,⟨⟨(R u32 Z775 32),Z6240,(R u32 Z775 32),(R u32 Z775 32)⟩,⟨Z1740,(R Z7744 u108 108),Z1740,Z1740⟩,(R (R Z2741 u54 54) u61 61),Z4996⟩⟩,⟨⟨⟨Z141,(R (R Z5504 u60 60) u117 117),Z141,Z141⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z6554 u108 108),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,Z1959,Z3355⟩,⟨⟨(R u65 Z421 65),(R Z5766 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R Z6861 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2162 u46 46) u58 58),Z3633⟩,⟨⟨Z615,Z5992,Z615,Z615⟩,⟨Z1497,(R Z7358 u108 108),Z1497,Z1497⟩,(R (R Z2503 u108 108) u128 128),Z3881⟩,⟨⟨(R u65 Z845 65),Z6312,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,(R (R Z7792 u108 108) u116 116),Z1761,Z1761⟩,(R (R Z2875 u117 117) u127 127),(R Z5049 u60 60)⟩⟩,⟨⟨⟨Z268,Z5560,Z268,Z268⟩,⟨Z1119,Z6620,Z1119,Z1119⟩,(R u104 (R u71 Z2010 71) 104),Z3415⟩,⟨⟨Z473,(R Z5805 u60 60),Z473,Z473⟩,⟨Z1326,Z6898,Z1326,Z1326⟩,Z2244,Z3675⟩,⟨⟨Z657,Z6040,Z657,Z657⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z7539,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,(R (R Z2586 u54 54) u58 58),(R (R Z4848 u63 63) u127 127)⟩,⟨⟨(R u84 Z902 84),Z6380,(R u84 Z902 84),(R u84 Z902 84)⟩,(R Z1814 u67 67),(R u121 Z2956 121),(R Z5275 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5371 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z997 84),Z6450,(R u84 Z997 84),(R u84 Z997 84)⟩,Z1871,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z315 7),(R Z5673 u48 48),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R Z6700 u108 108),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u104 Z2073 104),Z3503⟩,⟨⟨(R u75 Z529 75),(R Z5854 u56 56),(R u75 Z529 75),(R u75 Z529 75)⟩,⟨Z1394,Z7009,Z1394,Z1394⟩,Z2347,Z3763⟩,⟨⟨Z701,Z6114,Z701,Z701⟩,⟨(R u65 Z1701 65),Z7690,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2661 u116 116),(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5417 u60 60) u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,Z6512,Z1023,Z1023⟩,(R (R Z1923 u69 69) u117 117),(R u126 Z3207 126)⟩,⟨⟨(R u71 Z363 71),(R (R Z5736 u48 48) u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1220 84),Z6841,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u121 Z2117 121),Z3570⟩,⟨⟨(R u75 Z573 75),Z5958,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1447,(R Z7135 u116 116),Z1447,Z1447⟩,Z2428,Z3822⟩,⟨⟨Z799,Z6256,Z799,Z799⟩,⟨Z1746,Z7753,Z1746,Z1746⟩,(R u126 Z2813 126),(R Z5018 u56 56)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5524,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1082,Z6568,Z1082,Z1082⟩,(R u104 Z1965 104),Z3373⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z5777 u60 60),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u121 Z1279 121),Z6885,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2183 u108 108),Z3642⟩,⟨⟨Z625,Z6004,Z625,Z625⟩,⟨(R u126 Z1535 126),Z7446,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u57 Z2518 57),(R (R Z4709 u56 56) u117 117)⟩,⟨⟨(R u65 Z853 65),Z6324,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,(R (R Z7828 u108 108) u116 116),Z1765,Z1765⟩,(R u104 Z2920 104),(R (R (R Z5056 u60 60) u63 63) u127 127)⟩⟩,⟨⟨⟨Z272,(R (R Z5565 u63 63) u127 127),Z272,Z272⟩,⟨Z1125,Z6632,Z1125,Z1125⟩,(R u71 Z2018 71),Z3445⟩,⟨⟨Z479,(R Z5818 u48 48),Z479,Z479⟩,⟨Z1337,Z6923,Z1337,Z1337⟩,(R (R Z2263 u48 48) u60 60),Z3710⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6052,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 Z1614 32),(R Z7584 u108 108),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R Z2610 u116 116),(R Z4861 u48 48)⟩,⟨⟨(R u84 Z906 84),Z6404,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1818,(R u121 Z2960 121),(R Z5290 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5302 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z938 u20 20),Z6420,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1827,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z293,(R (R Z5580 u63 63) u127 127),Z293,Z293⟩,⟨(R u7 Z1132 7),(R Z6648 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u104 Z2057 104),Z3455⟩,⟨⟨Z484,(R (R Z5833 u60 60) u117 117),Z484,Z484⟩,⟨Z1346,(R Z6955 u108 108),Z1346,Z1346⟩,(R (R Z2318 u46 46) u61 61),Z3727⟩,⟨⟨Z683,Z6068,Z683,Z683⟩,⟨(R u64 (R u32 Z1626 32) 64),Z7591,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,Z2620,(R (R Z4875 u63 63) u127 127)⟩⟩,⟨⟨⟨Z35,(R Z5388 u60 60),Z35,Z35⟩,⟨(R u84 Z1004 84),Z6468,(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z1888,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5692 u48 48) u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),Z6713,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u104 Z2078 104),Z3522⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u79 79),(R (R (R Z5861 u56 56) u63 63) u127 127),(R (R u75 (R Z544 u67 67) 75) u79 79),(R (R u75 (R Z544 u67 67) 75) u79 79)⟩,⟨(R u84 Z1422 84),Z7072,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u126 Z2386 126),Z3783⟩,⟨⟨(R u7 Z713 7),Z6142,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,(R Z7719 u108 108),Z1723,Z1723⟩,Z2669,(R Z4964 u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5471 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1051,Z6532,Z1051,Z1051⟩,(R (R Z1949 u46 46) u54 54),Z3319⟩,⟨⟨(R u71 Z368 71),(R (R Z5748 u60 60) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,Z6847,Z1235,Z1235⟩,(R u121 Z2126 121),Z3594⟩,⟨⟨(R u75 Z580 75),Z5978,(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1475,(R Z7159 u108 108),Z1475,Z1475⟩,(R (R Z2450 u79 79) u127 127),Z3833⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z6284,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1754,(R Z7768 u116 116),Z1754,Z1754⟩,Z2825,(R Z5032 u117 117)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5537,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1104,Z6592,Z1104,Z1104⟩,(R u7 Z1990 7),Z3382⟩,⟨⟨Z456,(R (R (R Z5787 u56 56) u63 63) u127 127),Z456,Z456⟩,⟨(R (R Z1310 u30 30) u58 58),Z6890,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2189,Z3651⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z6020,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R Z1547 u96 96),(R Z7464 u108 108),(R Z1547 u96 96),(R Z1547 u96 96)⟩,(R u121 Z2548 121),Z4789⟩,⟨⟨(R Z887 u20 20),Z6352,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1790,(R u121 Z2949 121),(R (R Z5234 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5308 u60 60) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z945 84),(R Z6434 u108 108),(R u84 Z945 84),(R u84 Z945 84)⟩,Z1834,(R u57 Z3032 57)⟩,⟨⟨(R Z297 u69 69),(R Z5661 u60 60),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1141 7),(R Z6660 u108 108),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u104 Z2062 104),Z3470⟩,⟨⟨Z488,(R (R Z5841 u48 48) u60 60),Z488,Z488⟩,⟨(R u75 Z1375 75),Z6975,(R u75 Z1375 75),(R u75 Z1375 75)⟩,Z2332,Z3738⟩,⟨⟨Z691,(R Z6086 u108 108),Z691,Z691⟩,⟨(R u1 Z1672 1),Z7596,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2652,(R (R (R Z4888 u48 48) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5402 u48 48) u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1013 84),(R Z6488 u116 116),(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z1897,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u7 Z336 7),(R (R Z5705 u56 56) u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1177,Z6745,Z1177,Z1177⟩,(R u104 Z2082 104),Z3546⟩,⟨⟨Z559,(R (R (R Z5867 u56 56) u63 63) u127 127),Z559,Z559⟩,⟨(R u84 Z1429 84),Z7079,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u126 Z2393 126),Z3800⟩,⟨⟨(R u7 Z725 7),(R Z6164 u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1734,Z7735,Z1734,Z1734⟩,(R (R (R Z2692 u20 20) u56 56) u60 60),(R Z4976 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5492 u48 48) u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z6542,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u104 Z1953 104),Z3351⟩,⟨⟨(R u1 Z392 1),(R Z5754 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),(R Z6854 u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2157 u46 46) u58 58),Z3613⟩,⟨⟨Z599,Z5986,Z599,Z599⟩,⟨Z1487,Z7322,Z1487,Z1487⟩,(R u104 Z2482 104),Z3861⟩,⟨⟨(R u1 Z823 1),Z6300,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,(R Z7778 u108 108),Z1758,Z1758⟩,Z2858,(R Z5045 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5545,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,Z6604,Z1112,Z1112⟩,(R u7 Z1996 7),Z3388⟩,⟨⟨Z469,(R (R Z5795 u63 63) u127 127),Z469,Z469⟩,⟨Z1319,Z6894,Z1319,Z1319⟩,(R u75 Z2234 75),Z3668⟩,⟨⟨Z652,Z6028,Z652,Z652⟩,⟨Z1590,(R Z7527 u108 108),Z1590,Z1590⟩,(R (R Z2581 u54 54) u58 58),(R (R Z4825 u63 63) u127 127)⟩,⟨⟨Z897,Z6360,Z897,Z897⟩,Z1805,(R u121 Z2953 121),(R Z5266 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5338 u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z952 84),(R Z6444 u116 116),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u104 Z1851 104),(R u121 Z3047 121)⟩,⟨⟨(R u7 Z305 7),(R Z5668 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R Z6692 u108 108),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u104 Z2069 104),Z3498⟩,⟨⟨Z492,(R (R (R Z5850 u48 48) u56 56) u60 60),Z492,Z492⟩,⟨(R u75 Z1386 75),(R Z6999 u116 116),(R u75 Z1386 75),(R u75 Z1386 75)⟩,Z2344,Z3754⟩,⟨⟨Z696,Z6100,Z696,Z696⟩,⟨(R u65 Z1695 65),(R Z7656 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2658,(R (R (R Z4903 u60 60) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5413 u60 60) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z6502,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R (R Z1920 u69 69) u117 117),(R u126 Z3204 126)⟩,⟨⟨(R u7 Z342 7),(R (R Z5716 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1209 84),(R Z6791 u116 116),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u57 Z2095 57),Z3566⟩,⟨⟨Z563,(R (R (R (R Z5872 u56 56) u60 60) u63 63) u127 127),Z563,Z563⟩,⟨Z1436,Z7097,Z1436,Z1436⟩,(R (R Z2425 u48 48) u63 63),Z3808⟩,⟨⟨(R Z780 u48 48),Z6244,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1741,Z7748,Z1741,Z1741⟩,(R (R Z2744 u54 54) u61 61),(R Z5000 u60 60)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z5505 u63 63) u117 117) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1076,Z6560,Z1076,Z1076⟩,(R u104 Z1961 104),Z3357⟩,⟨⟨(R u65 Z422 65),(R (R Z5767 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),(R Z6865 u108 108),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2169,Z3635⟩,⟨⟨Z620,Z5996,Z620,Z620⟩,⟨Z1498,(R Z7360 u116 116),Z1498,Z1498⟩,Z2507,Z4197⟩,⟨⟨(R u65 Z847 65),Z6316,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1762,(R Z7799 u108 108),Z1762,Z1762⟩,(R (R Z2877 u117 117) u127 127),(R (R Z5052 u60 60) u117 117)⟩⟩,⟨⟨⟨Z269,Z5561,Z269,Z269⟩,⟨Z1121,(R Z6622 u116 116),Z1121,Z1121⟩,(R u104 (R u71 Z2012 71) 104),Z3417⟩,⟨⟨Z476,(R Z5809 u60 60),Z476,Z476⟩,⟨Z1328,(R Z6899 u116 116),Z1328,Z1328⟩,Z2246,Z3677⟩,⟨⟨Z663,Z6044,Z663,Z663⟩,⟨(R (R Z1605 u79 79) u127 127),Z7543,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,Z2596,Z4849⟩,⟨⟨(R u84 Z903 84),(R Z6386 u108 108),(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z1815 u67 67),(R u121 Z2957 121),(R (R Z5276 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5372 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z998 84),Z6452,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1873,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z316 7),(R (R Z5679 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R Z6704 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u104 Z2074 104),Z3505⟩,⟨⟨(R u75 Z535 75),(R Z5855 u60 60),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u32 Z1395 32),Z7053,(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u126 Z2377 126),Z3775⟩,⟨⟨Z702,Z6126,Z702,Z702⟩,⟨(R u65 Z1703 65),(R Z7693 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2662 u116 116),Z4940⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5429 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,(R Z6518 u108 108),Z1032,Z1032⟩,Z1924,(R u126 Z3208 126)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z5737 u48 48) u63 63) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u84 Z1221 84),Z6842,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u121 Z2119 121),Z3575⟩,⟨⟨(R u75 Z574 75),Z5968,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1461,Z7137,Z1461,Z1461⟩,Z2429,Z3823⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z6260,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1749,(R Z7755 u108 108),Z1749,Z1749⟩,(R u126 Z2815 126),(R Z5019 u60 60)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5527,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1088,Z6572,Z1088,Z1088⟩,(R u104 Z1966 104),Z3375⟩,⟨⟨(R u65 Z431 65),(R (R Z5778 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),Z6886,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2185 u108 108),Z3644⟩,⟨⟨Z631,Z6006,Z631,Z631⟩,⟨(R u126 Z1536 126),(R Z7449 u108 108),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2535 121),Z4741⟩,⟨⟨(R u65 Z854 65),Z6328,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1773,(R (R Z2926 u116 116) u128 128),(R Z5206 u60 60)⟩⟩,⟨⟨⟨Z288,(R (R (R Z5571 u48 48) u63 63) u127 127),Z288,Z288⟩,⟨Z1126,(R Z6638 u108 108),Z1126,Z1126⟩,(R u71 Z2019 71),Z3446⟩,⟨⟨Z480,(R (R (R Z5822 u48 48) u63 63) u127 127),Z480,Z480⟩,⟨Z1338,Z6935,Z1338,Z1338⟩,(R Z2264 u48 48),Z3712⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6054,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z7587,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,Z2611,Z4862⟩,⟨⟨Z908,Z6408,Z908,Z908⟩,Z1820,(R u121 Z2961 121),(R (R Z5291 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5305 u60 60),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z940 u20 20),Z6422,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1828,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z294 u69 69),(R (R (R Z5583 u63 63) u117 117) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1135 7),Z6650,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u104 Z2058 104),Z3456⟩,⟨⟨Z485,(R (R (R Z5834 u63 63) u117 117) u127 127),Z485,Z485⟩,⟨(R Z1364 u11 11),Z6956,(R Z1364 u11 11),(R Z1364 u11 11)⟩,(R (R Z2320 u46 46) u61 61),Z3729⟩,⟨⟨Z684,Z6074,Z684,Z684⟩,⟨Z1659,(R Z7593 u108 108),Z1659,Z1659⟩,Z2623,(R Z4881 u60 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5395 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1007 84),Z6472,(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z1893,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R Z5696 u60 60),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨(R u71 Z1172 71),Z6732,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u104 Z2079 104),Z3524⟩,⟨⟨(R (R u75 (R Z545 u67 67) 75) u79 79),(R (R (R Z5862 u60 60) u63 63) u127 127),(R (R u75 (R Z545 u67 67) 75) u79 79),(R (R u75 (R Z545 u67 67) 75) u79 79)⟩,⟨Z1423,Z7073,Z1423,Z1423⟩,(R u126 Z2388 126),Z3793⟩,⟨⟨(R u7 Z714 7),Z6148,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1724,(R Z7727 u108 108),Z1724,Z1724⟩,(R (R Z2689 u20 20) u56 56),Z4968⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5479 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1054,Z6534,Z1054,Z1054⟩,(R (R (R Z1950 u40 40) u46 46) u54 54),Z3320⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u57 Z1239 57),Z6848,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2128 121),Z3595⟩,⟨⟨Z583,Z5980,Z583,Z583⟩,⟨Z1476,Z7296,Z1476,Z1476⟩,(R (R Z2451 u79 79) u127 127),Z3837⟩,⟨⟨Z811,(R Z6288 u116 116),Z811,Z811⟩,⟨Z1755,Z7769,Z1755,Z1755⟩,(R Z2848 u56 56),(R Z5034 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5538 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z6596 u116 116),Z1105,Z1105⟩,(R u7 Z1992 7),Z3384⟩,⟨⟨Z459,(R (R (R Z5788 u60 60) u63 63) u127 127),Z459,Z459⟩,⟨(R (R Z1311 u30 30) u58 58),Z6891,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2194,Z3661⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z6022 u116 116),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1553,(R Z7466 u116 116),Z1553,Z1553⟩,(R Z2556 u117 117),(R Z4797 u60 60)⟩,⟨⟨(R u84 Z891 84),Z6354,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1791,(R u121 Z2950 121),Z5252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z947 84),(R Z6436 u108 108),(R u84 Z947 84),(R u84 Z947 84)⟩,Z1838,(R u57 Z3033 57)⟩,⟨⟨(R Z298 u69 69),(R (R Z5662 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1143 7),Z6664,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u104 Z2064 104),Z3471⟩,⟨⟨Z489,(R (R (R Z5842 u48 48) u63 63) u127 127),Z489,Z489⟩,⟨(R u75 Z1377 75),(R Z6988 u108 108),(R u75 Z1377 75),(R u75 Z1377 75)⟩,Z2334,Z3739⟩,⟨⟨Z692,Z6092,Z692,Z692⟩,⟨(R u65 Z1689 65),Z7646,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2655,(R Z4892 u60 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5407 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1017 84),Z6492,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z1899,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5706 u56 56) u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,Z6769,Z1182,Z1182⟩,Z2083,Z3547⟩,⟨⟨Z560,(R (R (R Z5868 u60 60) u63 63) u127 127),Z560,Z560⟩,⟨Z1430,Z7088,Z1430,Z1430⟩,(R u126 Z2394 126),Z3801⟩,⟨⟨Z758,Z6168,Z758,Z758⟩,⟨Z1735,(R Z7737 u108 108),Z1735,Z1735⟩,Z2735,(R Z4977 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5493 u48 48) u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1073 u69 69) u117 117),Z6544,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R u104 Z1954 104),Z3352⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z5759 u60 60),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u121 Z1268 121),Z6856,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2159 u46 46) u58 58),Z3620⟩,⟨⟨Z606,Z5988,Z606,Z606⟩,⟨Z1495,Z7355,Z1495,Z1495⟩,(R u104 Z2489 104),Z3866⟩,⟨⟨(R u65 Z840 65),Z6304,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1759,(R Z7780 u116 116),Z1759,Z1759⟩,(R (R Z2872 u117 117) u127 127),(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5547 u117 117),Z247,Z247⟩,⟨Z1114,Z6608,Z1114,Z1114⟩,(R u7 Z1997 7),Z3412⟩,⟨⟨Z470,(R (R Z5800 u48 48) u60 60),Z470,Z470⟩,⟨Z1320,Z6895,Z1320,Z1320⟩,(R u75 Z2235 75),Z3671⟩,⟨⟨Z653,Z6030,Z653,Z653⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z7529 u116 116),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,(R (R Z2582 u54 54) u58 58),Z4839⟩,⟨⟨Z899,Z6368,Z899,Z899⟩,Z1808,(R u121 Z2954 121),(R (R Z5267 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5361 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,Z6446,Z958,Z958⟩,(R u104 Z1857 104),(R u121 Z3048 121)⟩,⟨⟨(R u7 Z306 7),(R Z5670 u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),(R (R Z6694 u108 108) u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u104 Z2070 104),Z3500⟩,⟨⟨(R u75 Z522 75),(R (R (R (R Z5851 u48 48) u56 56) u63 63) u127 127),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u75 Z1387 75),Z7001,(R u75 Z1387 75),(R u75 Z1387 75)⟩,Z2345,Z3755⟩,⟨⟨Z699,Z6108,Z699,Z699⟩,⟨(R u65 Z1698 65),Z7661,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2659,Z4923⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6504,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R (R Z1921 u69 69) u117 117),(R u126 Z3205 126)⟩,⟨⟨(R u71 Z361 71),(R (R Z5724 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1212,Z6808,Z1212,Z1212⟩,(R u121 Z2112 121),Z3568⟩,⟨⟨Z564,Z5954,Z564,Z564⟩,⟨(R u84 Z1440 84),Z7118,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R (R Z2426 u48 48) u63 63),Z3809⟩,⟨⟨Z795,Z6248,Z795,Z795⟩,⟨Z1743,(R Z7750 u108 108),Z1743,Z1743⟩,(R u126 Z2809 126),(R Z5010 u60 60)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5507 u56 56) u63 63) u127 127),Z163,Z163⟩,⟨Z1077,(R Z6562 u116 116),Z1077,Z1077⟩,(R u104 Z1962 104),Z3359⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z5772 u48 48) u60 60),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u121 Z1276 121),(R Z6867 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2171,Z3637⟩,⟨⟨Z621,Z5998,Z621,Z621⟩,⟨Z1499,Z7413,Z1499,Z1499⟩,(R u57 Z2509 57),Z4473⟩,⟨⟨(R u65 Z849 65),Z6318,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,(R Z7801 u116 116),Z1763,Z1763⟩,(R u104 Z2907 104),(R (R (R Z5053 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨Z270,(R Z5562 u117 117),Z270,Z270⟩,⟨Z1123,(R Z6624 u116 116),Z1123,Z1123⟩,(R u104 (R u71 Z2013 71) 104),Z3441⟩,⟨⟨Z477,(R (R (R Z5815 u56 56) u63 63) u127 127),Z477,Z477⟩,⟨Z1331,Z6900,Z1331,Z1331⟩,Z2251,Z3679⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6046,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u32 Z1611 32),Z7568,(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R Z2607 u116 116),(R Z4857 u60 60)⟩,⟨⟨(R u84 Z904 84),(R Z6396 u116 116),(R u84 Z904 84),(R u84 Z904 84)⟩,(R Z1816 u67 67),(R u121 Z2958 121),(R (R Z5284 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5379 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z999 84),Z6456,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1876,(R Z3069 u127 127)⟩,⟨⟨(R u7 Z317 7),Z5682,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),Z6708,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u104 Z2075 104),Z3506⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u79 79),(R (R Z5858 u60 60) u117 117),(R (R u75 (R Z540 u67 67) 75) u79 79),(R (R u75 (R Z540 u67 67) 75) u79 79)⟩,⟨(R u32 Z1400 32),Z7058,(R u32 Z1400 32),(R u32 Z1400 32)⟩,(R u126 Z2380 126),Z3778⟩,⟨⟨Z703,Z6128,Z703,Z703⟩,⟨(R u65 Z1704 65),(R Z7701 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2663 u116 116),(R Z4949 u56 56)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5452 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,(R Z6520 u108 108),Z1044,Z1044⟩,Z1931,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z365 71),(R Z5741 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1224,(R Z6844 u108 108),Z1224,Z1224⟩,(R u121 Z2121 121),Z3585⟩,⟨⟨(R u75 Z575 75),Z5972,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7143 u116 116),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2432,Z3824⟩,⟨⟨(R Z806 u79 79),Z6264,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1750,(R Z7757 u116 116),Z1750,Z1750⟩,(R u126 Z2816 126),(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5529 u56 56),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6576,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z1968,Z3376⟩,⟨⟨Z440,(R Z5781 u60 60),Z440,Z440⟩,⟨Z1282,Z6887,Z1282,Z1282⟩,(R Z2186 u108 108),Z3645⟩,⟨⟨Z632,Z6008,Z632,Z632⟩,⟨(R u126 Z1544 126),(R Z7451 u116 116),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u121 Z2541 121),(R Z4749 u60 60)⟩,⟨⟨(R u65 Z856 65),Z6340,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1787,(R u57 Z2946 57),(R (R Z5207 u63 63) u127 127)⟩⟩,⟨⟨⟨Z290,(R Z5575 u60 60),Z290,Z290⟩,⟨Z1127,(R Z6640 u108 108),Z1127,Z1127⟩,(R u71 Z2021 71),Z3447⟩,⟨⟨Z481,(R Z5828 u117 117),Z481,Z481⟩,⟨Z1339,Z6936,Z1339,Z1339⟩,(R (R Z2267 u48 48) u60 60),Z3713⟩,⟨⟨Z679,Z6056,Z679,Z679⟩,⟨(R u64 (R u32 Z1616 32) 64),Z7588,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,(R Z2612 u116 116),(R Z4866 u60 60)⟩,⟨⟨Z909,Z6410,Z909,Z909⟩,Z1821,(R u121 Z2962 121),(R (R Z5296 u48 48) u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27794 ok27794)
