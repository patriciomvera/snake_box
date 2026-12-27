import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s14421 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 114354578456584) (lf 286725) (lf 286725)) (lf 98531217785703672605851654) (lf 2007261) (lf 963853891597418520)) (node (node (lf 5435957257) (lf 82465922514966) (lf 5435957257) (lf 5435957257)) (lf 62128917192781) (lf 3178821) (lf 963886874261880876)) (node (node (lf 102265051635850) (lf 122052099637286) (lf 102265051635850) (lf 102265051635850)) (lf 66526963769417) (lf 83572212875288) (lf 7896161336625625464904)) (node (lf 12550824083) (lf 9224444023324234498218) (lf 128652189614186) (lf 1053965465221333082))) (node (node (node (lf 1597587) (lf 122052099637256) (lf 1597587) (lf 1597587)) (lf 13960290500) (lf 3211529) (lf 1116976278525575192)) (node (node (lf 46732801187861) (lf 999881586957074454) (lf 46732801187861) (lf 46732801187861)) (lf 6107619411) (lf 3391829) (lf 8486457135990288580660)) (node (node (lf 6375596059) (lf 999913472794427448) (lf 6375596059) (lf 6375596059)) (lf 53332690034775) (lf 963870384875814966) (lf 1026930674659786824)) (node (lf 16510279858) (lf 131407344877774) (lf 9150287705672744402968) (lf 1117015861346893920))) (node (node (node (lf 319495) (lf 5682272791614206427148) (lf 319495) (lf 319495)) (lf 114912724082885) (lf 3227927) (lf 7896044218846057807900)) (node (node (lf 7822230220957683957892) (lf 8781415875692177211418) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 9003002017000365523092) (lf 3457381) (lf 1116991672091082804)) (node (node (lf 10846928735012479320070) (lf 130849266401350) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 123709958095056) (lf 102263910547514) (lf 963886876006727764)) (node (lf 69823216705591) (lf 2056371) (lf 7527091320773662916632) (lf 134700241190934))) (node (node (node (lf 42334217805837) (lf 81367618846740) (lf 42334217805837) (lf 42334217805837)) (lf 7449747535) (lf 3440941) (lf 1026906484464451612)) (node (node (lf 48929945346069) (lf 4161208358) (lf 48929945346069) (lf 48929945346069)) (lf 53332287348821) (lf 3252619) (lf 8486529194683838267446)) (node (lf 4228243499) (lf 1892455) (lf 136348770959450) (lf 117655261102166)) (node (lf 117111478853827) (lf 8523800631) (lf 9150485864056349065240) (lf 882787994900283400)))) (node (node (node (node (lf 548883) (lf 107756837699592) (lf 548883) (lf 548883)) (lf 44535120453701) (lf 8523604031) (lf 8634085116382599184408)) (node (node (lf 1812127763) (lf 82468070014998) (lf 1812127763) (lf 1812127763)) (lf 101553901350691461298454544) (lf 3211591) (lf 1117015860944044076)) (node (node (lf 156132597514260) (lf 5906087992) (lf 156132597514260) (lf 156132597514260)) (lf 103971162662587912732344344) (lf 1053928084040663068) (lf 954873080621727816)) (node (lf 1387137825643986964) (lf 15906726093) (lf 9329164400) (lf 136347495825498))) (node (node (node (lf 1409359877) (lf 666609713080860684) (lf 1409359877) (lf 1409359877)) (lf 99740291233317385788735498) (lf 3195149) (lf 954848888547016732)) (node (node (lf 117108525670547) (lf 936831191234428950) (lf 117108525670547) (lf 117108525670547)) (lf 14430134467) (lf 3359063) (lf 963869283820683316)) (node (node (lf 1286297) (lf 936856480001867844) (lf 1286297) (lf 1286297)) (lf 105785658228184424395685918) (lf 1008906381418037302) (lf 1053952272424058952)) (node (lf 31339772813337) (lf 974931) (lf 954846689523761176) (lf 1117018060370149476))) (node (node (node (lf 79791760533807327459983364) (lf 76969572335628) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 130306155323589) (lf 3522841) (lf 8412670146501176623132)) (node (node (lf 84023517546408279781031942) (lf 84667093467162) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 52232775720983) (lf 3408231) (lf 918834387998048310)) (node (lf 1400875) (lf 15772459235) (lf 1035937874518523976) (lf 8486511196778003169364)) (node (lf 5033730115) (lf 9224480056518695862450) (lf 8264961083723387158552) (lf 16442245176))) (node (node (node (lf 85771370446980) (lf 882786895388934164) (lf 85771370446980) (lf 85771370446980)) (lf 6375989319) (lf 3391797) (lf 1035913684658733084)) (node (node (lf 31337759285257) (lf 114354578456614) (lf 31337759285257) (lf 31337759285257)) (lf 53332287348809) (lf 3187075) (lf 1035927977370370102)) (node (lf 3691421747) (lf 135255904018658) (lf 123154362925152) (lf 1008923971792142422)) (node (lf 117111478853765) (lf 16712130775) (lf 7896161310237346398232) (lf 999881586956746760)))) (node (node (node (node (lf 1204357) (lf 1071964470836232200) (lf 1204357) (lf 1204357)) (lf 44535120453641) (lf 1040481) (lf 8486529178191163850776)) (node (node (lf 14161191059) (lf 8191120063133374562326) (lf 14161191059) (lf 14161191059)) (lf 1008921229322191048) (lf 3342663) (lf 136347898544172)) (node (node (lf 10537361549) (lf 107758045659192) (lf 10537361549) (lf 10537361549)) (lf 1558297154224275530) (lf 128652189450284) (lf 9150548940839411433544)) (node (lf 16376045716) (lf 69826572574827) (lf 6641530511643681980440) (lf 9150612004428334268512))) (node (node (node (lf 2483134469) (lf 666609714825691148) (lf 2483134469) (lf 2483134469)) (lf 8634004080183119200394) (lf 3211535) (lf 8412526031313100505116)) (node (node (lf 117108257235077) (lf 999881586957287446) (lf 117108257235077) (lf 117108257235077)) (lf 1531272257522516036) (lf 3359067) (lf 9150593965840568942644)) (node (node (lf 15033663640) (lf 936856480538820676) (lf 15033663640) (lf 15033663640)) (lf 15034212566) (lf 100064618856502) (lf 9150548943038434689100)) (node (lf 1405189058262892568) (lf 1666396739890462770) (lf 83571339788312) (lf 1117019159881777254))) (node (node (node (lf 221195) (lf 909804095509299212) (lf 221195) (lf 221195)) (lf 8707854109071898132676) (lf 3490077) (lf 954848891365916700)) (node (node (lf 819738705199775878) (lf 3758407716) (lf 819738705199775878) (lf 819738705199775878)) (lf 103367511432038939215151174) (lf 3457387) (lf 9150539923744552026166)) (node (lf 102266058326154) (lf 15772442787) (lf 1008923973335646294) (lf 1026937270790029396)) (node (lf 15235326147) (lf 2007221) (lf 7822257240352062128152) (lf 666609712007053320))) (node (node (node (lf 253969) (lf 999880487445397524) (lf 253969) (lf 253969)) (lf 14966989007) (lf 3522869) (lf 954862082686615596)) (node (node (lf 10330573028832560988180) (lf 5906087974) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 48934106505241) (lf 702645114081869848) (lf 1116992771602710582)) (node (lf 12282405043) (lf 2040037) (lf 123154363039840) (lf 1026938370301657174)) (node (lf 8412670172896167502018) (lf 16577650871) (lf 954846691403137048) (lf 5905874952)))) (node (node (node (node (lf 1597575) (lf 130849266253832) (lf 1597575) (lf 1597575)) (lf 48933166948361) (lf 3187075) (lf 1035911484695953432)) (node (node (lf 1220629) (lf 82469278122006) (lf 1220629) (lf 1220629)) (lf 123159329734856) (lf 3211601) (lf 7822320306140008218676)) (node (node (lf 121506572181645) (lf 122052099489848) (lf 121506572181645) (lf 121506572181645)) (lf 14832804045) (lf 1116991672963498036) (lf 1008916275210747976)) (node (lf 31339772698647) (lf 131407411994831) (lf 7895909108658213191704) (lf 1053965465624068192))) (node (node (node (lf 13221601413) (lf 7674512144379207122956) (lf 13221601413) (lf 13221601413)) (lf 44535388921925) (lf 3326223) (lf 810733703289798684)) (node (node (lf 6641530511650192507012) (lf 84666153746458) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 121510330671253) (lf 3514795) (lf 1035926877858742324)) (node (node (lf 12013887651) (lf 114355115524166) (lf 12013887651) (lf 12013887651)) (lf 1843297) (lf 1035930178205564986) (lf 112158642667596)) (node (lf 137451504287914) (lf 2007219) (lf 8486313005409049673752) (lf 136347898544240))) (node (node (node (lf 1269899) (lf 675621313871790100) (lf 1269899) (lf 1269899)) (lf 1695823) (lf 3309863) (lf 963856090620674076)) (node (node (lf 963870385950048390) (lf 5906153508) (lf 963870385950048390) (lf 963870385950048390)) (lf 1108007568553951382) (lf 3359091) (lf 963870384271835190)) (node (lf 24741897609229) (lf 1603336999258325028) (lf 117656804900950) (lf 1035944470984310868)) (node (lf 46734412161093) (lf 8121147479) (lf 7822320290746845429784) (lf 81368558239752))) (node (node (node (lf 1695879) (lf 81369766608916) (lf 1695879) (lf 1695879)) (lf 16040845519) (lf 3473723) (lf 100064014286892)) (node (node (lf 50031738724379) (lf 107758045659174) (lf 50031738724379) (lf 50031738724379)) (lf 53332287332377) (lf 954846693215076376) (lf 102263038017594)) (node (lf 12550856883) (lf 1925227) (lf 125353654730852) (lf 1035945570495938646)) (node (lf 8412670172895966150788) (lf 16712122612) (lf 8265105198911463276568) (lf 5905891336))))) (node (node (node (node (node (lf 548869) (lf 5906038792) (lf 548869) (lf 548869)) (lf 98531217821735768226848774) (lf 1941725) (lf 1008889885857890328)) (node (node (lf 1204243) (lf 82467130474518) (lf 1204243) (lf 1204243)) (lf 62128917192777) (lf 3195205) (lf 1035945568885194796)) (node (node (lf 837755303000948874) (lf 93462649569322) (lf 837755303000948874) (lf 837755303000948874)) (lf 53332287234073) (lf 810733704162213916) (lf 8265096218100487585864)) (node (lf 1482805) (lf 9224435015574619766954) (lf 136348502524016) (lf 123152819290202))) (node (node (node (lf 1597603) (lf 130849266401288) (lf 1597603) (lf 1597603)) (lf 1663051) (lf 3227913) (lf 83571340345368)) (node (node (lf 83417800140907063963435012) (lf 1071939182068744214) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 14430150867) (lf 3473749) (lf 954862084565925940)) (node (node (lf 4228112407) (lf 122052099637304) (lf 4228112407) (lf 4228112407)) (lf 69825498701915) (lf 963870385144250422) (lf 8634112164368642523208)) (node (lf 135252212596886) (lf 7584211025) (lf 702645113209454616) (lf 1035953266137808996))) (node (node (node (lf 581639) (lf 675616915825278988) (lf 581639) (lf 581639)) (lf 114912724082829) (lf 3277079) (lf 7822320292945868685340)) (node (node (lf 7822230220957885309060) (lf 84666556547098) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1098999269653250196) (lf 3506533) (lf 7822257256844736544822)) (node (node (lf 10847144907794593103878) (lf 1071978764487606342) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6913040483) (lf 963880280480464968) (lf 9150548947436481200212)) (node (lf 11732412989545260630046) (lf 1859795) (lf 7822239225953552613400) (lf 16442130468))) (node (node (node (lf 80999653353768227677749252) (lf 81367618863124) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 5302214727) (lf 3457325) (lf 9150611967044938924060)) (node (node (lf 31337759301641) (lf 107756703383590) (lf 31337759301641) (lf 31337759301641)) (lf 48934106603593) (lf 3408249) (lf 1026920778115612726)) (node (lf 4228243495) (lf 61029808136231) (lf 9329164378) (lf 1117010363385856086)) (node (lf 117111747289283) (lf 7986798679) (lf 900803496814116888) (lf 82468069883912)))) (node (node (node (node (lf 548899) (lf 936856480001851400) (lf 548899) (lf 548899)) (lf 48933166964805) (lf 69826438225983) (lf 1008889886931681304)) (node (node (lf 10134659219) (lf 82469277974550) (lf 10134659219) (lf 10134659219)) (lf 123709085573325) (lf 3227975) (lf 123153758814252)) (node (node (lf 156132597514252) (lf 122052099424312) (lf 156132597514252) (lf 156132597514252)) (lf 103972048106303450790821912) (lf 1116978478823964700) (lf 963880277460566088)) (node (lf 1387139475112755220) (lf 15906676941) (lf 136348502573176) (lf 8456634458))) (node (node (node (lf 2483101701) (lf 666609713215078412) (lf 2483101701) (lf 2483101701)) (lf 129206509478091) (lf 3244301) (lf 963856087935975452)) (node (node (lf 117110136283283) (lf 82469278236694) (lf 117110136283283) (lf 117110136283283)) (lf 14430134419) (lf 3490135) (lf 963869284760207412)) (node (node (lf 15100780697) (lf 107758045675588) (lf 15100780697) (lf 15100780697)) (lf 105785658223678075989245982) (lf 1035927978913873974) (lf 1117002666804641864)) (node (lf 66524279136309) (lf 974899) (lf 963853888912719896) (lf 9150639029324633423974))) (node (node (node (lf 9740205138888510980100) (lf 76969572352012) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 114912724033677) (lf 3195163) (lf 8486457122796149047324)) (node (node (lf 100615582834835) (lf 84668301426714) (lf 100615582834835) (lf 100615582834835)) (lf 48934106488855) (lf 3457383) (lf 7896161326730020814902)) (node (lf 58827831877675) (lf 15369789603) (lf 109960223391816) (lf 1008922872280514644)) (node (lf 5033746499) (lf 2040053) (lf 8412535036313332006936) (lf 134704133701688))) (node (node (node (lf 918820095354028164) (lf 81368558534676) (lf 918820095354028164) (lf 918820095354028164)) (lf 7449731143) (lf 3424565) (lf 1116978477548830748)) (node (node (lf 48929945329673) (lf 5906038822) (lf 48929945329673) (lf 48929945329673)) (lf 66526963769431) (lf 3219847) (lf 1035927978309894198)) (node (lf 3959857203) (lf 1892581) (lf 123154631360608) (lf 9150593984532266614870)) (node (lf 125908377247941) (lf 16712130743) (lf 8265096191712208519192) (lf 84666556301320)))) (node (node (node (node (lf 1335429) (lf 114354578571272) (lf 1335429) (lf 1335429)) (lf 48933166964745) (lf 991345) (lf 1026904285441196056)) (node (node (lf 10403111059) (lf 82467533291542) (lf 10403111059) (lf 10403111059)) (lf 114912791199944) (lf 3490121) (lf 8412535051706494795828)) (node (node (lf 86322065875085) (lf 1071964470836232248) (lf 86322065875085) (lf 86322065875085)) (lf 15101305045) (lf 136348770959404) (lf 963880279876485192)) (node (lf 1499191) (lf 69826572574823) (lf 6715317487938654404632) (lf 1026943868799320160))) (node (node (node (lf 4630618117) (lf 7231790286609372577804) (lf 4630618117) (lf 4630618117)) (lf 1053954476615417994) (lf 3244303) (lf 8486313007608072929308)) (node (node (lf 117108525670533) (lf 1071939182068957206) (lf 117108525670533) (lf 117108525670533)) (lf 1531272257522515988) (lf 3277151) (lf 1008905281033994292)) (node (node (lf 2617548835) (lf 8191291225207982391364) (lf 2617548835) (lf 2617548835)) (lf 15034212558) (lf 100064887291958) (lf 9150593979034708475980)) (node (lf 34638576050203) (lf 2023669) (lf 7379508360984463310872) (lf 1117021358502314090))) (node (node (node (lf 352267) (lf 76971720097804) (lf 352267) (lf 352267)) (lf 8707854109071898132620) (lf 3162407) (lf 8486466129995403804700)) (node (node (lf 963853893275631750) (lf 4161060900) (lf 963853893275631750) (lf 963853893275631750)) (lf 103367511432038939215151126) (lf 3285391) (lf 954863185017077814)) (node (lf 128654337392778) (lf 195719848542276) (lf 1008923973604081750) (lf 1026937271729553492)) (node (lf 14161633475) (lf 2023543) (lf 7896044216647034552344) (lf 76969572139016))) (node (node (node (lf 647215) (lf 1071938082557067284) (lf 647215) (lf 647215)) (lf 16040730831) (lf 3359031) (lf 954863182198259756)) (node (node (lf 10268893333) (lf 122052099424294) (lf 10268893333) (lf 10268893333)) (lf 66526426882073) (lf 810731505138958360) (lf 900822187572265018)) (node (lf 12550840499) (lf 1876169) (lf 123154631475296) (lf 9150611998930776129622)) (node (lf 7822338331541218279556) (lf 2039929) (lf 9150539907251877609496) (lf 3758407688)))) (node (node (node (node (lf 1204363) (lf 114355115524104) (lf 1204363) (lf 1204363)) (lf 48933703852041) (lf 3318163) (lf 9150620972045170425880)) (node (node (lf 29139004497941) (lf 999881586957025302) (lf 29139004497941) (lf 29139004497941)) (lf 1728595) (lf 3244369) (lf 900818889037381684)) (node (node (lf 990878240020267148) (lf 130849266253880) (lf 990878240020267148) (lf 990878240020267148)) (lf 14832803997) (lf 98965375664180) (lf 9150593976835685220424)) (node (lf 34638307581975) (lf 16040935654) (lf 8412417942723020161048) (lf 1053965466563592288))) (node (node (node (lf 13221666949) (lf 666609716570521612) (lf 13221666949) (lf 13221666949)) (lf 44535388921869) (lf 3195157) (lf 819740901605031964)) (node (node (lf 7822122132367603810436) (lf 999883785980133402) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1098999269653364932) (lf 3375461) (lf 1035926878798266420)) (node (node (lf 15235113123) (lf 999913472794427462) (lf 15235113123) (lf 15235113123)) (lf 53332690018385) (lf 1053944576715079738) (lf 1117004866230616140)) (node (lf 137451504287898) (lf 2023651) (lf 810731503327019032) (lf 16442130440))) (node (node (node (lf 1400971) (lf 693635710233821204) (lf 1400971) (lf 1400971)) (lf 5436465227) (lf 3326247) (lf 8486511165991677591580)) (node (node (lf 1253401) (lf 114355115524132) (lf 1253401) (lf 1253401)) (lf 135254360342678) (lf 3391859) (lf 8634085132875273601078)) (node (lf 164929764409380) (lf 195719848296484) (lf 117657073336406) (lf 1117009263874408532)) (node (lf 55530505183301) (lf 8121147447) (lf 7896107267041817853976) (lf 81369766199304))) (node (node (node (lf 13825556614) (lf 1071938082557329428) (lf 13825556614) (lf 13825556614)) (lf 1712209) (lf 3244351) (lf 1035937872303685676)) (node (node (lf 85231410240267290920763402) (lf 5906153510) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 66526426865737) (lf 1008889888743620632) (lf 1116994970625966138)) (node (lf 12282388643) (lf 1630363545429098538) (lf 126452897808486) (lf 1117010363386036310)) (node (lf 8412670172896167501956) (lf 2056427) (lf 8486466127796380549144) (lf 4161208328))))) (node (node (node (node (node (lf 286731) (lf 130849266139144) (lf 286731) (lf 286731)) (lf 98531217821735768159698950) (lf 137455329968348) (lf 83571340165144)) (node (node (lf 1543675923) (lf 82467533127702) (lf 1543675923) (lf 1543675923)) (lf 101553310987325458780586000) (lf 3342661) (lf 1117010363385823276)) (node (node (lf 1286173) (lf 93464394399786) (lf 1286173) (lf 1286173)) (lf 66526963769369) (lf 819740903416971292) (lf 954873079682203720)) (node (lf 1387139475112869924) (lf 9224444022773874507946) (lf 136348770959472) (lf 1117015860944044122))) (node (node (node (lf 7158066364012550996100) (lf 5534689831825006821388) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 58829979623499) (lf 3260681) (lf 1116976278928293912)) (node (node (lf 83418980732527781374738436) (lf 882787995034877974) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 14295916739) (lf 3490133) (lf 9150539922645040398388)) (node (node (lf 6375596055) (lf 130849266401336) (lf 6375596055) (lf 6375596055)) (lf 69825498701911) (lf 100064886997046) (lf 1035937873914544200)) (node (lf 135252212596886) (lf 202317723713616) (lf 810731499300421656) (lf 1117018059967430756))) (node (node (node (lf 1237127) (lf 693631312187310092) (lf 1237127) (lf 1237127)) (lf 130305886871749) (lf 3326231) (lf 900805694897848348)) (node (node (lf 47832447000599) (lf 84668301377562) (lf 47832447000599) (lf 47832447000599)) (lf 1761367) (lf 3539301) (lf 900819988549009462)) (node (node (lf 10847144912192639614982) (lf 8781650092559614853200) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 7181475939) (lf 1008916276754251848) (lf 963886876946251860)) (node (lf 1597507) (lf 1859763) (lf 7896026202248525037592) (lf 16442130470))) (node (node (node (lf 81000833945388945089052676) (lf 765693304271880212) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 6375989323) (lf 3522861) (lf 1026906485403975708)) (node (node (lf 48929945346057) (lf 4698079270) (lf 48929945346057) (lf 48929945346057)) (lf 66526426882133) (lf 3449251) (lf 9150611981338590085174)) (node (lf 7449468967) (lf 13208400242012121219142) (lf 1026943869403299936) (lf 117656200626262)) (node (lf 125908377182403) (lf 7986667575) (lf 8265060162915189489688) (lf 936831191234035720)))) (node (node (node (node (lf 1106053) (lf 107758045659144) (lf 1106053) (lf 1106053)) (lf 40136939708425) (lf 1040505) (lf 9150593950447406153752)) (node (node (lf 10403094675) (lf 1071939182068547606) (lf 10403094675) (lf 10403094675)) (lf 123709085573321) (lf 3260743) (lf 136347495825452)) (node (node (lf 156132597465100) (lf 130849266188344) (lf 156132597465100) (lf 156132597465100)) (lf 103972048137830297584074776) (lf 85771236130844) (lf 8265105225299742343240)) (node (lf 16376045746) (lf 130307833233612) (lf 136348771008632) (lf 136347898544218))) (node (node (node (lf 4630585349) (lf 6272559594774731063308) (lf 4630585349) (lf 4630585349)) (lf 129206375243971) (lf 3293453) (lf 1035913683047645212)) (node (node (lf 117108525703317) (lf 999881586957139990) (lf 117108525703317) (lf 117108525703317)) (lf 1744981) (lf 3178841) (lf 8634085131775761973300)) (node (node (lf 1843357) (lf 999906875724578884) (lf 1843357) (lf 1843357)) (lf 123710025162959) (lf 100064618741814) (lf 109959619412040)) (node (lf 66524279136281) (lf 811059) (lf 1026904284635430936) (lf 1117019159479058534))) (node (node (node (lf 9740205143286557491204) (lf 76971719835660) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 121510062301325) (lf 3277083) (lf 954848890426392604)) (node (node (lf 118209782161559) (lf 999883785980395546) (lf 118209782161559) (lf 118209782161559)) (lf 52232641470487) (lf 3359083) (lf 8486457137089800208438)) (node (lf 90067113590792198824411146) (lf 15772475619) (lf 109960223506504) (lf 9150593983432754987092)) (node (lf 13624713411) (lf 2007269) (lf 819738702581776408) (lf 16442392632))) (node (node (node (lf 112159649513604) (lf 936830091722686484) (lf 112159649513604) (lf 112159649513604)) (lf 7449862223) (lf 3473717) (lf 85770363600924)) (node (node (lf 48932092846101) (lf 122052099375142) (lf 48932092846101) (lf 48932092846101)) (lf 53332287348761) (lf 3416479) (lf 1116992771199991862)) (node (lf 3557187619) (lf 2040039) (lf 1117015861950873696) (lf 1008923972731666518)) (node (lf 117111747289221) (lf 16577781975) (lf 8412670144302153367576) (lf 4697915400)))) (node (node (node (node (lf 1597573) (lf 5906153480) (lf 1597573) (lf 1597573)) (lf 48933703852101) (lf 991329) (lf 9150611964845915668504)) (node (node (lf 14161207443) (lf 82468070162454) (lf 14161207443) (lf 14161207443)) (lf 123159329751244) (lf 3162443) (lf 819754095744565300)) (node (node (lf 10537312397) (lf 114354578571320) (lf 10537312397) (lf 10537312397)) (lf 15101305037) (lf 9329164332) (lf 1008916274136957000)) (node (lf 34638441930791) (lf 69826438324327) (lf 7379400274593406222360) (lf 1035951067114553440))) (node (node (node (lf 4630683653) (lf 666609715362562060) (lf 4630683653) (lf 4630683653)) (lf 1053955576127045770) (lf 3260687) (lf 810733702350274588)) (node (node (lf 117110136348821) (lf 8781650060673777647638) (lf 117110136348821) (lf 117110136348821)) (lf 1531270608053633044) (lf 3318163) (lf 9150611980239078457396)) (node (node (lf 2885984291) (lf 999906875724726340) (lf 2885984291) (lf 2885984291)) (lf 123160269340878) (lf 963872584167505978) (lf 9150621000632472748108)) (node (lf 1414164371814629418) (lf 2007267) (lf 7896017195049270280216) (lf 128651317084266))) (node (node (node (lf 614411) (lf 999876089399148556) (lf 614411) (lf 614411)) (lf 8707854107422429315212) (lf 3211559) (lf 963856089681149980)) (node (node (lf 7896026202252887867526) (lf 4161208356) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 135254830145746) (lf 3408241) (lf 8486466144289054965814)) (node (lf 128655344099466) (lf 195719848542244) (lf 1053959969877868630) (lf 1035944470044786772)) (node (lf 15235375299) (lf 8523817079) (lf 8412553050711841521688) (lf 675621309442588680))) (node (node (node (lf 81605370723245044590002182) (lf 882786895523250196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 14966972619) (lf 3277113) (lf 1035927976698888236)) (node (node (lf 10268885140) (lf 130849266188326) (lf 10268885140) (lf 10268885140)) (lf 53332287332425) (lf 837753102903230488) (lf 7896161328929044070458)) (node (lf 12148170915) (lf 2040009) (lf 125353654616164) (lf 1026938371241181270)) (node (lf 8412634141899923931268) (lf 8120901689) (lf 954846692342661144) (lf 107756703236104)))) (node (node (node (node (lf 1597579) (lf 999913472794427400) (lf 1597579) (lf 1597579)) (lf 12101460473106039095364) (lf 3350935) (lf 1035911485635477528)) (node (node (lf 46731190542357) (lf 1071939182068695062) (lf 46731190542357) (lf 46731190542357)) (lf 5839167571) (lf 3342673) (lf 900818889976905780)) (node (node (lf 2080595991) (lf 111056580591672) (lf 2080595991) (lf 2080595991)) (lf 14832738461) (lf 837769595577647158) (lf 1008916276150272072)) (node (lf 93696104730989123407855638) (lf 16040935630) (lf 8486204919017992585240) (lf 1117015860944175200))) (node (node (node (lf 73735) (lf 8191020978444014092300) (lf 73735) (lf 73735)) (lf 42336231399437) (lf 3227925) (lf 9150404801462079504412)) (node (node (lf 7822230220957885309074) (lf 765696602806763546) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1098999269653364884) (lf 3391845) (lf 1116991671688364084)) (node (node (lf 124256760709283) (lf 1071971067906097222) (lf 124256760709283) (lf 124256760709283)) (lf 15101321437) (lf 102263910432826) (lf 8265105231896812109908)) (node (lf 137451504222362) (lf 2023635) (lf 9150395792063801491480) (lf 134700106973204))) (node (node (node (lf 1663115) (lf 693635710636474388) (lf 1663115) (lf 1663115)) (lf 5436465223) (lf 3195179) (lf 1008892085954936860)) (node (node (lf 13745439023113) (lf 93462246801446) (lf 13745439023113) (lf 13745439023113)) (lf 135254830145686) (lf 3473779) (lf 1008906379606097974)) (node (lf 1351104630041640972) (lf 15906676933) (lf 123154631229530) (lf 116556689178708)) (node (lf 55531042054213) (lf 8523800679) (lf 8265042148516679974936) (lf 82467130359816))) (node (node (node (lf 1140957193) (lf 6272586621870053474326) (lf 1140957193) (lf 1140957193)) (lf 53331750395977) (lf 3350935) (lf 109958679560236)) (node (node (lf 85232590957989897410068490) (lf 122052099489830) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 48933972287513) (lf 83571944325144) (lf 918844282663174216)) (node (lf 12282388627) (lf 131407411765419) (lf 126452897923174) (lf 117656200806486)) (node (lf 56630687899719) (lf 2056379) (lf 963853890657894424) (lf 107756703383560))))) (node (node (node (node (node (lf 548875) (lf 5906087944) (lf 548875) (lf 548875)) (lf 1646665) (lf 8523735103) (lf 8486511163792654336024)) (node (node (lf 1812111379) (lf 82467130490902) (lf 1812111379) (lf 1812111379)) (lf 101553901283135817486237712) (lf 3162439) (lf 123152819290156)) (node (node (lf 15944730714125) (lf 1071950177185087530) (lf 15944730714125) (lf 15944730714125)) (lf 66526426767385) (lf 954848892238331932) (lf 9150539933640156676168)) (node (lf 1387139475112869908) (lf 15906726117) (lf 9060728944) (lf 123153758814298))) (node (node (node (lf 872488965) (lf 5682263784414951669772) (lf 872488965) (lf 872488965)) (lf 99740291179273090748661770) (lf 3326217) (lf 810733698323677212)) (node (node (lf 117108257235091) (lf 7674728322658879438870) (lf 117108257235091) (lf 117108257235091)) (lf 14295916691) (lf 3539285) (lf 954862085505450036)) (node (node (lf 6375858207) (lf 5906153534) (lf 6375858207) (lf 6375858207)) (lf 69825364451415) (lf 1008906381149601846) (lf 1053952271484534856)) (node (lf 16510279830) (lf 974947) (lf 819738698689380376) (lf 125352782200932))) (node (node (node (lf 9739988966106397196292) (lf 693631312589963276) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 112713566560397) (lf 3408153) (lf 900805695837372444)) (node (node (lf 84023517438318590189256710) (lf 999883785980280858) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 52232775721031) (lf 3359079) (lf 900819989488533558)) (node (node (lf 10847144912193109417990) (lf 1071978764487606360) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 7181492323) (lf 1008916277022687304) (lf 1117009263874228308)) (node (lf 4765294659) (lf 1728691) (lf 819738701105381400) (lf 16844783654))) (node (node (node (lf 81000834017446539126980612) (lf 81368021663764) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 7449731147) (lf 3375413) (lf 1035913683719208988)) (node (node (lf 48932092846103) (lf 111055640920102) (lf 48932092846103) (lf 48932092846103)) (lf 48934106603545) (lf 3539321) (lf 1026920779055136822)) (node (lf 1466419) (lf 13208400238163494748198) (lf 1035951068658057312) (lf 8634085150467459645526)) (node (lf 117111747322053) (lf 16712130791) (lf 918817894384107544) (lf 82469277843464)))) (node (node (node (node (lf 1138821) (lf 999906875724562440) (lf 1138821) (lf 1138821)) (lf 48933703852103) (lf 1040497) (lf 1008889887871205400)) (node (node (lf 12013707411) (lf 765694404186161174) (lf 12013707411) (lf 12013707411)) (lf 123709085556937) (lf 3293511) (lf 8456634412)) (node (node (lf 10537361557) (lf 107756837699640) (lf 10537361557) (lf 10537361557)) (lf 52232909840411) (lf 126453166161964) (lf 963880278936961096)) (node (lf 134152566751380) (lf 62129856929895) (lf 702645107706527768) (lf 1026943867859796064))) (node (node (node (lf 1409392645) (lf 666609714423037964) (lf 1409392645) (lf 1409392645)) (lf 927853687049044106) (lf 3326221) (lf 7379508363183486566428)) (node (node (lf 99516071190661) (lf 8191291199919214952470) (lf 99516071190661) (lf 99516071190661)) (lf 48933972254741) (lf 3277145) (lf 1008905280094470196)) (node (node (lf 1843353) (lf 1071964470836248644) (lf 1843353) (lf 1843353)) (lf 123160269340878) (lf 1116992772475125814) (lf 1117002667207360584)) (node (lf 66524279119897) (lf 679987) (lf 83570400264216) (lf 126452293828710))) (node (node (node (lf 106507) (lf 76969975152652) (lf 106507) (lf 106507)) (lf 130305886822541) (lf 3440925) (lf 9150539909450900865052)) (node (node (lf 118209782145171) (lf 999883785980543002) (lf 118209782145171) (lf 118209782145171)) (lf 52232641372183) (lf 3391851) (lf 954863184077553718)) (node (lf 90068884532267569981440010) (lf 15772442819) (lf 1117004867103031372) (lf 1008922873220038740)) (node (lf 14161584323) (lf 2007253) (lf 819738703521300504) (lf 138004682096696))) (node (node (node (lf 112160656171146) (lf 81369766494228) (lf 112160656171146) (lf 112160656171146)) (lf 14027448523) (lf 3506485) (lf 1116978477951549468)) (node (node (lf 48932092846089) (lf 130849266139174) (lf 48932092846089) (lf 48932092846089)) (lf 66526426882121) (lf 3383707) (lf 100064014762038)) (node (lf 3959873587) (lf 1892553) (lf 1117015862219309152) (lf 8486529212276024311894)) (node (lf 125908377182341) (lf 16577781943) (lf 8486457120597125791768) (lf 114354578292744)))) (node (node (node (node (lf 1204359) (lf 122052099489800) (lf 1204359) (lf 1204359)) (lf 44535120437257) (lf 925793) (lf 1026904286380720152)) (node (node (lf 14161240211) (lf 936831191234314262) (lf 14161240211) (lf 14161240211)) (lf 123159329751240) (lf 3342667) (lf 819754096684089396)) (node (node (lf 14832345229) (lf 5906153528) (lf 14832345229) (lf 14832345229)) (lf 15101304989) (lf 954862086377865268) (lf 109959619231816)) (node (lf 34638441930775) (lf 69826438291503) (lf 7822122132363240767512) (lf 1035951068054077536))) (node (node (node (lf 10000375941) (lf 7453151215494289850380) (lf 10000375941) (lf 10000375941)) (lf 1679437) (lf 3293455) (lf 9150395794262824747036)) (node (node (lf 117110136283269) (lf 765696601867206682) (lf 117110136283269) (lf 117110136283269)) (lf 1531272257522401300) (lf 3342687) (lf 1026919679543509044)) (node (node (lf 2886000675) (lf 1071964470836396100) (lf 2886000675) (lf 2886000675)) (lf 14967029966) (lf 1008908580441292858) (lf 1117004865827897420)) (node (lf 1414162721943142426) (lf 2007251) (lf 8412526029114077249560) (lf 1117021358905032810))) (node (node (node (lf 1155211) (lf 675621311724306452) (lf 1155211) (lf 1155211)) (lf 8707854109071898083468) (lf 3227943) (lf 9150548916650155622428)) (node (node (lf 963870386017198214) (lf 114354578571300) (lf 963870386017198214) (lf 963870386017198214)) (lf 122060220809366) (lf 3482023) (lf 963870383332311094)) (node (lf 1053944578863022218) (lf 1603336999258325028) (lf 117656804786262) (lf 9150621005030519259220)) (node (lf 1613893) (lf 8121147495) (lf 7527172385566955733016) (lf 81367618715656))) (node (node (node (lf 1695883) (lf 882786896731209748) (lf 1695883) (lf 1695883)) (lf 16040714443) (lf 3359035) (lf 100063074762796)) (node (node (lf 1269787) (lf 107756837699622) (lf 1269787) (lf 1269787)) (lf 66526963769429) (lf 900803497686532120) (lf 1116994970223247418)) (node (lf 12148170899) (lf 136354878750920) (lf 1117018061242564708) (lf 1035945569556414550)) (node (lf 8412670170696942895236) (lf 1693419988264353848) (lf 963853889181499416) (lf 4697931784)))) (node (node (node (node (lf 1335443) (lf 1071971067906097160) (lf 1335443) (lf 1335443)) (lf 14027399365) (lf 3178761) (lf 1053925884144992280)) (node (node (lf 46732801155093) (lf 82469278171158) (lf 46732801155093) (lf 46732801155093)) (lf 6107603027) (lf 3375445) (lf 8412670159695316156468)) (node (node (lf 4228112411) (lf 114355115524152) (lf 4228112411) (lf 4228112411)) (lf 1826911) (lf 900819990092513334) (lf 1026930673720262728)) (node (lf 12282380438) (lf 16040902862) (lf 702645112269930520) (lf 123153758945376))) (node (node (node (lf 188423) (lf 8781316788803793485836) (lf 188423) (lf 188423)) (lf 44535388872717) (lf 3162391) (lf 819740902544556060)) (node (node (lf 7822230218758660702340) (lf 765696603209416730) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1098995421161226388) (lf 3424613) (lf 98964503134260)) (node (node (lf 55528894341157) (lf 122052099637318) (lf 55528894341157) (lf 55528894341157)) (lf 15101321425) (lf 1116994971498381370) (lf 8486466160781729382484)) (node (lf 1126002723126591642) (lf 2023603) (lf 810731504266543128) (lf 137998641856532))) (node (node (node (lf 1155085) (lf 8781343814799604269076) (lf 1155085) (lf 1155085)) (lf 6376005711) (lf 3309867) (lf 8486529180390187106332)) (node (node (lf 31337759301653) (lf 93462649454630) (lf 31337759301653) (lf 31337759301653)) (lf 1108007568553951382) (lf 3506547) (lf 1008906380545622070)) (node (lf 3154468903) (lf 1099008066820260036) (lf 128652189450330) (lf 1117009264277127252)) (node (lf 97926090784102505085681668) (lf 8523800663) (lf 900803495874592792) (lf 82467533013000))) (node (node (node (lf 5435957261) (lf 8191048005539336503318) (lf 5435957261) (lf 5435957261)) (lf 62127843418185) (lf 3547567) (lf 109959619084332)) (node (node (lf 85772310036618) (lf 999913472794427430) (lf 85772310036618) (lf 85772310036618)) (lf 66526426865689) (lf 83571944439832) (lf 9150503904843137646664)) (node (lf 12550824099) (lf 9224444023324234498250) (lf 1117021359777448042) (lf 1117010363788755030)) (node (lf 98530627489893313900199942) (lf 2007277) (lf 9150548914451132366872) (lf 4698079240))))))
set_option maxRecDepth 524288 in
private def p14421 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x230c285884f1386118c02c801b01a2036c06c82c510ba232c3f5805700b2211c03e802f008e109423a84af0362028418582131191270e07c8560909f118c42749819376006c06c856b138511e626884788adf26042b749c3918614bc0e0858c938313041a949bf8ac60704292456b80360344097856a909f015c02c884e8ad71054209856a896b0f44202404b804e012425a804a937b006c09480d09377006c06c88c30a7f14fc209853c91870fa4258484f9186213c0838866937300e403640cd819a04ee15182da827304e409d83c884cf099c0e58363040926de209840d0e5926d620685f486b3011416b4203868a0d62064c25d0422032410149b3804e26c611d8064935f12d403144d9806a136221dc219055e012421d80a4935b024c06c49ab82f206e24d4c8eb032e222a4d3c34306a912de25b84ba83f70c4c15d40c3811a040a05ec0c3002202f20f8c1f1002a07ea4d2c039048e07340f949a388e206124d0c173037d0b7e1f882de933f0a8c15e497383d60d7a24cc34906fd123e2418498886702b415e40058082123c2458973086600140a1499d807201aa4cdc10110fd26662148488932f0804064c98d0079019e01f82cf00ce25640644995869a0dfa4c9c02d041a08044c6804889d30e1c27440fb80a6058407d499185460aea4c4c1710319260620b858492ff12d4032497b87120e0a4b5c0bb0186023c0c644ef854625aa275c1c703fd13a61a4838289cb08fc03244e186320af2126c29d09a5046608c824d00d5137e1e5840489b30abc05244d786321012269c4cd08cd12fe04580d0895712ac1d84117822e101225cc0d3034f0fc40d0419f833e0efc0d344379306080220ec041086d106e020841c8833098c20d432b808610620a6c053029909b6040898884cb09b4195406784ca2602027c04f12fd012e0278066807b00f40254047807a011a026c03d0099012601e8048828301040a040fd80a203f2100c0430401018e0278062844f015411341ff808607fa102c0430409080e0218202828b01040a241478082051a064c03f0191031e01f80c680cb013c032414f80a6053a114c0550451125627284be887b138421e447f89d21252238c47f08e1119623f8464889311fc22444ab897212aa252c4b90949124e25c849288a312e422844d189ae1342265c4d70995130626b84c0899b13bc26c44c789de133225bc4ef098d11f623e84b6893b11f424e448588fa1212259c4d3096512be26984ae88eb134c23a448389d6120a1d8c4df0761137626e83b089b313641d843f987d20fe2117c05d045d01b602b806c84630174118423380ba08ca1c0c3fb0701054602d815082a7016c0a9415780b6055a0ddc3fd03750af61e782bc87070fec1c140d1808a034206bc04501ad036602280d880d7015c035406980ae01a2037c05700dd035602280d481a70114069435f879a0d7a161c3cf05850afe1e782be85770f3c15d42c1879e0b021c2c3fb07090dfe1fd837e831f0f440c7419187a206420dec3fd037906e61fe81b8812f016404b40ff80b203fa081c0590205255e1e8895688c70114079897a88af11b426b84628387058c020811f08ae070a24bc47d092d10d602c847a828701040a14075886a01d223dc27100f5115e22b847a931f005c03d498d8896107a20dc03d00aa106c276449186ca1244264441d883a01d24c5c05b00f50cae205832a846b017411a4989842e0a124c3c271066d019e013806689db096c01e81cb0422080221cc43900e9136e211849a886f10dc0a1449189da136c1d841c38366070a20ec41d028d10c623e849081f706cc03a843101f5261620687a692ff00f403e8063009212d6211842a829b06cc0a6445f882a1c72216c45f096a10b2250c4ed094125c60b5818688af138422b897092fb104c3da497582d606120aac05b02a910ee21d84eb084111de139807a884713842114441807e01d422080c888bb13bc23b442989d610a222cc3b112ea12ea229c4eb08b910764bf8456826f010409b441b892201d420e84388833114c22c84190836107c247897c886710cc03a497d92fa012a245c4e10915260e22c84b5091d04de09b81429303072c1678204888311044bfc4e1086525f6001820092df015c08a896e887f13a421f444d89a611324bcc97908a5121e2748452889713a42434431889613ac218410180b204024bdc08b01a125e6274841e92ef13ac21d497589de13624b9c41b08b1133e27684ce886f116403a841b086d25c609b814092df00dc034496d8d22103c34645b18b62103c2d7496b879e079c18c82ba87f30f3c1fc4969819a0692084c0f9021111a6276846892cf0fac258c3cb07f111ce2778472833b03140ce44a989de12c2168c2d1093e13bc254496587fa06ec0de817f02a5258e0c3844f889e11ae272846a85a70f9417680c505a52586171895f853a0ac24aec011004207ca0c6c3d10319256e079808b017106fe1fe81be92b31234221c4d30885255e0b9818c92ab0fa41984953862a094a4a8c0f3011602ea12bc31504ad0b76138829685af0b741de82d6929b01740e6894c929f0cfc1388332929b0904137822e863b0c7420244bd89da12f24a5c31508090a36146807a812f025c07f42a5854a0a9c012431185420c424a4c2e904fa0872399c27f05061cca10ec1fd0439) (q (ReplayFast.packedGroup 6 0x229e1a383950fb5228e0b481849143213c0c54595813e165242ec34510b9224623a81468893129c22480f08d131a44208868889cb1054272488f881a1ada3c8c7a908221e42446c179037521fe1f7857e875f213c0c442b58986131423884a503120ebc15a475f894a0ada287c50f082210543af46b18d821044358414382860b5a43ec08d017121663fe812d1041211e423840f081a1d6a423c75d08261d7a422c845081e10443a548458eba105c3a748418ffa2086410840f081a1e72410c7fd0f3e104c3d047fd8822105c20a87b88c9319243dac411082e1ed2357c7fd0d5e103c35947fd8822105c35f42f785ee0bec38c41a383461fae04980fe830f138c23484a1030e0ebc15945a387220e543aa45938142027c2d142f985f2164a3f4c2eb06021c023f2c38f0eb11f86353840f0d451f6e0fe83648fab07744b047998356141a394c86710e6102c438458b8b16103c20687b28b1725f43db45838b06103c209858a8b07161c20685828e4b103420986be8e471b0420786bc8bdb17b420784130d811a7e3c9840f0f1d19263cd840f0f3117b635f840d0d79040e00881028b4f0bd417b82e10e21164e17a82e10bb5143e3a6840d0e9d139620686b2888b10342df40fb823e03ea039c20d00e510661ee84448657020419540c981020322033c12500cd0486040841881fb048407e4265879e143a0b0c07f09c905360b0814c824f049c132404f804e013a00ec315003912661c38498823300dc08c458986c60002085c1690352042c04d89628b0304fc0ae457f82f206820a3c09f0fd5050e282846280e7071c01681990afe107c2258487040201cc0a340018002050a2bfc0e3009915ce18982bc8adf0f8c1ec83df0f6115b607687d48ad715ac392838f0e5115ae1c983910e450d3e013834e8ac704cc0b181408ac3173c2df81ab0c4914ce0b1819508350d3e03e89af008d08b61c4834f045a0dfa0eac015039a07540b885328abf00e4034455d8fb6038c42c448f842a08fc019807f04ba071c24785390912122c241849b03be0be4142448f842a08fc019807f05ce0bb40ef848f050914d61b1853488fb011423e820d0422229a2adc31905811556104881c8a93049416780c688fb01143f082090fc911161c983648653111423e83288a7f14fc3ff8219121d14fe109820b0ff914ee29d853f0426084448f4543827e062c2a0c84f06b514fe48b853d8436245209bc15f026d03361f880cc8a771ffc401820f100114ae2b6840d0ae1148609f835a8003002c00089968a3f266403243e787ce14ac02283750a82248c41088b1120224fc0cc821112ce147a1f3c52b0a8212c402282d706ea01e41f383eb073e148429f853b0436152c2a483930a9914862908543041e14f22a9c1c7132504ee1f4813a89a7134c0c2454f830e213c1a9413b808a04ea29fc04510421fa416588168a5714ac258453b808a251c4a182cb116914ae2a0807907ce0fac1ba82970a7e14ec295454180f2230c19a453f86c201e414b839f11fe24ec1b189448a77011429d453d808a2464456819911f914ee47f8921033222ba195c425091a08440ff80030091050e19581428a73071c10581fe8a6f04cc29ac165028514ce05f80b906360aea154c1cd045d03f618780fc83ab0aa40ea83c88a5303cc069452583de0d7a291c34106b20a32273c47109ce0fda28ec51d0a46166c04f86488a47026c05085ec8a3b16dc318809d0d3d14562d380610b2514461fe84048a1f0a8c286c3f10791142e0ee834506a50ea61d483ab0ad514260ed83528a0b0fc416a44f5868a0d5419bc9a3098906c619b853f066e06c429b84170a790e860cb88d28363230c29a851d036201dc25883e70a9e14e41d085410a760e5428280c5025e13d2282c8a3113a065444643378a0a149428583370962153c2888379036201dc1f3850f074214541ca81c1114624340cc88f4866f04b40d8805b066e154c284814b0a1a07042944337918606c403b80590a6603e4258854f066e148c2ad814b0aaa0c9c2c0455b80b6016445e88b7032a22fa299c9bf0a66052c2af85538962153e03b805d00b60eec1f388c88a6706c402d85288a5f02743f5452991be223c0cc89028a171494096850504aa06c4289850b0a521584289812d0a16016c02c80f90a5e15fc0a588bd10fa066445b452f80ba015c02d84e90712254c1c1828f069a0dda294c1b100ae01642a780610ac203e44208845032e211a292c2550ade230c29285530822156a292c5250a5e141416281b100ee0cd4094805b00b2148c29481c10366140406288908a5f0b1428281b100ee016419785250a4614a40e089bf01f21432294c90b1142066447945258a4a157419285628a4b0c8419385728a47231c43f8199117514162828529082214ca282c2550a5e06c403b8059025a141429280f91186148c2998337064e266c46782cb1199095620684130b11007602e805b09d2015c00e800f07120952482c4a50561232e0a5890491930e7c1c2425584aa094c14781f690bb0d54427c4c108d9145e0b4809b030d141e0b481868a070c4c4cf44f9868a0d52279c34502960dea278c4f10a0613cc05084f88a07027404d851689e313c4281809f0a0d06761f2819c8fd70a7417382b28ad70acc23ac18708e2129a0d8c9bb137a15ac4c0801b01b2) (ReplayFast.packedGroup 6 0x193e22584808c6f092c4ce451f80fe0e7411d851e8a8f02042a346058f4a103c3d445e988221892291c32d0a4516d61e583cf07a21a942f9809b0c9d1666327809f0c6d0c7e2da8599014217a201ac035063d17de2fb86050c1d06de0b5814b036d06961e781a5012a099406947618fde084c46b45f9806e01aa2c4c319118d15de13c807a8ae30f3408b824f137115a618b80fe8acf140c189856580760aea168c95f053a0b422b1c3bd0bf104de4c181368aa309ac2c4451986320b0a289c5770a2604fc28c4545803e02e229cc40d0c2d14ae20685278826188a26fc40d018f104c33640898112031a09cc13902a11376013804888fb1894207862083eb004401081f48877220c0ca8880883b1214217400b8126034a003c007001610721d3c08b01a90b4e1d382d2850f096c143422f84ea08ba21bc3fb0712137a1f5c47b05a9044e08980fe87cf09a429c439d84c6072c0ff4359805210ea18fc1c704160abc0ef42df86fa0e72166c26f048601ac00ac015045d08c60cd8908827709ac099843680330df4118400d8a5601141f3831f001a0d642a8801911120b1c445401987ce0c7c1ac8551001a0b3c16488fa801b0f9c18f8045001a006429383eb034a15a41b6837106ea0f1c0b385670aca151416f83430aa20f8c0fe82cd09ba132c20c8570803300341f3831f03320d642a882cf0592245a006c079008a0dd42a28297001a22a43f1821b1155003603c8375052e15141b6856706e20064006847d03fa07dc09d8550865709741954433863610ca294c38b12e50756045852883a7074c0ea4535832a158a21bc363086e14d22a3c217005a0122227c0a112e107ce01d81f282130424227897089f7037c437880301ba2262067c0cf05b50c1627d8301060a13da27dc4fb060e151a0afc761081a1fa2000c15f00011d8e45e87630f0915be2b787fc916b052c0ad47e783fa1dfa0dfc05900b606fa2aec05d11690cd6138833482c3052c0da40e98066058206fc55d01d2037c3f348cd8126034245ac1cd00491d1e04280c68bb7034c0d2450d919a1a4225cc1710a19102e25c819e8793248c205892485430a8445a874682ff176c0bf4095834a02541e448cd8f6e052c37d48a382ea05dc012489b82f605f4012429184e20a423b1c3250ec51c0606882d68c070c6c152802501520af2282c50507e217e61e381a08bef17dc30183270bf10be617c87008c0b1814190860081230c5c26f408f811e02441e4482182fa06823fec3d70ef11fa63fe87e905fa0b8c30047fd8e8a17d417887088fd31c4c17385e28fb71df4177872c8ecf0bcc2f847618ece1d8417e82e70e211ed63ad862105ce1dea02bc01b00ad1e6e2ef8787881e178a3c0c40f0e251d9e3a185f305e21c1a3b0c5e105c617fa2a0c54103091d3e34b81ad0b7d1b6e1ea83d90ef91ab61ea83db0ddd1a7e1f9858a853f0a7c14e87608d27031444c464982d213d202bc00f017e015a304c40f0d39172e1c787da8b6f1a3409f86bc89a71cbc207872a87f30fe43c644a5825a02d21fcc40f0f110a8614f82a10e850f96145807a87630c6c15e43378b961a4c0d685b6840704fc1d7820285a70cdc1aa41bb87e225a205ac0b5104202d43fe4147828e1a7a05ac0b511a61a7c05a88d3028f104420b87a6816b051c1fc8147016a23d416988ad03760cc41d887670d5a1b6c30488cd0f021e6c062832711350ec60a388f5115a02d416983450d5e1fa43c383e5027e129415083b10dbe129e20786dc876305a40d483b109a512963da876c87cb1a2c207868687630f841f2876c828f230c16988ad0c9221141a28787053e255c09486af0fd2051c25384a508e20ec4207868711461b721d8c76d0dbe0f940b483b0828f1abc42287e90e9e051c3dac40f0ed10b4e48083f9120202d447a88ad082e104435787b50efa1bbc311878b068a0f9419082a102d20b4a480c8c3115a255c480474d82d206a43a64901882e104435787b50efa1d7434786ef027e05a41a283e5053a24023a7c74f0eda1acc0a3860e9203133425d84f891ff07f445548fd818a226a47ac31b11e912ae24984c2837726b406a818103750b4e25582d291eb12c41de843291e70c6c4c848df86460c943b045f786460c942fb415d827e057422b818a89eb04fc27a444788d2111a451c1a9027e228a469c37110811fa6305840f0c1d1e1e3c3840f0f051c063f4870105da1762448c8910e1a0b9c2ee432f84f20cba244c9770911224617182fd0bf11fa617483030bd11d3604f88908047004c01181f28b4f0d2c1af41738e9a169c3f481728e9b1d3446f88d28e9b1cf43a682ef0e05237e17282fb0e19234e38d82e30ed505ce3a182e90e0d02d60b980b5031d06f61a3838f06f5046e0dd81bd00b6046a467c05900b606f22edc30505d60c042ed417f82fe0bcc183870c82ff177417785f8823705fc0c0802480af016402b811a827b0d2c09e48cd8c1206a436d4561835e158207bc14901ed0eae0e68232866f0eac19b48c9806e01a240ec9331276083440e479981361e62463c1eb057522fe1d68188917b0c9c191876a8b9706ac0d785ca9177075c15d48b783ba142c48284c2916b0a743b148b1882a1e4a18ec3fd063922be39784110e3503de07b81bc88eb02742df42b788ea0ada3afc75f098522b60bc83eb0341))) (q (q (ReplayFast.packedGroup 6 0x18ca1bfc2a303f50df61be8599013a026c352437d8be6168405085bc80eb01d43104379882a104c3b440b18ec61e32053c0a7016200921b0c8cf12c9089e11c822686b30974275431d80fa137217cc2c707cd08561f9821485bf04542fc40f1821e03c2161c2a30acd074e18982c282fb0fc40e9409582fa025214bc3d1097108561ea856e823b1c2c38b83250e29022608e8088807f09bc01f405380a6189c109820f0416202a029c053052e086410a8812852f24a410d880880a7014c495429386260d02138c4ab1291096612c87d484d7078415d426785e61a4a12cc9c10945014e029893884af0a0c10e41b586aa213c0da4235846a1eb41ca87b2846b0e441c987aa84531ec43dc838f0f6d081613982968403102c06841ed8e8a0bfc30041cb873e0dfa0dec2f911221c0c2f582f10e7906de18c82ba836b05ac0c441b39142269a0cdc18d077e12c20c2c389063900b61c3802c82cb00cc0ef841d00c9058e09f84bd08d204ee45f8354826f04fc25e8469030a0d52099c8d111aa066c441412787e62102091c16b0a81004e009801f017504862c98121013a02842dc41218bde026c350411f810e0d62089c14b037903f61bd8479036903c604680fe81c3026c0d480f1088e141a06fc7630f4103260f6855a8127024c04e809f0c69024e326809b0d4501e602e827500f501d6335809b0d7901ce147825680cf0c843be40558f06237c3c5403d89f600f402a885701d61f7202ac0e501c21f5a029c627042e2052028c34d06920dda026c16b027e06dc0a58581020e0622020c3c50776068201ec0df01ce03bc2b6402b811a044a003c39b073e09dc1c1400584560e244ca40019056000400288350fa200f441b80411066083441a8005000200f441b80411066071c003802b107d010610f803f84820a4a01ec8350002001c41f81cb0c5200ae09d88288003001441a803f1072000441b802b105a262c4158045104a1f4401e8163024100f609188308057000441b8835107220ac01f87d1026e13b2000c839000a20ac41a803f005620fc00082df1059000612e87d104222224000402b82ca00aa002c835007e0012015c7d11112192a002c07900ee1f44414882b0056001441f853708b6121c218841f007a20e423d826f107a20dc3388266807b084439140058fa200ac002800704f220e441e8889019208444068193007900fe41a882b007e20e43e88829005620bc1088723083e121c29a8830807f001c45a883e807b04cc015803c805b0d241af400784e6005c1b087d1105620d41b78293105e20ec10980ef000e20cc120883704c6072c1008431084e22040264007805a071c0778073009a209420f8045089611dc0038200802f09cc1cf400780ba20dc1318834800b20d4002826904ba20f44a78838800b005c00d8005107a001c2bb883e800f001441e8017007e209c21a8839106a20ac00388a900e9001e00b801b111201ec1388838800b20ac41a8007107e0d8c020882500ce20d4003883f06c601044128125059e22a40024007808220940928835059e22a404184b3000e03f422040078042014c02a882d106e09dc1be8234800b00140038204807f024c41f8017003612cc03d8093107e0104412811d00a220d401f88a904b209dc13c8273087220dc41e88390862072c167863903fd024e41a882b06c60104412809300cf03f4033409380822094415809301fb06644174093906a09ac0208825023a22a4028882b06c6106a033c8350082209404180170036222403d883904e209bc41e8067106d01d631c85510fa10106418882b0082024c41380511152020c00f811f024e12cc03a844d0a66096413c8277087220d441e8837092e0c3c07e81cb03660de411445338036263a03ac1270126209c08f8051115220ac02084b300ea006c00b825900f512ce00b801b111201ec1398838824f024c413882b002e006c41f8533111201ec41c827104de20d441e8837061e19c4093437986f2054c416412784ce12cc09345338a6620fa45ac363106914ce4158093104e014408f88b5106a0d8c299882e916b09ac41a48a99056058e0b18830911302043e844eb841213aa440c02b105112ce259848c90370c4c160422784b60724113403d92f200f2406c2c5059e03644124723810200f2338c2c71075192e10885508c73083c41d46298fa2084c41d46278c4e203410889308c4f0824106881a8b4b11d42fa458f8b1e1694314809f0c4d169604d809d0ce1163e2d4858f01421692060c1150181012e03e804a818300dc060463380760302143c239050d0a26040821b0512136c024459d801207fa2c9c59d0c96027c31944758b2611d431c45e98bd206c222bc457116915e620785788dbb233c0d845e980b601644d0459780b60174274450f882a104c36e43ad881a1afa0a2c1050a3d04ce0998144830b0eb40c24445889612b2076c50f0fde03b4222809f0b2e103428787ef01da111404f85270b2f0f2c2f485968b7f01342dac98d0739165e1e5812d0c1911161e583d10e460bfc22245918b76103c2df450f879e16441e5850e8b2304b4076c0ed0fde11143f78591079e02844da85b48b230f3c1e883cb0b2e16842c8840d0b25116622c83528ffb1004291807a888b0f441e584450b7903b607680eb0f751fbe09783cb10811e1618484150615) (ReplayFast.packedGroup 6 0x7c4252897a840b0a64102822c8703239410888e8800f001c1c04447901e155440b408f8076023a1f1c7f111b6084446c4231807607da0d6c45f115d0566468884b02b223720cac4470ff1044e0898195046222620cac199032a227a089c9a911e1004e009819b0b15004e00983e31312044c209840d0dde1df40d68622814f0fcc20980a7108d128e209840d0d1d111e47c820d11f50f8e15880128227262422340138336004c0c6898902ce15740af844709460dac089839b045222cc07188228227178431085ff0be6186c1f1829d0225128e0c8855d12d600ec4c4819b0bd206341e283bf09a60ddc224c053088311dc1b44323825e210208ec323023a110438e441d881e1cea181c77b0f120c9c3dc42a5854a0c0c17485fe854b1834178876a81930a940db81e3019206321d0c3a11002083c3ff43a1842614f2160c4170ed9019e20b86de80ab019c02a40fd8ed210443be40ab8156063a009c55d0026066c0af401381fa004c269416f881e1bc2009c01301fa0b041b58989088e22640b783a10e860314368416f82de17ca1d0c41d018a0e8220ec63d09461b921d0c65709461dca1cac54d1221004e07e875b0c4219ac04e886f0026255c34686f702ae232a07ec36d01fa0e544c48447073615ac44e878704a603143c04253881e1b1a07ec0fd072905be0b7829d116e103c30b416f881e1802089c347071e154207ec36d06e22624223895701fa05bc1298113081e1dd2129c371053a1a4c45b840f0dcd05be1298601083a17140e085d281fb255c1b68989088e112425d83a10d961d1437a81c102de03f21d0c0c5074112ee1cd85650fca2272224c9570bea170c2e881c102de1122089c50b0976131c25186530c56044c32044a3813a128a20ec5fb0b5617142e98347071e14da129c29d116e10742d6861104a6175207ec36d0e7e03f434043a18d9a1b0c33983a104a7094c089444986da17bc2d480fd868e0e3c07e439593120e542ef86450d8a1c3c382852f013a031422443959312159c1ca86550bfa02741b88771094707743af850a872b26242b384470ada128c31d80c506da19b41cd8667072a2272251c9890ace15b429784a309960db41b8829d116e1e9c3d183df87be229a2b6c29d06e222dc30945678e821d742f884470d9e03141b685658736168c44e455d825e156e0cd88408ab309f439b40558ed21e7c193805480cf237c03380548aaf1044396455183fa1242160c22905811536401820d122d13ae275818c860315340c842f785ee0c04382441d8c260e843084093883a024c2f842c18736249211ac235058218ba14dc29b036d03261e380c888b701fc22d45178352145a0bec02102f90fae03b83ea823f03ac08f43a187c60e822a6c03b12d5111e1d380d502ee063a133c26703f50f6617d83070be907b620681ec86030fcc18042b1825e049a064c1750156032422842a5878e0632133c1e903c202ac1528572835b06b4133429f81aa0e9c1538572815f02bc0c8426b888e1d0417f85fc814f0a7c1584025912603943fd400d854a029c05c802503c20032053c2bd04d6029a1ebc3d707b1152e04f85ce8a2b14542e04541827e0184424453782de03f21ecc3d907b61b5215bc0a1056d14d60f28175015502ee05e8000811f023c05d42ab8556033a299c3f3108d14c618b84048a5b052c07c88c0895726242f64301860212aa284c2790681033e1f880ce815702dc05542e58aca0af20f6c1ed05ca0bcc2fa41a382f2068c446426587f60992055c0ab004913fe2098984812b02542ed44fd825e178222fc40d08bd0c8e08e8323064e1c3227dc4110e31134e4db84d289eb0e6403d435181360d42276c89d0746225a275c3c703f5139e0b584f4858308d42ca400d801a0b02132c00d04c9029e00680a68237003408d4079801a01e226ec00d0ff911de006847687d700341f544bd801a15da252c00d0ab911ee006860288a3003445143e5801a0f9221dc00d113510b6006898a8833003423d407b801a01ea146c00d051900960068024854b00341524253899e132211ac0a1013a16ca0c2c185094903f60a580fc829b0d341b44135933a00b2031c23504a500c60188159026a018c216814c87430d1c2e5413382660e8421d8884808b071c0ef400d8b060dd4022800d082e10442c3410d80c211440864045808a160c4b384190a6101162c1812f09ba011446184bd09ce0bc406284eb06da23fc2bd44eb808a103c1b688ff0af9139e2ab840f0ab109660ee834304b113762a5840f0a99135e12e81fe897b13f420784fe80e301c402444b9859623aa22cc29d07c60d0c0ee84588833103c2964383868607f41a984b70831013625d84c508ba1194238804c827304e41c144b3881a22c2255c79d05ee1d2a24bc40d0e55121e23c840f04ab09542c2447984aa1632160c2a5058111d620684130e71116e017810713610d7e319835e889b0c1c17785fc888f0b943b3401984ee0062220c32306421c4a21cc3cf09ad0e860cc83a0886b103c31d441d8126167c05085ba883719bc207866a85db25640444235858a05fc38d82ed0bc108a611a822884a705fc2ff871106061daa128c2530abe09421f3c3430a110f562c483c30a510d46273897084cb226c012835104c90eee10c820b0fb10e7e23a85a50ca2026c353439192ba)) (q (ReplayFast.packedGroup 6 0x1bea026c5ed12da04fc2c58345009a06d40a4c40f0ded025e4b382a5011e06ac2f68097027701d42078625013619ba04bc08f054a09ac4b385ed035625b404b884702760dbc09f84d303ba076209dc08f0bda06ac4b6813f056e26ac0a4815b08c211ac24a813a812f023c2f6896d027e0fec04b83ef069a06940b3818908da13041fd83ef069a06941e3831311760d6a04bc08f012e0ade2f6896d027e0adc20786f70f5a0d0c16942b78df60adc3d842ef875e269a160c40f0581037e06f860685a71af42db81b485a3023c016404d8d221edc33786c1009a1bea15dc38904560a2c128402d825a00b2073c13f01cd0ae630085e30bea096430e409587860f1c04a427183ba0ac20edc1db04e20f9a026c13f00990ade1a181b4856b19fc09f869c85630bd41ee81fd064a0b42152c12f04d7259c42040b7816e1e742ac872a844b09ac3d842158e6207f439a419b881a066a0d5c08f056207ba022c64f0089066e28081af0a3505d61f7819f1042034a091c01f02f6176a089c12d024d01ce1f98841025a023c039840d02461054089412382ea01ce047872500e6103420986ef0c921a3a039c12703361c9434f810d06320f3c20683890a2204342518389026e04fc0d5841309c61be41fb812303ae0dfc28c87db12de01ca0d5c13f05a5066e0938725094604dc20984e30d5a066c1fb4187825e173a026c04d09f1029e0c381ab014e04bc287418789ca04bc053410d824e04bc0868989030e07be39281af0a55079644781af0a71061e0c3810d131201bc392840d082611d425185410cd9061e01184fe821b04bc209808f075a10340c386230e7219b4347846f013604320ecc2b50a41066e09782a4830f188c35f866d0f321bba066c40d082603320bac12f081a029a0a1c2bd05ca0aec0fa80b882730fec09c413d8546050a081c40d073d03360818622818f0bec423403d819a00b2011c373018e061c1f9812d004600f405a815505ee0c6c094830502ea07bc0f2843b027a11ea0c3c0c7030e0764206841508be0c1c3074187818e076401e819b030d076604780c703b2061c01e802d05e5025e189888d012e15cc172887c83b3061c063803d025e066e0668300830f0fcc42080c7025e0ae2063c3f310b20dac06340cf881a0fcc0cd40c787e6210401e82b1011e061c0168051042a0fcc20680c7082612ac0678526830f00f4158808f0a560fcc20984ab108e024c0d781868337104c2f68847033619b2067c6f9035e0d42016c50305860a8c06780b88047049c0118387079a0c4c1fd840480470e1c1e68349005a00f41b9836b12ba0764011800683b314442b4888c807b0fcc420812d0079066e05081878752061c1fb403d86e600f20bbc08f0e4900f60bb803d07e614cc17d84d282ef00f40478413081a1d7439c866d0dde1afc39681d902d206ac15b403d87e62104209817706e600f423a806f07e6103426984a30b160fd4336878b05de0184112877d06fe0eac428417787e6210404784130d5a0fcc20685ed0cda1bbc0d583f709c611a428b812f0a55044e35981ab0dbd029e1f985610e9d00f6093812f070e0d241b9803d005a0dac188895d03360cb4380403d87e621041f98373005a00f41b58311025e057a01ec36b06e600b4190802312ba023c1c88135070e0d241e680070a220364053812f067a00f4089851502ed029e01681d706420dac1eb83f709c61284053432186d600b4188c387062607941a4819b04e612644a6822f068109ce139850886031054209837905de1c62179c413089a1c3c17985de81eb036407a42f788260bda152c40d0a4e0bfc15242b9881a0f6438482ff0bc50a96209875c82070bcc3be406b820601aa141c299123d0a0634280610e6109ae3f3872e84cf12a418840e783fa039a064c7430eae07f438340ab819202aa0c8c26b0f6906363bf8625018a1bc20bac99100c5039e1a18365096e0d52071c0e3041e086c40c40e3903e084c49e40b78e6602da012c0e301ce0092077c2810eb1038e44f880701c62422073c0e701de1f7a047c55d011d001e0a88006811f064400983d1031a0f142ad83c702ea262436e8267077e0f04096808f0dba0a34110428188221d2206fc4110c3902c63b180df01620c843bf427d86ea2102009c9890322004c0c683c7077e118c16d41f7894625b20f1c61303ba17c20cdc2a9039505fe01081f68027066c42c8012816f1cac37f82810e3502ae2ef85d705021772028c88d0016067a009c0ab002602dc0cd8989031a06442f483bf0a6a0ddc02884f506d105de42a884d108606640bb40c984fa182c13f85e4816f004c0cd8989031a17a41e384d3019207ec14c80528157004c0bf8313131206340c885e9078205d405b84b501560a0c0f1853507190a0e00984eb02fd06c61c087f282ff004c0c68175032202dc4c48957036202ac1e0817f0a6a0ae40f1838d096905fe0cd8013031a0f1c0db829900a6134a031c17f00c502ae22880aa84fb09f414185e682ff05fc152422d845a23ac0728886845b03bc071888a840b103c3a040af8fee082c3fa4013815e004c4c48301031a00b41df83c5040a066c1bb42058bd20db422484d282ef17142e783270b8d02be00980af031a0f140bb817512ae054425d822d131217a4228819b09a604bc1028052897700b425284e8845b) (ReplayFast.packedGroup 6 0x5344738151040e238c0e482ad058a264408c884b006608f40ef848108960e74472415180620cc42fb88ec829b010c0a2c26f0529046e10f811a82730b7c4254135888a0c2a08dc2990087010c47240fb84260342021c7c70086092421c40d18b6a0c72021c8eb0062238c0db82a3130e03c40ea88ed1172221c16482ed05f100c6018804311d20cfc3f9822d11d603ac43181d50a0a118a018c7f3045a23ac075886303aa118c1f880d1109601f402188e901b604c4082810f11c2158c45c83eb085a237401888d081bb255425840d181a2010c47480db0fe604c4475822d01d6218c16f828f0105010e08d833901f6239412e804304f6036c3f981b1010225bc037806910c608dc008803901ba0a1447188870936071c069848b058a07fa08dc0fb01b604c207dc04301a3045409c4083806e0454009895a8087010c11687f28087010c0ea81388087212c06d813501a2006c0a6807f11ca010c06d84bf10c6233445c810701a2020c0108011003e238407d88dd0236054209ac1350273218c09c87f2826b0aac162813511c6212c06d803b028a007402e88e702ca041405c8171040105963f9807f04f626cc215848b11ca06c41ce41458fe6009c01d82c504f61f1c0e781d1039a0a5c47388e5036205144ad401d807600720aec2c50f8a1f1c0be88e702af147c47241558412239209ac84b026a23aa0a6c26104be23bc25e88ec829708fc0b240bf811e02fa09cc0eb11d504d624788e48247096c473410b858e23aa081c0ff117103de22b897480d708d42ec864301361a6200ec43b034d003e1e68156800f1eb420787b080030004097808f07f6001c00d80d3033d0006097800f00d6023c09682d1017a0fc4461803d00f601e41158277029a04341be80010e5221841b986c10d2204fc3d44001811e230c0008376801f023c2cb800f0036230c096803d05a213c405c801d10c20434289406b87e2230c07b81a7078e0ee41e2817b0272100c1c38151070a01ac27a837681ef0fec0bc81bf011e03dc096812f000e0fc40d140f7915a210205ac0b50122004c30440b58122105c04880b5081e178c097871c816b00f40d4825281231cb424b872d09f604bc096864500261a6c4b386c502d202442ef81030a2e119c239819d11860402048c3710e5a0f2c4b386c503821bcc1fe810b01ee02d40c2838d012103de085872706e21c7c39689670d8a004c34d867d027e05a41f0864501ee155c38c81230e0a04d404d812f0bbd04d61a2813f0312080c23381d705361332091c0a110ba0622085c72d024603dc21b831509f503de322867d0e5a259c36280130d36070437983710e3e1bf403081350bbe06a404d810b01ee057209ac72d025e13ea091c72d082204b438c4103807a06a436241018e26103c38740f987c61d8410d820f0fd9030e20885c880a30f3402840b184b608e41364093887e112c16782690b3a1522031c71f081e1c8202cc01102fd01461c5894a808317c417185fc801b14fc1ca400b8bc618740fe8600800f002c1b9803d000e0144020812d00190106005800700460104294405191a6002a006c0bd0205001e005800d007a0dc4003815f025a02f41be886e801b0dc401e80630161001e005800d06d604b41b880510126001c0aa8058800f0d241c380070a4a1512049c313079a025440d835d080901660618100801b0dc401e806307aa02dc141400b812600340918059012600341ba812d033e002c09a80f9007a064c431886710b6070c432413580a2054400f817b0815048e09680bc8207040c0f6886e801b024c02c83cf062604b4006809505ca02e4045819e801b0c4c2b981d3077a0a9c0f48123001902c619880b1124502561de8094812709f402c405b89be106a02cc96702ea0dda026c093073e0e4c090403d854a00f41b5804c807b023c01e8059111a01341b88135025a165c0cd805b00b2040209ac8d3009b00f402685790ae900f6047803c820308a41cd896d083605242c5852d07f10326064881c81f3040c1be40c9888e084410b892c807b0a940f7803c80d7148c03d403d84d603240a58001825a230c1f8836b007a04bc1be80bd0202068c20d81a5000204d4035822907360fe407c885e834b25b4030841d0e6d0406096836b007a04bc05e88c306fa0f3418a838b0a220694114839b0202217c1fc841b01f303e40a441a5862a04b415d807a82970324461814a819303241b980c906ea09ac02687a5025e0dd4026840f03b10326135812f0191055e1fd83870a61052e0268604819309ac0d2837106d6052c09680bd02be0df40e58879044a03240ab8135000225b4269841b00c208520e5c229073621ea0abc38b062a0d2415d81cb0542088c159840f093e1dec3c4830304cd052e135812d034a052c037836b06e207ac39786910efe18943d8866f02ae1cea0f5c14b00de0dc41b5840f0e561a343bd86210cd61eb439b815783fa0bc4030885282970dc41b5838b03d601442d382b704520e6c0ab814b081e1cbc3bf87b10a1a07f4483414b8e561a343bd87ad0dee1ecc0fe814a856f0e2c0f585a700a20d2400341a5809a259c35a87a5081e06920ecc6b7034b185c0d787a88297052c483413b881e195204bc6650d6e02843a9404d84d604b44b382a5011e06ac04b81670bda04ec02641678afe0fc402841498292)))) (q (q (ReplayFast.packedGroup 6 0x267442540098fe60414162801911ca23ac10982c711da008400880d3025623940048335109623a401c802711c5008647288eb058e23b4162801900061f143e38021066204ac06b809512ce0ec40af402191ca23ac16388ed058a0084094815080130cd40044021820a006400187c50f8e04ac18b833f01ae034c0048221012a008442582bd0ae2045c12781f88033221c472801511ce000c43180310fe600a4015802f00320e72017c7f3006e2392015c88709722392013c01511ce098c01885470102107c213855308fe12741138287071e0cbc4774019891a10c4221842700e21d1a00ac01511da00bc45c802b109623ac11187f3003223a412188e5042600cc082802680670b1c0018863006218dc08688e3055e04d417c40158056212c00a824711c6090c47482370006218c47580310fe6151c2108483006a239200ac2750056212c00a806c805f017401788ed04ea01ea017c223005e23a400cc7f301020062017c02b10960444166402b91d6000c43187f300fa00ac45c8107023e00244a688e280571fcc01888eb11ca084c18e8425095e088c01788ed0006218c015894d130e238c16282af0f0900ae111802f11da1fcc47588e5042609d44748009020a1fac19988870006218c0188339005601e4476402b859609740928093005612b4206830c805f1fcc03e801991d6239c00188630fe600a4018802f11d2086c19d825f00920a2420f844b007e00cc00c403f91ce09dc1d188ee806723ac01788e906761fcc10d825f0062000c43180290092109c24e8285046e0aa2017c8eb0006218c3f980290062011c20f844b129a006647182f911c9002600487f300620d3a004c7f30006218c00c8009007e23a403f802f00be00c40ac842d008e107c210844b085226cc473803304ea2394476810b09ad006601f88e90006218c017805f006223ac02181cd008a1fcc025831d009e08dc2108977014a028c15688e504ba23440ac813f003223bc02c81f106ea019420a83a30511019630a81290cc50166011837106e613f405b404391d623a403f800310c600bc01888e704760194215843d014a010c022c20f11c9010e0018863005e23a447588e7047601fc032842f093a096c14282e102ad00fe47488e302aa23a447180310006218c47580e9085610f403f82af09b200240a54033840e00fc0d8402b810a0b3c1948548804f000c43180870062253447182f90912136200ec54709b602c2001c8e50056000c464884a8007009c47488eb0066238c105800300621fcc18e841f08960be400e40278066238c12e80270fe500ce475802b000600c4472803311d218dc425804311ce1fcc07d82c70039010e019894d11d100ce47288eb005600c410780330936108c02288e7008605944254043848e17e2019c8e511d6083c12e802b00060ce401887f3010200cc142884b046e0c7421284af021a010c186404591d6083c245839d00870b140594033805618dc47485f911d6000c19c8081043600ca013c02b00060ce401880270a8e136c1364037842623aa019c237048e048c142402b825a000a00ec33f11d9000e0188003040e010c02288e3003a00ac0828037046e090c42580330fe6012e18e807d12fd00de0218145003900ae00e80430056090c2fc402b8fe6000c0218207109600c400e826f052a08dc025842d02b1007647587f311ce010c00182070062239400e884b01a20b14163833511d9007608a8037003a25444738003040e00c444388eb11ca1fcc16580d1073a212c2468443011200ac45c40458086087c0014043803a010c471803b008a022c07980be808b221c47488eb11ca0b2c07887f28087000c0eb8220804f08dc11f85f91095000e00188e311d6009c3f982190359009e06e88ed118623ac00188e303aa1fcc443821905920402001c8e5000623ac01388ed058e040410987f2804f007400188eb037a239416e88e9041e040416580f3110d000e162804311ca007401888eb0fe6084c02c80450886020c474825d0102000c2188427063a212c00980c0800708dc02188e500760074018839d03fe239c0e28003134a091425282310092212c1a58421004e10a445c8065011204144a88886810700c41258241109603ec473405991ca007401881f3039a239c07d81388087239400e8031011602344ae88871172010c1628089088623ac3f98045884a00c4109832b063a23a4125884a8087007402c88eb06e205ca013c08d021e004c1af401d91ca02a4475804311d20ab4018820f015a0b1408c808301e6118c3f9884b09ee04c40228027020a238c0ae801c823302b415188eb008623a410780a905b60fa40d640f180620cac221808901e222e2056c8eb008623a410780a901660402054c043044202a410388eb008623a415681e703c21fcc4728139015a02ce16581d5110d02b60188118815323ac01882c5054613bc472811b086602cc05488f303c21fcc16f884b01f6239c02e80ac8237010c47284ef058a081c47588e9055a00c42fc884b008a238c0f087f302330cac07d84af11ce0c2419d822f11d901161ac8033047e0112056c233045e099425f82d68087010c08d88e3015a0a4447688e511d6082c163813d020102b608d88e3029a239c0e48043055a00c41038119015a17e44258033047a077c242842702cb0c743f941198236) (q (ReplayFast.packedGroup 6 0xb9c367400d803a006c005801111860dd41b880630ee21e9c0fe800d0c2604bc208878e803b006c005896706e21b8a00dc1d70016004400484b107a60db446189670686006c377867702c604fc29081b509921314238818902da14842628465027e1b5c1a183750122011407383df06ce0e5c0a0845508a6053c0ad401b82d200441a181d70012006c1d783568037002c00d81a9027e1a3c2d7812f08221a1a00dc16900220d0c0eb80090a9d002e2078375001500360d482f1122d002e20b801d00160024008816906e21e4c177813f0d15002e00d812d11860db4006801d030600244b3812f004e00ec1d380b9011a00ac00581a91132231406281010a760cfc4a68923123a0c3c3b2402b9156245c0cb8926804f21bc43c81a90015006e09784b1077a060c1b8812d11860db400e87e9062600ac2b982e5028604b40c180b900361fa4189812d030601ec1458273008604cc01380e30a7606a40174027856a018a00ec3711186259c36c800d03ae0044373834306a6130c24983750d8e007436f82e904ad007600889670dce0d0c00681d706a6230c36c83750d8e130c249801d04f608741788186803b259c373801d027e19e200ec96701f21b1a006c01109620ef44618967001a103c36c83710dce00741ba86c6803b007436f81fb04b21b4a00ec1db0d9209640db86d2801b105c1ba800d002200244618967004e02d400e8049006a0d8c06c808b10ea0eec43c4049816a00d40cc836311561f8c10c88a4806b06540578219042623da013c0b506da005c029401d803a250449b820d1045007600e892f0426204200ec20b04322062006c00d09620ef4008837100120f4c461806302020d0c20781690e3a07ec384824d0a0d0046008836d003a009a008c12f09620ef401a81fb03ae04b4008800906da230c4b3837506e20124025876f0dc2197c308804d00c5012e02586830cea18b42d8867b009b06a406283a101c1012e09f854301f202d2024c03509620ef41ba8313025a00440c18371028615cc0fd803b0172006c1f2403586da00d43aa803500220db446189670eee1ba43a6812f0c3100d6008836d1186259c20787790dd61d643a6812f0c3900ae4618967025e0a7a013c797081e1e52008c08f00210076208801c80230db40134009801212c41df8099031e0db40088027804e1aea008c02b002200241b68129009204bc01a404986da0024008802b0252104433480a10eb100d601a865a8057004400484b1077e02640c7836d024204b406f809f01dd009e20786b88023026425883bd00120db42b980110f2e007620b87ae8023026425883bd00120db42b9840f08221e52004c8c3001200442588099077a00742b982c101f9007610287448013004404c800909620efc0c783bd0fc215cc35740098022026425883bd003a002427088448013007400888450132259c46184b1077a0024008837506e2007401382bf03ea03d2013c299108a0afc19881f501aa009c0fe802b035202ac2fb893a80570cc448b891905e217da013c3310f3602d408e88fc803b026425883bd0ae604b41b88375077e063c1e9836d025e0134035851d01ce163a008c011004e028404f801d118619640948600803b0ab4013809f0142004425883bf0132063c1b688c306ea0dc40158129003900ae156864704b2025a013c01109620efc04c818f11861aac1ba83710d3a096435b401180560044013812d09620efc04c818f06ea0dc4024809d025e1642024c6350c5e18c40ee83828057004414e8027025a0ab400484b1077e02640c783d306da230c0b480a1013e0dd41b8812f0b360134015834309210046013812d00220284461813a802312c41df8099031e230c008402789620efc04c818f0d5e009c46180a1013e103c32a81290bf9009e20780270142027c024837506e204a4048865d04e21982024c2ad06ea1e6c1b8860b03c60ac2013c4b1077e02640c786ae801301244b3804f0012009c0508434804f012c0248967004d013e025812d108a04b409480090092259c04f80c2809712c41de809912ce15cc0248411094d00264b384b1077e02640c78009009312c41df8099031e259c34b83bd0dde012431f80a10da615cc033404989620efc04c818f12ce1a5c1de83b10252152c3694047808e04bc066404786f20bac209840d0f3d011637481fd0dad008e1ea802280870c5415d40058732001201fc2a30a060b0c096895b05b100e60b5813f12ea11b423384d108ba13cc2038160806f184c17e8750806b028442240338502195a018c08f0d6100be30f838f0c3900ae035812103fa0c7a014c08f0bd9009e20786ce804300f40398336803b0ae430b4015802a1bb200cc37d0175005601e816e8023103c3544009881e1a52001c8e50fe600dc00188630052002400a88e711ca00c42df400991ca0b1447582c711da0074004833511d1002647288eb003200243f982130006218c01482c5002a239c018808100921084214802101b226b400888b908b601a4425402191ca23ac00c8009003a1fcc10980310006218c01480810092108421482c711da0b1401388e30262032c010855f1095008600a88e70006218c22d8102803b239447582c711da002400a88e704c60ce419f88e9041e1fcc00a88e70006218c01880290102007402488e3084e127414282370476) (ReplayFast.packedGroup 5 0x4b4086400d824e10340068031005e004a006c031002614cc0bb81ab001a138c23484130df2113c4b8866d02560072009c373002500c627f802d805a128a017c12f02cd00b6039803d001a138c09b8176804704fc0c5400b8016101200dc6fb0d821ea434884e70f6d004e08980130046006c047802b07e6031c067401b811e10340534013805e01cc0158013060e14e2009c01b00e6004c01781e5005a1034373861707b60fdc27184690a2e04b4332402f825e006a016c01300e6223a014c27f0055009e09f81b2804300a40048789081a009a00ec623013e1d72005c7ef004200741e583cf0f761f340058191082611f2005c40107fe039407587c103aa002a00ec3cb003a0c8c010c3d1002a0f341e5802108f900761d983b9034200741b7802b006201dc017802c80631b7403d402f876a0ecc220401d87960f341bb8401079e0f4401780310042007405e812700ae1372018c02f08020ecc1dc83ff076e06ec36e807b05aa04a420c827504a20432017c3cb06460f341e5837707a211f400a87c30a2613743c883d107960f3428984dd005e04fc344402f87961374018402d8f761f2c10887c880570024269400d87e621040978413007a003436d804707ed003620684130c4600ac17f812d0eba140c161800c805700f420684130c460fdc0478725005600b43ae402b813e0ea200ec01d0f9900a620780278f160024209878c803b03b43de401b80e612ca00ac0150352004200ac0150022036c00d4015802206bc01e801480230024014400d811e0aac05c400b8f7a1efc2024009811e003400589670012103c34b40098016002400e85908013259c46180090022002c00683750c12009c20786aa804f036c062802e801b023c015800d0016004400488c312ce1a542c880c5004e00be0fe82f111560e9c43c402b811e0076097800b0d5d003600588c3011e1aa2005c01b025e230c00580fd003a003400d812f10890036008800b06ea02441b8800d02d2006c22c812f028d003600e800d00160db446189670dae1b3c1ba837101221b8c02282e303ba24aa00ec00d001612c41de88c3003a009e1ba8090803b07ec1988055036e081c14c80c88037003400584b1077a230c1ba8091003607ec0db829900aa0cc4064401b80160dd40488371001a060c00488c312ce00740de801b0fd204b405e802710d206a40204027812200dc0f181dd05e2081200ec00b06ea02441b8800d030600244b3801d025a02f44378877004e078c0d486e2803b002c1ba8371001a0db446189670039009e437887703c607740d486ce803b024402a8331126a248c0f181a9008a24fa00dc6d70b9a))) (q (q (ReplayFast.packedGroup 4 0x1418a841904ea04b4027801504a20e2c003836101fe007c0c081530371001e006801b0bda162c0fb80390099000e011800900060c4c007800b000e0112005c009009e002c00a837306ba2014489802b1235002e0048313009e00543e7800a801f0e6c003c3fb070e002a001c0230012001c047804f002a004c008800f017a000c1b987d710d6015c1b1886d002e21ca008c009009e00541cd80450f9e00240228007004600440278015004e00a200ec01d081e00c2013c58b068e009a014c00909aa0144016840f074a00d41b98028805b00240fb808f025a00f402d806f00c20062013c469099e0dec013801312e2103c0268507005e0072013c0130086141c017803080470024003808f001a17b40478009009e00540098027005a11b401181f6805b13044d3840f0095009e013803a802704b4047812f0012011c027840f005a026c009402b841a00aa02bc21100550156109802a80a70bc4015400d801a181200dc00d0035013e006847c806700340194019801a0062003c00d000d01360068148809700342db4049801a0632023c00d00e901160068228808700342864041801a1dea01ec00d0e6d00ee0068690806f00343dc4035801a1cea018c00d0de100b600686c0803b003437640138cde0036093800d005a004c1ea84fe8027) (ReplayFast.packedGroup 3 0x106403d832d04f2035c02484ec800307dc00e887f000201342c580f706d604fc006400580120014001808f009e0054009800707da00fc096806f017a0064438886703ee016c20480610069001e005802f01ae0014004804f002a04b40378487001e001c0128477002201241e4805301ca00cc3e940118fba226402a8894800f003c1498006801f023c004804f002a121c002812d00de002c01780d700260a3414980bd003221c442b886b059e00ca005c08f0012013c00a812d002600842f6805b02120132003c009011e004c096804f002a02f40af886e800b0c540048487000a0f941a040058006023c004848700f6)) (q (ReplayFast.packedGroup 1 0x13c00a8013000205a4283846708e6064c0028009009e0054003840f04aa01ec19682790082035c062819d080e2272003c0050012013c00a8479006e) (ReplayFast.packedGroup 0 0x24420812f011e00242f680090006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14421 : (runProg 6 (evenMask 217) (s14421,get4 s14421 0) p14421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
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
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h64 h79 h80 h84 h88 h96 h99 h108 h109 h116 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u88 (R u80 (R u71 Z368 71) 80) 88)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u86 := (R u96 (R u88 (R u84 Z1219 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u96 (R u88 (R u80 Z1640 80) 88) 96)
  have u94 := (R u96 (R u88 (R u80 Z1646 80) 88) 96)
  have u128 := (R u96 (R u88 (R u80 Z1652 80) 88) 96)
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
  have good : Claims4 f s14421 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6843 u68 68) u92 92),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1788,(R u126 Z3205 126),(R Z4875 u127 127)⟩,⟨⟨(R u7 Z341 7),(R (R Z7202 u82 82) u83 83),(R u7 Z341 7),(R u7 Z341 7)⟩,Z2044,Z3632,(R Z5268 u86 86)⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R (R Z7627 u83 83) u108 108),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,Z2259,(R Z4048 u127 127),Z5663⟩,⟨(R u121 Z1280 121),Z2767,(R Z4720 u127 127),(R Z5819 u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z6878 u68 68) u108 108),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1866 u68 68) u99 99) u108 108),Z3352,(R Z4901 u120 120)⟩,⟨⟨Z459,(R Z7262 u95 95),Z459,Z459⟩,(R u57 Z2095 57),Z3708,Z5377⟩,⟨⟨(R u7 Z720 7),(R Z7760 u92 92),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2402,Z4334,(R Z5697 u127 127)⟩,⟨(R (R (R Z1389 u83 83) u92 92) u95 95),(R (R Z2877 u87 87) u127 127),Z4749,(R Z5852 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6901,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1951,Z3425,Z4970⟩,⟨⟨Z491,Z7342,Z491,Z491⟩,Z2187,Z3780,(R Z5417 u127 127)⟩,⟨⟨(R Z938 u20 20),(R (R Z7829 u99 99) u108 108),(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R Z2501 u108 108) u128 128),(R Z4420 u127 127),(R Z5758 u120 120)⟩,⟨Z1566,(R u121 Z2960 121),Z4802,(R Z6194 u92 92)⟩⟩,⟨⟨⟨Z267,(R (R Z7085 u82 82) u92 92),Z267,Z267⟩,(R u7 Z1987 7),Z3530,(R Z5044 u120 120)⟩,⟨⟨Z550,(R (R (R Z7588 u83 83) u92 92) u95 95),Z550,Z550⟩,Z2243,Z3854,Z5494⟩,⟨(R u7 Z1143 7),Z2613,(R Z4644 u109 109),(R (R Z5793 u109 109) u120 120)⟩,⟨Z1740,(R u57 Z3031 57),Z4847,(R Z6756 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6856 u68 68) u99 99),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1819,(R u64 Z3221 64),Z4885⟩,⟨⟨(R u1 Z398 1),(R (R Z7220 u83 83) u99 99),(R u1 Z398 1),(R u1 Z398 1)⟩,Z2055,Z3644,(R Z5296 u86 86)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z7737 u92 92) u95 95) u108 108),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,Z2264,Z4108,(R Z5671 u127 127)⟩,⟨(R (R Z1313 u30 30) u58 58),(R u126 Z2806 126),(R (R Z4728 u120 120) u127 127),(R (R Z5835 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6887 u82 82),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1897,Z3373,(R Z4927 u86 86)⟩,⟨⟨Z473,(R Z7273 u99 99),Z473,Z473⟩,(R u121 Z2123 121),Z3716,(R Z5387 u120 120)⟩,⟨⟨(R u96 (R u80 Z796 80) 96),(R Z7798 u99 99),(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,Z2426,Z4344,(R Z5704 u127 127)⟩,⟨Z1397,(R u57 Z2940 57),(R Z4774 u86 86),(R Z5862 u127 127)⟩⟩,⟨⟨⟨Z163,(R (R Z6949 u82 82) u92 92),Z163,Z163⟩,Z1962,Z3439,Z5015⟩,⟨⟨Z519,(R (R Z7363 u95 95) u99 99),Z519,Z519⟩,Z2196,Z3786,(R Z5463 u127 127)⟩,⟨Z1023,(R u121 Z2538 121),Z4494,Z5769⟩,⟨(R u1 Z1666 1),(R u121 Z2964 121),Z4806,(R (R Z6542 u92 92) u99 99)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u86 86),(R Z7129 u92 92),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,(R u7 Z1995 7),Z3564,(R Z5050 u127 127)⟩,⟨⟨Z560,(R (R Z7592 u83 83) u92 92),Z560,Z560⟩,Z2247,Z3866,(R Z5500 u120 120)⟩,⟨(R u57 Z1239 57),(R (R Z2665 u83 83) u99 99),(R Z4662 u120 120),(R Z5799 u120 120)⟩,⟨Z1753,(R u121 Z3047 121),Z4859,(R Z6761 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6862 u68 68),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1825,(R u64 (R u62 Z3267 62) 64),Z4889⟩,⟨⟨(R u65 Z422 65),Z7235,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z2078 u72 72),Z3651,(R (R Z5312 u86 86) u127 127)⟩,⟨⟨(R u80 Z680 80),(R (R Z7744 u92 92) u108 108),(R u80 Z680 80),(R u80 Z680 80)⟩,(R (R Z2316 u46 46) u61 61),(R Z4240 u86 86),Z5678⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),Z2827,Z4735,Z5841⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6892 u95 95),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1920,Z3384,Z4946⟩,⟨⟨Z481,(R Z7287 u108 108),Z481,Z481⟩,(R (R Z2157 u46 46) u58 58),Z3733,Z5401⟩,⟨⟨(R u80 (R (R Z806 u72 72) u79 79) 80),(R Z7808 u108 108),(R u80 (R (R Z806 u72 72) u79 79) 80),(R u80 (R (R Z806 u72 72) u79 79) 80)⟩,(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z4366 u127 127),Z5723⟩,⟨(R (R Z1420 u20 20) u32 32),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4783 u86 86) u127 127),(R Z5868 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6995 u92 92),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1971,Z3456,(R Z5020 u127 127)⟩,⟨⟨(R Z540 u79 79),(R (R (R Z7491 u82 82) u83 83) u92 92),(R Z540 u79 79),(R Z540 u79 79)⟩,Z2210,Z3806,Z5471⟩,⟨(R (R Z1070 u86 86) u87 87),(R u121 Z2551 121),Z4594,(R Z5776 u120 120)⟩,⟨(R u65 Z1695 65),(R u126 (R u121 Z2998 121) 126),Z4816,(R Z6713 u68 68)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z7134 u92 92),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z2012 71),Z3570,(R Z5198 u86 86)⟩,⟨⟨(R Z569 u16 16),(R (R (R Z7601 u83 83) u95 95) u108 108),(R Z569 u16 16),(R Z569 u16 16)⟩,Z2251,Z3976,(R Z5508 u127 127)⟩,⟨(R u121 Z1265 121),(R u116 (R u84 Z2707 84) 116),(R Z4670 u127 127),(R Z5804 u120 120)⟩,⟨Z1759,(R u121 Z3060 121),(R Z4865 u120 120),(R (R (R Z6802 u68 68) u82 82) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6868 u68 68) u99 99),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1833,Z3318,(R Z4895 u120 120)⟩,⟨⟨Z440,(R (R Z7253 u92 92) u108 108),Z440,Z440⟩,(R (R Z2082 u72 72) u120 120),Z3690,Z5353⟩,⟨⟨Z696,(R (R Z7751 u92 92) u99 99),Z696,Z696⟩,(R u126 Z2391 126),Z4308,(R Z5690 u120 120)⟩,⟨Z1349,Z2863,Z4742,(R Z5847 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6896,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1925,Z3390,(R Z4951 u127 127)⟩,⟨⟨Z487,(R (R Z7322 u83 83) u92 92),Z487,Z487⟩,Z2180,Z3763,(R Z5409 u120 120)⟩,⟨⟨(R u65 Z854 65),(R (R Z7823 u99 99) u108 108),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2454,Z4404,(R (R Z5751 u120 120) u127 127)⟩,⟨(R (R Z1495 u94 94) u95 95),(R u121 Z2953 121),Z4794,(R (R Z5872 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z7049 u108 108),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1977,Z3505,(R Z5028 u127 127)⟩,⟨⟨(R Z545 u79 79),(R (R (R Z7548 u82 82) u99 99) u108 108),(R Z545 u79 79),(R Z545 u79 79)⟩,(R Z2238 u108 108),Z3833,(R Z5480 u127 127)⟩,⟨Z1082,(R (R Z2585 u54 54) u58 58),(R Z4618 u127 127),(R Z5782 u127 127)⟩,⟨Z1723,(R u57 Z3021 57),Z4839,(R (R Z6741 u68 68) u99 99)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R Z7154 u99 99) u108 108),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u71 Z2023 71),Z3594,(R (R Z5221 u86 86) u127 127)⟩,⟨⟨Z609,(R (R Z7608 u83 83) u108 108),Z609,Z609⟩,Z2255,Z4012,(R (R Z5585 u120 120) u127 127)⟩,⟨(R u121 Z1274 121),Z2719,(R Z4692 u127 127),(R Z5810 u127 127)⟩,⟨Z1763,(R (R (R Z3120 u92 92) u108 108) u128 128),Z4869,(R (R (R Z6814 u68 68) u83 83) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z6844 u68 68) u92 92) u108 108),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1790,(R u126 Z3207 126),(R Z4876 u109 109)⟩,⟨⟨Z387,(R (R Z7205 u82 82) u92 92),Z387,Z387⟩,Z2047,Z3633,(R Z5280 u86 86)⟩,⟨⟨(R Z650 u109 109),(R (R Z7643 u92 92) u95 95),(R Z650 u109 109),(R Z650 u109 109)⟩,Z2260,Z4060,Z5665⟩,⟨Z1288,Z2770,(R Z4722 u120 120),(R (R Z5820 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z6880 u68 68) u108 108),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1871,Z3353,(R (R Z4902 u120 120) u127 127)⟩,⟨⟨Z461,(R Z7264 u95 95),Z461,Z461⟩,(R u121 Z2112 121),Z3712,(R Z5379 u120 120)⟩,⟨⟨(R u7 Z722 7),(R (R Z7763 u92 92) u108 108),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2404,Z4336,Z5698⟩,⟨(R (R Z1390 u92 92) u95 95),(R u64 Z2886 64),(R Z4750 u127 127),(R Z5854 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6913 u108 108),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1954,Z3427,Z4992⟩,⟨⟨Z492,(R (R Z7353 u92 92) u95 95),Z492,Z492⟩,(R Z2188 u108 108),Z3782,Z5421⟩,⟨⟨(R Z940 u20 20),(R Z7831 u99 99),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u57 Z2509 57),Z4478,Z5759⟩,⟨(R Z1574 u32 32),(R u121 Z2961 121),Z4803,(R (R Z6362 u82 82) u92 92)⟩⟩,⟨⟨⟨Z268,(R (R Z7097 u83 83) u92 92),Z268,Z268⟩,(R u7 Z1990 7),Z3531,Z5045⟩,⟨⟨Z554,(R (R Z7589 u83 83) u92 92),Z554,Z554⟩,Z2244,Z3859,(R Z5496 u120 120)⟩,⟨(R u7 Z1146 7),Z2632,(R (R Z4648 u109 109) u127 127),(R Z5794 u109 109)⟩,⟨Z1743,(R u57 Z3032 57),(R Z4848 u127 127),(R (R Z6757 u68 68) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6858 u68 68),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1820,Z3231,(R Z4886 u120 120)⟩,⟨⟨(R u65 Z415 65),(R (R Z7223 u83 83) u108 108),(R u65 Z415 65),(R u65 Z415 65)⟩,Z2058,Z3645,(R (R Z5297 u86 86) u127 127)⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z7738 u92 92) u95 95),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,Z2266,Z4116,(R Z5672 u109 109)⟩,⟨(R (R Z1314 u30 30) u58 58),(R u126 Z2815 126),(R Z4730 u127 127),(R (R (R Z5836 u109 109) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6888 u83 83),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1900,Z3375,(R Z4928 u86 86)⟩,⟨⟨Z476,(R (R Z7274 u99 99) u108 108),Z476,Z476⟩,(R u121 Z2125 121),Z3722,(R Z5389 u127 127)⟩,⟨⟨(R u80 Z797 80),(R (R Z7799 u99 99) u108 108),(R u80 Z797 80),(R u80 Z797 80)⟩,Z2427,Z4350,(R Z5705 u120 120)⟩,⟨Z1398,(R u57 Z2941 57),(R Z4775 u86 86),Z5864⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z6961 u83 83) u92 92),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1963,Z3443,Z5016⟩,⟨⟨Z522,(R (R Z7366 u95 95) u108 108),Z522,Z522⟩,Z2198,Z3789,Z5464⟩,⟨Z1032,(R u121 Z2542 121),(R Z4502 u120 120),(R Z5771 u120 120)⟩,⟨(R u1 Z1672 1),(R u126 (R u121 Z2992 121) 126),Z4807,(R Z6550 u92 92)⟩⟩,⟨⟨⟨(R Z295 u72 72),(R (R Z7130 u92 92) u99 99),(R Z295 u72 72),(R Z295 u72 72)⟩,(R u7 Z1996 7),Z3566,(R Z5054 u120 120)⟩,⟨⟨Z561,(R (R (R Z7593 u83 83) u92 92) u108 108),Z561,Z561⟩,Z2248,Z3868,(R Z5502 u127 127)⟩,⟨(R u57 Z1242 57),(R u116 (R u84 Z2696 84) 116),(R Z4664 u120 120),Z5800⟩,⟨Z1755,(R u121 Z3048 121),Z4861,(R (R Z6770 u68 68) u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6864 u68 68) u99 99),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1827,(R u64 (R u62 Z3275 62) 64),(R Z4891 u120 120)⟩,⟨⟨(R u65 Z424 65),(R (R Z7248 u92 92) u95 95),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z2079 u72 72) u120 120),Z3658,Z5321⟩,⟨⟨Z683,(R Z7747 u92 92),Z683,Z683⟩,(R u126 Z2386 126),(R Z4248 u86 86),(R Z5679 u127 127)⟩,⟨Z1341,Z2830,Z4736,(R Z5842 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6893,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1922 u109 109),Z3385,Z4947⟩,⟨⟨Z484,(R Z7289 u108 108),Z484,Z484⟩,(R (R Z2159 u46 46) u58 58),Z3754,(R Z5402 u127 127)⟩,⟨⟨(R u1 Z814 1),Z7809,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z4368 u127 127),Z5736⟩,⟨Z1461,(R u121 Z2949 121),Z4787,(R Z5869 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z7018 u99 99) u108 108),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1974,Z3498,Z5024⟩,⟨⟨(R Z541 u79 79),(R (R (R Z7492 u82 82) u83 83) u95 95),(R Z541 u79 79),(R Z541 u79 79)⟩,Z2212,Z3823,(R Z5472 u127 127)⟩,⟨(R (R Z1072 u86 86) u87 87),(R (R (R Z2581 u52 52) u54 54) u58 58),Z4596,(R Z5778 u127 127)⟩,⟨(R u65 Z1703 65),Z3018,Z4817,(R (R Z6721 u68 68) u92 92)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z7136 u92 92),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z2013 71),Z3572,(R Z5212 u86 86)⟩,⟨⟨(R u80 Z573 80),(R (R Z7602 u83 83) u95 95),(R u80 Z573 80),(R u80 Z573 80)⟩,Z2252,Z3988,(R Z5529 u120 120)⟩,⟨(R u121 Z1268 121),(R u116 (R u84 Z2708 84) 116),(R Z4672 u127 127),Z5805⟩,⟨Z1760,Z3071,Z4866,(R (R (R Z6808 u68 68) u83 83) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6874 u68 68) u108 108),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1836,Z3326,Z4896⟩,⟨⟨Z452,(R Z7254 u92 92),Z452,Z452⟩,Z2083,Z3691,(R Z5360 u120 120)⟩,⟨⟨(R Z703 u94 94),(R (R Z7753 u92 92) u99 99),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u126 Z2393 126),(R Z4312 u127 127),Z5691⟩,⟨Z1358,(R (R (R Z2873 u87 87) u120 120) u127 127),Z4745,(R Z5849 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6897 u108 108),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1928,Z3413,(R Z4963 u120 120)⟩,⟨⟨Z488,(R Z7329 u83 83),Z488,Z488⟩,(R Z2183 u108 108),Z3775,(R Z5411 u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z7824 u99 99),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2459,Z4408,(R Z5752 u127 127)⟩,⟨(R (R Z1496 u94 94) u95 95),(R u121 Z2955 121),(R Z4796 u120 120),(R (R Z5990 u68 68) u92 92)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7058 u92 92),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u7 Z1981 7),Z3506,Z5037⟩,⟨⟨Z546,(R (R Z7557 u82 82) u108 108),Z546,Z546⟩,(R (R Z2239 u99 99) u108 108),Z3835,Z5490⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4620 u127 127),(R Z5786 u120 120)⟩,⟨Z1724,(R u57 Z3022 57),Z4840,(R (R Z6744 u68 68) u108 108)⟩⟩,⟨⟨⟨(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87),(R Z7169 u108 108),(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87),(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87)⟩,Z2030,Z3609,(R Z5253 u86 86)⟩,⟨⟨Z620,(R (R (R Z7614 u83 83) u99 99) u108 108),Z620,Z620⟩,Z2256,Z4024,(R Z5586 u127 127)⟩,⟨(R u121 Z1276 121),(R (R Z2741 u54 54) u61 61),(R Z4698 u120 120),(R Z5814 u120 120)⟩,⟨Z1764,(R u126 (R u121 Z3155 121) 126),Z4871,(R (R (R Z6839 u68 68) u92 92) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z6847 u68 68) u92 92),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1791,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z4882 u109 109) u127 127)⟩,⟨⟨(R u1 Z389 1),(R (R Z7206 u82 82) u95 95),(R u1 Z389 1),(R u1 Z389 1)⟩,Z2052,Z3641,(R Z5283 u86 86)⟩,⟨⟨Z652,(R (R Z7648 u92 92) u108 108),Z652,Z652⟩,Z2261,Z4064,(R Z5669 u120 120)⟩,⟨(R (R Z1310 u30 30) u58 58),Z2771,(R Z4724 u120 120),(R Z5821 u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6884,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1879,Z3355,(R Z4903 u127 127)⟩,⟨⟨Z462,(R Z7265 u99 99),Z462,Z462⟩,(R u121 Z2117 121),Z3713,Z5380⟩,⟨⟨(R u7 Z723 7),(R (R Z7765 u92 92) u108 108),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2407,(R Z4340 u109 109),(R Z5701 u127 127)⟩,⟨(R (R Z1391 u83 83) u92 92),(R (R (R Z2901 u24 24) u52 52) u54 54),(R Z4768 u86 86),(R Z5860 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6922 u92 92),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1956,Z3430,(R Z4999 u120 120)⟩,⟨⟨Z503,(R (R Z7358 u92 92) u108 108),Z503,Z503⟩,Z2189,Z3783,(R Z5451 u120 120)⟩,⟨⟨(R Z941 u20 20),Z7847,(R Z941 u20 20),(R Z941 u20 20)⟩,(R u57 Z2512 57),Z4486,(R Z5760 u127 127)⟩,⟨Z1659,(R u121 Z2962 121),Z4804,(R (R Z6410 u83 83) u92 92)⟩⟩,⟨⟨⟨Z269,(R Z7108 u92 92),Z269,Z269⟩,(R u7 Z1992 7),Z3534,(R Z5046 u127 127)⟩,⟨⟨Z555,(R (R (R Z7590 u83 83) u92 92) u99 99),Z555,Z555⟩,Z2245,Z3861,Z5497⟩,⟨(R u7 Z1148 7),(R Z2634 u52 52),Z4650,(R (R Z5795 u109 109) u127 127)⟩,⟨Z1746,(R u57 Z3034 57),Z4852,(R Z6759 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6859 u68 68) u108 108),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1822,(R u64 (R u62 Z3265 62) 64),Z4887⟩,⟨⟨(R u65 Z418 65),(R Z7226 u83 83),(R u65 Z418 65),(R u65 Z418 65)⟩,Z2061,Z3647,(R (R Z5310 u86 86) u120 120)⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z7740 u92 92) u95 95),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,Z2267,(R Z4120 u127 127),Z5673⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R Z2821 u86 86) u120 120),(R Z4732 u127 127),(R (R Z5837 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6889,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1903,Z3378,(R Z4932 u86 86)⟩,⟨⟨Z479,(R Z7275 u99 99),Z479,Z479⟩,Z2136,Z3725,Z5399⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R Z7800 u99 99),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,Z2432,(R Z4358 u120 120),(R (R Z5706 u120 120) u127 127)⟩,⟨Z1404,(R u57 Z2946 57),(R Z4778 u86 86),(R Z5866 u120 120)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z6967 u83 83) u108 108),(R Z165 u20 20),(R Z165 u20 20)⟩,Z1965,Z3446,(R Z5018 u120 120)⟩,⟨⟨Z529,(R Z7380 u99 99),Z529,Z529⟩,Z2202,Z3801,Z5468⟩,⟨Z1044,(R u121 Z2544 121),(R Z4510 u127 127),Z5772⟩,⟨(R u65 Z1692 65),(R u126 (R u121 Z2996 121) 126),(R Z4810 u120 120),(R (R Z6554 u92 92) u108 108)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u86 86),(R Z7132 u92 92),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,(R u7 Z1997 7),Z3568,(R (R Z5055 u120 120) u127 127)⟩,⟨⟨Z562,(R (R Z7594 u83 83) u92 92),Z562,Z562⟩,Z2249,Z3875,(R Z5506 u120 120)⟩,⟨(R u57 Z1244 57),(R u116 (R u84 Z2701 84) 116),Z4666,(R Z5801 u127 127)⟩,⟨Z1756,(R u121 Z3058 121),Z4862,(R (R (R Z6799 u68 68) u82 82) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z6865 u68 68) u99 99) u108 108),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1829,(R u64 (R u62 Z3276 62) 64),Z4892⟩,⟨⟨(R u65 Z428 65),(R (R Z7250 u92 92) u99 99),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z2080 u72 72) u120 120),Z3661,(R Z5324 u120 120)⟩,⟨⟨(R u80 Z689 80),(R (R Z7749 u92 92) u99 99),(R u80 Z689 80),(R u80 Z689 80)⟩,(R u126 Z2388 126),(R (R Z4252 u86 86) u127 127),(R Z5680 u109 109)⟩,⟨Z1346,Z2836,Z4739,(R Z5844 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6894 u99 99),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1923 u109 109),Z3386,(R Z4949 u120 120)⟩,⟨⟨Z485,Z7291,Z485,Z485⟩,(R (R Z2161 u46 46) u58 58),Z3756,Z5406⟩,⟨⟨(R u1 Z817 1),(R Z7812 u108 108),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z2452 u79 79) u127 127),Z4388,Z5745⟩,⟨(R (R Z1469 u30 30) u61 61),(R u121 Z2951 121),Z4790,(R (R Z5870 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7031 u108 108),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1975,Z3500,(R Z5026 u120 120)⟩,⟨⟨Z543,(R (R (R Z7522 u82 82) u92 92) u95 95),Z543,Z543⟩,(R (R Z2236 u99 99) u108 108),Z3827,Z5476⟩,⟨(R (R Z1073 u86 86) u87 87),(R (R (R Z2582 u52 52) u54 54) u58 58),Z4608,(R Z5780 u120 120)⟩,⟨(R u65 Z1704 65),(R u57 Z3019 57),Z4820,(R Z6731 u68 68)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z7145 u99 99),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u71 Z2018 71),Z3585,(R Z5217 u86 86)⟩,⟨⟨(R (R (R Z596 u68 68) u92 92) u108 108),(R (R Z7604 u83 83) u95 95),(R (R (R Z596 u68 68) u92 92) u108 108),(R (R (R Z596 u68 68) u92 92) u108 108)⟩,Z2253,Z3996,Z5542⟩,⟨(R u121 Z1270 121),(R u116 (R u84 Z2712 84) 116),(R Z4684 u120 120),(R Z5806 u127 127)⟩,⟨Z1761,(R u64 Z3090 64),(R Z4867 u127 127),(R (R Z6810 u68 68) u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6875 u68 68),(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1839 u52 52),Z3328,(R Z4897 u127 127)⟩,⟨⟨Z453,(R Z7256 u92 92),Z453,Z453⟩,(R u57 Z2086 57),Z3696,(R Z5362 u127 127)⟩,⟨⟨(R u7 Z716 7),(R (R Z7755 u92 92) u108 108),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u126 Z2394 126),Z4316,(R Z5692 u127 127)⟩,⟨Z1364,(R (R (R Z2875 u87 87) u120 120) u127 127),Z4746,(R Z5850 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6898,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1931,Z3415,Z4964⟩,⟨⟨Z489,(R Z7333 u92 92),Z489,Z489⟩,(R Z2185 u108 108),Z3776,(R Z5415 u120 120)⟩,⟨⟨(R (R Z859 u82 82) u83 83),(R Z7826 u99 99),(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,(R u80 Z2484 80),(R Z4412 u120 120),Z5754⟩,⟨(R (R Z1497 u94 94) u95 95),(R u121 Z2956 121),Z4797,(R Z6130 u92 92)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7059 u95 95),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u7 Z1984 7),Z3519,(R Z5039 u120 120)⟩,⟨⟨Z548,(R (R Z7568 u83 83) u92 92),Z548,Z548⟩,(R (R Z2240 u99 99) u108 108),Z3839,(R Z5491 u120 120)⟩,⟨(R (R Z1101 u30 30) u54 54),(R u116 Z2598 116),(R Z4624 u109 109),(R (R Z5787 u120 120) u127 127)⟩,⟨Z1726,(R u57 Z3029 57),Z4842,(R (R Z6754 u68 68) u92 92)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z7176,(R u7 Z335 7),(R u7 Z335 7)⟩,Z2041,Z3613,(R (R Z5255 u86 86) u120 120)⟩,⟨⟨Z625,(R (R Z7615 u83 83) u99 99),Z625,Z625⟩,Z2257,(R Z4038 u120 120),(R Z5660 u120 120)⟩,⟨(R u121 Z1277 121),Z2761,(R Z4706 u127 127),(R (R Z5815 u120 120) u127 127)⟩,⟨Z1773,(R u126 (R u121 Z3157 121) 126),(R Z4873 u120 120),(R (R Z6840 u68 68) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z6852 u68 68) u95 95) u108 108),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1818,(R u64 Z3220 64),Z4884⟩,⟨⟨(R u1 Z392 1),(R (R Z7217 u83 83) u92 92),(R u1 Z392 1),(R u1 Z392 1)⟩,Z2053,Z3642,(R (R Z5295 u86 86) u120 120)⟩,⟨⟨Z657,(R Z7672 u99 99),Z657,Z657⟩,Z2262,Z4084,Z5670⟩,⟨(R (R Z1311 u30 30) u58 58),(R u126 Z2803 126),(R (R Z4726 u120 120) u127 127),(R (R Z5822 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6885,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1894,Z3359,(R Z4921 u86 86)⟩,⟨⟨Z470,Z7267,Z470,Z470⟩,(R u121 Z2119 121),Z3715,(R Z5381 u127 127)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z7778 u95 95) u99 99) u108 108),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2413,Z4342,(R Z5702 u120 120)⟩,⟨(R (R (R Z1392 u83 83) u92 92) u95 95),(R u57 Z2939 57),(R Z4769 u86 86),(R (R Z5861 u120 120) u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z6923 u95 95),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1957,Z3433,(R Z5001 u127 127)⟩,⟨⟨Z515,(R Z7359 u92 92),Z515,Z515⟩,Z2194,Z3784,(R Z5453 u127 127)⟩,⟨⟨(R Z942 u20 20),(R Z7850 u108 108),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u57 Z2518 57),Z4488,(R Z5766 u109 109)⟩,⟨(R u1 Z1663 1),(R u121 Z2963 121),(R Z4805 u109 109),(R (R Z6412 u83 83) u92 92)⟩⟩,⟨⟨⟨Z270,(R (R Z7128 u92 92) u95 95),Z270,Z270⟩,(R u7 Z1993 7),Z3563,(R Z5048 u120 120)⟩,⟨⟨Z556,(R (R Z7591 u83 83) u92 92),Z556,Z556⟩,Z2246,Z3864,(R Z5498 u127 127)⟩,⟨Z1235,(R Z2637 u52 52),Z4654,Z5798⟩,⟨Z1749,(R u121 Z3046 121),(R Z4856 u120 120),(R (R Z6760 u68 68) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6860 u68 68),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1823,(R u64 (R u62 Z3266 62) 64),(R Z4888 u127 127)⟩,⟨⟨(R u65 Z421 65),(R Z7229 u95 95),(R u65 Z421 65),(R u65 Z421 65)⟩,Z2067,Z3649,(R (R (R Z5311 u86 86) u120 120) u127 127)⟩,⟨⟨(R u80 Z679 80),(R (R Z7741 u92 92) u99 99),(R u80 Z679 80),(R u80 Z679 80)⟩,Z2310,(R Z4236 u86 86),(R Z5677 u120 120)⟩,⟨(R (R Z1337 u92 92) u94 94),Z2826,(R Z4734 u86 86),(R Z5840 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6891 u92 92),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1919 u109 109),Z3380,Z4940⟩,⟨⟨Z480,Z7284,Z480,Z480⟩,Z2151,Z3729,(R Z5400 u120 120)⟩,⟨⟨(R u96 (R u80 Z803 80) 96),(R Z7802 u99 99),(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,(R (R Z2449 u79 79) u109 109),Z4364,(R Z5707 u127 127)⟩,⟨Z1410,(R u57 Z2947 57),(R (R Z4781 u86 86) u120 120),(R (R Z5867 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z6992 u92 92) u95 95),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1969,Z3454,Z5019⟩,⟨⟨Z535,(R Z7392 u108 108),Z535,Z535⟩,Z2207,Z3803,(R Z5470 u120 120)⟩,⟨Z1049,(R u121 Z2550 121),Z4548,(R Z5773 u127 127)⟩,⟨(R u65 Z1694 65),(R u126 (R u121 Z2997 121) 126),(R Z4812 u127 127),(R Z6568 u92 92)⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u86 86),(R (R Z7133 u92 92) u108 108),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,(R u71 Z2007 71),Z3569,(R Z5056 u127 127)⟩,⟨⟨Z566,(R (R Z7596 u83 83) u92 92),Z566,Z566⟩,Z2250,Z3881,(R (R Z5507 u120 120) u127 127)⟩,⟨(R u57 Z1248 57),(R u116 (R u84 Z2702 84) 116),Z4668,Z5802⟩,⟨Z1758,(R u121 Z3059 121),Z4863,(R (R Z6801 u68 68) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6866 u68 68) u99 99),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1831,(R u64 (R u62 Z3278 62) 64),(R Z4893 u127 127)⟩,⟨⟨(R u65 Z431 65),(R Z7252 u92 92),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z2081 u72 72) u120 120),Z3670,(R Z5326 u127 127)⟩,⟨⟨(R u80 Z693 80),(R (R (R Z7750 u92 92) u99 99) u108 108),(R u80 Z693 80),(R u80 Z693 80)⟩,(R u126 Z2390 126),Z4276,(R (R Z5686 u109 109) u127 127)⟩,⟨Z1347,Z2843,Z4741,(R Z5846 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6895,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1924,Z3388,Z4950⟩,⟨⟨Z486,(R Z7320 u83 83),Z486,Z486⟩,(R (R Z2162 u46 46) u58 58),Z3757,(R Z5407 u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z7814 u108 108),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R (R Z2453 u79 79) u109 109) u127 127),Z4396,(R Z5750 u120 120)⟩,⟨(R (R Z1472 u30 30) u61 61),(R u121 Z2952 121),Z4793,(R Z5871 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7043 u92 92),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1976,Z3501,Z5027⟩,⟨⟨(R Z544 u79 79),(R (R Z7547 u82 82) u99 99),(R Z544 u79 79),(R Z544 u79 79)⟩,(R (R Z2237 u99 99) u108 108),Z3830,(R Z5478 u120 120)⟩,⟨(R Z1074 u86 86),(R (R Z2584 u52 52) u58 58),(R Z4610 u120 120),Z5781⟩,⟨Z1712,(R u57 Z3020 57),Z4838,(R (R Z6738 u68 68) u92 92)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z7148 u108 108),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u71 Z2019 71),Z3589,(R (R Z5219 u86 86) u120 120)⟩,⟨⟨Z599,(R (R Z7605 u83 83) u99 99),Z599,Z599⟩,Z2254,Z4004,(R Z5584 u120 120)⟩,⟨(R u121 Z1271 121),(R (R u116 Z2713 116) u120 120),Z4688,(R Z5808 u120 120)⟩,⟨Z1762,(R (R Z3095 u52 52) u58 58),(R Z4868 u109 109),(R (R (R Z6811 u68 68) u83 83) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6877 u68 68),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u116 Z1856 116),Z3351,(R Z4900 u127 127)⟩,⟨⟨Z456,(R (R Z7261 u95 95) u108 108),Z456,Z456⟩,(R u57 Z2089 57),Z3707,Z5376⟩,⟨⟨(R u7 Z719 7),(R (R Z7759 u92 92) u108 108),(R u7 Z719 7),(R u7 Z719 7)⟩,Z2401,Z4322,(R Z5695 u120 120)⟩,⟨(R (R (R Z1388 u83 83) u92 92) u95 95),(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z4748 u120 120),(R (R Z5851 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6900,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1937,Z3422,(R Z4965 u127 127)⟩,⟨⟨Z490,(R Z7334 u95 95),Z490,Z490⟩,(R Z2186 u108 108),Z3778,(R (R Z5416 u120 120) u127 127)⟩,⟨⟨Z882,(R (R Z7827 u99 99) u108 108),Z882,Z882⟩,(R u80 Z2489 80),Z4416,Z5756⟩,⟨(R Z1498 u94 94),(R u121 Z2957 121),(R Z4798 u127 127),(R Z6132 u92 92)⟩⟩,⟨⟨⟨Z247,Z7067,Z247,Z247⟩,(R u7 Z1986 7),Z3524,Z5042⟩,⟨⟨Z549,(R (R Z7569 u83 83) u95 95),Z549,Z549⟩,(R Z2241 u99 99),Z3840,(R Z5493 u127 127)⟩,⟨(R u7 Z1141 7),(R Z2611 u82 82),(R Z4636 u109 109),(R Z5788 u127 127)⟩,⟨Z1734,(R u57 Z3030 57),(R Z4846 u120 120),(R (R Z6755 u68 68) u95 95)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z7185,(R u7 Z338 7),(R u7 Z338 7)⟩,Z2042,Z3620,(R (R Z5257 u86 86) u127 127)⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z7624 u83 83),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,Z2258,(R Z4046 u127 127),Z5661⟩,⟨(R u121 Z1279 121),Z2766,Z4716,(R Z5816 u127 127)⟩,⟨Z1787,(R u126 Z3204 126),Z4874,(R (R (R Z6841 u68 68) u92 92) u99 99)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14421 ok14421)
