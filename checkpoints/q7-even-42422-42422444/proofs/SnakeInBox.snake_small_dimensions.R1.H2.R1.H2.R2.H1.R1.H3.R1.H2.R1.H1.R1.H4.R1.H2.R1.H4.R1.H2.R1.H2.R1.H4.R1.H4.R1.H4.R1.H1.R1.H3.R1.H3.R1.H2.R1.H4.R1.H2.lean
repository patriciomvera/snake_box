import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s26655 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918833285130780683) (lf 57349) (lf 57349)) (node (lf 7449600047) (lf 954863183003811894) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 1130494775867523092) (lf 6375989319) (lf 6375989319)) (node (lf 16175186156) (lf 828747000811290650) (lf 16175186156) (lf 16175186156))) (node (node (lf 13691617421) (lf 1117010364392734806) (lf 13691617421) (lf 13691617421)) (node (lf 9076626847213796245654) (lf 1035930177333149754) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 138000521101360) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056381) (lf 882806689014251576) (lf 2056381) (lf 2056381))) (node (node (lf 1515669) (lf 119855223881756) (lf 1515669) (lf 1515669)) (node (lf 55530505183301) (lf 963886876946251860) (lf 55530505183301) (lf 55530505183301)) (node (lf 105784551419033653416149022) (lf 738665112659066888) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3440941)) (node (node (lf 127005875298467) (lf 819754094670823476) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333810761) (lf 131949851967584) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273498697) (lf 828739302619283468) (lf 57731273498697) (lf 57731273498697)) (lf 3539291))) (node (node (node (lf 1597575) (lf 100062001020939) (lf 1597575) (lf 1597575)) (node (lf 131953275027628) (lf 1035927976699232310) (lf 131953275027628) (lf 131953275027628)) (node (lf 101553901283135817486237712) (lf 137998776270870) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023651) (lf 792723701350400036) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 9060728928) (lf 1543675923) (lf 1543675923)) (node (lf 16711622837) (lf 963880277863219272) (lf 16711622837) (lf 16711622837)) (node (lf 53332287332425) (lf 138001460625470) (lf 53332287332425) (lf 53332287332425)) (node (lf 925793) (lf 891820483728162884) (lf 925793) (lf 925793))) (node (node (lf 120409073868947) (lf 136347898544156) (lf 120409073868947) (lf 120409073868947)) (node (lf 125908377247941) (lf 9150666041026793046100) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913024035) (lf 8191183105831576469512) (lf 6913024035) (lf 6913024035)) (lf 3522875)) (node (node (lf 7046750217) (lf 9150503893848021368884) (lf 7046750217) (lf 7046750217)) (node (lf 118760746287240) (lf 1103458883646619656) (lf 118760746287240) (lf 118760746287240)) (node (lf 1925227) (lf 6493992585651732906004) (lf 1925227) (lf 1925227)) (lf 3457383))) (node (node (node (lf 13221568645) (lf 1080973869248479243) (lf 13221568645) (lf 13221568645)) (node (lf 1482805) (lf 7896107285733515526202) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 1130534358689366042) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147495) (lf 7453313359374526644262) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801187861) (lf 1035922479140667420) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058221) (lf 8634112164368642523208) (lf 12685058221) (lf 12685058221)) (node (lf 16711885013) (lf 138002266128458) (lf 16711885013) (lf 16711885013)) (lf 3195149)) (node (node (lf 6375858207) (lf 900814489917128748) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 1026938371241181270) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603336999258325028) (lf 5682263784414951669772) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457353)) (node (node (lf 15772000419) (lf 8855419039062914973748) (lf 15772000419) (lf 15772000419)) (node (lf 1053962173398221003) (lf 1130511267736879112) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16175177933) (lf 891794097059708948) (lf 16175177933) (lf 16175177933)) (lf 3408249))) (node (node (node (lf 1122313) (lf 116557293027412) (lf 1122313) (lf 1122313)) (node (lf 31339772698647) (lf 9150539925943575281722) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834291348) (lf 1130507971215212582) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2039929) (lf 999890383721447462) (lf 2039929) (lf 2039929))) (node (node (lf 10256777044239291965446) (lf 1116994970222805020) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1597507) (lf 1035940071327137868) (lf 1597507) (lf 1597507)) (node (lf 120410684874907) (lf 6051198663690790535176) (lf 120410684874907) (lf 120410684874907)) (lf 3277079)) (node (node (lf 99517413499043) (lf 1035922479141093420) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453701) (lf 1053962168028708954) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798886) (lf 7305604284502109274124) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424597)) (node (node (lf 11879686285) (lf 7379535399074901999670) (lf 11879686285) (lf 11879686285)) (node (lf 130305886871693) (lf 1130493675819008012) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192058031) (lf 828744800177422358) (lf 132507192058031) (lf 132507192058031)) (lf 117653515763723)))) (node (node (node (node (lf 286731) (lf 963869282075574283) (lf 286731) (lf 286731)) (node (lf 16040468655) (lf 8043744286519220420662) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 1103486372243030036) (lf 14966972619) (lf 14966972619)) (node (lf 16175169712) (lf 84669375315994) (lf 16175169712) (lf 16175169712))) (node (node (lf 647215) (lf 1080983764853276683) (lf 647215) (lf 647215)) (node (lf 3825655861) (lf 9150666026733141884986) (lf 3825655861) (lf 3825655861)) (node (lf 8191327264458147414166) (lf 138000521297968) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1941693) (lf 891813888269008952) (lf 1941693) (lf 1941693))) (node (node (lf 14564139157) (lf 131948912312348) (lf 14564139157) (lf 14564139157)) (node (lf 97926681079912863791333380) (lf 1035944469373648980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122610177982670) (lf 7305658325498614562824) (lf 122610177982670) (lf 122610177982670)) (lf 3309873)) (node (node (lf 1035927981061849222) (lf 9150404814656219037748) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485877828) (lf 1053967665586847844) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8121032807) (lf 891789699013197836) (lf 8121032807) (lf 8121032807)) (lf 3318163))) (node (node (node (lf 873787397950718084) (lf 963872583899070522) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3557187619) (lf 100064014630966) (lf 3557187619) (lf 3557187619)) (node (lf 5839167571) (lf 137998776467478) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 8191237164420267802660) (lf 2056403) (lf 2056403))) (node (node (lf 10403094675) (lf 125352782102539) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814629402) (lf 9150566955237920948296) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12691792317210438565960) (lf 138001460822078) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3227907) (lf 107759119499332) (lf 3227907) (lf 3227907))) (node (node (lf 119859250946194) (lf 8412526040109193527340) (lf 119859250946194) (lf 119859250946194)) (node (lf 8412670172896167502018) (lf 8412697199984778100822) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 882780299124572168) (lf 15369789603) (lf 15369789603)) (lf 3195205)) (node (node (lf 3825508361) (lf 954862083492184116) (lf 3825508361) (lf 3825508361)) (node (lf 99739700883462732043010058) (lf 1130485978969063432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 199018786078794) (lf 8191093040436098662420) (lf 199018786078794) (lf 199018786078794)) (lf 3441003))) (node (node (node (lf 11074183301) (lf 954875280248963148) (lf 11074183301) (lf 11074183301)) (node (lf 1387137825643986964) (lf 900822188511789114) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522515988) (lf 1103483074781839396) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523800663) (lf 828753597881057318) (lf 8523800663) (lf 8523800663))) (node (node (lf 12147925139) (lf 1026919677798285340) (lf 12147925139) (lf 12147925139)) (node (lf 12819325103) (lf 8855491107652069310536) (lf 12819325103) (lf 12819325103)) (node (lf 52232909840411) (lf 16845176912) (lf 52232909840411) (lf 52232909840411)) (lf 3211535)) (node (node (lf 12013838499) (lf 954857685445673004) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 1026940568519573594) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307497435301) (lf 6789068428839538032652) (lf 130307497435301) (lf 130307497435301)) (lf 3244363)) (node (node (lf 15772115107) (lf 1035926877187604532) (lf 15772115107) (lf 15772115107)) (node (lf 44535388921925) (lf 134699301863432) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906480301) (lf 972858890352525332) (lf 15906480301) (lf 15906480301)) (lf 3187075))) (node (node (node (lf 221195) (lf 1053958868151468043) (lf 221195) (lf 221195)) (node (lf 105015777091751) (lf 981886979791339578) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775720983) (lf 1103500667102363686) (lf 52232775720983) (lf 52232775720983)) (node (lf 66527500640313) (lf 828759095439196208) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429905047) (lf 109959619084316) (lf 14429905047) (lf 14429905047)) (node (lf 13356277955) (lf 8855464088253328293964) (lf 13356277955) (lf 13356277955)) (node (lf 9224362949183415074970) (lf 666607517010395144) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3375389)) (node (node (lf 125906229502117) (lf 9150611975841031946284) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852103) (lf 1035953265466703968) (lf 48933703852103) (lf 48933703852103)) (node (lf 127008828350631) (lf 6125057699778824273932) (lf 127008828350631) (lf 127008828350631)) (lf 3359063)) (node (node (lf 12684992653) (lf 8855274924974350483510) (lf 12684992653) (lf 12684992653)) (node (lf 990904631520952460) (lf 1103486371706159116) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8855513644349823500462) (lf 855766399552307222) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 9060728860)))) (node (node (node (node (lf 548899) (lf 1053941275965161483) (lf 548899) (lf 548899)) (node (lf 12819226791) (lf 963870384271835190) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 1130534358286712852) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 7010510435711887654948) (lf 811059) (lf 811059))) (node (node (lf 13825851526) (lf 125351037239307) (lf 13825851526) (lf 13825851526)) (node (lf 12416639157) (lf 8412634141893413404744) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 1103490772705525816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523735103) (lf 972878680488017976) (lf 8523735103) (lf 8523735103))) (node (node (lf 14564139145) (lf 1117018059967332380) (lf 14564139145) (lf 14564139145)) (node (lf 117111747289283) (lf 116556689047636) (lf 117111747289283) (lf 117111747289283)) (node (lf 122610177982670) (lf 6789194527430081380360) (lf 122610177982670) (lf 122610177982670)) (lf 3473717)) (node (node (lf 3825524773) (lf 9150422829054728552500) (lf 3825524773) (lf 3825524773)) (node (lf 110514274869385) (lf 9150639029324633423974) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584161893) (lf 8781559983183671934988) (lf 7584161893) (lf 7584161893)) (lf 3391845))) (node (node (node (lf 4630585349) (lf 102263037575179) (lf 4630585349) (lf 4630585349)) (node (lf 12148170915) (lf 8855473083357955145782) (lf 12148170915) (lf 12148170915)) (node (lf 14698586323) (lf 1130500273828397082) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 972867686445547556) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 1117021358502264843) (lf 12013723795) (lf 12013723795)) (node (lf 12819325083) (lf 1053952271081799752) (lf 12819325083) (lf 12819325083)) (node (lf 119311441764553) (lf 1130514570432561222) (lf 119311441764553) (lf 119311441764553)) (node (lf 3318163) (lf 108858631127110) (lf 3318163) (lf 3318163))) (node (node (lf 156132597514252) (lf 819749696624312364) (lf 156132597514252) (lf 156132597514252)) (node (lf 8412670172895966150788) (lf 981902374967394390) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442819) (lf 7969885227341442498568) (lf 15772442819) (lf 15772442819)) (lf 3162439)) (node (node (lf 7046897713) (lf 954862085505450036) (lf 7046897713) (lf 7046897713)) (node (lf 129206509478091) (lf 1103473177297993736) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943819) (lf 7010591491709087449108) (lf 16040943819) (lf 16040943819)) (lf 3285391))) (node (node (node (lf 73735) (lf 1026932871938015243) (lf 73735) (lf 73735)) (node (lf 99517816152213) (lf 8633995063081749282874) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237829) (lf 1130514568150859812) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986667575) (lf 891803991053746214) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408773) (lf 100062001020956) (lf 14295408773) (lf 14295408773)) (node (lf 1564861) (lf 1117002667207360584) (lf 1564861) (lf 1564861)) (node (lf 1558295504352788506) (lf 138003608305758) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326223)) (node (node (lf 15235080355) (lf 954857687458938924) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044291) (lf 1117012562409160794) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074083391570215076) (lf 7453151215494289850380) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457357)) (node (node (lf 128655344107682) (lf 98964503003188) (lf 128655344107682) (lf 128655344107682)) (node (lf 1495239061920104516) (lf 134699302060040) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826572574823) (lf 7010501420816051503126) (lf 69826572574823) (lf 69826572574823)) (lf 100064618266635))) (node (node (node (lf 80999653353768227677749252) (lf 116556688949259) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015642841255) (lf 1035930175722487866) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151174) (lf 137999850209318) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905708437688) (lf 8191327243009885143088) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10134659209) (lf 116554675683356) (lf 10134659209) (lf 10134659209)) (node (lf 13624729795) (lf 9150639015030982262860) (lf 13624729795) (lf 13624729795)) (node (lf 14832804045) (lf 675614716265152520) (lf 14832804045) (lf 14832804045)) (lf 3522845)) (node (node (lf 1026919682631049378) (lf 1053936879261270060) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933166964745) (lf 125352782102624) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365720846534) (lf 8191093036038052151308) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3227993)) (node (node (lf 130303739076749) (lf 9150485880549023481910) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 134699570298892) (lf 1695823) (lf 1695823)) (node (lf 62129856913489) (lf 972859988790345750) (lf 62129856913489) (lf 62129856913489)) (lf 94564442800139)))) (node (node (node (node (lf 1335429) (lf 98964502642699) (lf 1335429) (lf 1335429)) (node (lf 7583703085) (lf 8855419040162426601526) (lf 7583703085) (lf 7583703085)) (node (lf 62128917192781) (lf 1130500273559961622) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007267) (lf 747687705076613156) (lf 2007267) (lf 2007267))) (node (node (lf 3288473609) (lf 131948912312331) (lf 3288473609) (lf 3288473609)) (node (lf 16711622839) (lf 954873078608461896) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882133) (lf 138001058168888) (lf 66526426882133) (lf 66526426882133)) (node (lf 1040497) (lf 972878681561825336) (lf 1040497) (lf 1040497))) (node (node (lf 50031738724379) (lf 126452293746716) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840344261) (lf 8855473099850629562452) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913040483) (lf 7231952413996934955016) (lf 6913040483) (lf 6913040483)) (lf 3359035)) (node (node (lf 3288653833) (lf 9150485879449511854132) (lf 3288653833) (lf 3288653833)) (node (lf 972888033719779464) (lf 9150666053121420951658) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121098345) (lf 1071933684510949388) (lf 8121098345) (lf 8121098345)) (lf 3539301))) (node (node (node (lf 4630683653) (lf 109960223260744) (lf 4630683653) (lf 4630683653)) (node (lf 12282388627) (lf 1080963974583681078) (lf 12282388627) (lf 12282388627)) (node (lf 14430134467) (lf 1130514567479771162) (lf 14430134467) (lf 14430134467)) (node (lf 2007253) (lf 792724800862027814) (lf 2007253) (lf 2007253))) (node (node (lf 7748434236364146507923) (lf 136347898544139) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107381) (lf 8486529204579442917448) (lf 12685107381) (lf 12685107381)) (node (lf 14564384969) (lf 138001997692998) (lf 14564384969) (lf 14564384969)) (node (lf 3227913) (lf 972888577166475338) (lf 3227913) (lf 3227913))) (node (node (lf 4228112411) (lf 8412553061706957799468) (lf 4228112411) (lf 4228112411)) (node (lf 56630687883331) (lf 1080981565830070358) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731139018789) (lf 8191327221019652587528) (lf 57731139018789) (lf 57731139018789)) (lf 3293511)) (node (node (lf 10920940896786177097736) (lf 963869284760207412) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 129207314800843) (lf 1130504670667014152) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726117) (lf 828743702276407316) (lf 15906726117) (lf 15906726117)) (lf 3391859))) (node (node (node (lf 1122439) (lf 112158642372619) (lf 1122439) (lf 1122439)) (node (lf 9002857885867424645268) (lf 7896161328929044070458) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406084) (lf 1103478676869480486) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781975) (lf 972868784883367974) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 900822184887795740) (lf 1237015) (lf 1237015)) (node (lf 12685090993) (lf 963882478899740748) (lf 12685090993) (lf 12685090993)) (node (lf 121510733373595) (lf 5460866824533992112136) (lf 121510733373595) (lf 121510733373595)) (lf 3326229)) (node (node (lf 3557138469) (lf 981879283209945132) (lf 3557138469) (lf 3557138469)) (node (lf 8486466154191170060422) (lf 8634112174264247173210) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61029942616103) (lf 666609717644263436) (lf 61029942616103) (lf 61029942616103)) (lf 3244369)) (node (node (lf 164929965760524) (lf 1053941277307781172) (lf 164929965760524) (lf 164929965760524)) (node (lf 121509793849541) (lf 1130484879725854732) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192090855) (lf 8191102048734865047574) (lf 132507192090855) (lf 132507192090855)) (lf 109960223064092))) (node (node (node (lf 112711552835717) (lf 1026938371845161046) (lf 112711552835717) (lf 112711552835717)) (node (lf 135801968320663) (lf 9150611983537613340730) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881943) (lf 1103489672657010736) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056411) (lf 8191210153817619808312) (lf 2056411) (lf 2056411))) (node (node (lf 1777815) (lf 1117010363385823260) (lf 1777815) (lf 1777815)) (node (lf 15235375299) (lf 1117004866230616140) (lf 15235375299) (lf 15235375299)) (node (lf 69825498701915) (lf 6493992579054663139336) (lf 69825498701915) (lf 69825498701915)) (lf 3408169)) (node (node (lf 1026919682631049348) (lf 7379517383576880857140) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535120437257) (lf 1080992560946430048) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365720617126) (lf 7453232280287582666764) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391835)) (node (node (lf 4228259887) (lf 8486421108292781178934) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 1130534357749841932) (lf 7449747535) (lf 7449747535)) (node (lf 62129856716849) (lf 8191093043734633545754) (lf 62129856716849) (lf 62129856716849)) (lf 1080958476085461003))))) (node (node (node (node (node (lf 155653) (lf 954862086109429812) (lf 155653) (lf 155653)) (node (lf 1450159) (lf 8855392018564662329398) (lf 1450159) (lf 1450159)) (node (lf 7449731143) (lf 1103478675661520916) (lf 7449731143) (lf 7449731143)) (node (lf 132507124990128) (lf 891797393983979546) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 253969) (lf 117656804900950) (lf 253969) (lf 253969)) (node (lf 9076653869361651826838) (lf 8855491099955487916090) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976533143) (lf 1103500667773452336) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007277) (lf 891813886658396216) (lf 2007277) (lf 2007277))) (node (node (lf 1777813) (lf 125351037239324) (lf 1777813) (lf 1777813)) (node (lf 55531042054213) (lf 8855419056655101018196) (lf 55531042054213) (lf 55531042054213)) (node (lf 105785658228184424664121374) (lf 6494001586253917896712) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3457325)) (node (node (lf 127005875364007) (lf 8412535051706494795828) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852041) (lf 136347898544224) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274597) (lf 828739304229896204) (lf 7047274597) (lf 7047274597)) (lf 3162463))) (node (node (node (lf 1335443) (lf 100064618856502) (lf 1335443) (lf 1335443)) (node (lf 1466419) (lf 1053942375477149750) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298487312) (lf 1103500666028621846) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023635) (lf 7010591500505180471332) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 8456503307) (lf 1812111379) (lf 1812111379)) (node (lf 2039993) (lf 8634040106774604464200) (lf 2039993) (lf 2039993)) (node (lf 66526963769429) (lf 1103500668712976446) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162371) (lf 7969885260326791331908) (lf 3162371) (lf 3162371))) (node (node (lf 12483518610) (lf 6862999537914772619308) (lf 12483518610) (lf 12483518610)) (node (lf 117111747289221) (lf 1080980467258097748) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 828737105206640648) (lf 15504023779) (lf 15504023779)) (lf 3350935)) (node (node (lf 3825606693) (lf 918833288486420532) (lf 3825606693) (lf 3825606693)) (node (lf 1663051) (lf 1130480481410842632) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 6789140490831622602772) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3309929))) (node (node (node (lf 10000375941) (lf 1117002667811340360) (lf 10000375941) (lf 10000375941)) (node (lf 1387139475112869924) (lf 900822186498523194) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1744981) (lf 1130494776941264932) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 828753596270444582) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836931262867980292) (lf 94566456066076) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564735) (lf 8855473093253559795784) (lf 1564735) (lf 1564735)) (node (lf 16711885001) (lf 1130534361910591562) (lf 16711885001) (lf 16711885001)) (lf 3244301)) (node (node (lf 1335331) (lf 9150485875051465343020) (lf 1335331) (lf 1335331)) (node (lf 118210990497987) (lf 1035945570495938646) (lf 118210990497987) (lf 118210990497987)) (node (lf 1603338648727093284) (lf 6051198665889813790732) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3490121)) (node (node (lf 15772115117) (lf 9150566944242804670516) (lf 15772115117) (lf 15772115117)) (node (lf 1053962173263995074) (lf 1103490769484300296) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16175177901) (lf 909808493958610964) (lf 16175177901) (lf 16175177901)) (lf 3424633))) (node (node (node (lf 9740205138888510980100) (lf 116554675683339) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 34638307581975) (lf 954865384040333370) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 1130512369261789222) (lf 1761367) (lf 1761367)) (node (lf 8121147481) (lf 7305739412282139934768) (lf 8121147481) (lf 8121147481))) (node (node (lf 84023517546408279781031942) (lf 102263037575196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4765294659) (lf 1053954470105055308) (lf 4765294659) (lf 4765294659)) (node (lf 9224371956933029675210) (lf 6493920521460625080328) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326231)) (node (node (lf 125905692565667) (lf 1053936877919010860) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 9150666044325327929434) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214755541699262988326) (lf 7453178237092054122508) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473749)) (node (node (lf 12684992677) (lf 7527109351664846848054) (lf 12684992677) (lf 12684992677)) (node (lf 121509793800333) (lf 1103473177566429196) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407411994831) (lf 8191183113528157863958) (lf 131407411994831) (lf 131407411994831)) (lf 6442680331)))) (node (node (node (node (lf 548875) (lf 1026919680147488820) (lf 548875) (lf 548875)) (node (lf 1433767) (lf 963870382258569270) (lf 1433767) (lf 1433767)) (node (lf 16040714443) (lf 134700107169812) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 972862188887408666) (lf 974931) (lf 974931))) (node (node (lf 81605370723245044590002182) (lf 119855828156506) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 66524279136309) (lf 1080966173606936634) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798002144061571222) (lf 1130534360165761072) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1810621) (lf 8781541992974418231352) (lf 1810621) (lf 1810621))) (node (node (lf 1515657) (lf 136347495694364) (lf 1515657) (lf 1515657)) (node (lf 97926681115943860034904068) (lf 1053958868151566420) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 14967062742) (lf 7969741112153366380552) (lf 14967062742) (lf 14967062742)) (lf 3375413)) (node (node (lf 1035927981531652230) (lf 819754096684089396) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99135754527523827993837576) (lf 9150666049822886068324) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047274569) (lf 8781541968785162420236) (lf 7047274569) (lf 7047274569)) (lf 3342687))) (node (node (node (lf 872488965) (lf 102261024309259) (lf 872488965) (lf 872488965)) (node (lf 3959873587) (lf 8486529194683838267446) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 1130534358420930582) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 8781532974780047196196) (lf 2056371) (lf 2056371))) (node (node (lf 12013707411) (lf 126452897923174) (lf 12013707411) (lf 12013707411)) (node (lf 172627285393434) (lf 981894678385999944) (lf 172627285393434) (lf 172627285393434)) (node (lf 12691900403601495457864) (lf 1130534361105285182) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3252619) (lf 972885278631592004) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 8486313016404165951532) (lf 15944730714125) (lf 15944730714125)) (node (lf 7822338331541218279556) (lf 8486484176279750525014) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772475619) (lf 7969876220142187741192) (lf 15772475619) (lf 15772475619)) (lf 3227973)) (node (node (lf 7046897701) (lf 8412670159695316156468) (lf 7046897701) (lf 7046897701)) (node (lf 99740291179273090748661770) (lf 1130488177992351752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545429098570) (lf 6789149498030877360148) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3457387))) (node (node (node (lf 13221666949) (lf 963882476215304203) (lf 13221666949) (lf 13221666949)) (node (lf 1387139475112755220) (lf 7822338323837052616762) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531270608053633044) (lf 1130504672546062372) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800631) (lf 8781478932684030279718) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295408787) (lf 1035926877187244060) (lf 14295408787) (lf 14295408787)) (node (lf 12819292335) (lf 1053952272424058952) (lf 12819292335) (lf 12819292335)) (node (lf 1558297154224275530) (lf 138004682096720) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244303)) (node (node (lf 15235063971) (lf 8412670155297269645356) (lf 15235063971) (lf 15235063971)) (node (lf 127008023060679) (lf 1035947767908532314) (lf 127008023060679) (lf 127008023060679)) (node (lf 1099008066820260036) (lf 7010429357724455305228) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3342667)) (node (node (lf 102266259734690) (lf 1053941275965521972) (lf 102266259734690) (lf 102266259734690)) (node (lf 44535388921869) (lf 137997836746760) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 693636812966674454) (lf 1957999) (lf 1957999)) (lf 3219847))) (node (node (node (lf 614411) (lf 1080980466318344203) (lf 614411) (lf 614411)) (node (lf 105015777091735) (lf 8855419042361449857082) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426915254343) (lf 1130522264866586662) (lf 65426915254343) (lf 65426915254343)) (node (lf 13872496543862660726840) (lf 891809488611885104) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 118209782145171) (lf 112156629106716) (lf 118209782145171) (lf 118209782145171)) (node (lf 13624713411) (lf 9150611993433217990732) (lf 13624713411) (lf 13624713411)) (node (lf 9224371956382669815962) (lf 7969660047360073564168) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3440925)) (node (node (lf 125905692565637) (lf 1026915281496997932) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874311) (lf 1053967664244621408) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726941351) (lf 6789140486433576091660) (lf 135805726941351) (lf 135805726941351)) (lf 3408215)) (node (node (lf 97318390243469) (lf 9150422830154240180278) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062962225558880396) (lf 1130507969470382092) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1080995317913600174) (lf 8191246163922941165590) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 8455946251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080962874132037643) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040452263) (lf 981884780768084022) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998051014) (lf 1130488178931875862) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 679987) (lf 7231871364596804927524) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 126452897726560) (lf 1140957193) (lf 1140957193)) (node (lf 12416639157) (lf 9150503904843137646664) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 134702523088952) (lf 1777753) (lf 1777753)) (node (lf 8523604031) (lf 999900278654894136) (lf 8523604031) (lf 8523604031))) (node (node (lf 972878684649324680) (lf 125352782102556) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 125907840311491) (lf 8486529211176512684116) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690018385) (lf 7969786148149640167432) (lf 53332690018385) (lf 53332690018385)) (lf 3506485)) (node (node (lf 2617548809) (lf 837768495193604148) (lf 2617548809) (lf 2617548809)) (node (lf 119310502125705) (lf 9150666050922397696102) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500738633) (lf 999876089399083020) (lf 66527500738633) (lf 66527500738633)) (lf 3424613))) (node (node (node (lf 1409392645) (lf 918844284206678088) (lf 1409392645) (lf 1409392645)) (node (lf 12148170899) (lf 1035927978309894198) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 1130504671874973722) (lf 14295916739) (lf 14295916739)) (node (lf 9224480056518695862450) (lf 999889284209819684) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161207443) (lf 1117024657037197323) (lf 14161207443) (lf 14161207443)) (node (lf 12550824091) (lf 1080973869248675912) (lf 12550824091) (lf 12550824091)) (node (lf 136903762043093) (lf 138001997496390) (lf 136903762043093) (lf 136903762043093)) (node (lf 3449251) (lf 972886378143219782) (lf 3449251) (lf 3449251))) (node (node (lf 1279038238836817932) (lf 8412535047308448284716) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412670172896167501956) (lf 1026938369496318038) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772442787) (lf 891787499989942280) (lf 15772442787) (lf 15772442787)) (lf 3211591)) (node (node (lf 7046832137) (lf 8043744285419708792884) (lf 7046832137) (lf 7046832137)) (node (lf 120410282221763) (lf 1130494775062216712) (lf 120410282221763) (lf 120410282221763)) (node (lf 15772442827) (lf 7305739396888977145876) (lf 15772442827) (lf 15772442827)) (lf 3309935))) (node (node (node (lf 188423) (lf 1053954470104891403) (lf 188423) (lf 188423)) (node (lf 9002857885867424759972) (lf 8855355991966666555450) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510599237781) (lf 1130525563267301412) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130791) (lf 7969885243834116915238) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295670933) (lf 1035927976698888220) (lf 14295670933) (lf 14295670933)) (node (lf 12819308721) (lf 954875277631717452) (lf 12819308721) (lf 12819308721)) (node (lf 12765570287405265141786) (lf 1130534363252768862) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3178773)) (node (node (lf 1466531) (lf 8412679162496524402732) (lf 1466531) (lf 1466531)) (node (lf 127008023109831) (lf 119855223930970) (lf 127008023109831) (lf 127008023109831)) (node (lf 1099008066820014244) (lf 666609716033650700) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3490125)) (node (node (lf 128655344124066) (lf 9150611980239078457396) (lf 128655344124066) (lf 128655344124066)) (node (lf 1495239061920104460) (lf 137997836943368) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826438324327) (lf 6789149499130388987926) (lf 69826438324327) (lf 69826438324327)) (lf 9060483083))) (node (node (node (lf 81000833945388945089052676) (lf 981902375571374166) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 100617327796375) (lf 1080966172667281466) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038389123694614) (lf 1130534359494672422) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1121531563521802424) (lf 972874283515314224) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12416376981) (lf 116556688949276) (lf 12416376981) (lf 12416376981)) (node (lf 14161600707) (lf 1053954471447314508) (lf 14161600707) (lf 14161600707)) (node (lf 121510666338508) (lf 7969669054559328321544) (lf 121510666338508) (lf 121510666338508)) (lf 3227943)) (node (node (lf 1026915284114751620) (lf 9150666019036560490540) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259986953) (lf 1053968763756265568) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720846502) (lf 738667311682322444) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3277145)) (node (node (lf 8707709976289488437388) (lf 900819989488533558) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465227) (lf 137998105182220) (lf 5436465227) (lf 5436465227)) (node (lf 62129856913457) (lf 82470352060438) (lf 62129856913457) (lf 62129856913457)) (lf 1026915282100977708)))) (node (node (node (node (lf 1597573) (lf 837769595309211702) (lf 1597573) (lf 1597573)) (node (lf 11216124826914795126800) (lf 9150566945342316298294) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192777) (lf 1130507970141470742) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007251) (lf 6789194542823244169252) (lf 2007251) (lf 2007251))) (node (node (lf 5435957257) (lf 136347495694343) (lf 5435957257) (lf 5435957257)) (node (lf 16711622839) (lf 8486457146985404858440) (lf 16711622839) (lf 16711622839)) (node (lf 53332287348809) (lf 1130534360702631992) (lf 53332287348809) (lf 53332287348809)) (node (lf 1040481) (lf 999900279326097464) (lf 1040481) (lf 1040481))) (node (node (lf 50031738740763) (lf 128651317035036) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377215173) (lf 1035944470984310868) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181475939) (lf 7305739390291907379208) (lf 7181475939) (lf 7181475939)) (lf 3440955)) (node (node (lf 7046832167) (lf 900818889976905780) (lf 7046832167) (lf 7046832167)) (node (lf 110514207752328) (lf 1080992561886003306) (lf 110514207752328) (lf 110514207752328)) (node (lf 7584161865) (lf 6124994653782087483412) (lf 7584161865) (lf 7584161865)) (lf 3359079))) (node (node (node (lf 9463472261) (lf 109957605818379) (lf 9463472261) (lf 9463472261)) (node (lf 12550824099) (lf 1116992771602710582) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 137999044706330) (lf 14430134419) (lf 14430134419)) (node (lf 2007221) (lf 7010591501604692099110) (lf 2007221) (lf 2007221))) (node (node (lf 1220629) (lf 810742494416699420) (lf 1220629) (lf 1220629)) (node (lf 12685107373) (lf 8855464086054305038408) (lf 12685107373) (lf 12685107373)) (node (lf 16711885015) (lf 1130534361642156102) (lf 16711885015) (lf 16711885015)) (node (lf 3260681) (lf 118754235842640) (lf 3260681) (lf 3260681))) (node (node (lf 6375596059) (lf 9150422824656682041388) (lf 6375596059) (lf 6375596059)) (node (lf 98530627489893313900199942) (lf 1117010363385905238) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1603338648727339076) (lf 972852293282758664) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3342663)) (node (node (lf 12550791341) (lf 981883681256456244) (lf 12550791341) (lf 12550791341)) (node (lf 129207314768067) (lf 1103486371437723656) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906726093) (lf 8781478922788425629716) (lf 15906726093) (lf 15906726093)) (lf 3424627))) (node (node (node (lf 1237127) (lf 963886877550231636) (lf 1237127) (lf 1237127)) (node (lf 1499191) (lf 8043735281518988918842) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 1130500274633703462) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781943) (lf 91266445082662) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632915856606773254) (lf 918836583665713180) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1548465) (lf 9150566957436944203852) (lf 1548465) (lf 1548465)) (node (lf 122610245066955) (lf 7305541231908302716936) (lf 122610245066955) (lf 122610245066955)) (lf 3162391)) (node (node (lf 6778363941) (lf 8634058105779951190060) (lf 6778363941) (lf 6778363941)) (node (lf 8486466157489772093574) (lf 8855473103149164445786) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273252903) (lf 8781316788803793485836) (lf 57731273252903) (lf 57731273252903)) (lf 3342673)) (node (node (lf 164929764360204) (lf 9150666023434607001652) (lf 164929764360204) (lf 164929764360204)) (node (lf 130305886871749) (lf 1103464381473275916) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090831) (lf 747680008495218710) (lf 132507192090831) (lf 132507192090831)) (lf 109955994845195))) (node (node (node (lf 11543879812) (lf 1035945571099918422) (lf 11543879812) (lf 11543879812)) (node (lf 7010591510958326464662) (lf 8634112156672061128762) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 1130512369932877872) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056379) (lf 855785091249979448) (lf 2056379) (lf 2056379))) (node (node (lf 12416376969) (lf 117656200593436) (lf 12416376969) (lf 12416376969)) (node (lf 8338874188302428700867) (lf 963886874932985940) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825498701911) (lf 6789140484234552836104) (lf 69825498701911) (lf 69825498701911)) (lf 3457321)) (node (node (lf 6912663591) (lf 7822239241346715402292) (lf 6912663591) (lf 6912663591)) (node (lf 57730333745221) (lf 1117021358502264928) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870067985174806694) (lf 747674510937079820) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440987)) (node (node (lf 7449485359) (lf 8633995060882726027318) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 1103464382010146836) (lf 5302214727) (lf 5302214727)) (node (lf 62129454063665) (lf 6789149501329412243482) (lf 62129454063665) (lf 62129454063665)) (lf 94566456066059))))) (node (node (node (node (node (lf 548869) (lf 954862082686615563) (lf 548869) (lf 548869)) (node (lf 11879702695) (lf 9150539923744552026166) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 1103483073708097556) (lf 7449862223) (lf 7449862223)) (node (lf 132507124990128) (lf 891797395594592282) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 385041) (lf 119853210615819) (lf 385041) (lf 385041)) (node (lf 9076653868811560468630) (lf 9150639005135377612858) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 1130525564072607792) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007261) (lf 7969885253729721565240) (lf 2007261) (lf 2007261))) (node (node (lf 12416360585) (lf 126450683084828) (lf 12416360585) (lf 12416360585)) (node (lf 55531042086981) (lf 981901275455766612) (lf 55531042086981) (lf 55531042086981)) (node (lf 105785658228184424395685918) (lf 6789149491433807593480) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3506477)) (node (node (lf 819750800901554310) (lf 8486322028001467220020) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874249) (lf 8855473108646722584676) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584161895) (lf 7453340366678639755276) (lf 7584161895) (lf 7584161895)) (lf 3244383))) (node (node (node (lf 1597587) (lf 900822189115768890) (lf 1597587) (lf 1597587)) (node (lf 3691421747) (lf 1080963973644025910) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461298454544) (lf 1130525562327777302) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023603) (lf 7969822192339821985828) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 1053967664244621323) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 9150548940839411433544) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 1130525565012131902) (lf 66526426865737) (lf 66526426865737)) (node (lf 3187075) (lf 891820485338775620) (lf 3187075) (lf 3187075))) (node (node (lf 14631002258) (lf 7527082324569524437036) (lf 14631002258) (lf 14631002258)) (node (lf 125907840311429) (lf 1117009264277127252) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772459235) (lf 7969849198544423469064) (lf 15772459235) (lf 15772459235)) (lf 3547567)) (node (node (lf 3288637449) (lf 7896161325630509187124) (lf 3288637449) (lf 3288637449)) (node (lf 50032947060803) (lf 1103463281693196296) (lf 50032947060803) (lf 50032947060803)) (node (lf 199018987479138) (lf 7305649324896429572116) (lf 199018987479138) (lf 199018987479138)) (lf 3359083))) (node (node (node (lf 11074117765) (lf 109960223506504) (lf 11074117765) (lf 11074117765)) (node (lf 1387139475112869908) (lf 8855337977568157040698) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 48933972254741) (lf 1103478676735262756) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 7969822193439333613606) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046450943836164) (lf 981883680853491740) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 69823216705591) (lf 9150620998433449492552) (lf 69823216705591) (lf 69823216705591)) (node (lf 1117012018962530504) (lf 134704670638160) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3326221)) (node (node (lf 11208532131) (lf 918828888426643500) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 1080981566769725526) (lf 127007083520195) (lf 127007083520195)) (node (lf 130307497681061) (lf 6124985642184786214924) (lf 130307497681061) (lf 130307497681061)) (lf 3162443)) (node (node (lf 12550791331) (lf 981883683269722164) (lf 12550791331) (lf 12550791331)) (node (lf 1053962173398212802) (lf 1130512367248523272) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906676941) (lf 972858889278717972) (lf 15906676941) (lf 15906676941)) (lf 3449251))) (node (node (node (lf 109960357789828) (lf 1026937272333533268) (lf 109960357789828) (lf 109960357789828)) (node (lf 93696104703966975552176150) (lf 963872581281824826) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106587207) (lf 1130514568285077542) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121032793) (lf 828759093828583472) (lf 8121032793) (lf 8121032793))) (node (node (lf 12282159251) (lf 109957605818396) (lf 12282159251) (lf 12282159251)) (node (lf 5033730115) (lf 1117004865827766348) (lf 5033730115) (lf 5033730115)) (node (lf 9224371956933029675162) (lf 6789068426640514777096) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162395)) (node (node (lf 125906229436579) (lf 1116987273641721900) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259987013) (lf 1080983765792981082) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118569510) (lf 693631315408535564) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3490133)) (node (node (lf 11611185293) (lf 837769592691966006) (lf 11611185293) (lf 11611185293)) (node (lf 130305886822541) (lf 1130494775330652172) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080995317913796814) (lf 828744801788035094) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 125351036682251)))) (node (node (node (node (lf 286739) (lf 1026919677798285323) (lf 286739) (lf 286739)) (node (lf 1564847) (lf 8855401025763917086774) (lf 1564847) (lf 1564847)) (node (lf 14966972615) (lf 1103503964429336596) (lf 14966972615) (lf 14966972615)) (node (lf 974899) (lf 6494001601647080685604) (lf 974899) (lf 974899))) (node (node (lf 1695879) (lf 119855223881739) (lf 1695879) (lf 1695879)) (node (lf 8120639543) (lf 1116994970625966138) (lf 8120639543) (lf 8120639543)) (node (lf 9076770979996205891734) (lf 1130507972423172152) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1126034063100707004) (lf 909828285167910968) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1777801) (lf 8456503324) (lf 1777801) (lf 1777801)) (node (lf 117111478853827) (lf 1080980466318442580) (lf 117111478853827) (lf 117111478853827)) (node (lf 14967062734) (lf 8191102041038283653128) (lf 14967062734) (lf 14967062734)) (lf 3391797)) (node (node (lf 8486322024707295297670) (lf 837768493180338228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99135754527527676485877768) (lf 1080989263351119972) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642341) (lf 8191264172823892541452) (lf 66528037642341) (lf 66528037642341)) (lf 3514795))) (node (node (node (lf 1409359877) (lf 1080966172666970123) (lf 1409359877) (lf 1409359877)) (node (lf 12282405043) (lf 1026920779055136822) (lf 12282405043) (lf 12282405043)) (node (lf 6107619411) (lf 1130493676758532122) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 8191264186018032074788) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 126452293746699) (lf 14161191059) (lf 14161191059)) (node (lf 12819341499) (lf 1026930672914923592) (lf 12819341499) (lf 12819341499)) (node (lf 12691900407449987498056) (lf 134703328591940) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260675) (lf 909835983359918150) (lf 3260675) (lf 3260675))) (node (node (lf 1279038238836817932) (lf 9150395803058917769260) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412634141899923931268) (lf 8855419057754612645974) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007363) (lf 882780300735184904) (lf 15504007363) (lf 15504007363)) (lf 3260741)) (node (node (lf 7046733833) (lf 8486457135990288580660) (lf 7046733833) (lf 7046733833)) (node (lf 99740291233317385788735498) (lf 1103472077786349576) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962059) (lf 7305658332095684329492) (lf 131407411962059) (lf 131407411962059)) (lf 3506539))) (node (node (node (lf 13221798021) (lf 112156629106699) (lf 13221798021) (lf 13221798021)) (node (lf 101716973740197) (lf 8043699252721969889338) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531272257522401300) (lf 1130507971080994852) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7986798679) (lf 8191210143922015158310) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283283) (lf 1116991671687872540) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911309487) (lf 9150666034429723279432) (lf 105015911309487) (lf 105015911309487)) (node (lf 1558297154224275482) (lf 1103503968992739416) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260687)) (node (node (lf 1368227) (lf 8486457131592242069548) (lf 1368227) (lf 1368227)) (node (lf 118211393151171) (lf 1053962166686449754) (lf 118211393151171) (lf 118211393151171)) (node (lf 1099008066820260004) (lf 7231790286609372577804) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375437)) (node (node (lf 128654538801314) (lf 1080962874132398132) (lf 128654538801314) (lf 128654538801314)) (node (lf 42336231399437) (lf 1130522262853320712) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929895) (lf 6125057705276382412822) (lf 62129856929895) (lf 62129856929895)) (lf 3416479))) (node (node (node (lf 1155085) (lf 1117009264881107028) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 9150566947541339553850) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 1130525563401519142) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775325369) (lf 7969885249331675054128) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 963870385950048390) (lf 1117004865827602460) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14161584323) (lf 1026932873683042380) (lf 14161584323) (lf 14161584323)) (node (lf 14832853205) (lf 6124994647185017716744) (lf 14832853205) (lf 14832853205)) (lf 3473693)) (node (node (lf 125906229436549) (lf 1035922480751755308) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 1080989262411497568) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143297191) (lf 7305649320498383061004) (lf 131407143297191) (lf 131407143297191)) (lf 3424599)) (node (node (lf 130304007577765) (lf 8043681236124437119030) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062970472097464460) (lf 1103490769752735756) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1076488969238724782) (lf 891795196571336726) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 810742494416699403)))) (node (node (node (node (lf 1106053) (lf 1116991672695062580) (lf 1106053) (lf 1106053)) (node (lf 16040583343) (lf 8412697182392592056374) (lf 16040583343) (lf 16040583343)) (node (lf 53331750395977) (lf 1130493676490096662) (lf 53331750395977) (lf 53331750395977)) (node (lf 1666396739890462770) (lf 7969741127546529169444) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473613) (lf 126450683084811) (lf 3288473613) (lf 3288473613)) (node (lf 136901614297269) (lf 918844283602698312) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287348821) (lf 1103500668310323256) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826438225983) (lf 101162049732664) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269787) (lf 1053968763756265500) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 9150611997831264501844) (lf 125908377182403) (lf 125908377182403)) (node (lf 6510338137) (lf 8191147077034557440008) (lf 6510338137) (lf 6510338137)) (lf 3522869)) (node (node (lf 7046750245) (lf 7822320306140008218676) (lf 7046750245) (lf 7046750245)) (node (lf 119310502109321) (lf 1080990362862747750) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121032805) (lf 76972793921548) (lf 8121032805) (lf 8121032805)) (lf 3457381))) (node (node (node (lf 2483134469) (lf 954873081225707592) (lf 2483134469) (lf 2483134469)) (node (lf 12550856883) (lf 8855491097756464660534) (lf 12550856883) (lf 12550856883)) (node (lf 14295916691) (lf 1130507970409906202) (lf 14295916691) (lf 14295916691)) (node (lf 2040053) (lf 6789194543922755797030) (lf 2040053) (lf 2040053))) (node (node (lf 12013756563) (lf 131949851967499) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029082) (lf 1117002666804510792) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564384981) (lf 1130525565549002822) (lf 14564384981) (lf 14564384981)) (node (lf 3178761) (lf 999907975907491910) (lf 3178761) (lf 3178761))) (node (node (lf 156132597465100) (lf 9150404810258172526636) (lf 156132597465100) (lf 156132597465100)) (node (lf 1630279) (lf 1035945568885276758) (lf 1630279) (lf 1630279)) (node (lf 8634112179769926238370) (lf 972852292208951304) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3227975)) (node (node (lf 7046897673) (lf 963869282746941492) (lf 7046897673) (lf 7046897673)) (node (lf 129206375243971) (lf 1103478674856214536) (lf 129206375243971) (lf 129206375243971)) (node (lf 9224444023324234498250) (lf 828743700665794580) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3482023))) (node (node (node (lf 319495) (lf 1080976068271767563) (lf 319495) (lf 319495)) (node (lf 9002857885867424759956) (lf 9150503897146556252218) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307415701) (lf 134701181108260) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130775) (lf 8191246172719034187814) (lf 16712130775) (lf 16712130775))) (node (node (lf 117110136283269) (lf 1053942375476805660) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564857) (lf 8486457149184428113996) (lf 1564857) (lf 1564857)) (node (lf 122610379350219) (lf 134706147213416) (lf 122610379350219) (lf 122610379350219)) (lf 3195157)) (node (node (lf 1859747) (lf 8634040091381441675308) (lf 1859747) (lf 1859747)) (node (lf 7896134315035445444742) (lf 9150612001129799385178) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 7969660049559096819724) (lf 1892455) (lf 1892455)) (lf 3539277)) (node (node (lf 1417261) (lf 1026919679543509044) (lf 1417261) (lf 1417261)) (node (lf 1495237412451287052) (lf 1130534357481406472) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 110621361578709332299202606) (lf 7305658333195195957270) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 9060728843))) (node (node (node (lf 81000834017446539126980612) (lf 117656804655190) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015642742935) (lf 1116994970223116346) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748167) (lf 1103483075587145776) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905573990584) (lf 7305766438277950718008) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1237129) (lf 981902372551442460) (lf 1237129) (lf 1237129)) (node (lf 15235342531) (lf 9150666036628746534988) (lf 15235342531) (lf 15235342531)) (node (lf 1826911) (lf 7305604282303086018568) (lf 1826911) (lf 1826911)) (lf 3260711)) (node (node (lf 1026919682161262724) (lf 1080958477025542188) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933703852101) (lf 1117019159478976608) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071983720075411622) (lf 8781388846397831544844) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3342681)) (node (node (lf 1433647) (lf 8043699250522946633782) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 1103503963892465676) (lf 5436465223) (lf 5436465223)) (node (lf 7584211025) (lf 999881587628425238) (lf 7584211025) (lf 7584211025)) (lf 1026915279751708683)))) (node (node (node (node (lf 1204359) (lf 963870384875814966) (lf 1204359) (lf 1204359)) (node (lf 16174686383) (lf 981884782781349942) (lf 16174686383) (lf 16174686383)) (node (lf 53331750363153) (lf 1130512368188047382) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007219) (lf 7969786163542802956324) (lf 2007219) (lf 2007219))) (node (node (lf 5436219409) (lf 136348502524000) (lf 5436219409) (lf 5436219409)) (node (lf 1515701) (lf 9150539933640156676168) (lf 1515701) (lf 1515701)) (node (lf 66526963769431) (lf 1130512370872401982) (lf 66526963769431) (lf 66526963769431)) (node (lf 991345) (lf 8781650079365475319864) (lf 991345) (lf 991345))) (node (node (lf 85232590831888008332066826) (lf 1117024657037197340) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111478853765) (lf 8855491114249139077204) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181492323) (lf 828737103596027912) (lf 7181492323) (lf 7181492323)) (lf 3473723)) (node (node (lf 3825524745) (lf 7822338320538517733428) (lf 3825524745) (lf 3825524745)) (node (lf 972888033719779464) (lf 1117021358905032810) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121032777) (lf 675621314945531924) (lf 8121032777) (lf 8121032777)) (lf 3408231))) (node (node (node (lf 10000343173) (lf 1026930675263766600) (lf 10000343173) (lf 10000343173)) (node (lf 12550824083) (lf 7527172404258653405242) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 1130525562596212762) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 7231952430489609371686) (lf 2023543) (lf 2023543))) (node (node (lf 29139004465171) (lf 94564442800156) (lf 29139004465171) (lf 29139004465171)) (node (lf 1548469) (lf 9150611991234194735176) (lf 1548469) (lf 1548469)) (node (lf 136903762026697) (lf 138002265931850) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326217) (lf 999917871512141912) (lf 3326217) (lf 3326217))) (node (node (lf 4228112407) (lf 837764097147093036) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 117656200675414) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603338648727339044) (lf 999873891047030792) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3408201)) (node (node (lf 15772016813) (lf 8412697181293080428596) (lf 15772016813) (lf 15772016813)) (node (lf 981897982156300482) (lf 1130507969201946632) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15906726061) (lf 891794095449096212) (lf 15906726061) (lf 15906726061)) (lf 3473779))) (node (node (node (lf 1368199) (lf 963886874261880843) (lf 1368199) (lf 1368199)) (node (lf 34638441930791) (lf 8412670162993851039802) (lf 34638441930791) (lf 34638441930791)) (node (lf 9002984002601856041108) (lf 1103483074916057126) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577650871) (lf 8191327237512327004198) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256777031044682629126) (lf 102261024309276) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1515697) (lf 981896877409255500) (lf 1515697) (lf 1515697)) (node (lf 122610245066907) (lf 630578721601978376) (lf 122610245066907) (lf 122610245066907)) (lf 3211543)) (node (node (lf 6778429477) (lf 981879285223211052) (lf 6778429477) (lf 6778429477)) (node (lf 8486466157489704943750) (lf 1035947769519194202) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029808136231) (lf 675616916899020812) (lf 61029808136231) (lf 61029808136231)) (lf 3375445)) (node (node (lf 1351106279510409228) (lf 1080962875072053300) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 112713566560397) (lf 1130485979237498892) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090799) (lf 792716004769005590) (lf 132507192090799) (lf 132507192090799)) (lf 116557292929052))) (node (node (node (lf 13691363460) (lf 1053959967663112203) (lf 13691363460) (lf 13691363460)) (node (lf 9076653869361651925158) (lf 8855473085556978401338) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 1130514568956166192) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056429) (lf 7305793459875714990136) (lf 2056429) (lf 2056429))) (node (node (lf 14564139159) (lf 119853210615836) (lf 14564139159) (lf 14564139159)) (node (lf 1613893) (lf 8412679184486756958292) (lf 1613893) (lf 1613893)) (node (lf 69825364451415) (lf 7969732104954111623176) (lf 69825364451415) (lf 69825364451415)) (lf 3375405)) (node (node (lf 88859811120685952352403462) (lf 7896026217641687826484) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 128651317035104) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129454243941) (lf 7453277316283856453644) (lf 62129454243941) (lf 62129454243941)) (lf 3473755)) (node (node (lf 4228243495) (lf 918834387998048310) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 1103472078591655956) (lf 6375989323) (lf 6375989323)) (node (lf 7583965233) (lf 747682207518474266) (lf 7583965233) (lf 7583965233)) (lf 900818890580885556))))) (node (node (node (node (node (lf 155659) (lf 963869285364187188) (lf 155659) (lf 155659)) (node (lf 12819243183) (lf 954863185017077814) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 1130504671472320532) (lf 13893198023) (lf 13893198023)) (node (lf 16175186096) (lf 972862187813601306) (lf 16175186096) (lf 16175186096))) (node (node (lf 385055) (lf 1053962166686400523) (lf 385055) (lf 385055)) (node (lf 1515577) (lf 1053944575842664506) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 134701986414640) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1941725) (lf 8191246182614638837816) (lf 1941725) (lf 1941725))) (node (node (lf 14563844233) (lf 128649974775836) (lf 14563844233) (lf 14563844233)) (node (lf 97926090784102505085681668) (lf 1026937269984690260) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610245099727) (lf 7010510420318724866056) (lf 122610245099727) (lf 122610245099727)) (lf 3522861)) (node (node (lf 1035923583015338118) (lf 8855256909476329340980) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745161) (lf 9150621013826612281444) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755017) (lf 7453376395475658784780) (lf 66527500755017) (lf 66527500755017)) (lf 3277151))) (node (node (node (lf 1597603) (lf 954865384644313146) (lf 1597603) (lf 1597603)) (node (lf 3959857203) (lf 1116992771199860790) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 134700241584150) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 828752498369429540) (lf 2056419) (lf 2056419))) (node (node (lf 10134659219) (lf 1080989262411497483) (lf 10134659219) (lf 10134659219)) (node (lf 172627486793778) (lf 963880279876485192) (lf 172627486793778) (lf 172627486793778)) (node (lf 66526963769417) (lf 134702925938750) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195139) (lf 972885277557784644) (lf 3195139) (lf 3195139))) (node (node (lf 14631256219) (lf 810742497369554988) (lf 14631256219) (lf 14631256219)) (node (lf 125908377182341) (lf 981902372954128470) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 7305793433487435923464) (lf 15369789635) (lf 15369789635)) (lf 3178821)) (node (node (lf 7046832165) (lf 8043735278220454035508) (lf 7046832165) (lf 7046832165)) (node (lf 58829979623499) (lf 1103464381204840456) (lf 58829979623499) (lf 58829979623499)) (node (lf 199018987479114) (lf 738671708118220820) (lf 199018987479114) (lf 199018987479114)) (lf 3391851))) (node (node (node (lf 13221601413) (lf 109959619084299) (lf 13221601413) (lf 13221601413)) (node (lf 11363446580124630417428) (lf 9150485882748046737466) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1531272257522516036) (lf 1130500274499485732) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800679) (lf 8191183122324250886182) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182981059645083369476) (lf 98962489376796) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12819325111) (lf 1035937873914544200) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 16442523728) (lf 1794139) (lf 1794139)) (lf 3162383)) (node (node (lf 1351843) (lf 918828890439909420) (lf 1351843) (lf 1351843)) (node (lf 118211393167559) (lf 1117010363788755030) (lf 118211393167559) (lf 118211393167559)) (node (lf 125909316706469) (lf 6493920523659648335884) (lf 125909316706469) (lf 125909316706469)) (lf 3195211)) (node (node (lf 15772115119) (lf 1026919677798645812) (lf 15772115119) (lf 15772115119)) (node (lf 1679437) (lf 1130514566271811592) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 81370840432660) (lf 15906676909) (lf 15906676909)) (lf 3473785))) (node (node (node (lf 106507) (lf 1053958870097805396) (lf 106507) (lf 106507)) (node (lf 101717107957927) (lf 9150548933142830039098) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232775721031) (lf 137999850012710) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121032761) (lf 8191183127821809025072) (lf 8121032761) (lf 8121032761))) (node (node (lf 14429642899) (lf 1117002666804314140) (lf 14429642899) (lf 14429642899)) (node (lf 5033746499) (lf 112158642536524) (lf 5033746499) (lf 5033746499)) (node (lf 9224371956933029609626) (lf 7305577260705321746440) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195163)) (node (node (lf 99517413499013) (lf 94566456492076) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 1117012562812010586) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526567) (lf 8781343810401557757964) (lf 131407143526567) (lf 131407143526567)) (lf 3539285)) (node (node (lf 15906218149) (lf 8412553067204515938358) (lf 15906218149) (lf 15906218149)) (node (lf 1062970472097464516) (lf 1103478675124649996) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080995317913796782) (lf 8191210135125922136086) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 131948911755275)))) (node (node (node (node (lf 548883) (lf 1053941277911760948) (lf 548883) (lf 548883)) (node (lf 1958063) (lf 9150548930943806783542) (lf 1958063) (lf 1958063)) (node (lf 16040714439) (lf 137998642249748) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 6789149506826970382372) (lf 811091) (lf 811091))) (node (node (lf 1695919) (lf 125353386082400) (lf 1695919) (lf 1695919)) (node (lf 8120639541) (lf 918844281589432392) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061472918) (lf 1103489673193881656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523735135) (lf 909828286778523704) (lf 8523735135) (lf 8523735135))) (node (node (lf 1777849) (lf 1035953265466703900) (lf 1777849) (lf 1777849)) (node (lf 125907571876035) (lf 1117009263874277460) (lf 125907571876035) (lf 125907571876035)) (node (lf 14967029966) (lf 747672311913824264) (lf 14967029966) (lf 14967029966)) (lf 3424565)) (node (node (lf 3288653861) (lf 8855274923874838855732) (lf 3288653861) (lf 3288653861)) (node (lf 119310502125765) (lf 1117018060370149476) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129454227529) (lf 909804097522712588) (lf 62129454227529) (lf 62129454227529)) (lf 3375461))) (node (node (node (lf 2483101701) (lf 1116994971229945914) (lf 2483101701) (lf 2483101701)) (node (lf 12550840499) (lf 8634112154473037873206) (lf 12550840499) (lf 12550840499)) (node (lf 14430150867) (lf 1130494776270176282) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 8191327236412815376420) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 1080992560946429963) (lf 10403111059) (lf 10403111059)) (node (lf 12685107355) (lf 1035937872303882312) (lf 12685107355) (lf 12685107355)) (node (lf 12691900407449987481672) (lf 1130534361507938372) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3285391) (lf 972886377069412422) (lf 3285391) (lf 3285391))) (node (node (lf 156132597514260) (lf 810742499382820908) (lf 156132597514260) (lf 156132597514260)) (node (lf 8412670170696942895236) (lf 9150566962934502342742) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007331) (lf 891787498379329544) (lf 15504007331) (lf 15504007331)) (lf 3342661)) (node (node (lf 3825606665) (lf 9150539922645040398388) (lf 3825606665) (lf 3825606665)) (node (lf 120410416455883) (lf 1130493675550572552) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943843) (lf 6789194534027151147028) (lf 16040943843) (lf 16040943843)) (lf 3539307))) (node (node (node (lf 1105927) (lf 1026932874287022156) (lf 1105927) (lf 1105927)) (node (lf 103915996995749) (lf 8486421110491804434490) (lf 103915996995749) (lf 103915996995749)) (node (lf 117112149942421) (lf 1130512369127571492) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798647) (lf 855775195645329446) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147925125) (lf 98964502642716) (lf 12147925125) (lf 12147925125)) (node (lf 105015844192430) (lf 1080973870188331080) (lf 105015844192430) (lf 105015844192430)) (node (lf 1558297154224209946) (lf 138003205652568) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293455)) (node (node (lf 12013854883) (lf 9150539918246993887276) (lf 12013854883) (lf 12013854883)) (node (lf 127007486173379) (lf 1080983764853325914) (lf 127007486173379) (lf 127007486173379)) (node (lf 1099004218327990436) (lf 7305577262904345001996) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3440973)) (node (node (lf 128655344124076) (lf 1116991671688233012) (lf 128655344124076) (lf 128655344124076)) (node (lf 44535388872717) (lf 1130525561388253192) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574827) (lf 6789140491931134230550) (lf 69826572574827) (lf 69826572574827)) (lf 3383707))) (node (node (node (lf 42334217805837) (lf 116557293273172) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669479) (lf 981886981804605498) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232641372183) (lf 134701315325990) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905708437720) (lf 972874282441506864) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1237141) (lf 112158642372636) (lf 1237141) (lf 1237141)) (node (lf 15235326147) (lf 1035940072937799756) (lf 15235326147) (lf 15235326147)) (node (lf 14832853197) (lf 7305586267904576503816) (lf 14832853197) (lf 14832853197)) (lf 3490077)) (node (node (lf 810742502000967812) (lf 9150638997438796218412) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57730333745223) (lf 1117018059967332448) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805189808295) (lf 7453223273088327909388) (lf 135805189808295) (lf 135805189808295)) (lf 3178841)) (node (node (lf 103915460010125) (lf 900819987475267638) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472097415308) (lf 1130512367516958732) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1974385) (lf 909809595080851478) (lf 1974385) (lf 1974385)) (lf 918828887084204043)))) (node (node (node (node (lf 1204357) (lf 98965107228724) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 8486484158687564480566) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 1130494776001740822) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023669) (lf 8191102056431446442020) (lf 2023669) (lf 2023669))) (node (node (lf 5435957261) (lf 128649974775819) (lf 5435957261) (lf 5435957261)) (node (lf 1515703) (lf 7896161336625625464904) (lf 1515703) (lf 1515703)) (node (lf 48934106603593) (lf 134702523285560) (lf 48934106603593) (lf 48934106603593)) (node (lf 1040505) (lf 1071957873766563896) (lf 1040505) (lf 1040505))) (node (node (lf 50029725442067) (lf 1080990361923141660) (lf 50029725442067) (lf 50029725442067)) (node (lf 117111747322053) (lf 1026937271729553492) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510338129) (lf 792708308187611144) (lf 6510338129) (lf 6510338129)) (lf 3408183)) (node (node (lf 3825606695) (lf 900818887963639860) (lf 3825606695) (lf 3825606695)) (node (lf 118760746303684) (lf 1117019159881777254) (lf 118760746303684) (lf 118760746303684)) (node (lf 7047258185) (lf 972854492306014220) (lf 7047258185) (lf 7047258185)) (lf 3506533))) (node (node (node (lf 4630618117) (lf 963880280480464968) (lf 4630618117) (lf 4630618117)) (node (lf 12282388643) (lf 1053942376819408950) (lf 12282388643) (lf 12282388643)) (node (lf 14698602707) (lf 1130512368456482842) (lf 14698602707) (lf 14698602707)) (node (lf 2007269) (lf 7969786164642314584102) (lf 2007269) (lf 2007269))) (node (node (lf 14161240211) (lf 136348502573176) (lf 14161240211) (lf 14161240211)) (node (lf 1548475) (lf 109959619280968) (lf 1548475) (lf 1548475)) (node (lf 136903762043081) (lf 134703462809670) (lf 136903762043081) (lf 136903762043081)) (node (lf 3211529) (lf 111057654382666) (lf 3211529) (lf 3211529))) (node (node (lf 2080595991) (lf 819749698637578284) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 1053959967663194198) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876069) (lf 74773770665992) (lf 1876069) (lf 1876069)) (lf 3260743)) (node (node (lf 10920940896786848202788) (lf 9150548929844295155764) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 129207314784459) (lf 1130500272620437512) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177963) (lf 8191183112428646236180) (lf 16175177963) (lf 16175177963)) (lf 3359091))) (node (node (node (lf 581639) (lf 1117004866834595916) (lf 581639) (lf 581639)) (node (lf 9002857884217955877012) (lf 918836587021303866) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 1130534359360454692) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130743) (lf 891803992664358950) (lf 16712130743) (lf 16712130743))) (node (node (lf 954862087049461892) (lf 100064014286876) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564849) (lf 954875279644983372) (lf 1564849) (lf 1564849)) (node (lf 122610379350171) (lf 138004682096744) (lf 122610379350171) (lf 122610379350171)) (lf 3227925)) (node (node (lf 1351717) (lf 963864886713696300) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 1026940570264436826) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029942616135) (lf 8191020978444014092300) (lf 61029942616135) (lf 61029942616135)) (lf 3178833)) (node (node (lf 164929965760548) (lf 9150620987438333214772) (lf 164929965760548) (lf 164929965760548)) (node (lf 1495239061920055308) (lf 1103463281961631756) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 110621361574202983892762670) (lf 7969741119849947774998) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 100064618266652))) (node (node (node (lf 81000834017453136398098442) (lf 117654187327499) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 135802505322663) (lf 102263037886522) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610110881991) (lf 1130507971886301232) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056427) (lf 855785089639366712) (lf 2056427) (lf 2056427))) (node (node (lf 1515671) (lf 117654187327516) (lf 1515671) (lf 1515671)) (node (lf 14161633475) (lf 1080976069211586636) (lf 14161633475) (lf 14161633475)) (node (lf 53332690034775) (lf 6125057697579801018376) (lf 53332690034775) (lf 53332690034775)) (lf 3309863)) (node (node (lf 8412526040113556504708) (lf 1116987274044571692) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 126452293746784) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108012517094375590) (lf 6789149493632830849036) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359067)) (node (node (lf 3288719399) (lf 918834385984782390) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 134699570495500) (lf 6376005711) (lf 6376005711)) (node (lf 7584210993) (lf 6789140494130157486106) (lf 7584210993) (lf 7584210993)) (lf 1053936877918584843)))) (node (node (node (node (lf 1335431) (lf 100064618610742) (lf 1335431) (lf 1335431)) (node (lf 16174686381) (lf 1026920777310273590) (lf 16174686381) (lf 16174686381)) (node (lf 101553310987325458780586000) (lf 1130514567211335702) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056439) (lf 8191147092427720228900) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 136347495694347) (lf 1204243) (lf 1204243)) (node (lf 16711622837) (lf 954873080621727816) (lf 16711622837) (lf 16711622837)) (node (lf 66526426882121) (lf 1130514569895690302) (lf 66526426882121) (lf 66526426882121)) (node (lf 991329) (lf 1071957873766760504) (lf 991329) (lf 991329))) (node (node (lf 85232590957989897410068490) (lf 131949851967516) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907571875973) (lf 1053958869493825620) (lf 125907571875973) (lf 125907571875973)) (node (lf 6913024067) (lf 7969822176946659196936) (lf 6913024067) (lf 6913024067)) (lf 3506491)) (node (node (lf 7046897703) (lf 918833286473154612) (lf 7046897703) (lf 7046897703)) (node (lf 118760746303624) (lf 1117024657439916144) (lf 118760746303624) (lf 118760746303624)) (node (lf 108807751488355205487820872) (lf 693635713455046676) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3424615))) (node (node (node (lf 11074084997) (lf 1053952271081603083) (lf 11074084997) (lf 11074084997)) (node (lf 6863008549520194945170) (lf 7822320309438543102010) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569875) (lf 137999044902938) (lf 14698569875) (lf 14698569875)) (node (lf 8523817079) (lf 7305739406784581795878) (lf 8523817079) (lf 8523817079))) (node (node (lf 29139004465157) (lf 1026915279751708700) (lf 29139004465157) (lf 29139004465157)) (node (lf 1548461) (lf 1026930674659786824) (lf 1548461) (lf 1548461)) (node (lf 14564368585) (lf 1130525565817438282) (lf 14564368585) (lf 14564368585)) (lf 3178765)) (node (node (lf 6375596055) (lf 7822320301741961707564) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 9150611998930776129622) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13134550210374361710628) (lf 5534689831825006821388) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3424585)) (node (node (lf 12550774947) (lf 8486484157588052852788) (lf 12550774947) (lf 12550774947)) (node (lf 1053955576194228418) (lf 1103489669972656136) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16175177957) (lf 7969885233938512265236) (lf 16175177957) (lf 16175177957)) (lf 3252619))) (node (node (node (lf 1630343) (lf 981901276059746388) (lf 1630343) (lf 1630343)) (node (lf 34638441930775) (lf 8855392020763685584954) (lf 34638441930775) (lf 34638441930775)) (node (lf 9003002017000365523092) (lf 1130504672680280102) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1117028512710705334) (lf 972868785957175334) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10256777044238822162438) (lf 1080966172666970140) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 104466222612656) (lf 1026932871938179148) (lf 104466222612656) (lf 104466222612656)) (node (lf 122610245001371) (lf 5534689829625983565832) (lf 122610245001371) (lf 122610245001371)) (lf 3227927)) (node (node (lf 55528894341157) (lf 1026915279752134700) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 8855491117547673960538) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 6125012663782550487052) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391829)) (node (node (lf 11879686309) (lf 1116991672091082804) (lf 11879686309) (lf 11879686309)) (node (lf 121509793849485) (lf 1130488178260787212) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192058063) (lf 7305739397988488773654) (lf 132507192058063) (lf 132507192058063)) (lf 117656804573212))) (node (node (node (lf 112161729912964) (lf 1080981567373705302) (lf 112161729912964) (lf 112161729912964)) (node (lf 9076653869361651925142) (lf 9150620990736868098106) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976631495) (lf 134701986218032) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056413) (lf 882806687403638840) (lf 2056413) (lf 2056413))) (node (node (lf 1220745) (lf 1080983764853276700) (lf 1220745) (lf 1220745)) (node (lf 46734412161093) (lf 9150548947436481200212) (lf 46734412161093) (lf 46734412161093)) (node (lf 105785658228184424664186958) (lf 8191093033839028895752) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3391789)) (node (node (lf 127005338427555) (lf 8043600170231632674868) (lf 127005338427555) (lf 127005338427555)) (node (lf 57729259970569) (lf 1117024657037197408) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755045) (lf 7231952416195958210572) (lf 66527500755045) (lf 66527500755045)) (lf 3490139)) (node (node (lf 7449468967) (lf 8043735279319965663286) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 1103473178103300116) (lf 7449731147) (lf 7449731147)) (node (lf 132507192107185) (lf 828746999200677914) (lf 132507192107185) (lf 132507192107185)) (lf 900818886352863243))))))
set_option maxRecDepth 524288 in
private def p26655 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x754028808b0d8e1f2435f861f0c4e15ec33e867700ee315c7e086052007247c48d85cd1231315e5f2819317c11a9603486790cee19ec0e781d303aa009c0a383c318ae0f1c352802f00ea2fe27efc4c91fbe3e9c1018ff09fbf13247ef5001990a06646364ffd87e601441738ffc9fff01447fec36d06793fee0e9801f0121314e33b867b1f4e314a7fcc75708413fde0cc8c809feb066463d4ff19fe231f27f9c67d0c113fc60cc8c649fbf19dc33d8fa71fbd3f967f28fef8cee19ec7d3820f18a7074c63681470326314a7f6c40b01213fae02d80909fd308540484fe5899219dc33d8fa7041e074c0a38fe51fcf19ec33b820f03a6009c33c840b07893f967ee8c649fc7083c0484fe18cee19ec7d3820f1fbf074c63281471fbb064c6284fdb800a018a368c6d10115309661284c9183d334e66984c91e811aa63df86a89e8319e433b8f409fb319e433b8c9d194a3bac2648c9e9faf118c05280dc9fab1ae43ac4fc78cee3f1a7b7cf6f19760fec6614fd38d8e022a7e8cfd103fe08046304fd198e607f46554f619ec232fa7e7cfbb18951ee63e687b90c293f36231850a9f9715542f64fc99f76315a7e3c56d0bd93d0e2028f429e9f31dc1318c18988f19dc33d8f4f188d3f1610485ec9f77051c7dd472b8f7e1caa7e1c7230e753f0633b867b03c2073a7bacf7501153efe02281e51f7b051c0b74fbb8cee19ec0ef81d09ea705147a94fb980923ede0a2816e9f6b0144049807100c63ece35c86c29f631a7c55b4faf885a13dc2664fad89ee2dc279dc05d1e753eae2ef867d0c013ea610181d29f4f19dc33d8f9e9f4b1d6c7d1c7230d8907ae0f58cae9f431a5c4ec4f9f829a082c0e94f9d840a061237dc7b50df53e6e7c58b9c9f33124407c84869e77081479d4f978d36272a3bcc7cd0ef11f0e3e287c29f2b03bc13f4f938d9e022a3afc7cd0ebd3e4611382448553089c1544f8f844e090a7c6cc9f07fe32aa7c5c69f16f93e2611582c505513b267648baa9f0f18242f54f858822143210dc6770bce17b42f783f104351bce3df86f29f07063c0cc8bae8d731efc35c4f818cf219dc5e38eeb17893dfe029808b0e12038a7bec09d01151c663e78718946b19dc51b8a350ba228ba7bdcc650aba32c2360c7cb0d813de629e8f4b8c2a3d2c3c74f65881a3d927bbc5cf16b93dd636387c90d7d3dce01d807a94f719ec33b8a810b9e29ea7b8c67b0cf22d6c53e8119122d3dbe1ff840319613db6365808a9ed71efc39a4f6980aa015c6314f6785ce11bc1a04f658cf23b9a7b1c02303a53d867758cb49ebf3d447a44f5d80a61aba10dc21b01151ac635883f917953d6e02980da8d5f1abc0454f558f7e1b7a384c6df0f7e1b2a357c6af0d991ac60fd8f551796022c2fc821b8d9e086c35887089eab027404c8bca8db71f2436d4f538422017413481849937084433d867719353d3633d86770dc2084464dc14d03a51b8664d8c5718e6063c7a646af8d5e1b8406d4f3f830a096c06d4c9b9ea63d240f58c8b19363cfc6394c9b9ea63d240f58c8b00ba08440a2818504d2326c0d78f5517a93d6609b80da9eaf08441404f559ea6011402c86270c3e08440a2809100ca061c1a485709ea73d2416b8f508dcf1f2c3734f518d0219f433d867703e608347a7c14703a532be022807a8d4b0f1c33c86771dd60f7465d8caf19960b8c1b086a519a61cc6204850c8d571f2439846a587ea015c09d808b0d8e1b2c35286ab0eae1cd420f84f706751bd637087b10de91b563e586d49e9b0b5c6454f4b8f9e1eda7a4c67b0cee05e237bc6b10ded1e9e3e687a682f308340e7417182e200640bc4f478cf619e40934f45808601ea7a1c6790cee10041fe8f4199763bac6614f3f8336335a79ec05d04223cee0a281849e7301741088145030d3cde7978f358d2e3cce34f89669e63006c013816e9e5f25dc34d896492e725dc34c89729e5b122c2468f2b881a1432794c40d0a213c9e31c831709e2116278bcf170e3105460a781510c653c9631a84bd0cdd3c8e07482809e430464097470d8f9a1c3278ec63b1e393c7e326833708e13c7611682549e37195c31a82990ce53c660a580289e2f1f3c3854f158c7208bc06982549e2710ac22447bb8f761852788c6eb0ec31f143b04f0f8efe1e3438f4f0d8eba1dde3e787769e1704641554f098c6a19ba359c471074e1db426586b30ef53c1e238875d0ed31f3c3b44f058cf60ad411d81cc9e07257c34d896a9e031bac387c7c50e1d3bfe10e80909dfb08340e54efb8416073277cc4f10b8a0c841f34ef7892e3bd621484469de7005c012832a9de30ad40a38eef841a07320f1c14703c6072a776c48308fe02e2247c2f1091d3bae20382f107893ba67748d3506d634c2774cee31a6e0dbc6974ee789061422772c2bf0d193b8e1c083691a653b8602f83570cb20d52000c005000600041fa836908da0cec06e8edf8e6e3b763d886e09db70ae411782529db30234014414b8292052c3194ed780be101c1aa4ed588120f12769c6010c123b461048ecf88220242766c6210c5a122a3c1c7c90f0519d631a86749d970164032448f880e0ef2244c48f0c461222764cbc709922f3a763c16d02ca00a2762c14d03951e463e68790886b10cc21a80289d870534105818c9d8313dc21684ca9d7f126c20a83370711) (q (ReplayFast.packedGroup 6 0x19e465a8cbb0d2a222c60a4beb9e9a082402f809094fb018403b806900a219e433b808f07e230a46528c9d02763bac2078c9f1fa2022c36386c90f921f2c35f874714fa001433b867b18ae073c5f581d5079601d2628c1a1195130a6030805100ee30a41f8806902723f4404586cd0f621e1c628819d03260b747e74c5182720fc46368c730d2a145c2814c4f808e01f2614c13907e2023c03486770cf6102c2078cb118c607f404586c70d921f243e586bf0e8e30a41d4800518ae073c5f781d500e930a61e58c5717dd0ce60c98fbb189d018603b806900a219e4313861f0cee0cd41fa836d00c23d347e8857b067232946308a87027615740458b5d16b21b1c36585cf0f921efc3ab8735084a13ec6084339866a01847a68fd106da0fd403480510cf219dc09c808b0d961efc39a8c1106720f140108c158406024219cc6cb0f7e1cd436487cb0e8e187c19a86270af60fd403b806906723ffc60a8f7b0aba0ea41e58be598ae2f9260ac6cb0f7e1cd41fa80770c3e0cd4313857b06723ffc639855b19ad0ce633c82e7067232fc661869516b9304619a833b067e0b8417384231ef6330a030c36d07ea0cd403b806900a219e4313861f0cee01846528c61027630445438fd10af615740458b5d16b21b1c36585cf0f921efc3ab8735084a13ec19f4c1187ea01dc034840b193e0b9c6008ffd0ab632a2600c7330f961d1c53ec3a907961cee62b8bea80c30db41fa806900a204e40308fd101161b1c36587c90f7e1ad439a873b14fa03bc0318005005a3ffc608855d180129f60478c531f7611bc60a8193182d1cee36587bf0e6a1b1c3e486b506da0fd4398c05114f9018609c83f500d2014439d8061011607f4636846f08ce305c07c8c6a80c31cec205808f06da0fd419a807700c219e433b86c70d961f243df87570e6a1a947ff85550bce17bc212873101f20e7c55584fb1fdd1cee2058139011e0db41fa806900a219dc33d8c29011607f47f082e718ae073c19d8be503aa1cec1e58fa3200930a602886cb0f7e1cd4352833a8e631cc42ad8c6d08de305a398ccd108de30a2352c2e71fc101de39886a500ed1c26045870901b92a0610a8f8694fb018c002833a822f19f433b8f4e80ef19e403b81170a19108e33c86770789045e3988077081a045c64e842318f6326c48ac19918c5108e3988077081a108c08bc731022e328448a8c81193629ee0cc8c66922b1cc408b891494af0db4028867905ce3caa08bcfa700ee104433e81170c0a1cc45438409081a0fc4313861f0af60e9408d8a510aba2a0462d4a518cf629ec53e43a5874a07fe0fd81ff18b5045e7d3873100ee10445438409081a023c313861f0af6045c5288a4f18ae1cc416b8bea949f19fc33e806d07960fb45274a518cee19ec7bd81cf14f6087c53e4a4f8cee19ec5288a570ba6293a08bc07707e201a408d81191fbe314462b873100ee1044543840907e2045c5f24fdf8e6201dc2088a8708120fc4632811783fe045a628c02b05ce0f2c03986c30f7e1cd46284fdb80ba08140484bf998ae2fe27a6c6270c3e19dc7a647318e622fce04d80930132320462b8bf29faf0de420f4fc784263f1a7e6c67907e214322f6c6270c3e19dc10485ed17c215da7e0c6790a1932260cc81a1191133260d08cc89ee301447ed4f4f84263e1a7a6c2090aee17b2628c0510cf23d3a398c07718a219e43984c519e9a31441fc83ff197931467d38c509e9f0db4795cfcd067531467a68201027201dc08b8c5100ee04e4100806900a2022c36587bf0dbe3cac60cc0510cf2318c7b2840d182e3f5c28840e180a23d3c0708c189e5719e47958ff498a3080409c83a59fe201a4028808b0d961efc39a867905ce0e9462d8c51011e1444231833b06da319a628c6770cf6074c0a38c43834a310a1d2c05101161b2c3df87350aba3ff47fb411780d2014404580770cee19ec1018fbb18ae073c0e981d50286045c5f083a519612f8633c8f2a874b1b243e586a70d8e1f2435f806900a2313c5f7802f0749045e034805101161b243e586a70d8e1f2435f8be1005e064c6328be505ce045a5f0c6c90f961a9c36387c90d7e01a40288c5117c20b9c0158117822e01c27a6c07715063e9c63990071e873e9c63981931f9132ae0fc81fd18b52a0e33c8f84950319f433b867b0bf2181454585d3150501de03b8fa718da2a041018c5298af080c7e04a81833232121d2d00500e20e9408bc1170025245616b8ca08d4b026404d8ca105ae3202211c2d7193901de7d38077084608341018c61033231da211cfe500ee2a1c7ef86a508463f440fd81ff05ae316a211c6790cee19ec0e9802707860f1c0a381cf03aa187c77586270af63d0c09d806900a219f404586c70f921afc3ab900518ae3f043028a8109f224547b8842318ce157465949158cee173c2e88a7b02322452543cf4d195501de7d3807704063f9430f86770cf23f7c77586270af6402434a8a818cfa19dc33d8605200604645438a810b9a2a2a801c6772005402663990078332322a03bc6a51f4e01da352c0990126026c6408fc117e501de7f282c31fa2187c33b86791fbe3bac313857b1e8604ec03480510cfa19ec04586c70f921afc3528695039e074c0ea8027028e0f0c1e3807702322a1c54085cd151618147e08c57200b00ac03a4077878e) (ReplayFast.packedGroup 6 0xfdc04546a580c203845db43a58d9a022a0a1c3f31ef90386085868105bd00d6030867f0cfa19dc33d8c570406074c00c801f122a00d461a8c39175630bc6208bdf012203845f089f5187630f41f68c3f07961a542ac8aee81c300d448a8c41185e30e461a8c570cfe18ac313861f0cfa15ec61b855d01c20a14609826307da27e2070c61f122a189c2bd8035188230bc0308bab187230d462b867f0c5619f407d827d18660fb412e89fa806b245433d86770406074c00f801900c219f40708bbd150e024401a833517c227d47ec8ca10c0232a42f883a4806b038439d8fbb189a00d46308055122a3e3464f80691fa219ec33b820303a6050c64e82e70d4a306c052813700261a9c3e586c90116025c65046a580c203d45de40e180d2245433d86770406074c00f8019039e075462b8fbb0c56187c33e81390d4a0cd45f086a90dc2024414289f50c021b1c6608c65198632f407085f10ab21a545ca46c78cfa180433f83ed0f0e1d1c51786c704c60e9463385f118e128be4fc8a350ba6173451c474798e6098c3a349f5869201923a3c67919962fe466983cb13e91aa603086a9178d1b8633d86770406074c00f86a500460064315861f01f6024413e80ed068e0192354c06117aa0ffc5d980550dc11a9609c8069122a18ac313861f0af6293414286a918ca307c6618f7b04c61a92354c67d0cfe315c1f68fbb040619dc33d81cf03aa074c03481390e8e187c313857b1ed2050c35489fb145e305c12f810b18bd28be33e867f07da098c6108bdd183a0f2c527855d058a2bba4fdcc570cee27e45178be513f6319a4fcc6790cee27e450b4a2f8cee15746598bef13f70f2c4fd85d313f927e651783a713f11aa60348c2b19962fe47e48cbb014a1aa23a3cf6f1ed21d1a526c9151ede3da433d86770406073c0ea8c571f7603d43a34915949a103c48a4a4d8cf619dc519c2031ff5245630f867b0cee080c0e78627043e15dc2f346a985ce00d41e5809700ea004c35486c28f0f19f433f83ed0cf219ec6128c2117ba0f2c5268add058a27d23a3c061178e1b860308bb317962ebc5d181fd006a0f2c04b86cf9eea01d2363c4c9184a098c63646a58d2228ca281c0510116014436587bf0dbe3cfa19cc5f9084101867d383391e8e0182209c01d012101860308c3100c2066461743399e8e3e9c0308c2f00c23eec0c98c2c8437082404841ff8d561ad2030cbf300c1038633c86771ec101de775857a80c33e9c030807714f5018603b8061190101de19c8077193603840d7819905aa317a070c06100ee326c10d40779f4e1b3c07080610cfa1a9430281ff00ee19e42818413027204dc3708a7c8827038420986a51fa201a4028808b0d961efc36f80e100c219f430281ff00ee1d1c3638199183231b23a3c6a5188e0382367cfa701c2104c03b81ff0d4a018433e86050a0610340cc8c7318da1b1e33c85f90d2a2d92281c6270c3e32ec2bd8a8081c3018433e86a50c0a07fc03b806900a219e433b8c7718f6322c09c8eeb04023e9c63e808b18b61b2c3df86df14ae03846428695122a140a070c6790a22120c23180e08a0704e403480510402022c36787890f661b343d887870d921f2c3a386c70f921ad403b86950a06175420d84191ee20ea252bc0611f4e30a248acb610b9a2d92352cfa70d491b867738c1a8d4b018433e860903fe1a9437086770e6b083c2f546e1881e2452352c06118f6103c7e3821b9912316a0ffc06100ee19e4313861f0cfa19dc19a821b0c0a07fc64d86e10af62a041d28c5b0aba3ddc5ac41ff9f4e018433e821b0c0a07fc19a807700d20144313861f1fa215ec352808b02722a1c5408c768d4b0cd430f86270af619f430286790d961efc39a8a5708c614443528c47150317e41d246a5866a187c313857b0cf231dc62d8c8b190a1a542ae8b5c843707fc030867d0cee2a0403081ff022e19e410d850d14f9104e0cc8c608437018410d8413195607dc630441383fe01a4028867701163f9c1078fcb0d49086e0308c771fce083c5418c01190907fe7d3833500c201dc313861f0cfa086c302857b03fe04e454383a50bf230a21d2c6790cee2d945af85d316b507fe030821b074a3f440ff86e0874b018433b808f0cf6086c0e98027066a01a4028808b0d8e1f243ab8c111886104c1d28c47833231ca621c36d0cf219dc1e183c7084217e4804421b80c2104410d813b2001086e33d808f00c201a433b81d3028e086c62381f71885311e04780611821086e33b808f0cf6073c0ea840b00a2022c36587bf0e6a30a410d855503323ff46324c29811e304662d8193188d30061b6806100d2014433b8cab01161b1c35287c90aaa1d5c2f385ef0a2e1092030cfa700c129f609c813b19491a9636587bf0e6a1a947ff433987e20fd47e08a7c80c30b5c0308cc918cd01860308fcd0672318403086790a1a01dc034840d0822102464e8a87193e15741738c011ff92fae39985ed8f961d1a19cc06106720fc41fa83f907e617b47a0433980c219e419c850c94af01441b68c10867304e4030806900a2103420884091fa2022c36587bf0e6a0ce46318a5718c90ce6208840d08120ce4034813900a2022c36587bf0e6a3d0c2ae8fbb1ffa3f72030c06118a2318253ec6790cee0fdc1f98f6080c329f4030807717d630a402f8c149853))) (q (q (ReplayFast.packedGroup 6 0x3b5e10181df1d9f051c0e54ec99cc60b5c73a4d179d92345c0ce8e389d9306c40cb81af1a1d16362c9858d1585213e28d854090673b244198303109d3b2618282ff10793b0e1e580729b0f13241d44cd78ada06323e5c0390f95334e10680908e13014c3844cd1809a00a2665c52d1993196c3194cc38806155c19e4cc1815e03b265fc477081a0d6a64dc407193532f628c853c997710a424a8448996b1584659c78b0f1d32c63c8853c995714647bc4ca981a6329614e82549943195c33848ad886e139244ac8951159327e2188f26993b10c422c4c9b85e20d5a44ac69b112932363c687a8987f16fc3044333987e0f52194c32900360cca645c04707ba3226175832a990b1c541214c818c5e154263ec75107a931ee276843108b5134e27e84d298ef10c422f4c73853a0962638c32108bd31b6074865d092131ae32e827e98cf0c6c632c42f08b9318e3b0844685db18b42a6854b009a0bb41954c61885e116a62dc2bd0d19315e15e825498a71e6c37e4c5186421542626c65d01d209fa623c5cf0b4d310e29285b4988313bc1db84e2987f1e6c3a64c3d8cba03a425a848a987714a40144c398a52149c0144c378862138a61ac2bb0d1930ce060813298631c1c0ed4c2f8ea21df2616c21f0c0930ae11382aa9853051c0e64c2580d6307a3e1c7c30f5130863bf8c1c983f146c2d44c1d8856134260dc20d05620b3a60cc3d30ea21bb260bc06b07fe1d12609c01702dd304627784e898030ba41c7835497f31b0439947b780a611bc3db8edf01c51afe36d86be97e714ac2da4bef80620d9c19e81ff00c52f9601d807c97c302bc0914bdf84be3d6a5eec0b5045e048a5eac13d04c63d6a5e9c0a902452eae0b8817304620952363c2e909062eaa03ac097006e0f3c03a45358a661b1a17ac5350c650bce17a82f30c652f3e16d868c979b08b41294bcb881a0d7216cc2d90d192f1e0158379079e018c5e2cfb300e52f06292854a977b14642a04bb9896210bc7934bb785c60cea5d9c5db01212ebe10a8ece80e301c406186d70d852eae206835495072a0c0614ba9879e01ca5d1c4f108b52e566c3855b1b1d1bd606e86f502f9004e76e801296bf0ba41954b5b804e0cb25acc14b02e52bbe31a868c950f0374541c6db0da51f3e23780e28f9b1d147fc47cb888a03123e4c4f10d191f1620782e906ad1efe20780908f7b0ba419742ef85de0bb431941f1808a07c41f2807e83df07c40f7428381ea09ee13d86250505140e02e85028d9f019c36747bb81363f5a3dbc3fd1ecd1ed60338fb48f6719ec77847b180ce4012030c0611d911eae1c18ee280c70144031407580ce01d208ec0690239047e034811e867b015c19e407180ce01c21d5c06b07550cee02b833a8683015c1a0433f80ae0cfa0bec05502f9038e02980e281bb014c06e40df80a6037a1d4c06b075101ce0338072875b01ac1d644b78c6a12da3cfc7c50f751e4e3e2879e8edb1f143b6473f8f8a1cfa3c6c7c50f251bfe3e686fe8ee31efc3b846d78f7e1b5a3a2c7c91fa51a8e3e486a28e4b1f243a247218e4a1c8238ac7250e291c1e39287068de31c94378477f8f1a1dfa3b2c78d0ec91d4e3c687528e871e343a146ef8f1a1bba3d2c7b50f551e863da87a08ea31ed43a847418f6a1d023cac7b50f291ab63e786ac8f371f3c3d2478b8f9e1e6a391c7230f151dd639187748eb71c8c3ad472f8e461cba3c4c7890f651e8e3c487a28ee71ec43b947298f961ca230ac7bd0c291ab63db861480271ab400946a38d46004a540c0a514fb014c7ac4a7b80ba3e7252bc6531e49294615c8f148a9b18dc2a642578c76095a0c2c05d0309063602e818c831301740c4418780ba061a0c5c05d03150ad633d82b488b718e422d44e58cf21392273c67909cd13a633c84e889c719e4271435780be0d5a076c05b01d9152e31b854a8aa718dc2a9454f8c6e153a2a8c6370aa1118631c846088bb18e422e44598c72116222fc63908bd16d633b85b484ab18ec12a42598c760962129c63b04a519c631a86708ce718d433944eb8cf213aa1acc05f06b10d6e02f835a86ab017c1aa4a4f87461a9a526c0611f0128d63298f08945f18ec76d49fb85e23b5a4fcc05d1d8527d60308bd4922b01845e7478780c22f323a5c06117951d1e0308bc68e7701845e2470380c22f02372c06117711b860308bb68dbf01845d946cd80c22eba365c06117511b260308bd283df07bc34646c78a6200a2358c5bb0d1919be3da8702896f12dc32a866e86bb017c1ae46a98d160b7a353c2d700691a960308ba9177209845d946818e461d2a0a1c7c90dc9046e33b867b1f5100d67a38fa70069038607280b881b705140b9408b8696123201ac681006a022c16f806102162eaa045c03500c219f403480e1177a327c6308c7700aa07dc353808b1942181408d81430d4a1b2c06d8c8c82372a1c63086270c3e04dc60d8f650af63274540855d02362942353ca83011731dc63086a5191a329453e8061177a07dc02a80691942022c36580db8f7e1b7c07a8c1b014a098406d46a580c2042c5de406580b200fc03240e181c200d409c80690d020b7c35286a70216018433b867b1766015435881d503a2051c7c146a780c2042c5db46a580c2042c5ea40e1806a1a94070867b041e19dc0e9814700c23e0c5d9408b813a) (ReplayFast.packedGroup 6 0x1f4666d87df19d2028402c8d3507ea017402c8d0b009e0b7416a8d131a4a07dc04e8263027a1abc14b87d099b7016466d8deb1a39336e3ef837306da3a5242fc05b0225215e09f846f01b9207e7ef81228fbf217c731885f0fbe33a402d805f1bbe0284741809b103e3a1c09f83f705ae016c02f8ddf00ba38fc027827b1cea07f413187d10d5d207e42f805f00b6377c741805d1c7e13d442b8cdb19de0b0c131827b103d33be02f8ec899b71f7c02f885f00ba066471f4bc38176044a42fc7df00be0b74087885f1cda0e0c735485f821e217c3ef4a8798f60caa42fc1991a11216e42d837906fe3ac242dcea1070a3a92414c021002a13bc228832a8fbf017c02c8ce91a3636fc02f80590fbe40f2413c65d05091f7e3ef84a1094a0a8c44e47df80b2017c05d801d10b61f7c0928cf48fbf016402f80bb10b62a1c66d849317861cec00a807d00f617243ef8cef104e21cc08c8c351051209e2e4904710be046461a882699df017c02c83e31a5e0dd469347df8fbe411c3ee4a8780b2017c02d8cef014240dc67a8137150e417a42dc49300be016c63d885b091213d469c886190c2129c436505f806604ac062505d8a9640ee316845e9b8b1f1c3354dbf80b2017c68d805b19de40f4234849b093e34e444e4d1f80be016468f8d271a5e0ddc6994d1f86ca34b41b08d3686cb0dac1b2483386be20ca391c5010e461b8a674cd1f021e33a26dec7670e2a092a68fcce91a3e040c6da4d1f9b7a0164674836d1a3d141637187230a0936f6674805f2075347e0818ce499d3347c02f8ce91b8a36fc1c18dbc9b8b0dc41b68dc499d3017c02c8ce919cd347e080805f1a3e41741b8836d1d21417674283831d05416e1b8836d06e63aea82cc24b20af3e0c2a14d1f80be016468d8d1f06d23472527c021002a18e431b832e9093293c3a34833906621241808864a0ab008400a832f0b8a0caa829c89d20a31a5c4504d0980be01747298d091ca133ae6758383070a3aca675ceaf070e3ac2674cceb06d233a2827c7371ed63b747b6800701b90d961b28d28a09b148c2a6504b8c5a188424650498d3622da2bcc5790c4215d2823c4f118c1410e1b38e7ea077040c6d9485790ae017c81d80591a360e148214e6380be01747318e3ea087017c744485790ae40ec821504598f61432821c3850706017c0878eb2a08310bc638c4f118e140fe1db85b490af105469c903f0926129c250849b10ae220443684f10202318281fd03b00b2017c81ec10f1a6140ee1b6836b00b2348c1b5836d00b20da40878d3aa06702340109032a0730b9c1d44ef1826e3bc281bc01d024940d60af8542a06717042db83bea06339f468d4deb80be016468d836b1a4534e61518deb1a7140be2df854a861300c403183090e521ada80fc5190a7520d62148f1e8fb320d406087d89cfb0db41bc8e7c98b713bc62d4bf997f201ca80dc6571ecb0a643384d39a03e3d9402e80591a7239740d08ebca023195c14a90109ecb3d9414386749ecb017c02e805b1e363d94151901b1c8e19cc7438de30ca611b48104bef85c62fba684c05f00ba01641b483831a1140b68168495094220da816c839092e21d2815c18f0326344a642cc851979407e813808d00be016c287901f0a1940a6112815d0a3232f43278f4aa04f023432a850ea04b1ca41835023903e05ec449502190f605ec40e501f886e123280dc08d1e86143a6f5cca11bd6207c34d88229bd7023425d850f1bd619c4329901d203e0cdc80d501f8986395280ec8830d3621d280dc8ab0d36224a72ac8450d3620e26f5c05f00ba016c7438deb04c239523f9c15902ba1fca80ccf691f21405e10f816ea02b06640c98e1aa027171c0b48c8104a5404602e805b045a0a02807c05f00ba162c19b8e56a01b148c2bb4e6380be016468d81991cc51cc635d873706da1cc2805c5b10b6615c2804c65d05e5401e0e981cd046a401615d82b4a0070b8c1b1833a8e930fcc1e483a9060e1cac3a45001881e0d5a7ffc5e30a5615c27fcc2eb07793fde051812b0239137626e81289feb05440c24ff18992047a071c137014a038a5efc13d01422f7a7f7c2f90c653f9e19380490aa13f963d285a28efb1e943be4fe18f361c2a7efc67b056e1a327eec42f1fb319743194f27897a3c9a306c51b0a75182e305860d1ee13f5e291854a9fa70f447e8c7530f2d32262a6854b009a32227e7c65d090d3f3611980cd04ad3f2e27c84ca9f93173428e85a29f8f0c3c18f80289f77146c29e8c85990a1e627dac02b0d9d091e05d82469f67130c33a4fa9898219ca708c25f1c213e8e15e82529cf3056c2a14e4d8ca619c26f3ce791bce09847264d7f860a35fa7cec5bf0d193e562ec86029f1b3d3c3894f878a7a3e0e3ca87109f0308941224f7d8cb2022a2eac5d50f123e4a7bdc15b1ef3146c29e4f778b2214f27bac3a709953dc62248f6f848a3da638a87669ecf1e9438e4f6585463d0a7b0c7950a753d660ad8cbc98b718ec62d4f4f8eca11227a6c43709d11ec601580631f661ec27a1c6550ce53d0632a84bb0ce53cfe105814d030d0b6e795814514f6196c0b782d705b608b47ca82549e57081478a4f25808e01fa0a9c15302aa18ca78ac145030d3bc605287089dcf0efc1e284ef11593b8e158812286b7103c1ad4edb8406073411085b70b69)) (q (ReplayFast.packedGroup 6 0x163631b868c81ef07a40f0806d022a19e435780f70046007404f8121015e02a40e98cd303ea083c302858d0fb31a6c350891e8b1b030461986eb0ec232ec3468c0d181630246018bfb07ee050404e870881ef035c27086790d1a18d430b86190c123b8c16f8287021e042c07b8123052e122c0dd81bf030a17ac048805f0fa215ec1cc87d9107a210c2c6902d1b911abe0f481e109c219e43fe8023003a027c09080af19a6074c0fa820b0d1a185c31a82df021e122c4438cc518d2320c6518ccd1846015404e814104c60fdc35747fd83d207843fe4887894612544db47fd9dc6048c16f81bb0122017c02c8287021e1f441cc87fc90fb00e4774457d8afa32d2398c09b0e611d2617287488f6f04fc3db4869833a40521b2c37306c9218e09d8ff090c318e47ee458d8afe163242cc09717512156103809089a710b426948418b82182241fc097178d1ed601587b4905b0fcc684482b85463ea2406c2bd19511fe61098cd68fdf16e462141e3841a078a3f6c03b1d951f9e1518f408bff082c76245fd912220ac44b84cf1ece30922fbc5c30b82020210cc7f500fd079e022807e803f007c2db85f70b72229c3f685bd0ff2057c03387f903b61c1437787e6803f17dc3f6806900d6019c00f87ef043236346b185fd03ce1fe442a871d099e20b41588d850d2622d20f3c06700d6171c0f388a702ba35ba2fec7ef0432019c03585c30b7e1fb42fe81711add17f62df85c30bfd08663f685f70bfa08643fc88550dda1f9e3f3806900ce04c23fbc32d08b11fd600c801b0aeb073404783be84331fb42fb85fd0fde086410782030c0d086667985bf04320f1c03381cd004e051c0aa83bf0816101c2ff8d6d1aea35a42ae857511291fbe3f685f704320f1c2fe80808bff05740ac87f48bfb17f410c85c3113201ac03385c30b8e229c61287ad0ea60f4c28b88408bfb0864343806b00ce22bc3fb85bf114a057c0ed86fd0e0a1ddc3a983d505fa0c141808869107e17f42ff8459085e10c440645ff897a1a7c45844cf80d230aa00fc5f70fda0864343806900d6019c27a801f115e1fdc2df88a502be076c37e87050eee1d4c26783d5110e0bf4182830110d220fc21887ee803f1fb410c85f709ea2104679885910a216fc431801f02e221f200fc06700d633cc43085ff0406363c6c881cd0ab2007c0aa8895182a10342ba487d80ce01ac6b78861031e35f2435c4111fc5218e10c83c7010121663f685f7043213d442083c70d1210241df83c1004e006c17c82f109be01a40338cf303a20734106820f00fe0ad46b38d611abe18942ae857b11292156033866f02b2076a429c40d08ee3002428c8990d3622d2420c68700d201ac03385c70b86229c61287ad0ea61dfc1ea84cf05fa0c14180888910d621042188459097a226434f88b28fef22bc2e187f69023076c1ea87070ea92036035887d1d82221a2fbc7ed0bee1a842fe47f182be076a2fec2190d0e01ac03388970b7a16e43f8889102be076c37e87050eee1d4c1ea82fd06020c1441d88630bfa1fbe25f84588bfb01a403584270862134444245f7843217dc03585fd184a311c3f747fb828a06123f7c7fb0b8e22a22fec2190bee1ea43c686990ff6171c454851b102117de03580670bee169c3d787ad0e0e1d4c2fe81d88bef019c3f785f703b11fbe03580670e0a1d4c2fa83d2843301ac40685b90b8e16fc2e2885310aa1fbc10c8c4710b1086603387af0e0e0862406c80d00ce21442e485c10b761fd445388a51862086610c81d8986301ac37e879b188e22a2406c067101a3ddc62985c10b7622bc3fc8c2502be30c43d74c539eee019c42a87ef0b6e057c42981db18a630927bbc5c30b922152406c80d202616f42e48f7710a5404e3f785bb0fee3dde612851b0f521e344084813846a09f2408c15d1eed2036033815f03b61bf43cd8c250d4221342dd88968fdb1fb480988128bfb17f41e94801896211623f6c5b7102216fc4068c250f5a1d4c03580670b8220041ea85c30fda1ebc38390370a72076a81bc5c30fda16fc40685b7102230943d4878d1ef5404e34c88189f6f12e42444f598b063d6277dc20503153ba622280c69d93008c00b81749d4b05140c44e878a4a16e42a64e758c620a02737c03f1f6d17a6205820f0b6217a2736c04901ad39ae182884e9cc70db442d4e5995822b1c2e68aca958317442e78ac09be3196c291857099d733ac7744deb83be1eca3d5cceb1a6e1eac69d4ceba0b633aa2cdc59b0b322af226ec0b709b9377e0a381729b7f10c427246cf812e0fe43674d258c660bbc689c52f0051342617283c9075133ce0a68efa99e31024464c4df0a1922fe160901285430a8433843b58b7614c41da85b49177232445d815d117d23260ac815b1191179e0a2818c8bcb179404785e6996b146465e85d11969336e10281868fbf011c03d47d180b61f7c3e88cdb19e20dc41b68df099e3016c02c8cf306d233c267ac4f108bd33be21584468fa31f4466dc10f19b50ab626f812483c70ab40f14ce982de1542430c06700d635e23e8c7df0fa20dc41b68cdb00ba396416e81991cdd1f463ef8ce9017601643e8836906c611b4694886110ea129c677486186be023402f805b004200542448861208a0caa677ccdb05462202430c05f00b6122482384f51a72218425084a51139) (ReplayFast.packedGroup 6 0x2042578c971146e01bc63e871095c72b8c34d8af292df0adc33d8aef1fbe25bc66b8af0946f25c460c8a369ac71c541244ce981820e8c67484d919521a4c60f87a90e1e1e346848d6182ba39aa684c9fd0d3627dc60c894493fb251c4fe8c1982be0894124488f95ca1a6c57c469387462b7c60c869b111e257c0378d570d261a3c6a58d5b05923fb260ccb7112d601bc6ab8517183204d2675cb8f0d362dba56fcadf0d362bb2674cfdf19d2186c60f84e50f5e0454378812e99d30adc33d8aef1fbe25a45758cd780de2f5a662ccc5199b3e5c4ec4cc5874624a460f87ad0ea6267c18283d500de32d6497869b124d267e4d1869b133d24a64ea869b138d18361d1860d12522b22654c2b7194708d416382b492531a7c34b8b71183e1ea43c6896715ce057c7354925822a04ba306cfa10c1a1a5c4d189d5066701bc1828333183d18364948925060a307c3d4878d0b2a18322bac023004a15d2641c7f51906009c646c2f905d633a2641c3bf17da3b62634cf830491314e3cb87990e2a1d94629824898c7011403e4c538c26112a623c5cb0c0120f641e8c358d361a7c5924bfb843e18225f8cac917d32e7459bc69b16f52b2634f869716f91f5e490869b12151f564ef869b139d1f4e21f812109c91bb60ae8cbc8bfb19642b841bf8cf608d466541bb85e2101c1df404f837e13bc33c87d7009e06ec37681bf09de19e44ee886d159217f2376c1bb037e0ebc10f86ec837706fc1d7804f037602443ea869b0fa52ca633d8c34964313ec59448a585d6229245ac7a90f1a1832452c4c108b1219e253849f166d013e02781bf916a169c0df88b5074627744338bfb114929ce78782aa914b2c844528c1f0f5e1c84539869914ee2d4c5cd890c94e729cc4848b4f173704646154b218d361a8448f8b6515162e3408c8bf1183d22d60df8be9185906fe0df88b50b4d2c3658686990d2e2c82586cb230d3a2c922d3c5a70d321a6c58645a796461a8458841bf837e0aec0dd867b116a27742d38b6d95922db434c869716fd2db65648b810d3a2e0a564c69b0d421a7c5cf45a790ce3bac1d18aef07b22e6c5648699169e242421580c10b4e112424987e71672125c1cb8ab295930e8c7758b6d10ce2e6c5a9890d0856030456487a90e1e1d8422484931e3628a4621c2891f012b265c08fc915922dda5cdc69b0d42247c5b280c1174a1f9c5a2486790ce1a6c3508b9a93bb27744e68c318d3227424eec69b0d4227722d3c7630eba1e943bb85a718471a3c2654c218f4a307a606c01b02e9302e214879e980300846004c09887200a2601c0e91f6d300604683c497ff1d943cb4be98816083c5f44bfd881630b25fdcbed03a6023c1e28bf585f20bac2a54bf198421eb2405c20310152fb60aa81470a992fa60e9802707892f8e21d802897b718b43108486978f0c647eb4bbb84fe2ea60578124974f1f04386875f048a184c2244ba59d823c3465d4b6d881617aa58ec5231585297601f81f28efb1df452e4ac9a03606142bc4ac38ca615c2560c5cf0ba62b0a552c4c3072d2a5e24e84a7152d29762158fca949f10ec31947ab99d61eaa519c42b183a3c3422348a9915214ea4edc4fd16691f3604e87cc916b06ec10f88b3078a008410f80911167102c30248b193621a6c4d448af98563c5c7c748a9991a16a2453c3370abd16ae28e85d30b5522661818ef6809f013c27784e509de19e430d8ee491132b0456448038a361ee23ecc28b1f011ba619281e982d61542098cdb11b761a546db407990061a6434e89de809f013c03c84ef0cf204c43eb83af0dd213bc1d1888903d11abe53b869714e907a608a8be11f3e1abc1f782fd03d21f6444c88a596e21a645b648998a3616a43d4878d02ba213a3eccb7d0d2e2dea0f4c7d903d1222633c84ef10db18d4772486796fa1a645bc46af931a271c4e5851b0b521ebc39082ab044608ac4c082850cae1aba098c4ef0cf20aec346804f075e04c431a905290cb3c0412548439e2204ba159cdbd0899013e02787d90565203e34d89b09017083c30141e9843e07a2401c9dd0d2e276a0f4c2bf03d11f6600b8122856713bc33c82b30faf18dc77244918152035a1d9c4a10946125455242b3875e01e402782bf146607a60f980f7828e05d2027c07909c213bc1d7867903aa0aec09082b305621a3409886170746005402d805d00be035c142849100be017402d8059009e18d41e383ef05fa293c1af80f703d20ecc3eb80c10d3e21b23ebc05d00b601643da87d717762ec41318ba6876730346058c0917fe2e941fb8097028207f47da41e997d22e845eb8bed17e22fd45ed8be30282026c20080a108de07f438440f78c6e18d4401880b110e203c403851b0b5210a463187a880f313bc1d783b303ca07841ee81e900f203dc33c868d0c6a414c09886af0fb220f6587869716211f6631a90530dd218d416f8bd30122042c10587d901821ff648587dd8d2e24323eccba517fa064c5ff46af939e163634b89d0826306ec04840f783d20784036867901ee1abc2c683a302611bb6302820f1ff51ba610684131dc504c608a81230046074c10786050fba1f6409886ed0dd21e9438c85a90c22146c1558a5c8fbb1a8458e46af822a19e41d18121037e00a443387dd0d5e163443246af8a3616a43d786f1026103de0f4867901ee)))) (q (q (ReplayFast.packedGroup 6 0x8643eb451595a21a6c55a4333963e1f5210cc13506661fd41998219026a22a446585150d361a4c4e580c10c2a2d34511815f0856089412487110e261e543b28f59089236145b9451587462d845c489d90856030451b870b0e261ddc3b284cb089214545be48a9843222a434b8b36915308647cd46158746256c4b18ba50fce255210cc13506661fd409a833311620864478869b01823bac1d188a9119618540b888eb0a36057c482842b0c02172c20585a3078a1ea43d6802500361c3c3b0877f01ae0924774844909963694112865508ce282a482ca130c0208946e448eb969210ac0ac8a1f044a23ac1248a350e26124c7a746158d362564498895f08560894325851b0c2a1e7c3d2877b1846168a454c69b01823cbc6758b510a36057c21588a905fa0c0c55a86010b96168c3d487611b761122478c135066622c410c80c1074623c4465890512ae146c0af86010b96102c2d183c50f52009c012801b0e1e05dc06b82491b52369c11285171451255e1d18b7116ae2e943f38b40920b0e8c4ae8967174a1f9c4ab48f181823bac1d18b671e5e33ac5c1815f174a22a45a382fd06062b4425c83969163086409a83331dca1fd66238c7d07890cce09a804f17fa0f0210cc135163e086402786010cf60e8c2e5840b078a0bdc17c8c471252146c2d187a90f5a1dfc3ea863511960ccc34d89811376192c21584cb0f3e13f411189b50caa18ca199c9c513a23b043f389b8843304d41e083c3011e102c4598025024a30b415b82d71e0904d609a8b0b026a23c419982190b8604d41d187f50a3622c40af890500de3b8c180883d1196267c34d8a9900de25845008711044a25b24cfc06f153e281c11289610e2225b612182871f65258633787a503ba168c10b85cb0c0d24162e08ad29163170c60c47f58b7e2bca199c8b1026b08641d18135120e17043438ccd06661fd47628ae28feb16fc5c486938d362daa199c5c31add04d61d183330d261fd409a815f060a39ac454878f0f2e1e6c3a983d112c21a6c2d587d71f4224124b0c7d7121a1054474894585463eca09ac2190b7e04d43ee47559ede113209ac7f506661a4c10c85c30d0e0e8c037875505fe04d434b869b1182232c7d085bf143e2da455682250c9614742d584b70f52302c59948eb943e25145b448c18b7e33aa09ac2190d0e0ccc34987f5074601bc3aa82ff018216fc55f88c1171e12dc5b88b4119761d9c3788134918308642df88118d3e2dc23fac2190b8220441998693043217042df83a301821fd456f88c11f421a5c44748c18b82170c46088cb11d525161128dbd0b5523ae34d8ae11a123f842d548c18d2e170444747f5818217042df85c315da057c3fa8af911520c0c54a84b715ce2b6465d876711961c544fe48a98182314c42747f58a360e8c646878f0f36307a349c2190b8635f410c833311521a4c34b8fa10fb3170c79746938fea0e8c10c86870d260c1419980c10b86170445487d320661a0c0df89370fb225dc51a84930512057415947d981821f6461087108feb1fd410c46938d260862454c5bf0b860e8c34987f51152230447588c29153170c1d188a90d3635843c7879b0b562582454c0c10b860e8c4b688a912ee232c49b8d610f321c5462148cb846a0b1c32b829919e609f2454c3050a3615fc45447f58b82170c4a246938b7e170c78143338d260e8c10c85bf196a1fd4465833307461fd42e089a30d2e3e844d048cb93aa1a5c7d089d28feb16fc2e18f8d0fea0ccc46788cb11d716ac3d4878d11d51fd62e0899e837f196c33d8ca909c21fd40a981bf005132d665a82189f43194c7cbc2a30ce132d62e18cb49f1b16fc4944cc588523e3261dc17b1c31275e4e9858113ad229e28e85d3114d2bbe2a9854d064a30ea10ccaef043213bc33d8cc510793dde112824295df08642778aef0c6e3f7a7b3cfc50c113c5e32d82809e1f12ec7844be99f1a3e02577c21909de2bbc4a387d695df08642778aef1592251c5f44f0d99e6204a577cbfb04322bbc77284ef075e251c787869b113a3c32787c8b71e1b3bfc4204ee99b1e092a772c0c107461a5c34f8b710a36259c0af86010b96168c3d4870f0f1a092c333853c95df2c7c277867b056e2bbc3ea4ee387aa3f442a04ec5860a01bc3aa4dc98492172c7f287109b7b1ea438782489b77124c1cb4db1842e36462e586049b1f0a1c3384d8d8cc220f26c2c49314691f5e30687d69afb230c34d88bc9aeb089414582429adf25c434d89629acf10a42244ce985ee3fba66bd04d0af2181c6f88f3a998b0adc57749478c6a3f7a3aac0c107aa1d3c3aa87610de2112c6198427022a13924a2c9470d362512646c5950a79320e24c84a3166531f62058600988f009c00d8c8c963f1a7c2c64af1988e168a2bac61b0d19086610c857511e323cc34d88f08aeb08645fd857519062bc463e8b0b963e1a6c5854c7d87462bcc60f87af0e0e30640af81db00de2b4e56b869b15a530664a8869b12912bce58b869b160d2bc610c88b092df1a5c4d8421997f615d464183a3043225bc483c91b0d36241a4b7c7dd183e1ea43c6881111d722ec735481191de1a6c47547dd92261a6c4814693919e1a6c463460d8d3e1f7210ccbfb0aea320c3fa82190746035c3068cc5018233a44b784d90d2632a4571830515e21a6c4b1815f00de) (q (ReplayFast.packedGroup 6 0x253c7e24cc98af233244fd4fc5886e3f62636cc6d1f9d3ed62df8ed720993e7664487ee9b5314942a68da91f3701342a54f958b7e3e5242cc03710b12b4e0a381d0829318bc0a48ad29f1b08bc12a4c138046304a7b8c2eb00512c260bd8b089edf028406e4f65843e07ca4e5cb2517062e745688af913962d9a7a7c20d03a53c8e211803485ef0bdc1de4f0d81d235f46358f058422061a781c49b09d13bbe20683569dd31fbc0a38dba9dcb40043034ee3953613a2762c65b129e18ca735c02d00c538ae2c48ac691430ba46884869914233ec4348e0e9c5305647c74e13850202cc3194dc98cba293a6dec54d0c5e094a6ddc5dd039524fe4a084a3127d36a62928fbd0a99344611882330051253e11b8da89287250c4b284a1129d22864508d109b5308e40144da78426061a597c4fb165d36967e68257046200a26c2cae7074e2d4a450c1a5031e3412445c8a1111613dc4414d6f9a4639a40cc8e489ac3197421d82390c6526866b78d61134135f632e8f229ae303a413d4c6d98da13126b7cad1164a12845c14d61894a128c55b4a41894a2902688ce3510d2344252dca5909fa296a68bcd17036a06c40cf8d029a4b02ac0568632985b18fc6164ce999d238d40d08d109a27089c11289e49a1305ec5ba4a8b8d2e2a2a674c19b03663412164c2c90121332632c8572997b415c1214cb58eb61082646c63f0c862d12623c2e906b1310e32d8572985f1a644cd4c2d8c92192c5074c238606165c73c4afd893a2bf2599cb330485308632c8633183f14b46894c198b820c5c1f34c0b89322cf2600c7d300512ff6188845e978f12c46304ba5842e075a5c4c34b072d2dce5148b6b8d3228925a6cf6908952cde0af8b2c96673e0c42743d1985e0f423a1c7430f2d2cb60ae892e9653194c7b24b2189f213ec5964b178a361692585c15f206a076c38387988ac305ec2b04af3881633a41e247bf80be1efa578c58119792bb60af8f7695c712cc51a4ae197fe150a56fcb530d2e230256cc22508563dc256ac2131fe92b4e2a5804d02dd2b0e20885089197232c7604aa588120f02551c4390c6522c6112815911612a7e7e3854a953b0c7c2a74a9b88120efa54cc2ff1ded17f629185fc952f1a7c5a94a3786960e7a4b6c14712d9288e291854e943f0a5c62645fd869617f24fec5bf209927662df8552939710ac1d384a105fe105422383d10ea21d8a413c0e9104d26b631b85231991268658884a7153d126e204850e876726841d98a97093526864e589ad1341272e57d8b0f093e2a624d6c499094a2a824d0cab5092e2cea24dcaff09362a724cfc99f138a13dc4dc499f89f613e44d9499d8406088211ec2b5047708ec11e8028932b023c110496d840607324b1c6371f392586111824290270a5c409495d82b2090a4adc5770ae62566207835492af17145e34955829605ba4a6c67b005208ec6924907858e3c32482c2eb0785232e3b6877a809f013c46588f1898223ae1518674919705dc5f848a58b862ca23ecc49d094e2a8a0bbc177009e1f643d683c10786102c0138025114a1a2c092877d0c2a189441548a58fb2013c0bb87ad114a0f0a463ca2909ee284245ec4f91641229617b88a48fb3013c21884ed02ee1f640dd88a5077e102c45a88c7098222f2463c4bd18f619d4082839e918b081430148c196a21a6c5b347d98f5a013a3e9c65b0a5e18ca3d7c4fd09f22cea30aceef056905de0bb804f0f5a0f04205877d0c291eb631c85c10eff13c47ef45f789fa2cca0dfc49f166505de19987d7037e013c0bb863909da1f647ef4177809e06fc27686391fbe170c2fb85bf0b8210c427287d30f5a146c0dd81150746057c447806f0efe16ac2d1869b0b961a3c5ba8d71026a05dc0a285788f5b13b431c88c11fbd1dfe3d787ad0de21d4c3bf47d389da10c41d1897715f22e3c0af806f0a363b8c17e830108b2086625f8ad0837f0ccc306804f0d2e10c427684e50c723f7c2e085bf2066170c08a87d30746086428d88c5037e1a7c5738967145201bc0af82250516090c4b08710918b146c31c8fdf0b82170c34f8ae712ce2ddc037815f0afe3b8c65e82fd0f2e117c37780bb026522f6276843108b231ec17588a980960cb23fac5bf1fad1ea632c86328eff01bc1ea813305fa02ec22f46939f0e092a09ac4ed08620134024845e809f013c09a8b0a85f316fc623413585f2170409a8c010c02202c7f642f98efe013c09a8eeb07460f041e1808f0816009c00d82f705f20bac56188a9031a22d4552877d02ee1fd4205877d116a0e8c462869b0f522c4c4a68a9b15aa057c18086928f5316ac3d4878d1179231658b8ad712a2281c54f8b1b0602057c0bd8e12917b2c1c7ac89488feb26ac4d687f50b02265245ac5bf0c0122a631a867b046a195c31947f5936226ac4ce89ad132a16ac18088b48fbb16fc1e083c3081630b4623477f809e20f23bec5c318591a4e715868f1c51013e02785c3026a17041e08615811e0f0c01381cc843320445c7404f809e0864483404f8c2a086409a83a30efa013c3fa87dd0a361a4c30085cb0b461ea43d6870f0ec21dfc454869b117a057c46588d1044a22c614482429153243448088a91d8212dc47d48a9921a2404474842b0fab128418184468efb185431a813509e63f7a349c8c7119e23143be8af08c2b) (ReplayFast.packedGroup 6 0x171457750c18b8a152a85fc0cb01ce12d4089503b89e20c8481d8c5083d3171c19381e8a17b14a40b18c50a13328bc7c68049213142e65e890b9198d32de1b68379196d42ee1d885b4a1471a7c4c04cb7a14632da85cc36d196d427e050813f01b92bee07c827e91f30a344db48f791ee124c84f90a891ef2bec47b84a311f12bee31a863915f5142626f8508a16f028406f50b582ba2c52859c3dd189d42c64e3815b124d257e0ae815912bd3f461eb8fd10a8542be34d8a3a95ff289c34b8a2895f72bfc34f8afaa15b18dc31c863b160e05744d441ff83fe073a855cf4b0a7542a631a8b6ca14732b402690a297f3025c0e783cb17f1429e09e8f6ea0c7026c83148f98c6a18ec4db86350c7223e457f509f8d061804405909f0c2e186c7698091081e121a852c0410f79428e31b86390f7942862078600a13f185c30d805b00be123247cc0c111f142761098090a137178430148f78c7218ec47b89b501822bea84cc1c3039205ca2b0c64f0ac1425e6eb8efb0c052fd65fa83be9cf739246f282631cf542560ae8289044a3eea849c47713f52d6e1088ff4803300645ad5091808601fa847c23104a542362e3854ca11713c41908458a08b41140145089882210245f94df5826e04ec6fa5087885e1974074848ca10b18e433c84ed0d1924e601d807e924724e40ae89229e473c8c1758034987b10bc61e508380961162783cef508523c1a162c2c504560a9a7bac42d1ee942062e28552900310bc4004e698bb22fca71cc2110309388610781d2831f38e48408e211cd2063c7245081a102069c0ca8e34a103386c0cd8e0e9c7338e40d881ab033e383271cce210322068c71c4e219c4238640cb8e26a0ff13c42304b85860214ea2c2cb850b0941f60ac815b13a52e162c485950b322e125c5c03f12a9161683e8b8b0b0a2e1a83ec5830b222e4a83dc597171541e60178062a0ef08542f550758d2e1a7448f5073814a0372838c153039541be2048ff8a0ab131c092505182a63bf2824c29f0ce940ce17383fb0679409e0158062a04702cc0765021802e00941964dcd9b9e09746e6472f8e5e1b1280ec03f02ea05bc807c5c70a95400e0a68fdd841606127ecc40705e20d727d7c17101b608b414882bd00920952793c4050bad394e1db8c109baf084c0c54dbf856e0b2460a82de9b5b03047c04cdf99be253c6be4d9b87e610826c7c4b31e11347e0c0816e9943344401480c904a90ae615c8256852b0a546504ce78d12153266fc52d06a215da419c293045a3f744194c5b81a612fc22e4bcd88120ef245bc63b1fb1224e27883ee911714ac2b948819166176c2da487f8d16116a43cc2bd10f121ee21d848c90f30a445e648738f4a2c5a437c67918b521160268f7090670a4c78648238aba1564744481f827e11a47b748178802400a0e7c3fb05ce0cea0aac1cf039605542da481585a21a323e7c13f0f9d201e2768dbe8e7b1d7c39e47f380423e423f4cf8100433da465d401590721a7c80e8839104600843f48839003a005444084c101ad1fa641c9049004220e469c84c3098213ec41b886f102e13ec02f805b00b21fa406087f319be11bc67347f38fa2017402d87f3033a366a3f9c05f00ba11bc0ce8dac80431fcc01088390d3e3c2445b47f38d3620e2010c8390d3e00822bec5b1077d023608c8fae8043408c41c8021102a201c69c84fb102d0086010900f204620e469c9027011a130c2be86170c4620e402f8059106e1fcc272881f20aa347c42d8e6306ca20a61b38ea88fe7188402f80590d0e20a4277854b1a3e20cc42d8e6306ca3aa22bec839111613ec27c8872811b016c02c801d002a251441b87d1050e363a010d0230c4620e402f805d00b641443e8900f1a72195c3299027103a20dc79384bd004213ec42288ab02f6224c6eb40218c2e188c0468021110621ec81084f910e613b427184e5193a0efc40f831b206616f443c887f0fe615f2422c05f00ba13ec2378469115605ec7294837906e13ec4225051a04620e48288822a0d70c6c81750519102195c144881c910322dc27d8880904734e4824481f803a207a40ec81d09f6208a6ecc25f04ba3762811c6551bab3754807d0491071375634f88389b1f035c089489d897e41aa43accb30ac520e6828889d10ea1f444a288389127119c6ea4875a0a2227483789450fce20e443a8d8f0ca6224c811900e9b1f41446c7889ca0df0a1c8288ca1113941b681d8550a0d70c6c64e50698b7e0c6c7eb5007841e054c803506782ea05cc1609065845a413e14982548afb191c2be473187ea1cc260cc4f118311ba62e486e898a317146284ff18b8e3fc27c6c2b91f1932762768c9c87d7014c82743e987d61a1c1f4506386f200c40314ef180d23bc278cc03f1e31418625c839ea0bf0b04346505b80960caa790c0ed04660952780cf211e023e427b3cf670c0115ee2ff857aa0af03ac2468eef0915414e0758280a08b253c6e4503d8c46189405c50378a4e0c542a5502d8c5e188413f50158ad618ca225c42b0895404e32d85769ff70f0c01a4ff18a52058c2a64bed97da074a7f7cc6d0c623c32597c7af165e2d427f2c5291f913f8e21c82fa954719745514fe182de3f760a28d7c9fb308b46654fcf809205ba7e6c337168d3f2e18a843308bd293e32c8a4e9f9316fc2a64fc58cf2))) (q (q (ReplayFast.packedGroup 6 0x1407e817d07e2103c208840b0da2353c6ab8d510d0213241738011075905f60448d451ab206843d78cd8800b001407ed1091aa500166ad81f701ce02bc6a08069010a04e40448d4500aa08f47c98789000a355c07e85591ab103f634a82c3016202bc04280231e4e00462d0818c800b02246a28055015e35040348085027208f47b68f6b1f261bdc0128bcb1a9e15740028d4904ba05f40c8819d0022350c66c833d06be0192002c0891a8a157402a80af1a8201a404281391eda1ae47b580fb01fa001466c423d816202bc202840307fe355c6a78d511dda3f620fbcd5b0112351402a80af03ee43b42d085551ab6350409c82c300d202140128017003a008c7c987890bae1a546ab841321121a242de823d039507de05782c30162008c0c6c1d3200a0732044c0e504f1021e2b4856f0c6502160fa802303ee06140438d5b010a353c0c681f70112027c5ec8bd704b608e42d685550ace178c80a8d591b9202cc21f8d3f0a22355c3e786e31f8643f41b58d528b5b07dc0fa82b18046061a043c18d03ee07d401185cb0402352c0438185030e2fcc2de82c70395021e0fb81f5004606140c685b30402352c2e5808503ee07d401182770ae2061a042c18d03ee2f645eb82b11aa2021c6ad8201010a352a043c02500461fe42b685ad0472218a042c1f503ee008c0c28d5305623544203818d0b6607dc0448087010a027c0128bd917ae096c11c827504ee37243198d3f06aa10fc7ad835f091e1b8c37a83c719690ac60c681f703ea008c1d18edf047216bc6a582750562334477e85bd17e6061a668c0250ada355421d8cd1017116be11c818d03ee00945ec8bd70402356c2b685af10c737246aa42b1854a3b7c12d81f7010e027c13a8d3f1eb61b743739111081a355c43182b11a813b7e0fb81f504f3008c0c2418d83ee07d4011818503ee06346ad8f9f04020b1c6a5418d83ee07d404f80232222103c208840b1aa6353c6ab8d511ec6063412d88a504f234fc23787cf1dbe073a13cc02303ee07d47b1818d17b22f5c05780b304f209d480341fd847202bc13a81fc9ec744442078d4f0816354417384111aae354c0fb8089013e009400b801d17b22f5c2aa8d5906d60cf439986e71ec60a9411d8863202a02dc6a04f6383ea3d8a889c7b71a7d44460fa8412a02b159c80a41fda00a33ca0fbcd4503ee351c0fe85e8a21f0f1c247510d83424402874c26104c643a2885c3f904023db21f5c3eb0675442604d9100a20f051c0ef81cc800b018c002833ca20b0d845db51038d0e1822880c00d19b143f6237833e8683002c1a085551e7d43de0ef8220a1df096c0c24d55881e0d72220c46d021e3552177c05d04e618cc17780b3086a1102875c3f305ca0eaa37ac5f11ab1167e173833c801b00342cf8d4e801b042c07a86f5001a356402c8d49035606c46a18d47007e3cac79d80650ade09fc1a2894e8deb351437a90f71a8d1bd66a28d5905ba067c6a446f385ae351a006cd590216352416b81b11a8d002609e805304c6001c7b68f7f0de600340be4007800e002437a47cda1f235122fcc5f90f9943a68738d4899a308445ec8bd7004602d466886331b9219640c64cd1804608442b3818699870b4c6a447af80b202423d1c6970f5d1ce61778cd08cd306946a3459f9ab2167c6a945e985ae352a2cfc5e90cd23534171859f007e350c0d590e88cd30164020859f05ce354433490fd08161ce42ad909d1a891ce645283f50e7119a602088a507ea356c2ab86690e7343bc19f4669a1d6351c0858d490b3e003c39b8edd033e06ac07a8d451a8634fc79d846d01bf096c06f459f914a44046ad90eb0aae330c2f88d470e72042c3d18d490cd2067c0d5859f1a8a350c29b8f3b028a419a880c8a507ea43f419d90ef88da43ba87ec0592202086c87e8d468437016410d51018e6e1dcc45284111aae119c289810b1a9219a425650ff813a17ec21250fd8122084c0cd8d44914b0db41b48cd90bd304346aa43c1841e102c2d885e9077e0f0401384d903a622940e650fb8722434287cc19919b243de0cb90e8a1eb0fd46a950f3813a354a878c05919a543be07a8d3ea1db0fe46a950eb836606c466c90e98216352207ec0fb01fa33641b88d54a1cf0b4c6a5436786ce34ac1b68ea686cf0d841b38d34a1cb20f423dc33301821f5a23ac47b08ea18ca635c94f18d5370e32e848a879b43946e183cd1aa543961e783c91aa1438e31b863b028a05d2870c04d06611ec604987b081af010c06b50df8096035a6cdc3c91b352a5634a8a94a16b026c1c184251faa018a856c6350c7218ec85a90ad092a12744d750ada16a18d431d90df215942d631b8635216a42b424c815d16dd42d631b86350c72125424e90b4a1bf12644e74fa59f4a1082445c5d91115376638483eb1adf003c19d4195832a389c72481931a4506566b781a1032a33ea6b7ce0f035a3412687cd0f1c3206d467b4d0f835206ac6874d17850e37646f34ce99a2e33a46b750dd89ae049a86dc14902e1436605a8122a1af16dc10185dd0c05434e47585b70c02176c86950d586da0d8469650d38976143a868c0411d95433e25d850a9f2f188c7cb43d987b2135483750cd885e1ea2865c31b100143262e086009e1f194c78750c78c4a18bc2b850c580de0f5a42dc37310b5430e22a832e95df) (ReplayFast.packedGroup 6 0xafc2e1908487a7010c03e421987a6086426084b5168d08661e984f10432130457c421987a6168c26082188b47168c1e984ed0d261be237fc2f306b11be624985a909822d9c5cb83a709ee10b44658f1e8d27168c1e9845109da16a4260841516ce13dc1d28b6d06021fd45c745a989822e0a2d1c3d309822e721e9c66117e213b427883d30d3e36121e9c7f907a61a7c25f8ab68b0f05742ca869287a713c41e983d58d3e2b9a1e9c45108a6124c34f868707a6105c5c0858716e2146c2c98301170a1e3c3cb879b0ea6168c1ea85cb00de181410f89668b0f0f4c20b8b8110721fd45bb86410b0e14742d4896710be27443be85cb051e168c3e1866a8b53190441c868b0d0e01bc2d489d120ca09e45148157051a1be46e245a98c820a3c0ac866b0f821bfc0ed43d38cc22db43e78b710fea2ddc431851d12ce01bc1e9874d0f3616a2431c7cf16e220e442f89d10fea2ddc32085870a3a218c3e0828f0cd5218e3d385a890bf05a413c47f992361f5c27888ef09da24041d3890d08a2124c25e84b311d223ec20a842d09ee3b041d286a10ef60c0448f876d12261fd478f89188f9f164c180851b1fa62e1213cc6870d1609e46408256811712e404547cd965e2e0a0cac195033e343a3dfc1951a1e06740c88d008f5f16ec81f43b5804e072c0e8820f07691e26011801702e515be34f856f0cd51be63d086fb02f615846d881b68def16dc734848f201519ce26186570ce51bd62e18bfa8de717745d946d199621be229dc3050a751a061918cf48cd30af463945e98a462a722ebc5d9219116ce15e8879009241922d7c52d06a215c22d6c049007e044a2b7c63f16a515a60ae8fba8acb0d2c806454580ba084c7f645118d120b7a284c4f71689140e59584fb1695135e5a78b2116c91106311863104fd104e19b856487a3087c16f43cd86ce0de469843ad856e048a1d2c3a707a23dd2029c05d00a50d06113815f18561fc40958248867b10bc84542b9896a3182158c0c12032113213cc315064e115c6d242778cf213bc31d905e84e70c5c83f426f86361174316902e84d31b5c062423d9f8e3f5a10dc5b903923f1c5e042158b2a2dc2105c62f0c4209f2101c3f702821d120fbc3dd12090636054812482fb081479d81451e5608847d787f5009a03f60b78089857a4192042c22f0571014e0a28738803b135c09240038112351c0018d58801b080c87b40038006155400e400584121efa001c00d19b2000c02e81a11a89000e0068cd9000a2f645eb8003034206b40da801d1a8a350c6a48fdb1e7605141378f5307e2099c07e87391a9a0dfc0298bef1a9d014e6a68d4b1ab6103420383491aae0fa41e68a94805f05440c3400384120244001801d801a33640d081ad1a8a3cac6a140039aa6003466c840b1aa2103c6a78ffd1f861af42088d57070a44248868d450ad6018c0068cd9000a2f645eb8003006200bc6a68d431e76051439c825b04e6444a008c40b043500262928550800f016442f40058022353c87a80051ab6014c6a280071aae00740068ed119b206646a34005831a351c0be80051a7e014c6a280fd010a00446a7855d001217a20c6c0530f9905f60088d4f000a34fc0298d45001a33640ce84411a91037e204809080a7082c0298d530022353c0028d3f013e008c0068cd906da0ac42aa833f0e6e3b7406f818480a744040028d3f08c6001c6ab80fd00a6350405b80b5010a027c0128017003a008c5ec8bd702fa140c09e8d4b0a16048426b82cf05ae09dc134866905a2205465086331a861514764417d800e355c0298d4100d63544071c4090a11001e0088d4f013e001469f80e30f9e1b8c7e180071a8a04fc237808501fa0d047bf40e3800e351412d80231fb9001e0028d3f000e098c0be8d4a800f00446a780e31ab615740028d3f027e11bc042809f01fa001c7bf417da1f2351c0028d3f04c2330a071d0f91a8e001469f813f0022353c2378085013e082407e870900a63504012802300d6354420585b103a604841e2405381c6351c0c6801d21e6014c04840e382fa356c0718d45000a34fc09b80690022353c042809f041203f402987af19b2354c0ce83f51a9207dc7ae405382fa356c0028d3f026e01a40088d4f00a602141f8840b08221b446a88d571aa63f0c173846f114a0cea0c6d0f302fa356c0718d45000a34fc0088d4f042a352c13190f5031905f607e80e31a8a05f487c8d4682fb001469f80e31a8a43a40be41f784c6439a0bec01103ee353a071c02301c605f48798cdb1a8d05f6071823d004605f40c6423d8022353c00e83f1080642746ad41f7880606360028d3f00d204dc04f80851eb9038e0088d4f21ea0014008811503ee084c07e85671a7e04dc0348d4f00a6021404f8025002e00740118bd917ae0e9476e818d0f9e038c6ab84630822144421f8ec5030907de81e90c70ae218b405c401183ee001469f80111a8a098c1308d4b05aa3522008c00d19b207dc12d802314f600420fbc1f7081a355c0028d3f07e204fc6a99109013e02142038d5100d63d720fbc00d19b207dc008c0111a8d07de1018412831b008c877417d84b60622002c0050112351c1028d4501ea33640d08d588113003466c801183663562002c0051a9602246a290f90de500160448d4500aa02bc6a080690162021401182c30272)) (q (ReplayFast.packedGroup 6 0x2eaa04cc0f501fe042c16b82d1013243c41dc82cf07fe13a42758687082216d431786210a6202e40fc828087ff10fc21e83cd03f305342ff8ed90b7a00ec52e409980b232a40488099087e10f40e48ed9007e400c0c74099877219e427484eb0d0e1a1420890890b6a27e431786210a6202e4600818e812b248434c891c80e30fe42fc40559f1a096402a8ed71cc9015612c80711e3a015473b8f3d1c8606641ff405584b236d47c6807117c237fc0518069048207e409c8099195e3604019812b012a17fc7678e43041e015474b80c30da61b5c0a18745182e1b0c08e84031d1a01cc263910f1d05026612a82591f1a01c46da8beb02ce2f846ff809907ff03d468e4099827207e4051806904820144016809900c61ad435b87450daa030c07c812b1d22360443e8e7f18c61f3c1ee8e8307f63a32038c071057a09640f28cae80e301c415e825880e336d46c080331bc202847c6824107fe075416082550466048c6ff812b1506399404a80709507077c1ffcdb51b0200cc6f080a104820ffc732817d1c860b5c73b8bd50dba1b54061812b1bfe2f7462b43ff9b6a360401980671bc23e341208095028e17fc7678efd041e390c0fa8e771d2e04f413183ff1bfe04ac0508a8315010ffe6da8de101423e340938f5d07fe101474984df1d192f0e06c8bc297d70b0412c835f17d6019468e4beb8582095412c816717d603e47484beb86e20df474187cf1cfd24663198255015a1ce22e7c5cf12311f7e6618beb039d137626e8bd321ba116a39ec6250c5e15ca1f6c3ed0fbe0f9a1c4c4971dee1cf41c44d53970a14647a54b858b0214645c24d51a11618b462840e1847203826a7c4bf04e5353625f8c9e9a9710bc25a84589a933da47894d47885e12d422c8c73187a0ba47774d3f885e0ae425a8c731a020ba422c4d31921a128c4794ae99dde412a54fc2e918e52a467f88a9e94bf253c52f48e39326238c0608a6294bf19747ab8c6a931f18bc0174569844e15a246fc62f04722a7a158c3030561200e52f88df0182263a3b5cf6904911ace23c8be1115918fe34f869d167116a609184e88b271a8457a423b896a12fc4fd8359098208ec6158b6c847734c402f84b5097e0d54680808f13f613042498223066a16a45f88d450c8610b42c9823b156e18fc27e8ef908e22ab4401876a847710b431782230c620cd402f84f708e21acc0e981cd0ed608ec3dc868103d2146c54845939a6212fc25a84c100be0d5468085a91a8a10b4321849317e2023c4ac862f044618c419a859309ee1a8423886b303a607343b5823b0efa1ee434081e90a362ba22c9cd31097e12d4260805f1a0216a46a2842d0c862fc41ac8959044618c434b821908be0bf469f8b710a36164c8554d3f80be34fc34e8b809a8b1a7c6a1c697167916a65f889fb06aa103461b849304460cd46a1842d1a8a1f342d486490d6611c4572876b1df2200c5b74d4580be27ec1aa8d43011e124c19a84f71a8e1acc6a28ef9111d351e3188649151e0864568894f08be1a0417e83a515f1351627b842d044618c419a805f0d6611c40e9876b04761ee4340851b15d5350e59d8d418d362d1a547cc2d0ca228ea359c42d0d6518fe55a8aa1156e2ac4547863f085a13f435943a589ee10541d24d3f8c5e18943fa83270ae6253c8014d31896a12fc1aa89fb081a30dc2608adf096a12fc4fd8355081a30dc260869b152e2d9a687cb2f16cd340606580d10051022e32c808a99b3100487e4cd786d64352668c639219922062db888099870fec81c4cbd879243aa5c7c4bf171d2f2e30c8bca8ce70a6c3394cb587ea441213bc5c904ed32c60f0899c8b5f19642d74c85807e036a5fec4f117f93206049902698e712d4843481788ce205a633c4b118cd2f662e18bd8986f13b461b4bc18b722f02615c5b71cd1302633b861f0c4e17942bb840f0cf23bac83b80349803016478c4bfb8472384a59bc241166d2f6615f8f648fa708dc3e941778b4205da459c5c111651c8e3918f6e8d2b04dc839401d815200722eac4df1da90f363118e748283050434a85d486cf16fc2ef834919ad0d8e1e6836706e20da41b18d28879b0f345ec837d06ea34ba5eccea10706349a1e6c3cd1d452f5e8188e829797188431786270dfd0846108818a9767034c15c47438e863afa5cfc6551b1d2e662cb8651066e14640bd85629727194c58e900d209a084c3fd4b918cde07725c7c0d1063a1172595cb2b1131121e1a58659085e121a5a5c5190ac12d1619087f496573d843b14a9d8b1605ec72b43cd879a3aba1e8c2bf07a12a56060844c9237030409745d18a7a3e0c45b45cf8b9e2e4c2e98b988b9f173c2e88b9092332e5c5cf85cd17390a4e1498ca1019e3c72489c319205d23be278845891d3012c86148cb982639b23d4c5230f5122de1138248805f09fc1408211005d20ce1638235189900262dc80088b5b03a479885ad129e3f82397c83310f100de01b83070e5e01ca452c29b1e811efe1058572832b06543df48a19c1e388c1318dce90c719845b6485f844e32f23fcc319210115fe2bf8c848f9f017c45042b381820aca3e1c3ef09de0f141f44283852e0b1c1414797853a3e8a3a9c29d1f191d361fe8d868df302b46044693845a22dc6004151868619742178639063a0e444a786c9217e35f40a880288b47) (ReplayFast.packedGroup 6 0x106c70442ab85fa0dbc55e88e715520e94155436f882a10644888b550232381c701836f1c11106617e83a508320aac35086f516c5106637a86a112390e9637a843c855704642a1878f0e320aaa02dc2fd057a3c744858ab5144e2dbc5a881190b2e150c3c787191f122e0a02ac80d0c62034c02d845f09da117425a8cf518b6167c14e8a510c4a20ac334805502da22fc03f869f148e29544708a6714da24ec20a84f700de142c6c94055901a18c4069805b08be13b422e84b519ea316c2cf8625105619a40ab8223057a0a7478e8a5100aa1a7c53c89eb148e29545338a6d0b2e0c04328842d074a150c6a98a850f1e29fc3bb8c2b07463b021ebce6319ae34ca02acf1d087a0f5c20c80551d520a344f189e10602279a20cc441147a10645224441882a106c52943d794f2291c52a8301082a3aa202dc59f053a294440686251056016c1eb86f50d422a221ebc69f0b3d016e0698669009a167c14e8a51057a3c744068625105608cc31586310b360f5c220802900b6206c417828d0fa11106406862510560a7452883150d3e29e21ebc0d30cd2013417e859f053a294415e880d0c4a20ac0ab82330c62166c34f893b105e07b44228029148e2ff452a88e1082a01bc7e883d70b0211043a78a7f0f1a30ac4278a8480b718e40148c0100b6209425f81128b3f0a74528880d0c4a20ac35741ed971e328418681ec8b3708c4406457d8456089c4c0456b8b8a0c84278905c8a7f14642cb853e8acf12fc13745458a5205142a6403d807a3b2a296c6971021136e4af90b088832a242c78a46887f267c54189ba887b10f42ca859b0b3a2aea21ec43d20f62b3221ec5910b35108e34b88c287d701bc00143c388b619fc04342f792ca1a5c4b342ef865e0cac2e2904c85b700fc02c8eca849f2a54060876a8017376400583ea8223136c20482f681731974246904b0c5218c405740b59a862cea058caf50b222baa057caa3208901660578145007e016408880f101f60b6c05c80b5016208b412781851942084c2d780ec85b703ec0788145007e016475280e520ce30e416d411181fe044475281451e0a02bc01f9067052e40b416dc2db203904460578145007e016405c8111021603fc05a90c7068a3442088c111015e15b41cb4111828a02bc05c803f0726041c08880b5045a431c149c213030908f6680845c83fb1a5c34e8af683cb19e40f241ed886a316a0f2c633022f10fc08b417d811610e45f14117887a00a205cc03f02ea148c80e40b5816a09543448fd6815f02e401f814500b203d408b8cdb1d4a3c146d386070ce616141878fc7129e042c07f80af04fd045e801817d00b2051407a865b007e0e4408b830f129e07b40b7856721c6042c0f2827f1fd2178c6548e2083db0af4149417d807e400c0a280ff20cd045e32d81451be215c406d81750a5a0b0414940af815e40f205ac14501b605d41608254815f051402c803f02fa05d47e380b50a8e045c057839121c6042c8018f3f03cb0c6403e865b1be2321413f85450d4e3d420bec1170722051401f82c102d2419c0c28ea50426431c0858254822f39bc0448f3d021608f2057c391028a00fc02c80fb015d02e605c811701ea37ca057c0af1f8e036c0ba82c11e3a09540c28ea50426431a08bc0ff007e05140f682130ff6419c0f682130ff605146d385670aaa15ac0be811706be0e4407f80b903fa0fd401f90e300b20c3c2a483191f4e237c7e38d610afa32141778d9d1bde37746e5859f013a1ccc36083311aba079449c4331806604ac761411781fe045c0f6d00306623cfa08bc2eb007e01640a28f7121c6084c20587fb022e253c1e18319186d05f607f8145007e01647958f3b040a05f4833833103da0c3c18c84411972102c2114441807e3cec07f814520ce0c3c79583310ace438c02c82dd05ae03d435384411d8907f607a8dec8173400c07f839507220d7c01f814500b2096c0fe8dc71d763ac423690b720ce1b8c18783191f86073c75b80b91ee107f679f839506be01642aa818303fa0fd454086e31f86305c66c833f08da037c75e4a818662159c12d80ff072a00fc871814500b22a048338c0f216e11b46678c851c15303e6078c851b3d07f6198856701fe0e541c8803f21c6051402c8eb31b82042c833854903f932e620583bd11be15f2642c30f1f8e02dc76241fd86320c3c65c865b01b207f446f8fc71d8a3ab413f80b707e62ebc7028df51d6a11a426485130e45305e1fa8c848663196c07f8395072200fc6f88c170ae2036c34385c90c5a14b422d8330990b0cfc2cf846d1d71305e60b8c37828a00fc8334c179be20e447eb42db9e3a1a242a5423d9cde0af4642814500b20b6c288806501fe3c7412a8ea5046608f216dc03f05b52fae73690df0aa114fe3ca87410f4214fc1c581930ac52f7614d86571f510f8e1f18c4e97ab273c45b8a7482f317fc0bc827c8afb01740148187030a10fc4d643c38816369c7fc843f202907f6205857c8173400c79f865b129e402c7cf83c303fa048421f80b8965b11a434a4ae993de288419b8a0a9507274427e89b48bef17dc5b84a5d89f213dc55347c98c721f224fcc04f186d09861308e1092832ba47664823894a128c4a0474584c237a22fcc15b1659100e020833081330454106809887ff16dc30242d19d3e208c72441f9807e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5c497442388461a5c4a84423884608943aa42b38d2e24da0eec5bf0cce0a3434b866503ba233c4d189b1137218240378ef5042e2e443b141dd91621c44389866f0eca07744798ef511f507761598ad703ba1822333c2670d2e199c3328a0711ae0acc4c545658cb215925fec06f1ad5279e18b8c19193e279a3aac6650ea92fce07382748eab03043aa422b84563c2a42dcac518f50d9642d83651a4e0ddc6974be3948a0ae2274c42f09da13a486c8ab8977716745394baf844e1daa5c3c69716c71a7c514424f844e093a5aac81d05bd2cae18990c084ff02cc13f4b118a464034174895a960f10ec4054aa9862a2aa2580c32121812bf63308b0c95ef08b4069904e93cf3bac1cb426784ce218a48ac5c713cd153e48a839a80b301642a74aa98a460c9c5544af5900212c42768f2c95df18dc33b85251ac126ee41b891d0a95099e13385898d2e1a7c2c48b76918b061c6d388c484cf099c4dd82148bc3196c2f081830ae52bae1c882db20192af6588849d16012aee6928112937716fc1b38aba922b3f641f4480b8cba415a3e1c80b03991b2e31786ca829318bc0a446cb8c421b2a3dbc7c318fa0fa20a4c1490a991d1e06488108d970a0413f85451e091a4e2948a4485db12d419e42758a4e2502138c5451af9099e13386970b3a38aa133c2150cc21fd44fe804d0a46196c2aa85bf04b626ec55e8267206e256c436818105b62ae455480290dee142c4828fab1e461d1c04f891506aa09d439d87b70d95099e55e87f513fa013432d85bf0c6e0cac1768ef3098a0ecc174900d05b61e1c4d6869304e2099c1e88148957b1fd44fe804d0a46196c31b8321062613141d9895b03020b6c01487871a4a022437a816e937727f414b865b0fea01344dd81830a462af404849399e4a24e41d04a83897e31ec5418c9c95b7009c00d81728bef17dc5a44ad5900e10245624ab181de09ea435c5950b3a21aa3ecc7d915612b362ef881c958b10c427685a9015213a255ec5df06a615c255dc81d2136024210ac69704292ae631c8679086218ca556c8491ebd085634f8214955318e421a894c80b301641cd4aa395fa2c1a301c6890c050b3613e8281059a3faa54ac6830c110c46278846108b611641888a4488c313c42198435148a0c8c2304a938c5a11fc2b84a91a106116a544c5df1fd52a1611a82c7177632a2541c30d14891efe32d820704121efa540c18120251dae21480c10ed6112253fc34b18e5278621c89e094f329cc28a486f8b8221ba539c6971f6129b634d8aac94cf400c6644a5f8bc63ffc2038bf282eb01140ba4a5382a60742528c2250afd21ae2c48ab88f130e9c216811914e61342042c0850f65106e09587b4849b093420d4085824a06343c48084802b005443540b9802a02e20f2c01503c9045e00a8116815f0054057423d802a08f20bec01502f9001e00a8006948f005469f4919802a2462522c0151a0128f600a8a5e93cf005454848df802a237a2d6c0150b59054600a81508437005410d40df802a037a37cc0150df1278e00a8c1e93c300546104279802a09e24ddc01519bd1a4e00a86928de700543794739802a1ce2422c0151089267e00a8fe8929f0054635494d802a3b1248ec0151871244600a8dbe91db005465048e7802a3b42461c0151ee122ae00a8fc48593005416448a1802a3442441c0151b4921b600a894e90ab00544a64839802a2bba41bc0151f8d20be00a8c14905700546694829802a2152412c015175d207600a8efe903700547694811802a3b1a048c015012100a600a8028886b005421a480d8f4e1e723e8c5c910d915ee295857a80ff0c9c7f3845e808701fc792804308bd1d3e03f8f25008a00223a2c6330a6b005429a46b189de1ac2242c31111dd0d76242865b06b91c1e0c08c4284c322841308dcd1ba1145e171830687af05a42e38dbc80bf0f5c12b405d81821fa200ac015128a375200acdd50e0e005480888391a72145c34d8e55050e1f9c3388d391072017c02e8653103a22ac441817b066e394200ac7e700291cce18185191655077610b806f03b91c1e6ea87e7128a1f4441c88371a7119ce15e8ca48b5f160c814459f89da31da2cdc4c707790f5e318845e8107020c0314341832e33e212ec25f04ba376a155c7451c9d08ee0d28d0a84331e3c3cc87190e0e1c541a041f9860201bc20a8fd080b71a5c10c400780b6203411986310b36034c33482bd053a001c22f804d00523f2c5d5400780b6001c25a84bf01a620343188625105618bc31582bd053a3c742cd866914a218e434384f109da11442a5817303f2006c11d80551d4a142c155821907ae1a5c220c441170e165c56244418b16160c55e43d78d2e2cbc1d2ce9b1a7a067473042ab88320ef404781ca83db0f5c69b88291d61016e40686251056016c3be8b6c80b7083c15e80d3053a3c7440686251056294416783d116d9015631786250c5618c42bb8ad5218d001e069829d000e034c334880d0c621174026845b09e20a74528823318f604a402a862510560af478e859b03da00a418a805b05561a7c20d83a50d3a2d3c4848a2502320a34700441b809a2eaa20cc5b5041e41c2155c04d0dea05ca02dc669046601343e7812902ae088c14e82ab00b50dbe04782ce855701340ab817305562b6c54988ed15d604642cb86f515ea) (q (ReplayFast.packedGroup 6 0x1f36327817b0b0621d47ac47c583123a9484747b3885610a447a425380ea0a7412947ab81921cf60b28667923a199a37cc3371539164e2c98ae48cbf3f34568422b8e3208aa2f1cabd07cd140e2dd85028a6b14d455c45a98b82157e18b8892859f326c3e285b482ab326c0aa8027059d141e28c855f196614f2167c53109e50a06167828085f718bc31889fb05f60d620aac3572002326c04781548a0719dc3e444f38b6e36ec2da43bb804a13b41dd85a889d73eb45ab439d86860e72272c88f069f1a5c1ea434d8d362dd2179cf0309c90b3e2818b5d09ee2d0a140c50316ed096659787cd1a1e13dc5a34075853a25d403a420d85e61232043c7c50f5501d615e829d010e18ac12a86790c3e18a403a810301de3cb205ccaad0069021e03a87e7010e2db42e08609041a021c14e82bd0502326c167825904aa07ac05c42cf85022db410f80870b8208347a28c9b069e0fa205cc0b907d10a065b6820d00ea0d4c40e420d810e2db42e0829d00ea0af440d8280810f01d43f3808716d907b6077848c810f01d43f38087053a01d415e8007041a07b41a682cf04b23e3476b42cf8206416c1978a7883db083415e829d000e01d4140850709e6258c19481ec85030a0412a86310c4a3e62140c0ef02061222106c81d010d02e627587ce810f0a7403a863b017221e404485b3045a03a4081808681730a7405c82bd05be083416740b9857a0b7c03a822f05923e34517810301de02e420786068173122482584110a0e22043be87b2810f1974140814501721be417980871dc908861108972869f0ba43e283570c022652197c32f069e0e1c1bd83811a5115ee52789e10051155e64d90010fdd0cbe1a7832f06fa0dd469b432f9a5a0e0c7544279804a0cba02fc27900bd10f622c86870aa10dfe51d869b144d0d3e1a7837f06ee0de469d437f9a6a0dfc75d4075800e01d21ebc5d914ce30aa1b2c5d90af50d6e4fd835b0fdd0a7e1eb8d04839b07340e8808f122108c679c8f2b05bd08161b2888882cf059c2ac855b1d15059e71f85571c9501d65eb8075046201d460b80c9019e08142db86f50de6377c29a88391f3901d603a8205053a19a414f8e87087a059a14fc075053d0f5e71f836d1c8501d61eb822f040a19dc15e863b053a3e3402480c901de040c29a904900ea05945e08919108a1fbc0e380910bc63c5432f82c704f50f5e14e8c0f098a081415e896d0092032403a83d702ca2f0442287ef041e072a03acc0f087a01d20f6c1ed14f10d3e7558ea7070a34aa14fc29f0ce218947d1423b847640ac67e81991c3908ee71b823b1c290a86025832e840b0af414e8205182a3064118c29d1f4608c415e8c17019e21e4476862f1f921894150862b0c6218ec0b3844100aa0d3c5aa8b5b133e1cf260ccc19182f0a7415e82550c4a0a8460b4c19853a305415e8c1905be08748834c19982a0a7402486f505ae30fc06d8ce892db3c744b64c179e3a13144b64c0b86f2390a55fc2d704f529b65368abe84c7345c6f38de304c6391a5ebc29d12eb0af4102496d9e42044a3d8cf3b1e7a0b7a110c69d0d2e25d2102c06517ad059e08183b31d3234ec0d48e3080eb13141d98d3b053a3a6403a81af1ce501d626283b31a760a7474c81eb00ea0884102819d1cbd01d61d984c51b2e34ec0ea816700ea0cbc19482e9078e1eac3d840758766365c6058eab0d6e1b0403a8eba83bf077c4b64c0b876613147558d3b20c63aea5ebc0ff04b1211642282eb02ca0cba560c1af035206747064ab78a121a643508ab6805700b4015800286cb396456041ed86ca07b2275c04b009a096217dc2fb09d51c0e3a5870306c21cea5ddcbd71816410c68e450997762aca26bc50909ad2b3e34c89f295832b045674c1596da303e570904896431a6448644d796722e0427e84d68a132c8428484d6981739f41b08d1897771a6c5674ae1853a0af4338862502060952565c30315c2226217dccbf05f522264448aca9723247443688609657332c4f1894c8ac706742b14ad5a076314406580d112392b162628e4494b31544316845c947f12d421788ee8ac314742e98560934b13b486548838d161a24836405f9f96017c1938882934728fc24f8a58917f026c03142c19346269424e89a884a705a416088bf04a60c3c18f88a088c342f4230908a957b3f641cc4aa38a3642aa41cc587102220e2549c4311dc6201a547c15d1eed276e2918cd09363174c2d242758a4609d23dfc2050f7d21ae32c8a928d6319e4358444190d61102198c097066125263218a8e927f0d7c49f48398b0e20e24a1c52d19d51c1e29787068b0f149c59541fb851e161a038c1fb00e124fe1c28cb690473d2482845fd8b7236a22b2c943127e208c2538948877f2b141df8bd315a90a4e2b282930bf9121e25884869347128c24c89b483bb19840ee8b6c926f12c463248bd863627622fbc8bd0bed23ee55e84a318150f5e16083d683bb1bd40ee40558c3a01523d9c18d0f651d566418aa28a07140c27c89da846718bc11882330ccf20dc81745899636128c5bb4085845e02120eec1dd0b11085651484a3140d07760ee8215177627f43fa831f061e0a740b28405857a23b20a0c4050281108e06788a0856712fc64e41dd9776085483489570fea27f417e831f02ae05bc0a2856504ce0774159828d0846) (ReplayFast.packedGroup 6 0x22c45cb4a838472414a3d3c1f3028e1e9a4c7c977173a24844ef853b151925be28582591d7925063c88af092230c0c449474386021d0c5c2453b82be14ea46bc235058e2bea458c5190ba1224e2508647066e13ec78348878a622502440c9cf110e26ba435c4ed10d50d361a68b9690df13c41f347af988200543d7486b88620bca3c5ca750552273a368c23b04561ac629b88790b66377a2ebc2d70c0916be074808b02fa06041e64365985627ec1b245958fda0fba2c4d0d1022515fe074834b0116300c21b8f8510d515766d38f2b0c09140e379877c884719e445843d78a560f5a1a7c4350e890c162dd850d1f0a42ea145c0271819021634b8893010908be6bd855d1b1102160ee80850457198410ac6f516d906de3cb84230cd1021633082150d2e0c1429b81b70b421a7c5b6860d170e259c43780851ef62b7c53b822b0f1d06de34b83050cc21a7c5f88b6d170e175c4b38b770b76056c28c8f5902f61b443c781b70f16085c6c88a58842b085458f9095170d08565648215045e0c1415f8502842b08bc34b8b1f1f16218c34b8305057e0d3c10a86610d3e20f41458adf0856175c2d78588842b235c10a860b140d0d3e35886190de61eba117c86315921a5c18285d712dd0216437822f010a1e5a182c537069e0c1434b8892860b19845b686f5060a1a5c003857e810b0af404245798bbe0d242bc457f860a0f5456d81e71e66438433087d7107a01bc14e8d7e860b0c141ea81fd0dea05c229dc2191ef10c1618283d50b2a05c2182c9110d2e18341ea8661163e2db40b881570d3e19845c38305044a42542d1857f17e222045bb43058cc22e1c41e8305131e14ea458c63908621f4c541453b9b5a3e0c29d43d587aa0a3c45848df81d219740a888de84cb08947c08bc304c90a2e330869f0fae20f4145860a94e72f94627839894c70a3c5314a6782be01bc6b94a63851a260a126c24d02e1219e33b88668f9b14643e64a598b062d2a1ddc431077529462768a9292db0a245474949804a2c1a242c463129110ce219848491bf10bc57a44198cee10620a8c15118e50936128824c878718e41e1414184020502399c52317e5163e2c78732915f08dc46f44a5894a182a444c6430cd50f56087888907aa165634b859487ab0f5434b88b11112043c457852d02ba19844b682271f762fc2457c10f0a5a198434f8b6d17e242544868a2887ab19845b6869714a222c444481c307aa168c4b6866102ba22bc34f860d02322b7a4b6c69f14ed0f561ea896d0cc2057442f8305107925b612088e314c605741829058921b0a5c16383d0916319845b68889163e2f641e986688b2b1bd42ca88b090e71df42e588729113296444482670d2e1a7c486808112d929664448879163d2946087852c94830a5c6b548b18b322e32444c889021e14b434b8f330d3e27445738a2911621c4433787f100de24324f0c5b7210a22024d1cf832069263e307875092eb0c142a1496f8cc21a7c5c3833316ee2cdc52849519b4642446b549398772013a48cc2b7103a0b2416f48898cc2222224cc9a30932290246ac6370cf210c464e87d315511f76075802e887b18dc21787dd096a03a418d88f30879219e0048aef10b51f6643387d88fbb12d43ee423d885e12d411e410f821e0b5c46a48f38c5a189c4c748c599523cfc479420b8d2e23ea087c661021e27f45b6410f8cc2043c14b8b6d0b7e3f247f288c5041523d614b820a901710bc18a880b10b70c9c18a8b90877f216c63d8c9d05d60efa3eec42f187a31cc0748eef04ea0c5421e46a78fba1a9a479cba904f513a632e842f0d66263c27448d5987e218a469c42f096a19740748f2c8f4f0b1c7a746cb8d961532322c29705bd128e34b849f8d3e29cc24f8b3c84770a3c58f41db851e0cca0c4c6f30c09043e0c4810f04a623d20ecc1d903b50626146810f821e128c0c48697140d062643186450946043c3d3886313fa3f940c4869701022b5c479895104762c6a3d3c253021e25bc251c863094619165ec8c4f13b1128e3d384a3094a124c48c810f0c8a077434b89f3127225b469847a79d0e2464322886313fa077430588d511a61474320866b0f821e9c4d888d68c1703043058ba70cd5246612990a30c8b191448c4973989e2f62322c64510c607744b9866b0f821c346d6860c92e7128c0ee89d9189e2f64306896d8d2e259c573806f02b235ca3a8c0c1169a36b211dc17b02b201bc6b4410f821e22f4431410f84a624443a885c710c62f64087849312d9043e3a8886317b21fb4801821f10d2043c11d496d989e0f4c52c47518ea20a3c129828d21451d4634f869712ce29cc34b869f15ce25b448c81dd10c61a5c34f8661170e056445887110df61d443eb89fd12e606e40bd8b7692e70df41c190c492db3cd443189fd03ba246434f896d0cd61f0438688b1170d25b63208645144124661298b1e92230a3447ac28f21450a2e4e8828b145118fe34f869d0c7e127c55948ed8cba18cc246826b0069094e12988790cc222243fc807491131a5c4448893851a2d8a444c8890d2e1a7c573869712861a7c334829d21221f5c4b3815b17f907660d181d891131e5c03a823316d91c8e09f8722910317646159003091e15e23a2c6770e8921d607f839e908b12d463248398192033c01447cf8626420217ac14b05e9))) (q (q (ReplayFast.packedGroup 6 0x1e943b281d908922dec30789b0817b406c0218b6f0b7e0a1c3fa89fd009a436c138402fa0362d4432e804316de242c4b289cf050e2a140ac814d161e036c0608f131ed22f52009c0092036085c5bf804316de0d7c4858965139e0a1c59d8179002605640178b0f076610a4060876b0892089c3b38a750de232a408a891a805f0d7c0bc8b750b162cec19b8b830c9200bc5bd85d30a3a229c40685a4805f16fc31b84ed1fbe421421889cf12ca05640bc890b06b600bc3a78ae500de0bcc6b68c130759004e004901b16762d4421682591706192448589cf12ca227c44d828716ea0cdc542815914ea089c08c84cd0ef61e04387876d0f3e1c845ea84730a3e148415480bd017e004c5ef4009a0360024199407f886e19742df86370cf213b41188fdf09d21acc17c88f300fe22aa0bcc65b0fea27f4588804d1a3d002644582830b7e002433c81af086e05e44fe90db135905e680d888b06be0a0c00481af02f20a1c21b865d0b7e18dc33c883314a6076632e8679086e03a4479883302aa106479f8c6d09aa20546b841af850618dc44580090cf20d7c0d7865b0fea148c4fe804d16223cc44a68181022d06be80d888b050606bc1af83b30b7e18dc0048f2f02b207642778fdf0d3624845a38b25175e2a320ecc35f0d362d1c57c8b97164a105417f858b0cbe0e220d7c88b20360a0c2df8637001213b47ef81af03f23cbc10c83bf09261a6c4908b4715f22e5c5ce864d066e1054037858b0a3a0764380873f0f26158c1c642198c6e13b47ef856b17a621aa0fcc65b03f227f20d7c283111600242df863709da3f7c8428287035e196c43583ad17c2304c36541798cf218e42768218829b10f425a85ac8013406c004833281b716fc24985ad01d227f413a89490aa22fac2c44009850e222c80d835f05062a14153838b01b605e429283a7058605347f2800920de13ca0bcc35f0d36272a0a6c5bf058605547f28fee81b70d7c80d888b05060a9c1c58287150a03a42df83bd060a053406d828701d218dc32e83bd11e616fc2a8816102f1053618280e9077a2a141da8557029a31b2182c3bd0b7e0c141898f3107623b5465783e8862703a431b865d11e616fc2a883250626253c7c285d6877b16fc3fa83b113f90c16292830481b73cc41d880db1afa35c41e6886d18da01141ab82d711650ec6192816104e309c40b7414d8c620f340a68f0c87170e2c80d850b098a0ecc1438a8504b20ec41de82c31c5d0e2e80d850b098a0ecc1438a8504b20e2c1dec287150a0ecc262850b04b20ec45698e2e876306ac4b7438b957a3a1c79f8ee91cba0ec40cb881d1ce10a9e46982871116406c1418a85054e0e2c3eb88c10d362fc44478b47151a089c3c4438b850e2a141c543a78cb61bda1c5c2831116406c12c850b054e0b0c34d897716ce2484546812702b22aca161cf311dd20ef40478ece854f16fc27883210ad63d141f74283a036010c4a142318cf2327446a880a842f406c10b41f9886207e210cc7d31a8d085e2f78b6c83f319e431c813512a906760ce838a83af2f2c623854a835f10c427685b90a4a2ae41dd807f10d9068e0d781a9034634520b9ca9315590586189832510d9036e0a2855c8087222c02180890b6621e41168537050e03240b086f513c605cc06d85e10e0e2a2478b41618086222c04482bd10f20a1c1188ab103ae0b1c0b0877d0de638820ebc6b1008506c603a85b30b5e1cba021d01b00860cca097c3a71c59010e80d8043025e24345b6412f80860a1c29b8171025e33cc1418194825f0a1c16382b720362db45aa85b70bb61802021c6d12036010c0d8812f0d36160c2cb8b750afe2ad2097c12f0b2e15fc56841b1a03608540fc86d12036010c0ae87d71e5e2fc410b8b8314ea06c411381d70dfa1c643cd82a70d222c5a10bcbf11e5e057434d8a8d168e165c0d8821903ae2b4442787010dfa0bf43878777116e02340608b67056620f20fcd01b00861b4410a8b6d0bfe04bc34d858316e904be2c18b968087406c199888b20361b441438043121a0f4416185030fae2fc428d81f90d3629d40ae85d11ef203043c78b0f0e32168c097878a83f3146c546815d0ba23de4060878f107a1c642d182a9025f046446040438a6e05c40fc8965121605740218ca9058e0adc08a88c505be085c0eb87010e0a1e343778e79025e246c17e80bb0b3e2c3a021c9651216057453a853b17e2010c41e80c10ba214643d7404392ca242c53a853b17e216dc21189651216010c53a47af8bfe2dd2021c6390a762fc40ae8ac9086213b4017888f0086299a0fcc15d0fae1a6c0fc8c3501821ebc4198ca9168e04544218cba8f5f263c2ff88b083f33cbc3eb853702e207e43d6888f0102299a0fcc69b1e5e057429b8171131e16dc0fc842398e617fc46f815483f31a6c0fc84bf0f5e108c63d80bb11611ebe34d8a8d0fae230412c850b0232049c6fc41f98d3618e43eb8ad1159210c401781f9111d00be33b83b70f5e394c615862f0c422f840174ac984b22b062858e32950b0b1c462c8c50cb62a12445d01b16d917fe32d85ff11152af632d83648a7f226429f87628fa710bc3e98a46916722cc1f44ab3823237e20d7ce1f035e33fa556cda1035e3382549c1a30352338a1a0ca9315820d0467b4a93834606440d48d02951f04644e148b1951a) (ReplayFast.packedGroup 6 0xdcc1c5846f1c8e142c6088e5308123d9c10285e51c95074e236838b06e21122055c0ab0062317462f81d2823f012c0188c5d18be1ef41548dfb05aa008c04f80ab014e374c08f81d38a46293c692865307662b1208fc13705d2326c1ac83571dde155c7208463011e391c34a84c90dba1b9c08f82a503a50b5603a90de855300c402587bd05d20cac2e280a9123a04b6054807517d500c605d84431c8600c472282d5066a38fc0778dd309d213ac682809b09aa0ba415480d3132e239422784a90ede1dcc36d86bb0d2a320483c88650259113e231846906aa103472342a9866a38fc26a82e908ae113c72184eb1a0a026c0188e4505aa03bc6e984e918ba317c2898e47081a3bbc1aa8ee108c613cc6fd86951dba1aec83c8e0f05522f8a279c04b015221545e944d589d6341472180311c8a0b5419a8e3f01de374c27484431c7a327483186b50db611fc240846309a911fe83186bd0eb61aec3b984a9054e118c23f44eb85aa00f2274c375070638f468284cd80963b2a19ac0ef099a10bc0188e451c860da419a82d5091a195453c44d58d2a06346fd44cd80623914721836905aa11ce239838a8903144c7948e4688e711b40778dd285c737ec07786951ba50b561af80311c8a390c22182d517720f4c6bb88750686291417187730d763204186c0ff1a090b8e2318c5d18be12a4255851307aa0aa472342d5806221d401882d501fe0e8216ace4906be00c47218317061a313c1c88d771a0a025c64086bd0eb60b8c7ec8d551c82392c1e582d485c70d7c6828c810d761dcc72284430692143c72385130cca12ba018c4bf00620f1c25a82e28063390c22a8e3d08e6110c25a81071a0a00c483186b70e52145c1838e3f05ca11fe4fd8e4088e70de40838d0485c7115471e8e4308860b8c71f810713f6341472083790062418c1e482e508e50b8e22a8e3d1c86110c1b082e3020e0f4c6828d770062418c1e78473a04a1ada22ec3d31aed11267658d0483ff0dc40ff8c80887b3bc46e94437812e3e94039443581f2374a1fcc3f907ee392c4738e46806f0f3c01b43c5831a131c26f882d1c810b561fc82d4849f00240428a6283ef1e9c16f41698ae615dc20787348173125c41a40618c4e1ba47a386790cee19ec2e38587211a2c042a5815702d20bf418c80b903d607dc3f68c3f0dc21d2c36485fb0a120dac1c0873b0f0e214c0308b0314d623fc12789c081733b2c33c86270c3e19dc36480b907463bac1e28a4d0e96102c1b586010ae208144fa442381120a4479f8ab0865f255c5fa4087810e0cba20cc35f00e91006147897c87730a2447c42ab89be2f3212ece7b04ba0aaa16ac5f10841071e263850a832f071c04882d5058e0ee40cb42d585aa30ac79f82c711ea0b542db81c70b6a176c04843bd852e19dc16a82b712c614941de81c70392070c16386a90de6246476d80df127223121dec1c9195201d404482910b66426405486668237057408d43b5823641f40ae892c85ab0e9c5b64213858e065e14b88c4823741f44b440278236006c76586790cee009401383b500363b2c08d86790cee0094013821300363b2c16a86e50dbe065c37042138426212216ac01b1d96046c16a86790cee006c012802704250ed671c803504273bac46187028237006c76580270236084a16ac2d50069084e28486270c3e19dc3648213181227d42b98e58842729ec0c286e1042617cc4fa411b804e046c7f943b18f9e043a1d6c075075a30bc28443ad8a120a240048ace874f195c14c88d71e350e36291865312b61fec047821306aa2c721c5caa70d362a821b6c36d00550d9e00483668713266c7c78a4886cf27c4144899886830d0461f435b82d6058c014402b8056018a1a0c8b50816207219ec34110d101561a280548627252c0ac89aa80ef2bcc03b427f84fe17dc5a04305a00218020e5c14703963b5c56985dd07fd0be62148caa85e7057c5de42c3885e23bc17e833d09e2411c5dc8b6f156a165c05d8bb3139e05742a187990e2a25b41258009144d0aa6240847f02950a9e1f983c90f750a0e36d86ab08de10046b7885684ff17dc2754279802e09e2138c1250c2908c621a845c8433014402b8d1a842f0d6474241f995aa043a0edd03b021d07662f2850b04b2173c74e4095a0ea0252004c21703b600240fc828302da1eac0ec8b6c842f01d400441f990f200220edc009050e08b462b41d9852a00220a6c31f061e053441b400980121bd444541af8cba21b43ee8028829b03ac05f8a3d030d04562e3852902c6154206dc62d03d210d205fc65d150502f613f863280ff304c48e40138b7e18dc5e786770cf21a9a004c013111601fc32e8009050e03a425c85ad050618dc05f88f31f9101fe445800920360a1c14185bf008602f405f807f161e2b944e7896512160204060806f0006232c4ec86cb01ca437a03fc04300fd02fe1b385230bc2024205ec63712ae0c643fc8913108218b4313862103d62e2c2a7407f86663cbc34d87d7107a05645a380c1092a32ec3b58767044e1bc454689251951010e2df906b0ace40dc34940098012010c34f828f132d010e004901b0a2900be147858c80130024009d01b03b5002680d804300122dbc31b821716fe16fc4b289cf06be0a1c5c1890b002602f45ba802f00fe056458780db106603045ea87110e26)) (q (ReplayFast.packedGroup 6 0x26600880a103dd01ce0208073006f34140008dab002202846e98e430f6a0e0c07c8e44802300046d580331c86003c06b8e45006e02ac0088d0519021adc36a80c304821ed40ea804100e601347de407383aa267419e4011801e43ec721800f01ae391401b80ab000236ac0198e3f00e60f1c00880c50da61b640a187750132391c23385130951026617580011b560aac8378a9b1bf6131c7fb8139013238ea008ce3f01ae3914008846d03dd0046721809701ae00dc00782eb1c7e0fd403981111c9204742f885fb1c96004471a411d9c8638fc1fa800f01ae391401b80ab012e10943ac87710cca12b2088c3c71c8a144c24a8e4701be0aac0fa8dfb01ea10f2039ce431c7e0fd400780d71c8a00dc0558097000236ac0198073086e1b0c3628f6b0dae1d6c062841f0a261254723833f01be39242fd8167041238d2055c369015638fa01bc0d71c8a003c7218097000236ac0198e41079601cc36186d7018a00dc682811106be4342088c00f000236ac0198e431c8a39041e580371a0a025c03986c50eb60fcc20f849517f243ec71f4037870600c2007ce431c7a20fc682800f06ea02b2007ce431c7a20fc68280011b5602b442c86c30dae025c22287cb001e00da020ce43012e00046d5803301ae39140208e3d06ea111442c80370d86003c134404181ae39142f78e43000236ac01980411c820f2c1f9843707023922020c11105d2035c72285ef1c8600046d5803301560474723851307ee10dc85a83c71a0a123c0208391150d047608880ab05d2047487d8d04823b00046d58033190200c41e3848f055607fa088c0d71c8a17bc7218097000236ac019806d1c7e0da41fa8437078e0f2c72082eb04060f64155811120de37ec22d84c7040a341408e836c840b0bac1a084028407390c71f83f51c8a0da42f78e470a2642d42128d050eae0a0c0f7c0f51ba5035e0868e43000236ac0198d05107e38f406b8c8100621ad41e383cb1c82002c0f58e3f03de391c071906f03ff37ec263811c83df0a0c21a41eb871e27ea06bce431a0a0e1472440a7800236ac231847d213e374a005c2eb08c6019c005835f071e0e5471f8d050432390c724809b19020fd405386b50eb21aac19d833f001e059c0f5840b1ba611e472381ef1fd5002e23180011b56002c055909308fa391c6e9813f1ede3b7435d8c810319002e72180d71a0a12d400540d788c60bac71f80d7012e00046d5803300c61af43ad83f50d6a1aac19d800f03d610d20f7c99f03ea080c71d41eb8e623b741fa80011b561a5485388571bf638ec72380df0556209410383c71c960ce471a400b991635dc04b80d71c7e0fd408680f508c638fc6e984890812037c0fa800b027a20ac71d40d79c7e0da414f80ad821a3912055c35f015a02ac06b40ad86be391c0f590d1015907ae1af82eb080e27ec0f5848f098e13647218463000236ac1fb81ef1ba61c8c20e813b03e3313c6bb41ef86be000423e803d18c2010419541eb86be27ec231840707ba390c6bb809707ee04ec6e990d1007904ee03380011b56028409f870903ea0242056cd0501560d7c4fd8463000236ac0168dfb02760f1c1ee8e43007a35dc04b8dd3025602b4039413b99360bac20389fb1dce14ac2478807115a0ca43438c8881570d7c84980ab1c8904760008dab0256028c35a8143023a04ec09c8e471c76102441541d3814211bc2828856838b01947e44005884a43fc2f88e35000a392a0c6c10d1a0904b663183d4823f418c7ea82a681bb39141b48e4281af434468240ab8706390a025cc5d18be07ba01ece431a0a0e0c14f847d1c8900c66408093178900761608880800302ac71e8e43007a03bc6e9800107ea38fc1c883f919d1000606b8e4702063914000846308da38fc206850e8003035c72380ab1c7a012c721803d06be00c462e8c5f01ba38fc000813d026e38ec6fd80a9031a2f4c00e82ad0922131c51788151c8207c43ef83cb1aed037606b8e47015638f40258e43007a0ba41c8840d1a0a026c04881f51de237ec0548bd3038a00a2000c1031c8a390c01e835f0002037435a80ff117e341206ec6ab0db60cec00780dc81af390c1fb81031c8a144c01e80ef1ba6047c186846906be035c724411f88d204fc36d8783165a14046fd84c70319035e04d83f70a261d5c3b784250b3212b2055ce430156391c1fb81031c8a144c0778dd308d2035c09f8dfb031a131c28080ff0f0a341435c906281af02ac72381031c8a390c0778dd3165a3b7435d9063061902ae07f80aa815b1afc34a40ab81de374c7218d0520c61ad436d8725078a37ec34a84630159029e68286b9190235dc67481eb032900f608180a71c7a391401e8d0506fa29e40538e3d01563d0c721803d015b142c2638d0520c61ad4392882d09363902055ce471e8639140538e3d01fe03bc6828dd306fa11a41c540a78206029c722811f1c7e390c1b48472814f040c23180a7023e38fc0188e45099a34141b880ab015a3b7472183f5025a3f0c35e8c811aee01d406b412d814e047c71f804b0062073c19d8e4105c20f6c46182a10a5204b417140ab823e38fc018905b05d639040ff845c814f047c71f80a70152374c6fd80ab08c61a5476e830d015b1cc472140ab806209e40558ef30b8a029c6e980a9015a047c71f804b03a639140838d051c92) (ReplayFast.packedGroup 6 0x2db2005c025004600fc37a8c13114220e43394005804a008c2024001806600e4682800506be00046d5802d1c86026c03186bd0eb6002c72083f31c9200ac722841f0842144c0088e46805700141af80391a0a00dc0058e41071e390c7248e3d0136418c1e482e506121af43ad85911b35001601c8d05000a38f4605803b1c8e00ac0028e3d0072341401b8031014e3b7435d803c8063001471e800b1c8200c40158001000a36ac71e8e45088a00e408980e70016390401d8e4707fa0b94682802d060e1c9c39283a90e9a131c0928dfa807700ac01c80370002120c23b81128057390c0058e41000a38f401c8d0506f2418c08f86b50d6e1c94015882d14ba391a002c0391a0a00dc174800508c60d5472183f1081a391c01d8e450706010201dc03705d20014231835512b2311c07c80391c8633a401b840d1c8e374c09f80391a0a026c72580510016390403580450d72442c01d4045806e10347238dd3027e00e4682809b0aaa00046d5802d00a2002c720806b1cd60b5c71d8201028217bc20b8995196207543678d768083144c025403b85ae38ea002ce431c9200046d580391a0a00b401b800b1c820fcc04d838500c60e2c35e875b0076374c363847d000a391c2898e44807700e46828e49070a00046d5802d0136018c35a86db006e03647b7813f1c8e214c0894039806e43ec0868e451c8600dc0058e41000236ac71e803905ca0dd41e48445060e1d2439684c70ee639240ee84af0956118c2404037806e00ec07a829e806f390c01d8041013600da020c00b1c82010471f81cf1f861af401d80011b5639ac01b40419c8638fc0208e45007603d46828371000236ac01684671c8e119423584630016390417383fb00ae01ac62f80450136012c71e8063093a125435a86b70d561b0436a903300e603b46608017013e37ec35180c7066214841148d770d5a1ee462783e300f61c2c38b87d104ca28148118ba280e738fc0208e45007603d46828371001639040008dab005a026c03186b50d5640cc2aa86b70d821c941fd804b093a119c7238463008a38f41738c5d18be039478d80731aee313c1f18047078e0f9403d8cc3075620541e884c70b420762039ce3f001639040008dab06620f2c6fd90551985012e0058e41000236ac016809b023e018c71e86bd0eb6107c1e383cb03e1010607c803b9c7e374c01d804108da02b2020c03b1ba6002c7208e3f0082073c08680dc808300046d587371dba42dc34a90a704b637ec60d8e3a8077374c71f800b1c8200046d58d05005a010414f803b039d010668280331ba638fc231846f1c8e0a7c0008dab005a002c7208e3f05ce0fec721809b00c61ad435e86ab0e4a1d6c8198cc3075601042104045801639041fd906301361ad435e8bef0e4a1d6c65e882d1b3601062e684c71586392a019c0331c8500ee39b8fc31dba1af40418f6e80670f1c0058e4107960f246bb8c4f1c7900c61e48e42805717b40e3882c802317ec2f88e3511ce392a005ce430062002c71f8407105e33a2005c011086a0fd4008802b0066002c71e80311a0a418c35a86db0d72026c02888571c8e038c06f8dfb03ea01a409b8f6c806700046d580a1086900c608680108057002c71e801100561ad4831818c8057118c0058e3d00221aac36d8cb51c7e11dc0538e46801f0d841fa885708de1b8c7e18bb6801700440008dab216635dc00581eb1c7e390c0078097025637ec0868d05053e00ac35a80f91ba60a0c0718e46802300c46bb8011007600cc7238e45000236ac03e83dd1c8638f41ba8513088a0104254846903dd01060008dab0ede1b6c40f81ee802300cc72383a30022390a019c041006235dc1ee83e1006600046d58e0f1c8a38f4222907f1c92154c33a853903ba2c52019c041006235dc01983df009500ce0008dab006235dc02083dd1c7a390c1e380331bf6028c03d80011b563914222803906ea00ec0228d051c1e418c35b87290daa0c2c0ae887c808300c46bb80810082006c54d81bd01bd0106018807d1aed00f68318e42806f03d46824033806235dc0198e4709be0ab40938017004a01ec0e185d4806700c46bb83a31c86004401d8e450a260fdc0008dab17ca0f1c1ee8e3d007211141ba8033083e1d647b58f550e561dc440b881f060e0c2c2578e3f1ba60b84042840717c20d7443682cc8067390c0188d77074600447b9809d03c238d2008cd0501360042018c0011b5600c46fd812b001d00c61d18033006233c472340338066101c72280011b56390c007812b1bf603d46e980371192391a01bc09707ee11a409d40339c8a38fc72183691c7e39140008dab1c86003c0958dfb01ea374c6788e470a2611b41fa813f0506074c3b78697095900c668280930023391472080011b5634140168e430706144c1fb8063216a1ad43558031002238f422288171c7e0e8423f40319c82102c2fa8e4a8023391472185131a0a0e0c1fb80011b5600b403186bd0eb6107c1e38ff9098e34147228e43070600046d5802d00c61ad435e875b0f06144c1fb90b5002238fc233869909fd00460028e48801f02646748099000236ac00880a11ba6003c020803703aa00c41af829f007a0ba44ca835480630264682800f00e601340008dab0022027c721803300620f2c72081471185026600080991b5501ce0008dab00e6)))) (q (q (q (ReplayFast.packedGroup 6 0x2a7c42240c9848600e2011c0c90cee218432e842f0c7203a442284b50272008c18e8744819319dc43085310a662912011c4b9004502fe2e08b6c804710ec0758f7d01920b2c0118187052e02fa064c239143d02be012802301922914083817d1de609e4057820102120582100c43b0472008c0048c4b035d02be00b8023015e0184609417d82fa040405f417d81d6008c00b817d04723c1450f4107852e041a0b0c025002e0bbc4a4410782ae041c0b041af812e3c320b0c23901d6009400b8023148a197443d8f0d06960bba083c2390046009421d8017001212e447481070c6e1b9404b81ae815f18dc0b08547015d07fe2938fe283ef0c7c187886d0c6e0d2c29181250af507d6026803f0731074610783ff03a105d66168485168d05160a2817483e305640ae895f12461fcc4a541ef93462bb20e3c15d038d07ae0bd8289000107862c78a0683b3125c6b341d396861a6c59a41cf84223bec16f41c38d3624220dec3030a7d04b634d80388187082c0618085025a14b2039c4f10ad60c842e280d100e504b66a2849d0d3a1a5c25180431701030e34b849f0d2e1a7434f84930186279c5c040c38cc22fc40df869f0072002406180bb07aa055c12587110f2a07747bc812d0d3e06fc01c8009018602ec1ea815704961c443ca81dd1ef21a7424983bf005606f402189031e022d220dec9091e022d3a096c213113a14b2061c493038606fc24981dd0d3e198c01c802b044e04b4139907f0ad62e8c3ec82fd018606f2096c69f005604b40e781bf0d2e0f5424f856702e1073e0df869f0072089c34e849318f6198431f8b3912122de45a78d4f0f1204c2096c69f0d2e1a745c082bf052e1a5c2e1821f03ee127c6a7812c838f05644a941c398f6084a0dfc007041506f60df8a6c831b3e4401541738d4228320a0c17b0281059e0268b5882ab00242008a0e829b1a6c01541438a3225b40ae85831f0d05063e28000827f3544087413b81a2032c1dd886d0a6904e62958886826f16043a1413183fa164a093c197120d001614e8004824b14bc540411f852e20ca08ec439041904460b6873c81af16dc0aa4045852e3a62013c6770cf2009c7fd403d8b7e00f43fa80d7062a0112072cd09144d037e252804a807330c44e686f5007100f64fe8587071900e64ee803902223a1c58f89cf21ae039480d85e71302272406f803c82232c7c4e7901b01ca27244c0817b007216dc4e384db02e2160c02b40e581ca2c7c72689ce81cb2c7c15189ce8073277401c80df801226041438b1f139e249c72689c90fce25144da8997066e1f344e385bf212e075c54e403981be272401c8b1f1652273a01cc0df13922c7c4e78a35007200ee260804a807300ec015857d1302333406f89c9163e273c07289b50852194401c89c70a361e7c38d82c513a100e632989fd0b7e00e479880d681cb037c4e48b1f1e1e273a01dc0df139203944e38b1f139e19ec01d40e5963e273c06f89c9146a249c0ad84c30fce13044cb89b50096038e2cb8aca81bf155458f89cf01be271c2df901b1302425c01ec17b0079037e58f89cf13a2037c80d898081bf333449385831eb232cc2b040dd861e3f5a06cc6a100571abc01588ea81af0e34826404182ba2502015c7e714ca13040258429098601d44c6849320362794015828901762fa2015c2a3008203642618075131a393453880d713ca0844144817b0055035e3f38a650082130c52182a30982012c03a898d1c9a29c419b800901ba32fc06b8db281bb29dc32b80090fce010426182a30982012c03a898d1c9a18d45328a4314e20cdc46e80c1180e36cc6db8c470dfe13f486c82fb14d103661518e4d203601042618075131a279414484c100961f9c1518a7102f600ac6eb818b14ee023c287813101af030446e40418fce0a8c78d8f09146a2794311862514e229dc62b817b131a0a240008dd71df6062c10886a9011e143c22d88dd0262030402040d5845e3662066c0cd01aa1cf445e40c798a2043a062c1970109030e2138aa2815b2964659901e81570bfc1c540a381461822053cf9b0a99028e03a901681430b74304409d9f6a3e5204cc16705a1025e31b87a88127051c3e140838bf225ac0ac89d4809f0ed47134015856e19e427785c1002a0edc027868d0c3a0ebc41582b4809f19e415784df0d1a18ec0274015802a13bc2e083ec802b1704041821f002a1812041c08309de19e415d85c10aea138a041c1c304ee013a008c00906fd002e0088165001620dc1ce881080fb1a8451c407b80120a1c53d8e3905bd01ce03d83ee80c718b42a3845e809720f480d8041907a28040208b09009626a414490030079015e84b8e188097303c41e40459fae41345c9804d16bd01067d0883c807b0a8c000403ba03616fc31b8653146a148c4fe803917263cc486d8475071900e678485bf13fa1fd4291831f071e15dc5c98545052a05ba01bc0e9006e002c55f8ce8806f18dc01b852300220514149800b00121b946b0834b106e0e6a01bc0111d4a05140a68f391e5600dc288854a806f00447528f390c5e3132008c01100163a1c4fe85bf1ece0d1c830403382e6368c6d781a519c900c64a68ff48017004400589d9072a3f241c880f52095002e00885bf001600fc48e902f07220e5440d80f5091100b64e78289144d002e0058011896e) (ReplayFast.packedGroup 6 0x284c4ff8a09122227b20a9c04100120a1c7268a170ce223c450986210caa25144ff902f141227b417e8892826f0a1c03283a480832a5c5b38041128a2aaa020c15300822d9c2ce81370ade1f043c8870d02aa2d5c20c89c502ba3e3c7bc8a6f018a2d820aac04116ce16740a981370ade1f04386815502fa055c20c8d75138905f60208b670b3a054c09b8253021e05f44e24155826e01045b3859d02a610644e28155021e05f6480860b15aa2c120aac419138a28740208b670b3a054c09b856f0f821c340ab8f8f14de0ef401d413780822d9c004828d143901067d0815306be2d740aa8b5700822874004829b16a63d045988137066e2b740b684c10866085a0b6c3370c9a054c0de8b04808305545ab8b5d08322714020879d17321f9c598415596ba0d7c0aa8b650b7e406c3f39097143a2cc40eb86f882ab1a845a9415382a62d9c2538b5282a7124c47540d991ee3012006d01b1c9a0afc06b81cf19d2035c06c86f50019036615f8e4d2036073c0ca40d7821a23aa010c0210495035600489eb0512264205cc3b902a9017e069831b00be05940b684bf0461017e441805e815716dc7ac834d0bb22e94302406b8b061bb2034c6770c3e189c3648c0903ba15cc2e789f480cf26bc67789c2807b094c0b2816d000a199a00fc01f0d2e007c34f88a280770b1c15b81df0c89007e01d803d02fa23ac570801f0d36223200fc8eb0982007c26182a30fce01a403380d50f021bc405c806b10ba30cc3f0406b91d6130405584f7085a1f9c47584c3098203543c086f10ef61db43b0849300d201ac0338a3318660bf406b88951e3e1a6c42340d79fae1f6c3ea87e4817303543bd876d10121ffc40284f70172393444a40d580d201ac60e8ec110b900f601d806900d6227c44287e710ee10b401e8c0f0072007c26889470f0200ac39084ce807b1f9c43b842d00d201ac60784d100721e0439084cf0056228c1d38821007a1f9c43b403d8c961a1c475849300d201ac21684fd09a61dec3b0876d09861304238883b00960cdc77b8899112a0bf47eb8890807701a4033817d11d600ec607803d00721f9c26184c110ee20ec025801f128e13bc3f1884d18663c4454c403d8076303c01e869b0fd500f615b801f128e4214277818d007a02ae34d8870807b23ac249806900ce030461986eb0ec2113465d84c30fce02ac425403b91d62b8401e80d9007a00ec06a818d007103560348067099e1c7c3778c330d321faa01dc8eb00761a8401ec03d10a223ac26186350dea406c869818702a63934040889501ae435c0c581af112a16dc034806701aa06fc6af83c10c01054e8698187203618d42db88eb0cf201a4033866d07ae425c44a80d7010206bc06a81bf1abe13840a940d5912a06bc03480671aca0f0406a41bf80ce15642ad85b11b1506be0358067172a35e20c3cf971881054e8388153043a074201ec8eb10a22b84034806b00ce061c01c88a30056225c3f184cf0e3a1c7c3d286ef0b56309461988951122012c52b8ae3203600f20c3c1870d3620c20c6c69b1031061e475806900ce1a6c40c87eb099e1c7c37784c1186621c20bec8b90d36227a0b0c2c70845054600480848277183409cc69f0d2e0214133800902722df47bd87950f8e054409d81bf11122cf20a8c69f0d2e0214133813916fa3dec3cc87150a3619845b6800903aa14dc01c81711c5207ec1ea802b01821eb441e413b852206c209cc69f0d2e056c042826700120314015813916ee19047ac87990f2a1c543e38f8f0cd600e414881b1000e23ea09cc661018a2db404281d50bfd0476042852c822b0b6c00040f783c22842079c18d007103ae0e08028815f0ba44544061951e2642011c69b13bd006e2588bb9085e2e3c00d8801126e0acc62d802300c202bc075823d022a1a1c07b82bf07a607ca075c687057e0d0c0ff828b14e607ca057c4b111d6087c5b64061891e2a941cc80f11f6d008e0e0801b047a006c2588343072d006e2588bb9003623ac4b98b6c80370c6c2178b8f000e03da00cc019006a008c15f8c73187a2bdc206801b00c23f0463983510cba10bc31c814b1d921ce411e4061987a31cc20686391a8e0d5c33f9008803730f4639840d01d2006401a802300361974217863901160d0c7e082f4803300d4452842f01d2018400c808b015e1bd42c240af80c2006414b815080c312d407480230cba10bc31c8c6508b219fc08e8153148900660308c3d18e6103425a803500460afc217801920420ba45238a4500523bbc34383c3008e209c41481f280c312d4074842f177228fc5d18323004619742178455091a370c174840d1dde3f042178639015e2caa01ac023006a218403080e9096a09d2030c061085e197463384b1134a03cc7964061804600d44308529085e06ba01ac4b50cfe432c31381e900c219e4011801b001210bc31c8459120a00d4075813911da09ac1a9850d1b8504e676586e481d719fc6a34023857e008c84288d2804708dc3438a468037008c11b823901d6006c01482f118e5006e01185bd0c5e16d400d82350cba30f409d8f8481d7034400dc5bd057e4214639802301d618bc21786810b7a123c00d831d059e30ac083cb9f16d9006e63985bd004618bc21780eb0d02123c2da840f00361974632893709660d5c37b8b6c81d7008c11b82390052)) (q (ReplayFast.packedGroup 6 0xf608f80c28063099c004866b0c7a0b1c0cb88130dea33ca00fc01f00e100be06c8c948047008c017818300620d2404840318a460162017c523004640bc5e0854b0cb640342b9834920ee17ac3df85108047196c3388031063e196c31b8523024a00240178aeb0dca15244dd8d2501fa196c0118267005e002457586e503ee00c46f88523061e0c7c43689ad0a9204944dd8637017a079401e80b7007e0aec6f58ac304b2399c0d98d20807f0c3c18f886d0cb618dc2918031024a00bc0048aeb0dca404c0c18549137602f45f6803d8a92297c41540318012196c0178aeb0dca0c3c18f886d135a148c31b8349071e00f441b80530e0e267c13e402f8a4618dc32d8fc9144641342f48e87061e19f44a6802f071e0e4401e8837030205a2017c5231d0e423467990128047148c01f9013004600bc8468cf2805f148c01f901305b6008c0048e89024a00c4017839a804700fc0118e86807f00c40048c990a4618dc32d83450ada2fec01f85b91d0e029c1ad88111f7900fe004895703763a3c74a835f0a6e00fc1c783931d02348c17283c901360c2201fc0090062326432d85230c6e15b45fd8915007e00241c88d23006215b400081931c4e0d2429180570bc230a202bcce90f7e17aa01fc0310ada0d141a485230cb6288c81783a1007e21b483b827c8063002464c85230cb615cc6f887070306015c1a285230ae6255c31b85b90fde029c0188117091d015e1a285230ae6019c1c7839100ad019e291900f19e5015e2918573193218dc1d0831f006220dc01ec0b3157500be0048549005e3a3c205832e805f0d7c2aa90330e6e3b744578009193226b441b800904b6027c05980b71bca29f470040238012148c80982db1a46060c0928c9906be18dc32d85b91782029c06e88af006220dc05b80bd1a4a38040f182551b7217f47df81d50836360a00bc87f04ad005638c8b9a802303046a48248801f003c5b68015181e2774007c02300ea251401182bd00120a1c00787c500f605fc047400f80220a3401182bd00ea0a1c02b8b550af20d3400b802300220a3402b828707a20af40178b5500ce05ec03e803d02ae001409185cb0822003a03ec02300220a1c334826101fe06a4683825f19d900f601e86870c01019e1438005057a01d400480ef01da03e43348bab068e07d202bc2d700ad003e327817b19d6160c05680671bfa376c7308e5b014a003a033c5830a0d00f600480230022019c10e808f057a18ec143803d0d1a18ac62b80ef01fe1a9201ec0090046019c10e808f043e005c03e8adb0079023e3fd8185029e1e5a03ec0670b820024017802300ea0044146881d000a005c09182d7000e0a1c01e90e100fa0d1c203840d01da139c12c826280fb0e6c086839680cf008c15e828705be015e004802f06de267c303402f802e008c37a8753019e0a1c6ef8a2e80470a1c0178e4d004500be0088015002e0a340048287005e3ecc4e9834d0dea160c0bd8171076a015c70c8689039d00be0048287005e08446eb818b1df6023c3018b54807b0a1c0ca818f00220b5c07a825d03560982017c011002a005c14682870dea05c40178367076a0d344eb8c3a805f1bd40b880d70329005e00b8075050e01e400b807500220a3400a89df002e01d400a812c802f00544a28333050e16fc15e8005022236f2008c017002200245c34017928a01d400b8015001225e411d8945131100561478014802f00240178661002a005c20c898a802f00bc3308015002e0d7c004828700ea23ac01c898709761304726897d12f601e44c28911130500be008835f00ea00f200bc35f002e01d4350802e802f198400a835f0d4201d401c401580ce2514144824100120a1c00a87e711e201e400b8a2d140e27cc508815d01c501e62df86710dea18847e480a71f79005600a8289001201f400bc69b002b090400a8945002d005614480090fce2514478804b145201e44988b6b02b20a2400489ef141623ac24982871c9a288457480b913ee0054689876b11a102e62c5864905fe2a6478387630d1e1d043d0819d082501e614480090d321bd4512406780120a2412080b8802f005c4758191002e23ac00480b9002e23ac01ec69f005d008e199828f01ed005e2498023049e00f437a807906ce04dc4e9892d0b2e005c25a89af0606308c5ff8066826f008c127807901ef002414480b9a15e00b200bc009049e00b437a83b502e2005c05c84f7158101e600b8009050e1f9c72690cf00f210fc144818c807b008c0048287075a00f43f384c11c9a433c03c827f087e135c14082890d3203da03cc009026e3a9477d810d034500f603c824f0021008e004803d097608ec0168023051200248574023807a12ec11d8009004500f611d819f007a00420cfc03d03230024144828d0047008c0164079851201e2017c009005e289a01ec01700120a1c72690cf007a04dc140843f03d6063646384f909fa282a09bc18d033e064409b8e32831b39840d581b51c2e0194686403d850e19c43108e4d00123a9467381ce802f00f414480170072061e34d804082fb1a844e04017807a0a340be4005802e00120bec075128a23020aac6310c4a07b20a9c699008100f601e800914321a84509403d8012054c50d828f010a25fc50a803d00e9054e0048153142a01041438e4d142e19c44788655128a) (ReplayFast.packedGroup 6 0x54401b8007010a099c01887c10f2202341ea81570a7a1844386807a806f021405980310f821e44133808d006e25d40ab83d4806f00dc04681fc81672bf401bc6f5006d0236431808d006e172410f8188811b218c04280310f8e00dc330887317e1020e4678993011a26e201bc697006e021401887c10e1a002429b813b12e2031449e80b301063e3c49740b38d62021201bc08500621f043c882670a6e3de40ab8879006d02c6271802e813f027c03540ad84b6003c0a0834c814f057c125401d803a059a052c01d104501ce00e8c0080e30074692406d803a0b62030c01d1fbd013600e814a808b011425e88ea808b02fc25f8045009a01cc0428942809b01346a780d3017635340178bb900e200e44668991136e018404687810de204cc03685a916d901c60528d4d062e353c038886f0746013406984f1097e116421380bb005e046c05384cb0ef61c3c12588b701a9029e6a68bb904b1029625f807280ef277c1138a8c80e30c5c27884bf08b218a415f87c8809b02fc00e877e808b007418b84f1097e353c065845901a2188c31880450b760d3c2af81c11e89011600e84bf062e029427884590c6218b431486231a9e0acc022804d030201dc7a28070809b10cc5224045814a029c25f8073009a00245dc8bdd0b0a0a5c02780c30089029e25f89e6814b12fc18b84f11a9e2ee42e480a501fe178a052c01d062e12fc15984f10b920c4422c86310c5a18a4311818100ee0f9a039c46100e500fe1908a3f00d63be44fd803e8123218c045c08b00ea01ac04881dd013f198434f833301be183204dc4ef005d024608e85bf0dea01d40fc85fd0125022e03a823a80a30c0c035402f80a200bc0458299128a23c43f3806b0122026c01c409191e22514035802f11d6124c1d3800902a6061c47e804b169e00ac02b82b1169100be01780911181026e4d9817d134e015c72689bd137e0c0c449816c8123061c47887e7128a01ac045803911fa284c0258b27044a03040ec87670e2a003c122408b80ea2514028c02f118101360698d4e808316fc3fc89130632161c2928caf0f6d00be34b8040803f017c03a401d803a042c00f401d801e007c045804d003a0e4c54a8c97011631d400f86370c32185c31a85850aee069c16d8c48803b325c0458c75003e3254017801d03360454624402f803e325c04586370c6a1a0c01786090b09013664b806b009a32441b58c92809b01ac0268c8f06ee324a026c01f0c6e18e4852401f803e022c54a401f803e024402881b300990246045801f18b2027c64340519762027c5e8404d833231ba00fcf3f014e029404886370c7615b45e88cc719aa014400781a5192e315449f804d028a3d4c04d8cad17ee329c00f8c26814f02440538bd0803f0f3c09e801e814f029404890b900d60e6c02681a518a90296048808b190d024604586850c6e1a0c31d80a518fe029c026814518f20fbc0488be6814f022c0528bb5035a3112026c04d21c502960d98bc90d0a18dc341863b034e2eb48718145009a0fbc5d08bbf0123400c1e782670121027e04581a103362ed204dc26d2005007631b86350c7218ec00e90ad02ba1d5459f40918c6e18d4058408b801e0242017c4630c36022c25c80fb01e200ba048d0a905ba18dc31d821f02e218d4624807d806e0ed2035ca791f4201f453c806b00ae2ada035c07500d604b44cd406b94da05745368a79001e01ac0a187990e2a3e3c04d869b012227ca04dca7900560e9c4f74091874e0e22047c555039e07aa03ecac70d362aba027c171009d01ee34f80c880f300e47c7802a80b302ec02c4071862e0fa2022c0090089019e7988c130246294202cc69f01e5015e4a28075054601e2013c6e505a6009a029cb8706fd010e2948fce807f0d8c0848bba806f1a5c0414023806e196c0118297024d00de011890d10c5008e0218023007e00c43e0875f0e1a099c0048037021e055c7c7849900a6090c3098d8d0c16111c17f88d880a7292c30588da806f010c01186610766198401b815713fa014c0218b0c80a71714291803702ae154419282fd076200fc01887c10ebe099c004860b0a4618dc22384270f6619e44a6403780ae014c0b18523006e010c011803f001200c43e0870d1f1e126412086370cb61d7c13386610486092c309822303ca1a7440187f511c6131428582fd1d7a111c52d4053808600fc00480310f821c347c7824113fa014a02bc043007e090400480310f821c347c7802302f2014e125869d1005010e011803f0482148c063804302f2015a021c03f001200c43e0870d0a46031c0ab86370cb6058c06d80430cfe258431940438a46031c0b185c702ae00fc01887c10e1a099c06d80430cee3d1c06180530fea40dc667845501c20d6a029c00900621f0438680528087148c31b865b00122aa4021863280af002401887c10e1a055c029cf8f0d3a2a2a021c6310446091c22f4023852e008a01fcb1f007b01d41488022806f05ac374810e806319845b6803d0d3e1a5c33086f512ce04ec4a1803109260a5c01f8037134100fe14b81b10b5a04fa018c6610d3e099c00486970dea259c09d8943006219ac3208b77039627f201ec69f04ce002434b8b3d0c8619ac47d849f008618345b881390dea259a018c69d04ce0024018803d0cd6047c646403d832e00f2018c1970062))) (q (q (ReplayFast.packedGroup 6 0x9603a86f5011216cc01287471bbd002e04880230159001603a80050972002c03a84b9005a19a43cb81b706860552016c6f500ea12e400282bd15b600b4318862b0c4a093403983a0805b1bd462b80cf1bbd008601087f302b20162013c00f1f1e00dc125401b81ba11c200cc0db001e2b62008c241002601044a1807d107a1f5c00c80bd0022023417e84931711005e112824105ee019c3fe804b005a192c2158f8115b21d440ac87110e161e5437d866f0d5a005c02089430156146c5f8401785fa01442b280db01c603cc4a1815901921fd40484013973e004c4a1801b01ca2e7c10a8013002e001c0b84017820e2e7c0038013128600fc5cf800700261bd401384b51286006c00b805b050e011c02684f10b82411c08286cd00da182202dc00f1c4d01365cf84e4808f02e457f80bf017200e40f782f6804f2e7c0098943004e13c45d984b5147e0ae417e80bb01160ccc5b6803f0d361704030854300ee31a2021c33300923eea01fc33316da057c014c6f51e6d009e009801b004e035425a82b91a963aec0578eb100d603fc69b4027973e139425a8ebb004e2e7c0098943003602fc75482e91d6201ac8688d36804f12d40138013003602d2013c01300362e7c4a180271d5202fc27240278026006c5cf845720420cb46e380471b2a1f5c09590551c11004e5cf8b6d0026211425a83270052196400d80130b7e40dc63080d5004e19fc217804d014500a60098c61003616fc81b832701aa009c2a381c50052028408940298036004c2df9037064e318406a9041004e039c01f859b1ece00a40758ee8807f16fc81b8327028e3b62013c5bf13fa3f2418285290e662f6c76c80d88027004c01f80cb1a960c541ad801b00260194009803f1a961524069842f173e006c176802702923ee40f384b500d2025c04680ed012a33746cb80e11b29009e61f8b9f00360bb401f8d4b00261524030800f0a8e071400b9003062a12d4013804300da023418280870131004e0838ad5007e034c00b810101fe27f42df8013212e0cf201fc0ef007d010e00b842f0cb2276c038804d04a208fa01fc01b08a609d422b86870a95007e0a6807a8037006c083801f00be319c83580431179007e08384b1003e121c01f8c610d0e035405b80d8807f007c21784b11efa03c451b401f800e2e7c0468017003b250c199801981f21a6c0a18afe802f30f4639840d002e352c06c80d4802f12d400b8c3d18e6103408f84dd052e03a4176831b064e0c542c480191536115c0624019802e007c32e8019085e19dc433804d02dd005e00e80d3002d0076452801902e200fc00e80d50cba10bc08f90dd01ae2f8424580a908a2211201fc01d09e2006401f8f252122211201fc7d700b6250c01f815f0665016e00c8f36807f0074278801901aa1a2c01f8ca30012016c520403f8012046414b8df6803b2f745b6803f023e0ae400c8d4b096a31cc17e80af01160ccc00e8f36807f250c15c80bb0032002440082fd14fe023419980a71e6d00764a1800902be1a6c03b807b10be2ccc01f8440802f197400c842f045a01d45e384b1126e19fc00e801681f70374783403f8bfe2fc201bc037018200fa07cc14300c502d62178a910fed00a60e48028812b0254110806f0261016e02c806f00b502c606a80b0816702cc05a40a7814e3e0c17940f781da039451540f58f46019c27b807880d70dc403540f386fa01aa076c58b00d503962cb806a81c70dec03540e1870601aa06fc38700d5037619b806a81b7128403540d9898e143206bc4c7025100be1db802e81ab13b401740d18cf200ba066c00f0ad100b6004802c8193003c0dc40c7801e2572062c50f1e9a1432061c07502f102fe180806a810f021c0354049844e089402440bd98a6112c2a087670c22358a05cc41500d502de2ef8600815b1a6c031408589ea27e40424023804602b203bc02300ed02ce0118d40809f008c02740ab804602aa04fc02302e9024601180e4805b008c016408d80460d32045c0230585021601182588107008c507407f8046281203dc023151901e60118b4680cf008c5c14063804628ea02dc02314a90166011893a8093008c4f5403f8046298201ec023126900de01188e0806b10c40174023845600dc01180350bf90096012811115b500d601b825300ea0014088886280630c4c06088ba8047077401b807b009200c42918023018e00d401e8c1310c61fd483481c50d92216a018c04900f600dc02d803102c232a409081f9026a051c7de80290b8e40da018c661042a018c03d805b009200c43e0870d006e003c01f805903b500fe03d8037007e019a02dc69700b6018c02480310f821c3401b800f00fe043c0ab807880ff00bc02480310f821de4386807b006e003c2b58ad505da02ec0ab80f30496020a02dc661042a016a031c00700f5016e024807b006e058411a82b719520b1c6798ba9050a18840638c13028e09c2024c661042a00dc03d8091008a043c18d8863205e0124031805b04dd012618d902f0092033403f407b8cc208543308b6d010a00dc2df807b0126043a042c66116da00dc37a808504a6059414881cc810b00dc37a81dd001e0214020809e810b00c43e0870d001e043c0ab803b00f31a7c03c403f808a10c463885c5064213b40078595007d00de3308037128501ee020808a806f) (ReplayFast.packedGroup 5 0x251400180e502ba004e0008005001a05c471340119c9a0002005c003000e2c8c060891e8013191c32481d28007000400180050016015c49440038002001401c800b0546393400880130dea0004028800911d6124c00280031dea1d8c3ca8017125e13ec00a401780a2039473c4015800223ac2498005125e24ac32480fa8027001401c8007000a203a008c9450001002e00289dc80131f9c000400791e20002002cc0f0001000e34d89b880032db400280030002004c37a8007168a01143d680090cb60d945f8894301ca0ccc066801e801300a40028001000e000c3d6800917e230ac1d1802f002a10b400883328013000437a8003000a001c5a2807d12861eb4022800f01ca010a003c0010dea00140018013002e006403e8171000e002c15b89e117e20214272801d004204bc00440218a1e33cc2bc401d893605da005c0070dea000c00b894300520ccc02480c70e2219bc00587f0800f000c00b86f502e201f4003401989ca005c4a180030dea039401480bf0666002c5854017800a16fc00086f513fa41a400980c307ae024a00ac001002602ca002c21500090046000801301ea132c3bd870f0092031a002c011000a2db42df8fc91d0e14a43e1401196da0014000800300220c9c7de40118b7e27645e08092801300d4058400596da0014001801d0119001600186f50012004414b80048023000c37a817100fa0004022800780121bd414b8081001635aa002c441009d000e0038001800a040400090e5000600545b680050b82004404d80d100da2102008cb6d00020ccc41e86f5000a0a1c0298225002e006434d87e9002201e200ac2970009000e5b686f5010200540058002802b0004872400b9e6e1f5c03784e4800b00045b686f5000a05c400a8b6d0dea00040028c130b7e002c15b8061004200ec029808f011a440c566860080430adc0cb8053011e023410d83d6802b00140008b6d0dea232c0058157004e1c2c79b883d08f61f5c5698ee9004200ac00a802f0e9e0fac272402196da000437a800b000a20f423d800f15a6027479f808d03d6008434d807900c61974074827b079a0292005c00106650016000833316da1bd400281591e6d00165b68005001e000441e847b1b46003c71385c1020603fc7128cfb032a06cc06f8e1b073e42847ed4005801e00045b686f51e6e20f427287d708f601bc4a8400196da0a7400080750dea21e47d182331286088c002809f001601540db400b857a0234011858300fe020c01e815b05f100065b6829d004a000402982bd004a1ec403a80230af22d52000c2bd004a1ec4007800100160af401287b100ea15e437a82c90395)) (q (ReplayFast.packedGroup 3 0x1402b800700121c4c3b28cbb0b4d0026000800d0016001402b800f0022005c15b81cf002600044a287e70022000c4758493197610a43ae8769002a28e4518800909f6006a00ac00f1b5a005200bc0031f223e044f4400da0360002005c00d000a002c5908005001a1a84005c00100ae002a00ac1eb122d0036000800500ae001c0068002802700440038b190006023c501400d8182169a005c1c300150016000800f128a1f9c0088003000e005480d800d000a004c07680f703a6243c589805d16d100160008003001e1f9c002800702b2136c0e38313002e1fa40f883a71265005e0018005000e00c200ac001001e) (ReplayFast.packedGroup 2 0x82a300021f9c002800d0006001c0098a0a800f0004001800d000a015c0048b728007000400a800b001e001c3f38011000623ac24981eb03a600240258cc51f010056000800d001600444758ea51df604340818032802700043f3805702e5002635080010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26655 : (runProg 6 (evenMask 217) (s26655,get4 s26655 0) p26655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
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
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h85 h96 h104 h116 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u79 := (R u96 (R u80 (R u76 Z790 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z796 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z801 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z803 76) 80) 96)
  have u21 := (R u85 Z1023 85)
  have u32 := (R u96 Z1606 96)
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
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s26655 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4271,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z1149 7),(R Z5466 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),Z6120,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7360 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z4614,(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨Z1391,(R Z5580 u127 127),Z1391,Z1391⟩,⟨Z2232,(R Z6516 u104 104),Z2232,Z2232⟩,⟨(R u126 Z3199 126),(R Z7746 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z5035 u78 78) u127 127),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1724,(R Z5760 u127 127),Z1724,Z1724⟩,⟨Z2423,(R Z6804 u116 116),Z2423,Z2423⟩,Z3530⟩,⟨⟨Z958,(R Z5320 u112 112),Z958,Z958⟩,⟨Z1835,(R (R Z5851 u112 112) u127 127),Z1835,Z1835⟩,⟨Z2669,(R Z6996 u104 104),Z2669,Z2669⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4343 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z5489 u112 112),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2053,(R Z6216 u104 104),Z2053,Z2053⟩,⟨(R u121 Z2955 121),(R Z7520 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4670 u112 112) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u76 Z1436 76),(R Z5673 u112 112),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2253,(R Z6584 u104 104),Z2253,Z2253⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7798 u104 104),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z644,(R (R Z5056 u78 78) u127 127),Z644,Z644⟩,⟨Z1755,Z5786,Z1755,Z1755⟩,⟨(R u57 Z2522 57),Z6845,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3596⟩,⟨⟨(R u20 Z980 20),Z5371,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5954,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2719,Z7084,Z2719,Z2719⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4503,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1288,Z5523,Z1288,Z1288⟩,⟨Z2131,Z6292,Z2131,Z2131⟩,⟨(R u57 Z3020 57),Z7591,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z459,(R Z4932 u78 78),Z459,Z459⟩,⟨(R u126 Z1544 126),Z5698,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u76 Z2284 76),(R Z6668 u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3373⟩,⟨⟨(R u7 Z725 7),(R Z5251 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,(R Z5806 u127 127),Z1791,Z1791⟩,⟨(R (R Z2585 u54 54) u58 58),Z6885,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3656⟩,⟨⟨(R u85 Z1056 85),Z5394,(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R Z1921 u69 69),Z6000,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u126 Z2812 126),(R Z7156 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3859⟩⟩,⟨⟨⟨Z141,(R Z4562 u112 112),Z141,Z141⟩,⟨Z1349,Z5549,Z1349,Z1349⟩,⟨Z2188,Z6416,Z2188,Z2188⟩,⟨Z3071,(R Z7630 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z518 u12 12),(R Z4977 u78 78),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1659,(R Z5733 u112 112),Z1659,Z1659⟩,⟨Z2339,Z6734,Z2339,Z2339⟩,Z3427⟩,⟨⟨Z895,(R Z5293 u112 112),Z895,Z895⟩,⟨Z1819,(R Z5834 u127 127),Z1819,Z1819⟩,⟨Z2635,Z6925,Z2635,Z2635⟩,Z3710⟩,⟨⟨(R u85 Z1105 85),Z5419,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1960,Z6048,Z1960,Z1960⟩,⟨Z2858,(R Z7252 u104 104),Z2858,Z2858⟩,(R Z4087 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4279,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1165 71),Z5473,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),Z6134,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z7390 u104 104) u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4639,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u20 Z1396 20),Z5584,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2237,(R Z6528 u116 116),Z2237,Z2237⟩,⟨(R u126 Z3208 126),(R Z7752 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5039 u78 78) u112 112),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1735,(R Z5769 u112 112),Z1735,Z1735⟩,⟨(R (R Z2449 u79 79) u112 112),Z6811,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3550⟩,⟨⟨(R Z967 u84 84),Z5325,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1839,(R Z5859 u127 127),Z1839,Z1839⟩,⟨(R u20 Z2675 20),(R Z7020 u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3756⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4386,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u57 Z1244 57),(R (R Z5493 u112 112) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2086 57),(R Z6228 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2959 121),Z7543,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4691 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5685,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2264 u12 12),(R Z6596 u116 116),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3321,(R (R Z7810 u104 104) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5202,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1759,Z5790,Z1759,Z1759⟩,⟨(R u121 Z2542 121),(R Z6858 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3633⟩,⟨⟨(R u20 Z984 20),(R Z5375 u112 112),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1893,Z5964,Z1893,Z1893⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),Z7092,(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4514,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5531 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6362,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),(R Z7595 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4946 u78 78),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u96 Z1581 96),Z5702,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2310,(R (R Z6684 u104 104) u116 116),Z2310,Z2310⟩,Z3384⟩,⟨⟨(R u65 Z845 65),(R Z5270 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,(R Z5817 u112 112),Z1797,Z1797⟩,⟨Z2605,Z6891,Z2605,Z2605⟩,Z3665⟩,⟨⟨(R u85 Z1067 85),(R Z5398 u112 112),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨Z1925,(R Z6010 u104 104),Z1925,Z1925⟩,⟨(R u126 Z2818 126),(R Z7168 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4575,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1372,(R Z5559 u112 112),Z1372,Z1372⟩,⟨Z2196,Z6434,Z2196,Z2196⟩,⟨Z3091,(R Z7695 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5001 u78 78) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u65 Z1689 65),Z5740,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2346,(R Z6743 u104 104),Z2346,Z2346⟩,Z3451⟩,⟨⟨Z908,Z5301,Z908,Z908⟩,⟨Z1823,(R Z5838 u112 112),Z1823,Z1823⟩,⟨Z2655,Z6946,Z2655,Z2655⟩,Z3716⟩,⟨⟨(R u85 Z1110 85),Z5428,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R Z1972 u104 104),Z6066,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2874,(R Z7263 u116 116),Z2874,Z2874⟩,(R (R Z4118 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4299,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1172 71),(R Z5480 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),Z6168,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),Z7492,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79),(R Z4651 u112 112),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79)⟩,⟨(R u96 Z1421 96),Z5657,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2241,Z6542,Z2241,Z2241⟩,⟨(R u64 Z3220 64),(R Z7759 u104 104),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u76 Z592 76),(R Z5045 u78 78),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1743,(R (R Z5773 u112 112) u127 127),Z1743,Z1743⟩,⟨(R (R Z2453 u79 79) u127 127),Z6829,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3568⟩,⟨⟨(R u20 Z972 20),Z5338,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1848,Z5864,Z1848,Z1848⟩,⟨(R u20 Z2679 20),Z7026,(R u20 Z2679 20),(R u20 Z2679 20)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4419 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1270 121),Z5500,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2115 121),Z6252,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2963 121),(R Z7562 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4715,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u85 Z1487 85),(R Z5689 u112 112),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2270,Z6632,Z2270,Z2270⟩,⟨Z3326,(R (R Z7825 u104 104) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5215 u112 112),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1763,(R Z5795 u127 127),Z1763,Z1763⟩,⟨(R u121 Z2550 121),Z6865,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3642⟩,⟨⟨(R u20 Z988 20),(R Z5381 u127 127),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1900,Z5978,Z1900,Z1900⟩,⟨(R u85 Z2761 85),Z7128,(R u85 Z2761 85),(R u85 Z2761 85)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4531,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1322,Z5538,Z1322,Z1322⟩,⟨Z2173,Z6380,Z2173,Z2173⟩,⟨(R u57 Z3034 57),(R Z7613 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4959 u78 78) u112 112),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u96 (R u80 Z1635 80) 96),(R Z5707 u127 127),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6704 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3390⟩,⟨⟨(R u65 Z853 65),(R Z5276 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1805,(R Z5821 u112 112),Z1805,Z1805⟩,⟨Z2611,Z6895,Z2611,Z2611⟩,Z3675⟩,⟨⟨(R u85 (R Z1074 u69 69) 85),(R (R Z5402 u112 112) u127 127),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6022 u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2830,Z7206,Z2830,Z2830⟩,Z3915⟩⟩,⟨⟨⟨Z268,(R Z4587 u127 127),Z268,Z268⟩,⟨Z1378,(R Z5567 u112 112),Z1378,Z1378⟩,⟨Z2210,(R Z6444 u116 116),Z2210,Z2210⟩,⟨(R (R Z3119 u116 116) u128 128),Z7727,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5014 u78 78) u112 112),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1698 65),Z5748,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2391 126),(R Z6759 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3458⟩,⟨⟨(R Z912 u84 84),(R Z5309 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1827,(R (R Z5842 u112 112) u127 127),Z1827,Z1827⟩,⟨(R Z2660 u116 116),Z6956,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3727⟩,⟨⟨Z1121,Z5452,Z1121,Z1121⟩,⟨Z1977,(R Z6082 u104 104),Z1977,Z1977⟩,⟨Z2884,(R Z7283 u104 104),Z2884,Z2884⟩,(R Z4227 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4311 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1195 20),Z5485,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2044,Z6192,Z2044,Z2044⟩,⟨(R u121 Z2951 121),(R Z7499 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4663 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1427 96),(R Z5665 u112 112),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2245,(R Z6564 u116 116),Z2245,Z2245⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7764 u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z609,(R (R Z5050 u78 78) u127 127),Z609,Z609⟩,⟨Z1750,Z5780,Z1750,Z1750⟩,⟨(R u57 Z2509 57),Z6840,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3589⟩,⟨⟨(R u20 Z976 20),Z5361,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1866 u104 104),Z5869,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u20 Z2684 20),(R Z7036 u116 116),(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4486 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1277 121),(R Z5507 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2123 121),Z6272,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7586 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z436,(R Z4731 u127 127),Z436,Z436⟩,⟨(R u126 Z1533 126),Z5693,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u76 Z2277 76),(R Z6648 u116 116),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3353,(R Z7838 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z719 7),Z5229,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1779,(R Z5799 u112 112),Z1779,Z1779⟩,⟨Z2576,Z6878,Z2576,Z2576⟩,Z3649⟩,⟨⟨(R u20 Z994 20),(R Z5389 u127 127),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1911,Z5992,Z1911,Z1911⟩,⟨(R u126 Z2803 126),(R Z7135 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4551 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1340,Z5542,Z1340,Z1340⟩,⟨Z2183,Z6406,Z2183,Z2183⟩,⟨(R u121 Z3058 121),(R Z7623 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z493,(R Z4967 u78 78),Z493,Z493⟩,⟨(R u96 Z1643 96),(R Z5724 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2330,Z6713,Z2330,Z2330⟩,Z3420⟩,⟨⟨(R u20 Z875 20),(R Z5285 u112 112),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1815,Z5828,Z1815,Z1815⟩,⟨Z2620,(R Z6899 u116 116),Z2620,Z2620⟩,Z3691⟩,⟨⟨(R (R (R Z1100 u21 21) u30 30) u54 54),(R Z5414 u127 127),(R (R (R Z1100 u21 21) u30 30) u54 54),(R (R (R Z1100 u21 21) u30 30) u54 54)⟩,⟨Z1955,Z6032,Z1955,Z1955⟩,⟨Z2852,Z7224,Z2852,Z2852⟩,(R Z4074 u78 78)⟩⟩,⟨⟨⟨Z292,Z4598,Z292,Z292⟩,⟨Z1387,Z5575,Z1387,Z1387⟩,⟨Z2222,Z6502,Z2222,Z2222⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7738,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5027 u78 78),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u65 Z1704 65),(R Z5752 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2404,Z6795,Z2404,Z2404⟩,Z3509⟩,⟨⟨(R Z916 u84 84),Z5315,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1831,(R Z5847 u112 112),Z1831,Z1831⟩,⟨(R Z2664 u116 116),Z6965,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3735⟩,⟨⟨(R u7 Z1137 7),Z5459,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),Z6100,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2888,Z7317,Z2888,Z2888⟩,Z4243⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4274,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 (R u71 Z1158 71) 85),Z5470,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u7 Z1996 7),Z6126,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7378 u104 104),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4618 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1392,Z5581,Z1392,Z1392⟩,⟨Z2233,Z6518,Z2233,Z2233⟩,⟨(R u126 Z3204 126),(R Z7749 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z5036 u78 78) u112 112),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1726,Z5765,Z1726,Z1726⟩,⟨Z2425,Z6807,Z2425,Z2425⟩,Z3531⟩,⟨⟨Z961,Z5321,Z961,Z961⟩,⟨Z1836,(R (R Z5852 u112 112) u127 127),Z1836,Z1836⟩,⟨(R u20 Z2670 20),(R Z6999 u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4366 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1235,(R Z5490 u112 112),Z1235,Z1235⟩,⟨Z2054,Z6218,Z2054,Z2054⟩,⟨(R u121 Z2956 121),Z7522,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4671 u112 112) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5676,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2254,Z6586,Z2254,Z2254⟩,⟨Z3317,Z7799,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),Z5194,(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨Z1756,(R Z5787 u127 127),Z1756,Z1756⟩,⟨(R u121 Z2535 121),(R Z6846 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3613⟩,⟨⟨(R u20 Z981 20),(R Z5372 u127 127),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1871,Z5956,Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),Z7085,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4506,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5525 u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2136,Z6352,Z2136,Z2136⟩,⟨(R u57 Z3021 57),(R Z7592 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4936 u78 78) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1553,Z5699,Z1553,Z1553⟩,⟨(R u76 Z2288 76),Z6672,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3375⟩,⟨⟨Z811,Z5256,Z811,Z811⟩,⟨Z1793,(R Z5810 u127 127),Z1793,Z1793⟩,⟨(R (R Z2586 u54 54) u58 58),Z6887,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3658⟩,⟨⟨(R u85 Z1058 85),Z5395,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R Z1922 u69 69),Z6002,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u126 Z2813 126),(R Z7158 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3860⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4563 u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1358,(R Z5550 u127 127),Z1358,Z1358⟩,⟨Z2189,Z6424,Z2189,Z2189⟩,⟨(R u64 Z3077 64),Z7690,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨Z519,(R (R Z4978 u78 78) u127 127),Z519,Z519⟩,⟨(R u1 Z1663 1),(R Z5734 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2342,Z6737,Z2342,Z2342⟩,Z3430⟩,⟨⟨Z897,(R Z5294 u112 112),Z897,Z897⟩,⟨Z1820,Z5835,Z1820,Z1820⟩,⟨Z2637,Z6926,Z2637,Z2637⟩,Z3712⟩,⟨⟨(R u85 Z1107 85),Z5420,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1968,Z6050,Z1968,Z1968⟩,⟨Z2863,Z7254,Z2863,Z2863⟩,(R (R Z4095 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4290,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z5474 u112 112),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u71 Z2019 71),(R Z6150 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),(R Z7393 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4646 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1398,(R Z5585 u127 127),Z1398,Z1398⟩,⟨Z2238,Z6532,Z2238,Z2238⟩,⟨(R u126 Z3209 126),Z7753,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R Z5040 u78 78) u112 112),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1738,(R Z5770 u112 112),Z1738,Z1738⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z6814,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,Z3563⟩,⟨⟨(R Z968 u84 84),(R Z5326 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1842,Z5860,Z1842,Z1842⟩,⟨(R u20 Z2676 20),Z7021,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4395 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1248 57),Z5494,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),Z6232,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2960 121),Z7545,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4706 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),(R Z5686 u127 127),(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨(R Z2266 u12 12),Z6600,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3322,(R Z7813 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z657,Z5203,Z657,Z657⟩,⟨Z1760,Z5791,Z1760,Z1760⟩,⟨(R u121 Z2544 121),Z6859,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3635⟩,⟨⟨(R u20 Z985 20),Z5376,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1894,Z5968,Z1894,Z1894⟩,⟨(R (R Z2745 u21 21) u61 61),Z7097,(R (R Z2745 u21 21) u61 61),(R (R Z2745 u21 21) u61 61)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4519,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5532,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6364,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),Z7596,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4947 u78 78),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u96 Z1584 96),(R Z5704 u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6688 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3385⟩,⟨⟨(R u65 Z847 65),Z5271,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1799,(R Z5818 u112 112),Z1799,Z1799⟩,⟨(R Z2607 u116 116),Z6892,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3670⟩,⟨⟨(R u85 (R Z1070 u69 69) 85),(R Z5399 u112 112),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z1928,(R Z6012 u104 104),Z1928,Z1928⟩,⟨Z2825,(R Z7186 u116 116),Z2825,Z2825⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4579,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1373,Z5563,Z1373,Z1373⟩,⟨Z2197,Z6436,Z2197,Z2197⟩,⟨(R Z3095 u58 58),(R Z7713 u104 104),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z535,(R (R Z5005 u78 78) u112 112),Z535,Z535⟩,⟨(R u65 Z1692 65),Z5741,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2347,Z6744,Z2347,Z2347⟩,Z3454⟩,⟨⟨Z909,(R Z5302 u127 127),Z909,Z909⟩,⟨Z1824,(R Z5839 u112 112),Z1824,Z1824⟩,⟨Z2657,Z6949,Z2657,Z2657⟩,Z3718⟩,⟨⟨Z1114,Z5429,Z1114,Z1114⟩,⟨(R Z1973 u104 104),Z6068,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2875 u127 127),Z7275,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R (R Z4119 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4303,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1174 71),(R Z5481 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2024 u104 104),Z6172,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2947 57),Z7493,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4654 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u76 Z1423 76),Z5661,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2242,(R Z6550 u104 104),Z2242,Z2242⟩,⟨(R u64 Z3221 64),(R Z7760 u104 104),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5046 u78 78) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1744,Z5774,Z1744,Z1744⟩,⟨Z2459,Z6835,Z2459,Z2459⟩,Z3569⟩,⟨⟨(R u20 Z973 20),(R Z5339 u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1853,Z5866,Z1853,Z1853⟩,⟨Z2680,(R Z7028 u104 104),Z2680,Z2680⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4470,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1271 121),(R Z5502 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),Z6256,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2964 121),(R Z7564 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4723,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u85 Z1490 85),(R Z5690 u112 112),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2271,(R Z6636 u104 104),Z2271,Z2271⟩,⟨Z3333,(R Z7828 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5216,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1764,(R Z5796 u112 112),Z1764,Z1764⟩,⟨(R u121 Z2551 121),(R Z6867 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3644⟩,⟨⟨(R u20 Z989 20),Z5382,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1902,Z5980,Z1902,Z1902⟩,⟨(R u85 Z2764 85),Z7130,(R u85 Z2764 85),(R u85 Z2764 85)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4539,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1336,Z5539,Z1336,Z1336⟩,⟨Z2175,Z6392,Z2175,Z2175⟩,⟨(R u121 Z3046 121),Z7614,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4961 u78 78),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u96 Z1637 96),(R Z5710 u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2321 u61 61),Z6708,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3412⟩,⟨⟨(R u85 (R u65 Z854 65) 85),Z5279,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1808,(R (R Z5822 u112 112) u127 127),Z1808,Z1808⟩,⟨(R Z2612 u116 116),(R Z6896 u104 104),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3677⟩,⟨⟨(R u85 (R Z1075 u69 69) 85),Z5406,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6024 u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2836,Z7217,Z2836,Z2836⟩,(R Z3947 u112 112)⟩⟩,⟨⟨⟨Z269,Z4590,Z269,Z269⟩,⟨Z1381,(R Z5569 u112 112),Z1381,Z1381⟩,⟨Z2215,Z6448,Z2215,Z2215⟩,⟨(R Z3120 u128 128),(R Z7728 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5020 u78 78) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1700 65),(R Z5749 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2396 u78 78) u112 112),Z6760,(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,Z3501⟩,⟨⟨(R Z913 u84 84),Z5310,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1828,(R Z5843 u112 112),Z1828,Z1828⟩,⟨(R Z2661 u116 116),(R Z6957 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3729⟩,⟨⟨Z1128,(R Z5453 u127 127),Z1128,Z1128⟩,⟨(R u7 Z1981 7),(R Z6084 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2885,(R (R Z7285 u104 104) u116 116),Z2885,Z2885⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4314,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1206 u32 32),Z5486,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2047,Z6200,Z2047,Z2047⟩,⟨(R u121 Z2952 121),Z7512,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4665 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u76 Z1430 76),Z5667,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2247,Z6568,Z2247,Z2247⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7766 u116 116),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z615,(R (R Z5053 u78 78) u127 127),Z615,Z615⟩,⟨Z1752,(R Z5782 u127 127),Z1752,Z1752⟩,⟨(R u57 Z2512 57),Z6841,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3593⟩,⟨⟨(R u20 Z977 20),(R Z5362 u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5870 u127 127),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u20 Z2685 20),Z7040,(R u20 Z2685 20),(R u20 Z2685 20)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4487 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1279 121),(R Z5508 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),(R Z6276 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7588,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z440,(R Z4921 u78 78),Z440,Z440⟩,⟨(R u126 Z1535 126),Z5695,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u76 Z2278 76),Z6652,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3355,(R (R Z7844 u104 104) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z720 7),Z5233,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1787,(R Z5800 u112 112),Z1787,Z1787⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6879 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3651⟩,⟨⟨(R u85 Z1051 85),(R Z5390 u112 112),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1914,Z5994,Z1914,Z1914⟩,⟨(R u126 Z2806 126),Z7136,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4554,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1341,Z5543,Z1341,Z1341⟩,⟨Z2185,Z6408,Z2185,Z2185⟩,⟨(R u121 Z3059 121),(R (R Z7625 u104 104) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4968 u78 78),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z5730,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨Z2332,Z6724,Z2332,Z2332⟩,Z3422⟩,⟨⟨(R u20 Z877 20),Z5288,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1816,Z5829,Z1816,Z1816⟩,⟨Z2623,Z6900,Z2623,Z2623⟩,Z3696⟩,⟨⟨(R (R (R Z1101 u21 21) u30 30) u54 54),Z5415,(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R (R Z1101 u21 21) u30 30) u54 54)⟩,⟨Z1956,Z6034,Z1956,Z1956⟩,⟨Z2854,(R Z7225 u116 116),Z2854,Z2854⟩,(R Z4075 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),Z4602,(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨Z1388,Z5577,Z1388,Z1388⟩,⟨Z2223,Z6508,Z2223,Z2223⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7739 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5028 u78 78) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1706,(R Z5754 u112 112),Z1706,Z1706⟩,⟨Z2407,Z6796,Z2407,Z2407⟩,Z3512⟩,⟨⟨(R u20 Z926 20),Z5317,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1832,(R Z5848 u112 112),Z1832,Z1832⟩,⟨Z2665,(R Z6969 u116 116),Z2665,Z2665⟩,Z3737⟩,⟨⟨(R u7 Z1139 7),Z5460,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),Z6102,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2897,Z7322,Z2897,Z2897⟩,(R Z4251 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4275,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1161 71),Z5471,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),Z6130,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7381 u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4623 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1393,Z5582,Z1393,Z1393⟩,⟨Z2235,Z6524,Z2235,Z2235⟩,⟨(R u126 Z3205 126),Z7750,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5037 u78 78) u112 112),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1729,(R Z5767 u127 127),Z1729,Z1729⟩,⟨Z2426,Z6808,Z2426,Z2426⟩,Z3533⟩,⟨⟨(R Z964 u84 84),Z5322,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1837,Z5854,Z1837,Z1837⟩,⟨(R u20 Z2673 20),Z7003,(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4374,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1239 57),(R Z5491 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2055,Z6224,Z2055,Z2055⟩,⟨(R u121 Z2957 121),Z7527,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4679,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,Z5678,Z1447,Z1447⟩,⟨Z2256,Z6592,Z2256,Z2256⟩,⟨Z3318,(R Z7801 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),Z5197,(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨Z1757,(R Z5788 u127 127),Z1757,Z1757⟩,⟨(R u121 Z2538 121),Z6852,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3620⟩,⟨⟨(R u20 Z982 20),Z5373,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1876,Z5958,Z1876,Z1876⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),Z7088,(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4510 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5529,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2151,Z6358,Z2151,Z2151⟩,⟨(R u57 Z3022 57),Z7593,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4944 u78 78),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1566,Z5700,Z1566,Z1566⟩,⟨(R Z2289 u112 112),(R Z6674 u104 104),(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3380⟩,⟨⟨(R u65 Z840 65),(R Z5261 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,(R Z5815 u127 127),Z1794,Z1794⟩,⟨Z2593,Z6888,Z2593,Z2593⟩,Z3661⟩,⟨⟨(R u85 Z1060 85),(R Z5396 u127 127),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R Z1923 u69 69),Z6004,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u126 Z2815 126),(R Z7163 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4566,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1365,(R Z5552 u112 112),Z1365,Z1365⟩,⟨Z2191,Z6428,Z2191,Z2191⟩,⟨(R u64 Z3088 64),(R Z7692 u104 104),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4995 u78 78) u112 112),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u1 Z1666 1),(R Z5736 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2344,Z6738,Z2344,Z2344⟩,Z3441⟩,⟨⟨Z899,(R Z5296 u112 112),Z899,Z899⟩,⟨Z1821,(R Z5836 u127 127),Z1821,Z1821⟩,⟨Z2638,(R Z6930 u116 116),Z2638,Z2638⟩,Z3713⟩,⟨⟨(R u85 Z1108 85),(R Z5424 u112 112),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1969,Z6052,Z1969,Z1969⟩,⟨(R Z2872 u127 127),(R Z7255 u116 116),(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R Z4099 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4291,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 (R u71 Z1169 71) 85),Z5478,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u71 Z2021 71),Z6158,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2941 57),Z7490,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4647 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u20 Z1403 20),(R Z5586 u127 127),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2239,Z6536,Z2239,Z2239⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7754 u104 104),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R (R Z5041 u78 78) u112 112) u127 127),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1740,(R Z5771 u112 112),Z1740,Z1740⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),Z6815,(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,Z3564⟩,⟨⟨Z969,(R Z5333 u112 112),Z969,Z969⟩,⟨Z1843,(R Z5861 u127 127),Z1843,Z1843⟩,⟨Z2677,Z7024,Z2677,Z2677⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4411,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1265 121),(R Z5498 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2095 57),Z6240,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),Z7554,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4707 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u85 Z1475 85),(R Z5687 u112 112),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2267 u12 12),(R Z6622 u116 116),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3323,(R Z7821 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z5206,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1761,Z5793,Z1761,Z1761⟩,⟨(R u121 Z2547 121),(R Z6861 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3637⟩,⟨⟨(R u20 Z986 20),Z5377,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1897,Z5974,Z1897,Z1897⟩,⟨Z2757,Z7100,Z2757,Z2757⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4527 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1316,Z5534,Z1316,Z1316⟩,⟨(R (R Z2162 u46 46) u58 58),Z6368,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),Z7602,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z476,(R Z4950 u78 78),Z476,Z476⟩,⟨Z1590,Z5705,Z1590,Z1590⟩,⟨(R (R Z2318 u46 46) u61 61),Z6690,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3386⟩,⟨⟨(R u85 (R u65 Z849 65) 85),Z5272,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1802,(R Z5819 u112 112),Z1802,Z1802⟩,⟨(R Z2608 u116 116),Z6893,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3671⟩,⟨⟨(R u85 (R Z1072 u69 69) 85),(R Z5400 u112 112),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨Z1931,Z6016,Z1931,Z1931⟩,⟨Z2826,Z7202,Z2826,Z2826⟩,Z3875⟩⟩,⟨⟨⟨Z247,Z4582,Z247,Z247⟩,⟨Z1375,Z5564,Z1375,Z1375⟩,⟨Z2198,Z6440,Z2198,Z2198⟩,⟨Z3107,Z7714,Z3107,Z3107⟩⟩,⟨⟨(R Z545 u79 79),(R Z5010 u78 78),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u65 Z1694 65),(R Z5742 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2380 126),Z6751,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3455⟩,⟨⟨Z910,(R Z5306 u127 127),Z910,Z910⟩,⟨Z1825,(R Z5840 u112 112),Z1825,Z1825⟩,⟨Z2658,Z6952,Z2658,Z2658⟩,Z3719⟩,⟨⟨Z1115,Z5446,Z1115,Z1115⟩,⟨(R Z1974 u104 104),Z6074,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2877 u127 127),(R Z7276 u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4306,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1175 71),Z5482,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2041,Z6180,Z2041,Z2041⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7497,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4655 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1424,(R Z5662 u127 127),Z1424,Z1424⟩,⟨Z2243,Z6554,Z2243,Z2243⟩,⟨Z3231,(R (R Z7761 u104 104) u116 116),Z3231,Z3231⟩⟩,⟨⟨Z599,(R Z5047 u78 78),Z599,Z599⟩,⟨Z1746,Z5777,Z1746,Z1746⟩,⟨(R u64 Z2460 64),Z6836,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3570⟩,⟨⟨(R u20 Z974 20),Z5353,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1859,(R Z5867 u127 127),Z1859,Z1859⟩,⟨(R u20 Z2681 20),(R (R Z7029 u104 104) u116 116),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4474,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1274 121),Z5503,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2119 121),Z6260,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7578,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4727 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1496,(R Z5691 u112 112),Z1496,Z1496⟩,⟨(R u76 Z2272 76),Z6644,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3351,(R Z7830 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5220,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1765,(R Z5797 u112 112),Z1765,Z1765⟩,⟨Z2556,(R Z6874 u104 104),Z2556,Z2556⟩,Z3645⟩,⟨⟨(R u20 Z990 20),(R Z5383 u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1903,Z5986,Z1903,Z1903⟩,⟨Z2766,(R Z7132 u104 104),Z2766,Z2766⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4543,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1337,Z5540,Z1337,Z1337⟩,⟨Z2177,(R Z6394 u116 116),Z2177,Z2177⟩,⟨(R u121 Z3047 121),Z7615,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z486,(R Z4962 u78 78),Z486,Z486⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5712,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2323,(R Z6710 u116 116),Z2323,Z2323⟩,Z3413⟩,⟨⟨(R u85 (R u65 Z856 65) 85),Z5281,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1813,Z5826,Z1813,Z1813⟩,⟨Z2613,Z6897,Z2613,Z2613⟩,Z3679⟩,⟨⟨Z1076,(R Z5407 u127 127),Z1076,Z1076⟩,⟨(R (R Z1949 u46 46) u54 54),Z6028,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2850,Z7220,Z2850,Z2850⟩,(R Z3971 u127 127)⟩⟩,⟨⟨⟨Z270,(R Z4594 u112 112),Z270,Z270⟩,⟨Z1384,(R Z5570 u112 112),Z1384,Z1384⟩,⟨Z2217,Z6494,Z2217,Z2217⟩,⟨(R (R Z3123 u116 116) u128 128),Z7734,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5021 u78 78),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u65 Z1701 65),Z5750,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2401,Z6772,Z2401,Z2401⟩,Z3503⟩,⟨⟨(R Z914 u84 84),(R Z5311 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1829,(R Z5845 u112 112),Z1829,Z1829⟩,⟨(R Z2662 u116 116),Z6958,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3732⟩,⟨⟨Z1129,Z5456,Z1129,Z1129⟩,⟨(R u7 Z1984 7),Z6090,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u64 Z2886 64),(R Z7290 u116 116),(R u64 Z2886 64),(R u64 Z2886 64)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4334,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z1217 96),(R Z5487 u127 127),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2048,Z6208,Z2048,Z2048⟩,⟨(R u121 Z2953 121),Z7518,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4666 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 (R u76 Z1432 76) 96),Z5670,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2248,Z6576,Z2248,Z2248⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7767,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z621,(R Z5054 u78 78),Z621,Z621⟩,⟨Z1753,Z5783,Z1753,Z1753⟩,⟨(R u57 Z2518 57),(R Z6843 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3594⟩,⟨⟨(R u20 Z978 20),Z5363,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1868 u116 116),(R Z5871 u127 127),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u20 Z2686 20),(R Z7051 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4490,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1280 121),Z5521,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),Z6284,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3018,Z7589,Z3018,Z3018⟩⟩,⟨⟨Z446,(R (R Z4930 u78 78) u112 112),Z446,Z446⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5696,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2282,(R Z6656 u104 104),Z2282,Z2282⟩,⟨Z3359,(R Z7849 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z722 7),(R Z5234 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,(R (R Z5801 u112 112) u127 127),Z1788,Z1788⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6881 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3653⟩,⟨⟨(R u85 Z1053 85),Z5391,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R Z1919 u69 69),Z5996,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 Z2807 126),(R Z7153 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4555,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1346,Z5545,Z1346,Z1346⟩,⟨Z2186,Z6410,Z2186,Z2186⟩,⟨(R u121 Z3060 121),Z7627,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4972 u78 78) u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z5731 u127 127),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2334,(R Z6729 u116 116),Z2334,Z2334⟩,Z3424⟩,⟨⟨(R u20 Z879 20),(R Z5291 u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1817,(R Z5831 u127 127),Z1817,Z1817⟩,⟨Z2632,(R Z6915 u116 116),Z2632,Z2632⟩,Z3707⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5416 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1957,Z6036,Z1957,Z1957⟩,⟨Z2855,(R Z7246 u116 116),Z2855,Z2855⟩,(R Z4082 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z4607,(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨Z1389,Z5578,Z1389,Z1389⟩,⟨Z2224,Z6512,Z2224,Z2224⟩,⟨(R u126 Z3197 126),Z7741,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5029 u78 78) u112 112),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1712,Z5755,Z1712,Z1712⟩,⟨Z2413,Z6802,Z2413,Z2413⟩,Z3527⟩,⟨⟨Z943,Z5318,Z943,Z943⟩,⟨Z1833,(R (R Z5849 u112 112) u127 127),Z1833,Z1833⟩,⟨Z2667,Z6986,Z2667,Z2667⟩,Z3738⟩,⟨⟨(R u7 Z1146 7),(R Z5463 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),Z6114,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 Z2898 64),(R Z7330 u116 116),(R u64 Z2898 64),(R u64 Z2898 64)⟩,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4278,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1163 71),(R Z5472 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),Z6132,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7388 u104 104),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z4635,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1394,(R Z5583 u127 127),Z1394,Z1394⟩,⟨Z2236,(R Z6526 u116 116),Z2236,Z2236⟩,⟨(R u126 Z3207 126),Z7751,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5038 u78 78) u112 112),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1734,(R Z5768 u112 112),Z1734,Z1734⟩,⟨Z2438,Z6809,Z2438,Z2438⟩,Z3534⟩,⟨⟨(R Z966 u84 84),Z5324,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1838,Z5855,Z1838,Z1838⟩,⟨Z2674,Z7016,Z2674,Z2674⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4382,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1242 57),(R Z5492 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,(R Z6226 u116 116),Z2083,Z2083⟩,⟨(R u121 Z2958 121),(R Z7529 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4683,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),(R Z5679 u127 127),(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨Z2259,(R Z6594 u116 116),Z2259,Z2259⟩,⟨Z3319,(R Z7808 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),(R Z5201 u112 112),(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨Z1758,(R Z5789 u112 112),Z1758,Z1758⟩,⟨(R u121 Z2541 121),Z6856,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3632⟩,⟨⟨(R u20 Z983 20),Z5374,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1879,Z5962,Z1879,Z1879⟩,⟨(R (R (R Z2743 u21 21) u54 54) u61 61),(R Z7090 u104 104),(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R (R Z2743 u21 21) u54 54) u61 61)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4511 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1312 u58 58),Z5530,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6360,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),Z7594,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4945 u78 78) u112 112),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u96 Z1580 96),(R Z5701 u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2295,(R (R Z6682 u104 104) u116 116),Z2295,Z2295⟩,Z3382⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R Z5267 u127 127),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1796,(R Z5816 u127 127),Z1796,Z1796⟩,⟨Z2596,Z6890,Z2596,Z2596⟩,Z3663⟩,⟨⟨(R u85 Z1064 85),(R Z5397 u112 112),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1924,Z6008,Z1924,Z1924⟩,⟨(R u126 Z2816 126),(R (R Z7165 u104 104) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4574,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1369,Z5557,Z1369,Z1369⟩,⟨Z2194,(R Z6432 u104 104),Z2194,Z2194⟩,⟨(R u64 Z3089 64),Z7694,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u76 Z523 76),(R Z5000 u78 78),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u1 Z1672 1),(R (R Z5737 u112 112) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2345,Z6741,Z2345,Z2345⟩,Z3443⟩,⟨⟨Z907,(R (R Z5297 u112 112) u127 127),Z907,Z907⟩,⟨Z1822,(R Z5837 u127 127),Z1822,Z1822⟩,⟨Z2652,Z6931,Z2652,Z2652⟩,Z3715⟩,⟨⟨(R u85 Z1109 85),Z5425,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R Z1971 u104 104),Z6058,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2873 u127 127),Z7262,(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R Z4111 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4298,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R u71 Z1171 71) 85),Z5479,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u71 Z2022 71),(R Z6164 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),Z7491,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4650 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1409 20),(R Z5656 u112 112),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2240,Z6538,Z2240,Z2240⟩,⟨(R u64 Z3219 64),(R Z7757 u116 116),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z5042 u78 78),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1741,(R Z5772 u112 112),Z1741,Z1741⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),(R Z6816 u116 116),(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,Z3566⟩,⟨⟨(R u20 Z971 20),Z5337,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1846,(R Z5862 u127 127),Z1846,Z1846⟩,⟨Z2678,(R Z7025 u116 116),Z2678,Z2678⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4414,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1268 121),Z5499,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2112 121),Z6244,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2962 121),Z7561,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4711,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u85 Z1481 85),(R Z5688 u112 112),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2268 u12 12),Z6628,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3324,(R Z7823 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5207 u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1762,Z5794,Z1762,Z1762⟩,⟨(R u121 Z2548 121),(R Z6864 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3641⟩,⟨⟨(R u20 Z987 20),Z5380,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1899,Z5976,Z1899,Z1899⟩,⟨(R u85 Z2758 85),Z7118,(R u85 Z2758 85),(R u85 Z2758 85)⟩,Z3809⟩⟩,⟨⟨⟨Z88,Z4530,Z88,Z88⟩,⟨Z1319,Z5537,Z1319,Z1319⟩,⟨Z2171,Z6376,Z2171,Z2171⟩,⟨(R u57 Z3033 57),(R Z7603 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4951 u78 78) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5706 u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6696 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3388⟩,⟨⟨(R u65 Z851 65),Z5275,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1803,(R Z5820 u112 112),Z1803,Z1803⟩,⟨(R Z2610 u116 116),Z6894,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3674⟩,⟨⟨(R u85 (R Z1073 u69 69) 85),(R Z5401 u112 112),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨Z1937,Z6020,Z1937,Z1937⟩,⟨Z2827,Z7205,Z2827,Z2827⟩,Z3881⟩⟩,⟨⟨⟨Z267,(R Z4586 u127 127),Z267,Z267⟩,⟨Z1376,(R Z5565 u127 127),Z1376,Z1376⟩,⟨Z2207,(R Z6442 u116 116),Z2207,Z2207⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7723 u104 104),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z5011 u78 78) u127 127),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u65 Z1695 65),(R Z5746 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2382 126),Z6757,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3456⟩,⟨⟨(R Z911 u84 84),Z5308,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1826,(R Z5841 u112 112),Z1826,Z1826⟩,⟨Z2659,Z6953,Z2659,Z2659⟩,Z3725⟩,⟨⟨Z1119,(R Z5447 u112 112),Z1119,Z1119⟩,⟨(R Z1976 u104 104),Z6076,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2878,(R Z7281 u116 116),Z2878,Z2878⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4310 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1182,Z5483,Z1182,Z1182⟩,⟨Z2042,Z6184,Z2042,Z2042⟩,⟨(R u121 Z2949 121),Z7498,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4659 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5663,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2244,(R Z6562 u116 116),Z2244,Z2244⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7762 u104 104),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z606,(R Z5048 u78 78),Z606,Z606⟩,⟨Z1749,(R Z5778 u127 127),Z1749,Z1749⟩,⟨(R u64 Z2462 64),(R Z6837 u116 116),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3574⟩,⟨⟨(R u20 Z975 20),(R Z5356 u112 112),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5868 u127 127),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u20 Z2682 20),(R Z7032 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4478,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1276 121),(R Z5505 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2121 121),Z6268,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7584,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4730 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R (R Z5692 u112 112) u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2276,(R Z6646 u116 116),Z2276,Z2276⟩,⟨Z3352,(R (R Z7835 u104 104) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z716 7),(R Z5221 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,(R Z5798 u112 112),Z1773,Z1773⟩,⟨Z2560,(R (R Z6876 u104 104) u116 116),Z2560,Z2560⟩,Z3647⟩,⟨⟨(R u20 Z992 20),Z5388,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1905,Z5988,Z1905,Z1905⟩,⟨(R u126 Z2800 126),Z7134,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4546,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1339,(R Z5541 u127 127),Z1339,Z1339⟩,⟨Z2180,Z6400,Z2180,Z2180⟩,⟨(R u121 Z3048 121),(R Z7616 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4965 u78 78) u127 127),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z5716 u127 127),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2325,(R Z6712 u116 116),Z2325,Z2325⟩,Z3415⟩,⟨⟨Z864,(R Z5284 u127 127),Z864,Z864⟩,⟨Z1814,(R Z5827 u127 127),Z1814,Z1814⟩,⟨Z2619,Z6898,Z2619,Z2619⟩,Z3689⟩,⟨⟨(R (R (R Z1098 u21 21) u30 30) u54 54),Z5410,(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R (R Z1098 u21 21) u30 30) u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6030,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2851,Z7223,Z2851,Z2851⟩,(R Z4062 u78 78)⟩⟩,⟨⟨⟨Z271,(R Z4595 u112 112),Z271,Z271⟩,⟨Z1385,(R (R Z5571 u112 112) u127 127),Z1385,Z1385⟩,⟨Z2220,Z6500,Z2220,Z2220⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7736 u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z5022 u78 78) u112 112),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u65 Z1703 65),(R Z5751 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2402,Z6793,Z2402,Z2402⟩,Z3505⟩,⟨⟨Z915,(R Z5312 u127 127),Z915,Z915⟩,⟨Z1830,(R (R Z5846 u112 112) u127 127),Z1830,Z1830⟩,⟨(R Z2663 u116 116),Z6961,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3733⟩,⟨⟨(R u7 Z1135 7),(R Z5457 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),(R Z6094 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u64 Z2887 64),Z7310,(R u64 Z2887 64),(R u64 Z2887 64)⟩,Z4239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4342 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z1223 96),(R Z5488 u112 112),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2052,Z6212,Z2052,Z2052⟩,⟨(R u121 Z2954 121),Z7519,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z387,(R Z4667 u112 112),Z387,Z387⟩,⟨(R u96 Z1433 96),(R Z5671 u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2250,Z6580,Z2250,Z2250⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7768 u116 116),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z625,(R (R Z5055 u78 78) u127 127),Z625,Z625⟩,⟨Z1754,(R Z5785 u127 127),Z1754,Z1754⟩,⟨(R u57 Z2521 57),Z6844,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3595⟩,⟨⟨(R u20 Z979 20),(R Z5366 u112 112),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5872 u127 127),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2687,(R Z7066 u116 116),Z2687,Z2687⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4499,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1282,Z5522,Z1282,Z1282⟩,⟨(R u121 Z2128 121),(R Z6288 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3019 57),Z7590,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z457,(R Z4931 u78 78),Z457,Z457⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5697 u127 127),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u76 Z2283 76),Z6664,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3372⟩,⟨⟨(R u7 Z723 7),Z5248,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1790,Z5805,Z1790,Z1790⟩,⟨(R Z2584 u58 58),Z6884,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3654⟩,⟨⟨(R u85 Z1054 85),Z5392,(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R Z1920 u69 69),Z5998,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u126 Z2809 126),Z7154,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4558,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1347,Z5548,Z1347,Z1347⟩,⟨Z2187,Z6412,Z2187,Z2187⟩,⟨(R Z3069 u127 127),(R Z7628 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4976 u78 78),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5732 u112 112),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2336,Z6731,Z2336,Z2336⟩,Z3425⟩,⟨⟨Z882,(R Z5292 u112 112),Z882,Z882⟩,⟨Z1818,Z5832,Z1818,Z1818⟩,⟨Z2634,Z6919,Z2634,Z2634⟩,Z3708⟩,⟨⟨(R u85 Z1103 85),(R Z5417 u127 127),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1959,Z6040,Z1959,Z1959⟩,⟨Z2857,Z7250,Z2857,Z2857⟩,(R Z4086 u78 78)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4610,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1390,Z5579,Z1390,Z1390⟩,⟨Z2226,(R Z6514 u104 104),Z2226,Z2226⟩,⟨(R u126 Z3198 126),(R Z7743 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5033 u78 78),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1723,Z5759,Z1723,Z1723⟩,⟨Z2422,Z6803,Z2422,Z2422⟩,Z3528⟩,⟨⟨Z956,Z5319,Z956,Z956⟩,⟨Z1834,(R Z5850 u112 112),Z1834,Z1834⟩,⟨Z2668,Z6993,Z2668,Z2668⟩,Z3739⟩,⟨⟨(R u7 Z1148 7),Z5465,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),Z6118,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2908,(R Z7357 u104 104),Z2908,Z2908⟩,Z4267⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26655 ok26655)
