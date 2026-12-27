import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s36349 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 57349) (lf 57349)) (node (lf 18144022470681) (lf 1117004867103031372) (lf 18144022470681) (lf 18144022470681)) (node (lf 96111964126363120197550110) (lf 9150449853951027707962) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321377) (lf 6493947549655459119124) (lf 15101321377) (lf 15101321377))) (node (node (lf 106507) (lf 3359083) (lf 106507) (lf 106507)) (node (lf 15503581351) (lf 837768490630152216) (lf 15503581351) (lf 15503581351)) (node (lf 15503777987) (lf 9150548947436481200212) (lf 15503777987) (lf 15503777987)) (node (lf 1621361844068098150) (lf 720660606935629850) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 10805715081) (lf 136348502523928) (lf 10805715081) (lf 10805715081)) (node (lf 11611185293) (lf 9150422815860589019164) (lf 11611185293) (lf 11611185293)) (node (lf 7449747535) (lf 5682272789415183171592) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 8560226100085774745656) (lf 2023543) (lf 2023543))) (node (node (lf 31338296188937) (lf 1116991671687872523) (lf 31338296188937) (lf 31338296188937)) (node (lf 34638307680295) (lf 7822257255745224917044) (lf 34638307680295) (lf 34638307680295)) (node (lf 14430134423) (lf 6789068428839538032652) (lf 14430134423) (lf 14430134423)) (lf 3326223))) (node (node (node (lf 1204357) (lf 3260743) (lf 1204357) (lf 1204357)) (node (lf 123708011454621) (lf 117656804786262) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953460897) (lf 9150620990736868098106) (lf 12953460897) (lf 12953460897)) (node (lf 15772442819) (lf 6493992585651732906004) (lf 15772442819) (lf 15772442819))) (node (node (lf 95118293082253) (lf 3506547) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879620745) (lf 102262098051096) (lf 11879620745) (lf 11879620745)) (node (lf 15638077637) (lf 1026938370301657174) (lf 15638077637) (lf 15638077637)) (node (lf 1630361895557480490) (lf 909811792090742810) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12013723795) (lf 1026906483658555403) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 9150593952646429409308) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 7305604282303086018568) (lf 16040845519) (lf 16040845519)) (lf 2039929)) (node (node (lf 120407060603027) (lf 100063074762763) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515577) (lf 963869283820683316) (lf 1515577) (lf 1515577)) (node (lf 16711950551) (lf 6051225687487578062860) (lf 16711950551) (lf 16711950551)) (lf 3326235))) (node (node (node (lf 1409392645) (lf 3375445) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 123152819290123) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 8634040102376557953088) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127558718357668) (lf 7674674278363839266836) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 647199) (lf 85771235328024) (lf 647199) (lf 647199)) (node (lf 32438747504683) (lf 1117004865827602456) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291179273090748661770) (lf 1035951067114553440) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503516619794991923246) (lf 8781415882289246978086) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117110136283269) (lf 981879286095626284) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953460911) (lf 837764096207568940) (lf 12953460911) (lf 12953460911)) (node (lf 1728595) (lf 6789149491433807593480) (lf 1728595) (lf 1728595)) (lf 925761)) (node (node (lf 1279038238836817932) (lf 102263641997370) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 136902151184567) (lf 8412553067204515938358) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 7305676342096147333132) (lf 122610245001371) (lf 122610245001371)) (lf 3309863))) (node (node (node (lf 188423) (lf 3162463) (lf 188423) (lf 188423)) (node (lf 15369347237) (lf 1117021359777448042) (lf 15369347237) (lf 15369347237)) (node (lf 15369674949) (lf 1116998268758130752) (lf 15369674949) (lf 15369674949)) (node (lf 135805726941351) (lf 8781388851895389683734) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7600842271574581133446) (lf 116557561364504) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8633913991695749628042) (lf 136347495825432) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1495239061920104460) (lf 6493884492663606050824) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129454063665) (lf 8781541985277836836906) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118209782145171) (lf 954862082686615563) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388627) (lf 9150566939844758159404) (lf 12282388627) (lf 12282388627)) (node (lf 186922681647172) (lf 7305703361494888349704) (lf 186922681647172) (lf 186922681647172)) (lf 3211529)) (node (node (lf 4228128799) (lf 1008911878707740736) (lf 4228128799) (lf 4228128799)) (node (lf 1581243) (lf 8486466144289054965814) (lf 1581243) (lf 1581243)) (node (lf 15101321431) (lf 6124994653782087483412) (lf 15101321431) (lf 15101321431)) (lf 3326257)))) (node (node (node (node (lf 548869) (lf 3244351) (lf 548869) (lf 548869)) (node (lf 53328528777233) (lf 1026937269984591883) (lf 53328528777233) (lf 53328528777233)) (node (lf 11732417495893667069982) (lf 8043744288718243676218) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1859683) (lf 7453178241490100633620) (lf 1859683) (lf 1859683))) (node (node (lf 1155211) (lf 3506539) (lf 1155211) (lf 1155211)) (node (lf 8486322024707295297670) (lf 1026919677798285336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 9150593983432754987092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016103) (lf 7453223280784909303834) (lf 16712016103) (lf 16712016103))) (node (node (lf 14027071633) (lf 810733698323546123) (lf 14027071633) (lf 14027071633)) (node (lf 3288719399) (lf 8633941003393546321948) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 6493929528659879837704) (lf 6375989319) (lf 6375989319)) (lf 7986798679)) (node (node (lf 10330428900450345582600) (lf 864791193073483830) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 93696104703966975552176150) (lf 7527136372163099492404) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16577650839) (lf 7453151215494289850380) (lf 16577650839) (lf 16577650839)) (lf 3227927))) (node (node (node (lf 1204363) (lf 3195211) (lf 1204363) (lf 1204363)) (node (lf 1008911880453079196) (lf 1117010364661170262) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4765294659) (lf 918839884616663104) (lf 4765294659) (lf 4765294659)) (node (lf 57731139264581) (lf 6789149498030877360148) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 6346382602072256233604) (lf 3408249) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15637717129) (lf 963875879145439256) (lf 15637717129) (lf 15637717129)) (node (lf 1908945) (lf 1053959968065929302) (lf 1908945) (lf 1908945)) (node (lf 129207851638955) (lf 828750296527601696) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7748434236364146507923) (lf 85771236016156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 1035913683719208988) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396644407632502292496) (lf 6493974564656153624584) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16712016057)) (node (node (lf 8043492070650799079562) (lf 864793392096739386) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35737953558553) (lf 8634085131775761973300) (lf 35737953558553) (lf 35737953558553)) (node (lf 2040021) (lf 693631312589963276) (lf 2040021) (lf 2040021)) (lf 3522845))) (node (node (node (lf 4630814725) (lf 3490133) (lf 4630814725) (lf 4630814725)) (node (lf 15235113123) (lf 1117015860944044043) (lf 15235113123) (lf 15235113123)) (node (lf 11953868503918561476612) (lf 981890279399964736) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 57731273252903) (lf 7674728321559367811092) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187975) (lf 100064618266648) (lf 1187975) (lf 1187975)) (node (lf 32438747488291) (lf 1008923970718318616) (lf 32438747488291) (lf 32438747488291)) (node (lf 129207314784459) (lf 1117015860944175200) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943791) (lf 7305739406784581795878) (lf 16040943791) (lf 16040943791))) (node (node (lf 954862087049461892) (lf 1053936880133685292) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 864788446912544912) (lf 9150449846254446313516) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839151171) (lf 7674593206973476683784) (lf 5839151171) (lf 5839151171)) (lf 3195139)) (node (node (lf 10805813403) (lf 1116994970222805003) (lf 10805813403) (lf 10805813403)) (node (lf 16711688377) (lf 7896071254737473241142) (lf 16711688377) (lf 16711688377)) (node (lf 120410617757850) (lf 792710504392294412) (lf 120410617757850) (lf 120410617757850)) (lf 3244331))) (node (node (node (lf 1237127) (lf 3375457) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 810733698323546136) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 963882477960216652) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266394278) (lf 6494019608349008805910) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473613) (lf 119856096296984) (lf 3288473613) (lf 3288473613)) (node (lf 24741897609229) (lf 6715425576528734748700) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 7453115184498247565320) (lf 114912724082829) (lf 114912724082829)) (node (lf 974899) (lf 891809487940730928) (lf 974899) (lf 974899))) (node (node (lf 963870385950048390) (lf 963869285632622644) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1482805) (lf 1026915280557473836) (lf 1482805) (lf 1482805)) (node (lf 186922681532436) (lf 7305739390291907379208) (lf 186922681532436) (lf 186922681532436)) (lf 3326217)) (node (node (lf 6375596059) (lf 1053947875249963072) (lf 6375596059) (lf 6375596059)) (node (lf 1581237) (lf 9150566945342316298294) (lf 1581237) (lf 1581237)) (node (lf 14967070935) (lf 675621312126959636) (lf 14967070935) (lf 14967070935)) (lf 3473717)))) (node (node (node (node (lf 286731) (lf 3547567) (lf 286731) (lf 286731)) (node (lf 87045020344130017658339344) (lf 1117009264881107028) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738356228129) (lf 981886980865081402) (lf 35738356228129) (lf 35738356228129)) (node (lf 6913024035) (lf 6493974571253223391252) (lf 6913024035) (lf 6913024035))) (node (node (lf 1155085) (lf 3260783) (lf 1155085) (lf 1155085)) (node (lf 15637733541) (lf 864791188308672536) (lf 15637733541) (lf 15637733541)) (node (lf 13356277897) (lf 9150621005030519259220) (lf 13356277897) (lf 13356277897)) (node (lf 1908965) (lf 6494019610548032061466) (lf 1908965) (lf 1908965))) (node (node (lf 1543675923) (lf 837755301926486044) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 918820093407363100) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 7453160220494521352200) (lf 14027448519) (lf 14027448519)) (lf 16712130791)) (node (node (lf 32437539397651) (lf 954863182198259723) (lf 32437539397651) (lf 32437539397651)) (node (lf 100617327796375) (lf 8486367063997741006900) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 8781316788803793485836) (lf 135804653068487) (lf 135804653068487)) (lf 3408153))) (node (node (node (lf 1597587) (lf 3375437) (lf 1597587) (lf 1597587)) (node (lf 2617548835) (lf 1117012562409111563) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 8265096213702441074752) (lf 13624713411) (lf 13624713411)) (node (lf 1603336999258325028) (lf 8560054943508725055508) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7527046286980775231620) (lf 3539321) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15637880969) (lf 1035933474257109016) (lf 15637880969) (lf 15637880969)) (node (lf 1044949476048404616) (lf 9150593986731289870426) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1957999) (lf 747687702258040868) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 810742500255236140) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695672337) (lf 1116978477548830748) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027448525) (lf 8560009900915381501960) (lf 14027448525) (lf 14027448525)) (lf 2015470)) (node (node (lf 1286173) (lf 954865384912748602) (lf 1286173) (lf 1286173)) (node (lf 66524816023605) (lf 1026919678603984948) (lf 66524816023605) (lf 66524816023605)) (node (lf 52232909840411) (lf 6789122472035066576908) (lf 52232909840411) (lf 52232909840411)) (lf 3326241))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275619) (lf 125353654616164) (lf 55528894275619) (lf 55528894275619)) (node (lf 14295802051) (lf 9150593972437638709312) (lf 14295802051) (lf 14295802051)) (node (lf 135805726957799) (lf 6493974572352735019030) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1302667) (lf 102263909990424) (lf 1302667) (lf 1302667)) (node (lf 90068884478223274941366282) (lf 123152819290136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634004080183119200394) (lf 9150639029324633423974) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584211049) (lf 8560118003799113007142) (lf 7584211049) (lf 7584211049))) (node (node (lf 47830836387863) (lf 1116987274916986924) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557187619) (lf 918828889500385324) (lf 3557187619) (lf 3557187619)) (node (lf 14295916691) (lf 6789167505832317108232) (lf 14295916691) (lf 14295916691)) (lf 3285391)) (node (node (lf 88521223348365) (lf 954868683179196480) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576050203) (lf 8486367065097252634678) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034719) (lf 7305739392490930634764) (lf 53332690034719) (lf 53332690034719)) (lf 3440941))) (node (node (node (lf 9739988966106397196292) (lf 3424613) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 1026906483658555416) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630279) (lf 8486529206778466173004) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 8191183113528157863958) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957257) (lf 125351036649483) (lf 5435957257) (lf 5435957257)) (node (lf 1351104630041640972) (lf 9150395794262824747036) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 936861435992506508) (lf 5903624711100845686792) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1666396739890462770) (lf 999900278654746680) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 13745439023113) (lf 1008905281906409524) (lf 13745439023113) (lf 13745439023113)) (node (lf 1387139475112755220) (lf 1116987273641852972) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 117112082825364) (lf 7305793433487435923464) (lf 117112082825364) (lf 117112082825364)) (lf 3260685)) (node (node (lf 10805829787) (lf 105562445316160) (lf 10805829787) (lf 10805829787)) (node (lf 1482909) (lf 9150611981338590085174) (lf 1482909) (lf 1482909)) (node (lf 14967038111) (lf 7674521155976508391444) (lf 14967038111) (lf 14967038111)) (lf 3424567)))) (node (node (node (node (lf 548899) (lf 3342661) (lf 548899) (lf 548899)) (node (lf 106113677910173) (lf 1008923970718318603) (lf 106113677910173) (lf 106113677910173)) (node (lf 35737953509409) (lf 9150593969139103825978) (lf 35737953509409) (lf 35737953509409)) (node (lf 15369789603) (lf 7453205263087864905748) (lf 15369789603) (lf 15369789603))) (node (node (lf 81000833945388945089052676) (lf 3359091) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416508041) (lf 1116992771199516696) (lf 12416508041) (lf 12416508041)) (node (lf 1908935) (lf 981902374027870294) (lf 1908935) (lf 1908935)) (node (lf 58830516477995) (lf 8560054946807259938842) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10403094675) (lf 954848892238331932) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 8412679153700431380508) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 6125012661583527231496) (lf 14966972619) (lf 14966972619)) (lf 2023607)) (node (node (lf 85232590831888008332066826) (lf 1026920779927552054) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1107986675685277846) (lf 9150503893848021368884) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15101255893) (lf 6272568601973985820684) (lf 15101255893) (lf 15101255893)) (lf 3195163))) (node (node (node (lf 872488965) (lf 3244369) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 1035951068658057312) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 8043744292016778559552) (lf 14161600707) (lf 14161600707)) (node (lf 127558718603460) (lf 828743699457835028) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (node (lf 1044936279761125512) (lf 963882476215304216) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 50032947060803) (lf 9150639022727563657306) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076833839) (lf 792723698531827748) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 83418980732527781374738436) (lf 864785695783780396) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91882494649641645491191824) (lf 7527091331768779194412) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14027432081) (lf 7231862342004387381256) (lf 14027432081) (lf 14027432081)) (lf 991345)) (node (node (lf 18143888187405) (lf 1008908580441292858) (lf 18143888187405) (lf 18143888187405)) (node (lf 11511308769138242404376) (lf 1053941276368257076) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1558297154224209946) (lf 738667308863750156) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3440987) (lf 11074183301) (lf 11074183301)) (node (lf 10773348927598900822020) (lf 126453166243942) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377182403) (lf 1035933474928508992) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526599) (lf 8560009908611962896406) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695879) (lf 105562444922904) (lf 1695879) (lf 1695879)) (node (lf 6862972516324592599178) (lf 126451354222616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921925) (lf 5903588682303826657288) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584210993) (lf 999890383050096678) (lf 7584210993) (lf 7584210993))) (node (node (lf 84023517438318590189256710) (lf 864790093561856052) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170915) (lf 9150539918246993887276) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 7674611221371986198536) (lf 14698569875) (lf 14698569875)) (lf 3350935)) (node (node (lf 720662262378037388) (lf 963875879145439243) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1414162721943142426) (lf 918834387058524214) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913153249393488019486) (lf 891789696731430924) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3211569))) (node (node (node (lf 1188963496839159814) (lf 3408231) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 88859811120685952352403462) (lf 1026915279751708696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736546106338197510) (lf 9150621000632472748108) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642343) (lf 6051252716781923729434) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731940489) (lf 128652189450264) (lf 9731940489) (lf 9731940489)) (node (lf 11611234469) (lf 9150404801462079504412) (lf 11611234469) (lf 11611234469)) (node (lf 1695823) (lf 666607515802435592) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 8191246182614638837816) (lf 1859795) (lf 1859795))) (node (node (lf 31337759301641) (lf 98965107114036) (lf 31337759301641) (lf 31337759301641)) (node (lf 1499191) (lf 8412535051706494795828) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 6051198665889813790732) (lf 52232641372183) (lf 52232641372183)) (lf 3211535)) (node (node (lf 14966579355) (lf 1116998270033264704) (lf 14966579355) (lf 14966579355)) (node (lf 35738356244527) (lf 9150639002936354357302) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332689952801) (lf 5903651739295679725588) (lf 53332689952801) (lf 53332689952801)) (lf 3359035))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 90117) (lf 90117)) (node (lf 18143888220177) (lf 963886874261880843) (lf 18143888220177) (lf 18143888220177)) (node (lf 11732417495893935570990) (lf 7822338323837052616762) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 123710025113761) (lf 6789095454835348815892) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 221195) (lf 3391851) (lf 221195) (lf 221195)) (node (lf 15503646887) (lf 864790088797028376) (lf 15503646887) (lf 15503646887)) (node (lf 15503843527) (lf 981901274516242516) (lf 15503843527) (lf 15503843527)) (node (lf 136904835916005) (lf 7305631313796454940698) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879456905) (lf 136347495104523) (lf 11879456905) (lf 11879456905)) (node (lf 792728653582860428) (lf 7822284264148849655836) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 5903633718300100444168) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 8560289150480558047288) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330320810210796666888) (lf 1116991672963498036) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 34638307581975) (lf 8264979113515059462196) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967038151) (lf 666609714825691148) (lf 14967038151) (lf 14967038151)) (lf 3195157))) (node (node (node (lf 1335429) (lf 3293511) (lf 1335429) (lf 1335429)) (node (lf 123708011454609) (lf 117657073221718) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115288670369) (lf 9150639005135377612858) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772442787) (lf 738671706910261268) (lf 15772442787) (lf 15772442787))) (node (node (lf 112710479126669) (lf 3539315) (lf 112710479126669) (lf 112710479126669)) (node (lf 15637815461) (lf 1116994970222805016) (lf 15637815461) (lf 15637815461)) (node (lf 1908933) (lf 9150611998930776129622) (lf 1908933) (lf 1908933)) (node (lf 131407411962059) (lf 6789149504627947126816) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161207443) (lf 1026906486276390940) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 8486529180390187106332) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 7453178234893030866952) (lf 1712209) (lf 1712209)) (lf 8121147497)) (node (node (lf 120409073885339) (lf 100064887177270) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953558581) (lf 9150548929844295155764) (lf 35737953558581) (lf 35737953558581)) (node (lf 2040023) (lf 6125012663782550487052) (lf 2040023) (lf 2040023)) (lf 3375389))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 12013854883) (lf 123154631360608) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 963875880890449984) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 8191183112428646236180) (lf 1892455) (lf 1892455))) (node (node (lf 647215) (lf 94560952975371) (lf 647215) (lf 647215)) (node (lf 32438613270563) (lf 1026937269984591896) (lf 32438613270563) (lf 32438613270563)) (node (lf 99740291233317385788735498) (lf 9150621011627589025888) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943847) (lf 6789194543922755797030) (lf 16040943847) (lf 16040943847))) (node (node (lf 810733704834072708) (lf 1008900880973791243) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953460909) (lf 9150422824656682041388) (lf 12953460909) (lf 12953460909)) (node (lf 5839167571) (lf 747672309095251976) (lf 5839167571) (lf 5839167571)) (lf 794689)) (node (node (lf 1279039888305586188) (lf 102262098051083) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 16711622839) (lf 837769593765707830) (lf 16711622839) (lf 16711622839)) (node (lf 122060489244874) (lf 7453250294686092181516) (lf 122060489244874) (lf 122060489244874)) (lf 3326247))) (node (node (node (lf 319495) (lf 3244383) (lf 319495) (lf 319495)) (node (lf 12148056197) (lf 136348502524016) (lf 12148056197) (lf 12148056197)) (node (lf 14295801989) (lf 8043735291414593568844) (lf 14295801989) (lf 14295801989)) (node (lf 131407143297191) (lf 6789149499130388987926) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187857) (lf 117653515730955) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 8264916049926136627228) (lf 1417261) (lf 1417261)) (node (lf 1495237412451287052) (lf 6789032397843495747592) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7583965233) (lf 8560199070791429079082) (lf 7583965233) (lf 7583965233))) (node (node (lf 118209782210711) (lf 954862086377865268) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550824099) (lf 8486511174787770613804) (lf 12550824099) (lf 12550824099)) (node (lf 186922681647124) (lf 7453277314084833198088) (lf 186922681647124) (lf 186922681647124)) (lf 3227913)) (node (node (lf 6375612447) (lf 1008911876090232843) (lf 6375612447) (lf 6375612447)) (node (lf 1532085) (lf 963870383332311094) (lf 1532085) (lf 1532085)) (node (lf 15101321423) (lf 6272568606372032331796) (lf 15101321423) (lf 15101321423)) (lf 3375413)))) (node (node (node (node (lf 155655) (lf 3277119) (lf 155655) (lf 155655)) (node (lf 53330676293661) (lf 1035944471588290644) (lf 53330676293661) (lf 53330676293661)) (node (lf 11732412989545260630046) (lf 8265105217603160948794) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913040483) (lf 8781343814799604269076) (lf 6913040483) (lf 6913040483))) (node (node (lf 1269899) (lf 3539307) (lf 1269899) (lf 1269899)) (node (lf 11879637157) (lf 1035926877187244056) (lf 11879637157) (lf 11879637157)) (node (lf 14027382981) (lf 1026937270790029396) (lf 14027382981) (lf 14027382981)) (node (lf 16712016103) (lf 6789149501329412243482) (lf 16712016103) (lf 16712016103))) (node (node (lf 14027202705) (lf 810733704162213916) (lf 14027202705) (lf 14027202705)) (node (lf 4228259887) (lf 864776897878818844) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 6789077433839769534472) (lf 7449731143) (lf 7449731143)) (lf 7986798647)) (node (node (lf 1269787) (lf 864791188308672523) (lf 1269787) (lf 1269787)) (node (lf 101717107957927) (lf 8043645206227906461748) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976631495) (lf 7674512144379207122956) (lf 122609976631495) (lf 122609976631495)) (lf 3277079))) (node (node (node (lf 1335435) (lf 3244363) (lf 1335435) (lf 1335435)) (node (lf 1008911880453079184) (lf 1008926169741606923) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5033730115) (lf 9150503900445091135552) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 6494019607249497178132) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7526974222789667537028) (lf 3424633) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416589961) (lf 981890277923356696) (lf 12416589961) (lf 12416589961)) (node (lf 1712265) (lf 9150639020528540401750) (lf 1712265) (lf 1712265)) (node (lf 130857656139978) (lf 8560118000500578123808) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1220629) (lf 1116978478555529244) (lf 1220629) (lf 1220629)) (node (lf 62125695688749) (lf 9150620974244193681436) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716465226540220432) (lf 6789122469836043321352) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 136905708339384)) (node (node (lf 8043618172539944263818) (lf 864793387331960843) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 66524816023607) (lf 1008905280094470196) (lf 66524816023607) (lf 66524816023607)) (node (lf 2040033) (lf 7305604284502109274124) (lf 2040033) (lf 2040033)) (lf 3178785))) (node (node (node (lf 9463472261) (lf 3539285) (lf 9463472261) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 1117015862219309152) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940561512599404548) (lf 9150566950839874437184) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 56631493189671) (lf 7674755343157132083220) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302673) (lf 100059182202891) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 117655261069336) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416439491) (lf 1053967664647323748) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040911055) (lf 7453313359374526644262) (lf 16040911055) (lf 16040911055))) (node (node (lf 7822230220957683957892) (lf 94565516541963) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466419) (lf 7822338316140471222316) (lf 1466419) (lf 1466419)) (node (lf 5839151123) (lf 8191102041038283653128) (lf 5839151123) (lf 5839151123)) (lf 3219847)) (node (node (lf 86322065875085) (lf 1116994971498381370) (lf 86322065875085) (lf 86322065875085)) (node (lf 1116998273120780468) (lf 8043645207327418089526) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 999919527894007962) (lf 7674638245168773726220) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260715))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 125906229436549) (lf 819740897712504856) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840311429) (lf 9150548943038434689100) (lf 125907840311429) (lf 125907840311429)) (node (lf 8781695141208057757862) (lf 792716001950433302) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5435957261) (lf 123154362794008) (lf 5435957261) (lf 5435957261)) (node (lf 26941055082509) (lf 7084360458003596869660) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 7674476113383164837896) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 909823886718648368) (lf 811091) (lf 811091))) (node (node (lf 963870386419851398) (lf 981883680853491723) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1387139475112869924) (lf 9150620983040286703660) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14295916693) (lf 8560117987306438590472) (lf 14295916693) (lf 14295916693)) (lf 3178765)) (node (node (lf 4228112407) (lf 105560632983559) (lf 4228112407) (lf 4228112407)) (node (lf 1581229) (lf 1008906379606097974) (lf 1581229) (lf 1581229)) (node (lf 122610245099679) (lf 7231799298206673846292) (lf 122610245099679) (lf 122610245099679)) (lf 3506485)))) (node (node (node (node (lf 548875) (lf 3178821) (lf 548875) (lf 548875)) (node (lf 87046200935750735069642768) (lf 1117009263874179083) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356162593) (lf 9150566947541339553850) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 6789122476433113088020) (lf 15504023779) (lf 15504023779))) (node (node (lf 42333143932933) (lf 3285391) (lf 42333143932933) (lf 42333143932933)) (node (lf 12416589991) (lf 1008906378532012056) (lf 12416589991) (lf 12416589991)) (node (lf 1712327) (lf 1053958868554301524) (lf 1712327) (lf 1712327)) (node (lf 2040041) (lf 6789167515727921758234) (lf 2040041) (lf 2040041))) (node (node (lf 1812111379) (lf 864776894657298443) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 8412670146501176623132) (lf 7449468971) (lf 7449468971)) (node (lf 14966989007) (lf 8559964864919107715080) (lf 14966989007) (lf 14966989007)) (lf 16712130743)) (node (node (lf 50029725442067) (lf 1008906381149601846) (lf 50029725442067) (lf 50029725442067)) (node (lf 135801968320663) (lf 864790092018352180) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 5682272791614206427148) (lf 122609976533143) (lf 122609976533143)) (lf 3490073))) (node (node (node (lf 1597603) (lf 3457357) (lf 1597603) (lf 1597603)) (node (lf 2885984291) (lf 1117012563684425818) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 8634031095177303195712) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727093284) (lf 8781415872393642328084) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 139275) (lf 3187075) (lf 139275) (lf 139275)) (node (lf 828759099600830600) (lf 1053947873035026456) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1663051) (lf 1026940569324912730) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 6494019616045590200356) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 29139004465157) (lf 819749699509993516) (lf 29139004465157) (lf 29139004465157)) (node (lf 11215908654132681342992) (lf 7527082324569524437036) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085573325) (lf 6272631650169745866760) (lf 123709085573325) (lf 123709085573325)) (lf 2015454)) (node (node (lf 18143888236565) (lf 963872584167505978) (lf 18143888236565) (lf 18143888236565)) (node (lf 66524279119897) (lf 9150611980239078457396) (lf 66524279119897) (lf 66524279119897)) (node (lf 50033349713947) (lf 720652910354235404) (lf 50033349713947) (lf 50033349713947)) (lf 3195173))) (node (node (node (lf 10000375941) (lf 3490135) (lf 10000375941) (lf 10000375941)) (node (lf 29140078338053) (lf 1117018059967332363) (lf 29140078338053) (lf 29140078338053)) (node (lf 15369543875) (lf 8486529200181396406336) (lf 15369543875) (lf 15369543875)) (node (lf 131407277777095) (lf 6789122477532624715798) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1433739) (lf 105557411430407) (lf 1433739) (lf 1433739)) (node (lf 90068884532267569981440010) (lf 1117015860944044056) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478226456714) (lf 1117019159479058534) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856913489) (lf 8781478932684030279718) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47832447000599) (lf 819754097288069172) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959873587) (lf 9150503889449974857772) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 765686707604766728) (lf 14698602707) (lf 14698602707)) (lf 3293443)) (node (node (lf 10805813397) (lf 954868679756480523) (lf 10805813397) (lf 10805813397)) (node (lf 32439015923739) (lf 8633941017687197483062) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909938767) (lf 7674674273965792755724) (lf 52232909938767) (lf 52232909938767)) (lf 3457325))) (node (node (node (lf 9739988966106397196292) (lf 3457381) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 85769423388696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687883331) (lf 1026932872743518284) (lf 56630687883331) (lf 56630687883331)) (node (lf 1908841) (lf 8560117995003019984918) (lf 1908841) (lf 1908841))) (node (node (lf 3288604689) (lf 125353654517784) (lf 3288604689) (lf 3288604689)) (node (lf 1351106279510409228) (lf 7084369465202851627036) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114362968260748) (lf 6124985639985762959368) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023651) (lf 8560172056890246201400) (lf 2023651) (lf 2023651))) (node (node (lf 31337759301653) (lf 1026919680415924276) (lf 31337759301653) (lf 31337759301653)) (node (lf 99517816152213) (lf 7084369478396991160372) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 5534689831825006821388) (lf 1761367) (lf 1761367)) (lf 3293453)) (node (node (lf 10805829783) (lf 1116998268757737479) (lf 10805829783) (lf 10805829783)) (node (lf 1417373) (lf 1035927977370370102) (lf 1417373) (lf 1417373)) (node (lf 8265145767599913156766) (lf 8191029990041315360788) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3473719)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863954589) (lf 1026938372113596502) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362477601) (lf 1026922977138868282) (lf 4362477601) (lf 4362477601)) (node (lf 15772475619) (lf 7674566191972782178324) (lf 15772475619) (lf 15772475619))) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637880999) (lf 864793387331960856) (lf 15637880999) (lf 15637880999)) (node (lf 1630345) (lf 9150566962934502342742) (lf 1630345) (lf 1630345)) (node (lf 1630363545429098570) (lf 792718200973688858) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12013707411) (lf 981870486713761803) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 963856089681149980) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 6272586614173472079880) (lf 16040714443) (lf 16040714443)) (lf 16577781975)) (node (node (lf 85232590957989897477251082) (lf 1035927978913873974) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9076626847213796245654) (lf 8412670159695316156468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761493) (lf 6493929530858903093260) (lf 1761493) (lf 1761493)) (lf 3244315))) (node (node (node (lf 1409359877) (lf 3260753) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 1035951066443415563) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 8265105220901695832128) (lf 15235342531) (lf 15235342531)) (node (lf 127558718603428) (lf 7231952420594004721684) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 385035) (lf 123154362793995) (lf 385035) (lf 385035)) (node (lf 1044936280432230536) (lf 1008918473160097816) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 58829040083011) (lf 1117012562409291866) (lf 58829040083011) (lf 58829040083011)) (node (lf 13503521126143666995278) (lf 8781442902787499622436) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 117108525670547) (lf 954857684640038923) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124835161333678096) (lf 819749697698054188) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709085556881) (lf 7305649318299359805448) (lf 123709085556881) (lf 123709085556881)) (lf 991329)) (node (node (lf 10477894764999764770828) (lf 1026922978950807610) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12416639157) (lf 9150639001836842729524) (lf 12416639157) (lf 12416639157)) (node (lf 1558295504352788506) (lf 6789149493632830849036) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3473755) (lf 13221666949) (lf 13221666949)) (node (lf 12148056227) (lf 1117019159478976523) (lf 12148056227) (lf 12148056227)) (node (lf 14295867589) (lf 9150620994035402981440) (lf 14295867589) (lf 14295867589)) (node (lf 131407143526567) (lf 6272631657866327261206) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433759) (lf 112159514787864) (lf 1433759) (lf 1433759)) (node (lf 8633859947400709554314) (lf 1117019159478976536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921869) (lf 6051162634893771505672) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856716849) (lf 792726997066711082) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84023517546408279848181766) (lf 864790088797028363) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148170899) (lf 963864885774172204) (lf 12148170899) (lf 12148170899)) (node (lf 8043744303020015894674) (lf 8781415865796572561416) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3416479)) (node (node (lf 1302559) (lf 963875882702389312) (lf 1302559) (lf 1302559)) (node (lf 12550824091) (lf 9150503894947532996662) (lf 12550824091) (lf 12550824091)) (node (lf 12913148743045081579550) (lf 909804095509348364) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3244337))) (node (node (node (lf 1122437) (lf 3424615) (lf 1122437) (lf 1122437)) (node (lf 12282290339) (lf 94565516541976) (lf 12282290339) (lf 12282290339)) (node (lf 12027736550504384708614) (lf 1053954470507790412) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642341) (lf 6272613645666841002010) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10805715085) (lf 9060614168) (lf 10805715085) (lf 10805715085)) (node (lf 95119232770189) (lf 7084387479601361141788) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 7305577260705321746440) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 8781541992974418231352) (lf 1859763) (lf 1859763))) (node (node (lf 18143619751945) (lf 98963563118603) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638441930791) (lf 8486322028001467220020) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104422856248672278) (lf 6124985642184786214924) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3244303)) (node (node (lf 14966579351) (lf 112157702848519) (lf 14966579351) (lf 14966579351)) (node (lf 35738356244511) (lf 1116992771199991862) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510223393) (lf 6051225691885624573972) (lf 6510223393) (lf 6510223393)) (lf 3391803))))) (node (node (node (node (node (lf 155653) (lf 3162431) (lf 155653) (lf 155653)) (node (lf 35736342732825) (lf 981901273039798283) (lf 35736342732825) (lf 35736342732825)) (node (lf 11732417495893935570974) (lf 9150503897146556252218) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15101206689) (lf 693635710636474388) (lf 15101206689) (lf 15101206689))) (node (node (lf 352267) (lf 3441003) (lf 352267) (lf 352267)) (node (lf 127005875298467) (lf 918833285130780696) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503909063) (lf 9150566961834990714964) (lf 15503909063) (lf 15503909063)) (node (lf 15638257893) (lf 7453205266386399789082) (lf 15638257893) (lf 15638257893))) (node (node (lf 14026940553) (lf 136348770959384) (lf 14026940553) (lf 14026940553)) (node (lf 1433647) (lf 7896071240443822080028) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 6124994647185017716744) (lf 6375989323) (lf 6375989323)) (lf 8121147479)) (node (node (lf 10330428900450345598996) (lf 837769590141796363) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 65425170161703) (lf 837768494254080052) (lf 65425170161703) (lf 65425170161703)) (node (lf 14967038103) (lf 7231790286609372577804) (lf 14967038103) (lf 14967038103)) (lf 3227925))) (node (node (node (lf 1597573) (lf 3342663) (lf 1597573) (lf 1597573)) (node (lf 864779649745649808) (lf 1117010364392734806) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115221553312) (lf 1116994970223247418) (lf 106115221553312) (lf 106115221553312)) (node (lf 8634112179769926238370) (lf 7453223277486374420500) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112710479093893) (lf 3252619) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416491657) (lf 918839882200645656) (lf 12416491657) (lf 12416491657)) (node (lf 1613961) (lf 1035945569556414550) (lf 1613961) (lf 1613961)) (node (lf 131407411962027) (lf 7674593220167616217120) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12013756563) (lf 85770967580700) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 1026906484464451612) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192783) (lf 6125039683181291503624) (lf 62128917192783) (lf 62128917192783)) (lf 8121032761)) (node (node (lf 120409073868947) (lf 1116992772206690358) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772813337) (lf 981883682330198068) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843413) (lf 6272586616372495335436) (lf 1843413) (lf 1843413)) (lf 3440925))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (node (lf 15235080355) (lf 1117015860944044039) (lf 15235080355) (lf 15235080355)) (node (lf 55531042086981) (lf 9150548936441364922432) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616135) (lf 8560117993903508357140) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 81605370723245044590002182) (lf 94567328481304) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58826892337187) (lf 116555749425176) (lf 58826892337187) (lf 58826892337187)) (node (lf 120410282221763) (lf 1053965465624068192) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411994831) (lf 828753595062485030) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 954848892909928580) (lf 1008900883859898412) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11879686289) (lf 7527136367765052981292) (lf 11879686289) (lf 11879686289)) (node (lf 6107603027) (lf 7305658325498614562824) (lf 6107603027) (lf 6107603027)) (lf 3162371)) (node (node (lf 88521223397525) (lf 102263910432826) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526453) (lf 9150422830154240180278) (lf 12953526453) (lf 12953526453)) (node (lf 122060489244826) (lf 8781415867995595816972) (lf 122060489244826) (lf 122060489244826)) (lf 3162411))) (node (node (node (lf 581639) (lf 3277151) (lf 581639) (lf 581639)) (node (lf 15369412773) (lf 136347495825419) (lf 15369412773) (lf 15369412773)) (node (lf 15369543813) (lf 954875278705459276) (lf 15369543813) (lf 15369543813)) (node (lf 135805189808295) (lf 747680005676646422) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1140957193) (lf 117657073008664) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131685) (lf 774704905331245084) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920055308) (lf 630578718783406088) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 974947) (lf 7305739412282139934768) (lf 974947) (lf 974947))) (node (node (lf 819742003734659206) (lf 963869285364187188) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550824083) (lf 1008900882047959084) (lf 12550824083) (lf 12550824083)) (node (lf 1531270608053633044) (lf 7674638242969750470664) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260681)) (node (node (lf 2080595991) (lf 1026926274868150283) (lf 2080595991) (lf 2080595991)) (node (lf 1532077) (lf 9150548930943806783542) (lf 1532077) (lf 1532077)) (node (lf 15101321375) (lf 6493929535256949604372) (lf 15101321375) (lf 15101321375)) (lf 3391797)))) (node (node (node (node (lf 548871) (lf 3309887) (lf 548871) (lf 548871)) (node (lf 35736342700049) (lf 116557293158484) (lf 35736342700049) (lf 35736342700049)) (node (lf 1581121) (lf 963872582355566650) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 6125039689778361270292) (lf 7181475939) (lf 7181475939))) (node (node (lf 1400971) (lf 3162479) (lf 1400971) (lf 1400971)) (node (lf 12416508069) (lf 98963563118616) (lf 12416508069) (lf 12416508069)) (node (lf 1630405) (lf 9150611997831264501844) (lf 1630405) (lf 1630405)) (node (lf 1908967) (lf 747682204699901978) (lf 1908967) (lf 1908967))) (node (node (lf 7674638256168252833928) (lf 819740903416971292) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449485359) (lf 9150449837458353291292) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 675614715057192968) (lf 7449862223) (lf 7449862223)) (lf 7986667575)) (node (node (lf 32437673631771) (lf 864791193341919286) (lf 32437673631771) (lf 32437673631771)) (node (lf 101717107859607) (lf 8265006135112823734324) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631447) (lf 8191020978444014092300) (lf 122609976631447) (lf 122609976631447)) (lf 3293463))) (node (node (node (lf 1597579) (lf 3260747) (lf 1597579) (lf 1597579)) (node (lf 1008911880453062800) (lf 119855828041818) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5033746499) (lf 7896161332227578953792) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727339076) (lf 6789167512429386874900) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 7527046280383705464964) (lf 3449251) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15637881009) (lf 1008911876090232856) (lf 15637881009) (lf 15637881009)) (node (lf 15638077577) (lf 1117010363386036310) (lf 15638077577) (lf 15638077577)) (node (lf 130857656139946) (lf 891800691847708704) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 29139004497941) (lf 1116978477548142603) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416605713) (lf 1053928082228723740) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396716473473078771728) (lf 720650711330979848) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16577847519)) (node (node (lf 8043618171440365453450) (lf 864793392365174842) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 66524279136281) (lf 9150593965840568942644) (lf 66524279136281) (lf 66524279136281)) (node (lf 136354475983060) (lf 7453178237092054122508) (lf 136354475983060) (lf 136354475983060)) (lf 3244321))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 1035953267949748324) (lf 1351717) (lf 1351717)) (node (lf 11953940565910645915652) (lf 8412724209487914467392) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 61029808136231) (lf 6272586621870053474326) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 100064886702104) (lf 1433745) (lf 1433745)) (node (lf 58827831861283) (lf 1117010363385823256) (lf 58827831861283) (lf 58827831861283)) (node (lf 129207314768067) (lf 9150639028225121796196) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040911023) (lf 7674674288259443916838) (lf 16040911023) (lf 16040911023))) (node (node (lf 954862087519248516) (lf 94567329038380) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3691421747) (lf 7896125292435443646508) (lf 3691421747) (lf 3691421747)) (node (lf 14698586323) (lf 8781397851398063046664) (lf 14698586323) (lf 14698586323)) (lf 3227907)) (node (node (lf 10537361557) (lf 918839882200645639) (lf 10537361557) (lf 10537361557)) (node (lf 1531963) (lf 8265006136212335362102) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 8781442889593360089100) (lf 1826911) (lf 1826911)) (lf 3309867))) (node (node (node (lf 1630343) (lf 3375461) (lf 1630343) (lf 1630343)) (node (lf 8412526040113556504708) (lf 837755296490422296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182341) (lf 1008918474234003532) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076843046387410583718) (lf 828744798969462806) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2214731785) (lf 123151744958475) (lf 2214731785) (lf 2214731785)) (node (lf 1351106279510458404) (lf 8412526031313100505116) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724033677) (lf 5534689829625983565832) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 8560199074089963962416) (lf 811059) (lf 811059))) (node (node (lf 7896026205551422750854) (lf 981883684142137396) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1387139475112869908) (lf 1053936878321745964) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 117112149942421) (lf 891787497708175368) (lf 117112149942421) (lf 117112149942421)) (lf 3195149)) (node (node (lf 6375596055) (lf 105562176880704) (lf 6375596055) (lf 6375596055)) (node (lf 1581213) (lf 9150593966940080570422) (lf 1581213) (lf 1581213)) (node (lf 14967070879) (lf 7305586274501646270484) (lf 14967070879) (lf 14967070879)) (lf 3522869)))) (node (node (node (node (lf 286739) (lf 3195205) (lf 286739) (lf 286739)) (node (lf 87046201075363972919820304) (lf 1117009265149542484) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362592305) (lf 8486511182484352008250) (lf 4362592305) (lf 4362592305)) (node (lf 15772459235) (lf 720657308400746516) (lf 15772459235) (lf 15772459235))) (node (node (lf 42334217805837) (lf 3309935) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879637129) (lf 1026920777309929496) (lf 11879637129) (lf 11879637129)) (node (lf 15638077639) (lf 9150639019429028773972) (lf 15638077639) (lf 15638077639)) (node (lf 1925227) (lf 765696603209416730) (lf 1925227) (lf 1925227))) (node (node (lf 1812127763) (lf 864776899690758172) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 954848890426392604) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 8781325793804024987656) (lf 16040730831) (lf 16040730831)) (lf 2023655)) (node (node (lf 50031738724379) (lf 1008906378532012043) (lf 50031738724379) (lf 50031738724379)) (node (lf 828762948696850582) (lf 9150449850652492824628) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 135804116066455) (lf 6051207673089068548108) (lf 135804116066455) (lf 135804116066455)) (lf 3522841))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 1026943869403299936) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 954868681635692608) (lf 15235326147) (lf 15235326147)) (node (lf 125909316706469) (lf 6789194534027151147028) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (node (lf 1044936280432230564) (lf 105560632983576) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 50033081294923) (lf 9150612001129799385178) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856929871) (lf 765702100767555620) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 46732801187861) (lf 837764092583575563) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124835161333678124) (lf 810742498443296812) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15101206735) (lf 6493992579054663139336) (lf 15101206735) (lf 15101206735)) (lf 1949918)) (node (node (lf 18143888236557) (lf 981886979388424203) (lf 18143888236557) (lf 18143888236557)) (node (lf 66524816023577) (lf 1035926877858742324) (lf 66524816023577) (lf 66524816023577)) (node (lf 1558297154224275530) (lf 7305631306099873546252) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3359067) (lf 11074117765) (lf 11074117765)) (node (lf 55528894341157) (lf 1117018061242564708) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 1026926275673751616) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777063) (lf 720658407912374294) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695883) (lf 105562176487448) (lf 1695883) (lf 1695883)) (node (lf 129205167038635) (lf 125351842578456) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058124478159274122) (lf 1117021358502314090) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856913457) (lf 891803990382592038) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 47832446984211) (lf 819754097556504628) (lf 47832446984211) (lf 47832446984211)) (node (lf 12282405043) (lf 8265096202707324796972) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 7305676339897124077576) (lf 14430134419) (lf 14430134419)) (lf 3318163)) (node (node (lf 10805813389) (lf 954868683447631936) (lf 10805813389) (lf 10805813389)) (node (lf 1414164371814629418) (lf 864791191529979958) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105784551419033653416149022) (lf 8191183108030599725068) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522861))) (node (node (node (lf 1188959098322862084) (lf 3506533) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144912192639614982) (lf 1116978477548142616) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687948871) (lf 9150611993433217990732) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243941) (lf 891795194289569814) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5436088337) (lf 126452897726488) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292645) (lf 8264961085922410414108) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713499443340) (lf 6493920521460625080328) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023635) (lf 8781532985775163473976) (lf 2023635) (lf 2023635))) (node (node (lf 18143619768329) (lf 1035926879670681652) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416622741) (lf 7896026217641687826484) (lf 12416622741) (lf 12416622741)) (node (lf 52232641470535) (lf 5682263784414951669772) (lf 52232641470535) (lf 52232641470535)) (lf 3326221)) (node (node (lf 14966595743) (lf 1116998269764829248) (lf 14966595743) (lf 14966595743)) (node (lf 864793395117523100) (lf 9150620988537844842550) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 1843297) (lf 8559964871516177481748) (lf 1843297) (lf 1843297)) (lf 3277113)))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (node (lf 123708011454623) (lf 1035945571099918422) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953526449) (lf 9150611983537613340730) (lf 12953526449) (lf 12953526449)) (node (lf 15504007363) (lf 8560009907512451268628) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017453136398098442) (lf 3424627) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15637733513) (lf 954865381221548056) (lf 15637733513) (lf 15637733513)) (node (lf 15637995657) (lf 1008923971792142422) (lf 15637995657) (lf 15637995657)) (node (lf 1630363545429098538) (lf 7453277323980437848090) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14161191059) (lf 981870490002604060) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 9150548916650155622428) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 6493947543058389352456) (lf 14966972615) (lf 14966972615)) (lf 16577781943)) (node (node (lf 85232590957989897410068490) (lf 1035927979182309430) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1107986675685179542) (lf 954862084565925940) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16711868629) (lf 6789077436038792790028) (lf 16711868629) (lf 16711868629)) (lf 3277083))) (node (node (node (lf 2483101701) (lf 3293521) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 1053965467167572064) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 8412679173491640680512) (lf 14161633475) (lf 14161633475)) (node (lf 1044961022799544484) (lf 7305739396888977145876) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 647179) (lf 136348770959367) (lf 647179) (lf 647179)) (node (lf 1044936280432214152) (lf 1026932871938015256) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 58829979623499) (lf 1026943867859796064) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503521126143666798638) (lf 6789167522324991524902) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 117110136283283) (lf 954857688331354156) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124835161333661712) (lf 9150404810258172526636) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15101206673) (lf 6272640657369000624136) (lf 15101206673) (lf 15101206673)) (lf 991297)) (node (node (lf 1279039888305635348) (lf 1035930178205564986) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 136901614297269) (lf 1116991671688364084) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245066955) (lf 747674508118507532) (lf 122610245066955) (lf 122610245066955)) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3490139) (lf 13221798021) (lf 13221798021)) (node (lf 15369281699) (lf 1117019160754192486) (lf 15369281699) (lf 15369281699)) (node (lf 15369609413) (lf 1053947873438023744) (lf 15369609413) (lf 15369609413)) (node (lf 127008828350631) (lf 6493992586751244533782) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695903) (lf 116557292929048) (lf 1695903) (lf 1695903)) (node (lf 8633913991695816810634) (lf 128650377510936) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 42336231399437) (lf 6124949611188743929864) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584161873) (lf 8781442906086034505770) (lf 7584161873) (lf 7584161873))) (node (node (lf 84023517546408279781031942) (lf 864790093830291508) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550856883) (lf 9150548925446248644652) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 6789194527430081380360) (lf 1744981) (lf 1744981)) (lf 3514795)) (node (node (lf 2214846491) (lf 981890277923356683) (lf 2214846491) (lf 2214846491)) (node (lf 102816351084699) (lf 954863184077553718) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195735) (lf 5682272796012252938260) (lf 123710025195735) (lf 123710025195735)) (lf 3260721))) (node (node (node (lf 1187977) (lf 3228009) (lf 1187977) (lf 1187977)) (node (lf 15503515811) (lf 1116987273641295896) (lf 15503515811) (lf 15503515811)) (node (lf 12027736550504854511622) (lf 1117004865827897420) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1621357445551800420) (lf 6493974574551758274586) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11879456909) (lf 7516389387) (lf 11879456909) (lf 11879456909)) (node (lf 97318390243469) (lf 7822257242551085383708) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 7453151213295266594824) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 8560199078488010473528) (lf 1728691) (lf 1728691))) (node (node (lf 31338296188949) (lf 98965375549492) (lf 31338296188949) (lf 31338296188949)) (node (lf 34638441930775) (lf 819754095744565300) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419007622332438) (lf 6272559594774731063308) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3260687)) (node (node (lf 999887088878043286) (lf 112159515082828) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 35738356211759) (lf 8265006138411358617658) (lf 35738356211759) (lf 35738356211759)) (node (lf 1585320401457250336) (lf 6125012668180596998164) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3440955))))) (node (node (node (node (node (lf 286725) (lf 3211583) (lf 286725) (lf 286725)) (node (lf 53328528777241) (lf 1008922873824018516) (lf 53328528777241) (lf 53328528777241)) (node (lf 11732417495893935505438) (lf 9150539925943575281722) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123709957996704) (lf 7305604288900155785236) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 614411) (lf 3457387) (lf 614411) (lf 614411)) (node (lf 127005875364007) (lf 1008905279020367896) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023109831) (lf 1008922872280514644) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257893) (lf 6789140494130157486106) (lf 15638257893) (lf 15638257893))) (node (node (lf 11879587985) (lf 774704907143184412) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 8412580074508629049372) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 6272568599774962565128) (lf 7449731147) (lf 7449731147)) (lf 8121147447)) (node (node (lf 10330428896601853558792) (lf 837769595577647158) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104730989123407855638) (lf 9150422829054728552500) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430036119) (lf 7305577262904345001996) (lf 14430036119) (lf 14430036119)) (lf 3162391))) (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 1008894837821505680) (lf 1117010363385823243) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1597507) (lf 8486421113790339317824) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 7674584206371291693076) (lf 1876069) (lf 1876069))) (node (node (lf 112711552966797) (lf 3375481) (lf 112711552966797) (lf 112711552966797)) (node (lf 15637880997) (lf 954868679756480536) (lf 15637880997) (lf 15637880997)) (node (lf 15637979273) (lf 9150621006130030886998) (lf 15637979273) (lf 15637979273)) (node (lf 131407411765419) (lf 7453250305681208459296) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161240211) (lf 85769423388683) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 9150611967044938924060) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 6272613635771236352008) (lf 62128917192781) (lf 62128917192781)) (lf 1693419988264484920)) (node (node (lf 6862900449933387776138) (lf 1116992772475125814) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 66524279136309) (lf 9150566944242804670516) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711950549) (lf 6789095450437302304780) (lf 16711950549) (lf 16711950549)) (lf 3490077))) (node (node (node (lf 4630683653) (lf 3473749) (lf 4630683653) (lf 4630683653)) (node (lf 12013887651) (lf 1117015861950873696) (lf 12013887651) (lf 12013887651)) (node (lf 46734412128261) (lf 8412697187890150195264) (lf 46734412128261) (lf 46734412128261)) (node (lf 61029942616103) (lf 7453367392674450538516) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187979) (lf 98965375057944) (lf 1187979) (lf 1187979)) (node (lf 58827831877675) (lf 1117009263874179096) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206375243971) (lf 9150639026026098540640) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040943823) (lf 7231952430489609371686) (lf 16040943823) (lf 16040943823))) (node (node (lf 954862087519248530) (lf 1026915282369413164) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953460881) (lf 864785693971841068) (lf 12953460881) (lf 12953460881)) (node (lf 6107619411) (lf 7453232278088559411208) (lf 6107619411) (lf 6107619411)) (lf 3187075)) (node (node (lf 88521223397517) (lf 1116994971229945914) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622837) (lf 7527136373262611120182) (lf 16711622837) (lf 16711622837)) (node (lf 122060489179290) (lf 6789194529629104635916) (lf 122060489179290) (lf 122060489179290)) (lf 3195179))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (node (lf 15369281669) (lf 136348770959472) (lf 15369281669) (lf 15369281669)) (node (lf 125908377247941) (lf 9150539935839179931724) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394310) (lf 8191102048734865047574) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214731789) (lf 119852807421963) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131661) (lf 9150359765465805717532) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 7305541231908302716936) (lf 114912724082885) (lf 114912724082885)) (node (lf 974931) (lf 7674674293757002055728) (lf 974931) (lf 974931))) (node (node (lf 963857191810515078) (lf 963869282075574283) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 6863008549520194945170) (lf 9150593961442522431532) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1531270608053633044) (lf 8781442887394336833544) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293449)) (node (node (lf 4228112411) (lf 1026926277485690944) (lf 4228112411) (lf 4228112411)) (node (lf 1532061) (lf 981884781841825846) (lf 1532061) (lf 1532061)) (node (lf 122610245099727) (lf 6789077440436839301140) (lf 122610245099727) (lf 122610245099727)) (lf 3424565)))) (node (node (node (node (lf 155659) (lf 3350935) (lf 155659) (lf 155659)) (node (lf 53330676293657) (lf 116557561593940) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356228145) (lf 9150548933142830039098) (lf 35738356228145) (lf 35738356228145)) (node (lf 7181492323) (lf 6272613642368306118676) (lf 7181492323) (lf 7181492323))) (node (node (lf 1663115) (lf 3244399) (lf 1663115) (lf 1663115)) (node (lf 11208532105) (lf 1116991671687872536) (lf 11208532105) (lf 11208532105)) (node (lf 15637995717) (lf 1035944470044786772) (lf 15637995717) (lf 15637995717)) (node (lf 16712016101) (lf 7453232287984164061210) (lf 16712016101) (lf 16712016101))) (node (node (lf 1204243) (lf 837755296490422283) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 7822338307344378200092) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 7305586267904576503816) (lf 14027448523) (lf 14027448523)) (lf 2040055)) (node (node (lf 50029859676187) (lf 954863185621057590) (lf 50029859676187) (lf 50029859676187)) (node (lf 135802102669479) (lf 8412580087702768582708) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 8559955859918876213260) (lf 118211661586583) (lf 118211661586583)) (lf 3326231))) (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 119856096477274) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 8043735284817523802176) (lf 13356277955) (lf 13356277955)) (node (lf 1603338648727339044) (lf 7674611227969055965204) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 7527046286980976582794) (lf 3506553) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 15637815433) (lf 1026926274868150296) (lf 15637815433) (lf 15637815433)) (node (lf 1908873) (lf 1008926170815397978) (lf 1908873) (lf 1908873)) (node (lf 129207784521898) (lf 6789149506826970382372) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 46731190542357) (lf 1116978478823964700) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446957) (lf 9150638988642703196188) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716473473078755344) (lf 7305631303900850290696) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 16510730462)) (node (node (lf 8043618172539877081226) (lf 954865381221548043) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35737953542169) (lf 8486529193584326639668) (lf 35737953542169) (lf 35737953542169)) (node (lf 1794139) (lf 6272613637970259607564) (lf 1794139) (lf 1794139)) (lf 3277089))) (node (node (node (lf 11074084997) (lf 3408215) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338083) (lf 125351842578443) (lf 29140078338083) (lf 29140078338083)) (node (lf 11953940565911115702276) (lf 1008911877164236864) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 108203214782563847118798886) (lf 6125039690877872898070) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695889) (lf 102258473893899) (lf 1695889) (lf 1695889)) (node (lf 90067113590792198824411146) (lf 1117012562409111576) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 1117018059967430756) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1076488969238724782) (lf 8191183122324250886182) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1237015) (lf 1116987273641295883) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 8265060173910305767468) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 6494019600652427411464) (lf 14295916739) (lf 14295916739)) (lf 3252619)) (node (node (lf 10537361549) (lf 918839886428602432) (lf 10537361549) (lf 10537361549)) (node (lf 34638576115755) (lf 8412580088802280210486) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690034775) (lf 828739301411323916) (lf 53332690034775) (lf 53332690034775)) (lf 3375405))) (node (node (node (lf 1122313) (lf 3391845) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 864776894657298456) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 9150593979034708475980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266164902) (lf 7674674279463350894614) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288473609) (lf 123154631229464) (lf 3288473609) (lf 3288473609)) (node (lf 1351106279510458380) (lf 810733702350274588) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114362968260804) (lf 5682263782215928414216) (lf 114362968260804) (lf 114362968260804)) (node (lf 679987) (lf 891813885987242040) (lf 679987) (lf 679987))) (node (node (lf 18143619768341) (lf 1008905281637974068) (lf 18143619768341) (lf 18143619768341)) (node (lf 1387137825643986964) (lf 9150638997438796218412) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295802005) (lf 909801896486092808) (lf 14295802005) (lf 14295802005)) (lf 3244301)) (node (node (lf 6375858207) (lf 105560632983563) (lf 6375858207) (lf 6375858207)) (node (lf 1482925) (lf 1026920778115612726) (lf 1482925) (lf 1482925)) (node (lf 14967038159) (lf 7453160227091591118868) (lf 14967038159) (lf 14967038159)) (lf 3359031)))) (node (node (node (node (lf 548883) (lf 3227973) (lf 548883) (lf 548883)) (node (lf 87046201075363972919787536) (lf 1008923973335646294) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4362592289) (lf 1008908578629353530) (lf 4362592289) (lf 4362592289)) (node (lf 15369789635) (lf 7305631310497920057364) (lf 15369789635) (lf 15369789635))) (node (node (lf 80999653353768227677749252) (lf 3482023) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637815463) (lf 100063074762776) (lf 15637815463) (lf 15637815463)) (node (lf 14027382921) (lf 1117009263874408532) (lf 14027382921) (lf 14027382921)) (node (lf 61030076604459) (lf 7453250302382673575962) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10134659219) (lf 954848888546885643) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 9150539909450900865052) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 5903651732698609958920) (lf 13893198023) (lf 13893198023)) (lf 2023639)) (node (node (lf 85231410240267290920763402) (lf 1008906381418037302) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1107986675685277862) (lf 918833287546896436) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9076798001593970114710) (lf 6124994649384040972300) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162395))) (node (node (node (lf 1089541) (lf 3211601) (lf 1089541) (lf 1089541)) (node (lf 6644097059) (lf 1026943867054456843) (lf 6644097059) (lf 6644097059)) (node (lf 13624729795) (lf 9150539929242110165056) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 7674638249566820237332) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 385041) (lf 3416479) (lf 385041) (lf 385041)) (node (lf 1044931881714614408) (lf 1116998268757737496) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 58829174317131) (lf 9150621008329054142554) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856897071) (lf 8781415881189735350308) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 83417800140907063963435012) (lf 864785690750451723) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124826914795126800) (lf 9150395803058917769260) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101206733) (lf 738665109840494600) (lf 15101206733) (lf 15101206733)) (lf 16510730462)) (node (node (lf 15944730714125) (lf 981886982677020730) (lf 15944730714125) (lf 15944730714125)) (node (lf 11511056563710617616408) (lf 9150620987438333214772) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1558297154224275482) (lf 7453205258689818394636) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3391835) (lf 13221601413) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 126451354222603) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311491) (lf 9150611986836148224064) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608413863) (lf 7305631311597431685142) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1302663) (lf 105557411430411) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 1117018059967332376) (lf 129204361715875) (lf 129204361715875)) (node (lf 1679437) (lf 5460866824533992112136) (lf 1679437) (lf 1679437)) (node (lf 7584211025) (lf 909818389160509478) (lf 7584211025) (lf 7584211025))) (node (node (lf 84022336846697872777953286) (lf 837768496066019380) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550840499) (lf 954857686519414828) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 7453250292487068925960) (lf 14698569923) (lf 14698569923)) (lf 3326211)) (node (node (lf 10537312397) (lf 963875882433953856) (lf 10537312397) (lf 10537312397)) (node (lf 1414164371814629402) (lf 9150449851752004452406) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12913153249393756454942) (lf 8560117989505461846028) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178801))) (node (node (node (lf 1188963496369373188) (lf 3539301) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10847144912193109417990) (lf 918828887084204056) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12027664488512300269574) (lf 1035940071998275660) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66527500755045) (lf 999881586957074454) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5436219409) (lf 126453166161944) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292621) (lf 819740901605031964) (lf 97318390292621) (lf 97318390292621)) (node (lf 114362968211596) (lf 6789068426640514777096) (lf 114362968211596) (lf 114362968211596)) (node (lf 2023603) (lf 7674737348549831868472) (lf 2023603) (lf 2023603))) (node (node (lf 31338296188951) (lf 1053941278180196404) (lf 31338296188951) (lf 31338296188951)) (node (lf 828761849185206420) (lf 8264961099116549947444) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 65427317907527) (lf 5903624713299868942348) (lf 65427317907527) (lf 65427317907527)) (lf 3162383)) (node (node (lf 10671579287) (lf 1116998268757737483) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244535) (lf 1053942375879884854) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338129) (lf 8781325800401094754324) (lf 6510338129) (lf 6510338129)) (lf 3309881)))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 1138821) (lf 1138821)) (node (lf 123705863938193) (lf 1035945571368353878) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953526433) (lf 1035930176393625658) (lf 12953526433) (lf 12953526433)) (node (lf 15504007331) (lf 6272631656766815633428) (lf 15504007331) (lf 15504007331))) (node (node (lf 112709673787525) (lf 3473779) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416589989) (lf 1008908577555300376) (lf 12416589989) (lf 12416589989)) (node (lf 1712325) (lf 9150593984532266614870) (lf 1712325) (lf 1712325)) (node (lf 1630363545428901930) (lf 8560117997202043240474) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10403111059) (lf 1008892084880637963) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 1008892085954936860) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 693629113566707720) (lf 16040714439) (lf 16040714439)) (lf 16577650871)) (node (node (lf 120407194837147) (lf 100064618741814) (lf 120407194837147) (lf 120407194837147)) (node (lf 1107986125593821334) (lf 9150539922645040398388) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843415) (lf 5903651734897633214476) (lf 1843415) (lf 1843415)) (lf 3293467))) (node (node (node (lf 4630585349) (lf 3342673) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 123154362925152) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 8486466149786613104704) (lf 15235375299) (lf 15235375299)) (node (lf 125909249589412) (lf 7453313349478921994260) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 385055) (lf 85763786211339) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 112157702848536) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 9150612004428334268512) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503521126143398363182) (lf 765703200279183398) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 117108525670533) (lf 963864887586111532) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879702701) (lf 8264979109117012951084) (lf 11879702701) (lf 11879702701)) (node (lf 1008921229322190992) (lf 6494001586253917896712) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 925793)) (node (node (lf 1279039888305635340) (lf 1053944576715079738) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953526455) (lf 8264979114614571089974) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066907) (lf 765688906628022284) (lf 122610245066907) (lf 122610245066907)) (lf 3260711))) (node (node (node (lf 73735) (lf 3539291) (lf 73735) (lf 73735)) (node (lf 12148121765) (lf 128652189499498) (lf 12148121765) (lf 12148121765)) (node (lf 13758931077) (lf 9150639008433912496192) (lf 13758931077) (lf 13758931077)) (node (lf 135805726941383) (lf 7674584207470803320854) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695919) (lf 116553869885451) (lf 1695919) (lf 1695919)) (node (lf 8633913990596238000266) (lf 1117021358502264856) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388872717) (lf 6272523563778688778248) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584161841) (lf 8781478934883053535274) (lf 7584161841) (lf 7584161841))) (node (node (lf 100615985488019) (lf 918833289358835764) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388643) (lf 981879284283686956) (lf 12282388643) (lf 12282388643)) (node (lf 46734814781461) (lf 792708305369038856) (lf 46734814781461) (lf 46734814781461)) (lf 3178761)) (node (node (lf 2214846487) (lf 981890281211904064) (lf 2214846487) (lf 2214846487)) (node (lf 102816283967642) (lf 9150539923744552026166) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101321435) (lf 5903633724897170210836) (lf 15101321435) (lf 15101321435)) (lf 3309873))) (node (node (node (lf 1138699) (lf 3309929) (lf 1138699) (lf 1138699)) (node (lf 12282355879) (lf 819754091852234776) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821735768159698950) (lf 963886876006727764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621361843598311524) (lf 6789122479731647971354) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 14026940557) (lf 9329049624) (lf 14026940557) (lf 14026940557)) (node (lf 11879686285) (lf 8412553052910864777244) (lf 11879686285) (lf 11879686285)) (node (lf 6376005711) (lf 8559955857719852957704) (lf 6376005711) (lf 6376005711)) (node (lf 135255098540210) (lf 8191291218610912624696) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 31337759285257) (lf 1116991672695062580) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772698647) (lf 9150404814656219037748) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038389123694614) (lf 6493920523659648335884) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3293455)) (node (node (lf 1318945) (lf 1117004865827602443) (lf 1318945) (lf 1318945)) (node (lf 34638576148527) (lf 864793390553235514) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321425) (lf 6272586620770541846548) (lf 15101321425) (lf 15101321425)) (lf 3473723))))))
set_option maxRecDepth 524288 in
private def p36349 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18041134ff38c0208a2244c06d09112036433880c9f1b03bc0bc8f8c8f833fcc3e0505386fe3e327c0c31503ce0f447c0840b0f7a229440450518dea1cca417c80f105d1e5e4598796a09f022c0fc9046a09b07cc0704fd38a4240aa7bdcfd305a53c660468f18818b031436d8f7a84e7018c1394fdf8bae03147ef8864a0971814113477d8efa0312824c10b0a220382823c10b208b144c07050438f72026a820c34101c140fe02f8f9ca07b1b6c2954fa780da3e9a81dc413042140e60428fc6a06f206c3af5035913621e2819c5f70a591de606288290ef1404e21690129f4b3e940625031861e3e02817c81d105322d4414502d811a0c6c07044d3811e134a7d3c58702cd1dde02f80c50eee22cc3af8075000e3e0a40fc0c51f4e05623bdc0c50eee1dec45988a50ebe207c039800908ed409e06287770ef622cc452875f103e409c23b44d5811e1352815c06b063a0382811c1e70106408a814c05f204f002403a502587063e32811c11507063f1a810c0390135407e07785030e9d407627d805f085a11e280cc05f08f11d8e3b188a50fb6406280dc8350a55406620a833a8f031e040625017818a1ddc459875f00e9405602f817502b1404e34b84c2a02317e478f500f9f9620e23a7c05f0e9d403617283329fcb05d47f24ff78eee03127bdcf7b06753e0e7c18272916f3fdc062489b916e226c378500380be400a805cfcb0fb540267bc8078a00f03b4802c05f00f1400e01e8070a00305d407683091f193ffe3a182129ffb017c01f80729ff7104c19d4ff98bf214b27c6c05f1f5e219c3e08271002a001c7c64faf80be1d9c3c68fae9f4b3e9413b4ff78efa202e449880a9f2303147c882168e97006c062874b0e911f3643387cc9feb01a40fd858502cd205e4528816904b203c4124ff390ce1e7a7f8cf6f1fb11ee63dc80c49fdf1de4062475187a203143a881969e3f03142968f1f0eed1e0e01d805f01da06cc0398783026d3fb67e682109fd7017c072809700e63fa67e5876e859f0f441674fe7810a0b3a3fdc8b70ff53f9602f80ed03be08440ab8fab0f593f8e41f880f0ee93f863e688670ee53f7e449877c8ebb1d744244857916e215a455c8ad11551dfe3bf80c4908722dc4214fdd869e0db27edc34f07ad3f661a7836a9eef03ec7bb47838f0622d43b04fd78a2a03823acc0f90eb13f561688fd3818a1d2c3e347c591661f127e8c2350c9a09e27e7c8a50f793f363d68fcb914a1d8a7e4c17504213f1e03080c51f4e05723fcc8b90ff13f163e387d9066d1db645a876c9efb3df419b4fc38c5e3e1e3788f8710d93f0645a87c69f4b3e943de4fb780c63eda7dfc1dd036a3e8606280990f731ddc459876a8eb3022402580a88eab209406287590f011d1e3dc87c10e8e1d543af88231f413ef63bd80c48e9f03143bb877b0e8e1d3c3af881f1f433e8403a4fbb914a207a7dcc7c110ce208a7dbc23504e53ed6216857908fd3ece0848fb18c0a08aa3c4c06101de05e406287770ef61d1c3a7875f0f123ebe038800502ad1f6645a87d89f5b023c28780e09f473e8c0624fab914a1e227d4c0f308323dfa7d3c7891f4b22943bd4fa38efa3ccc0ab47df8eaa1f7a7d0c00908f13dde04481d11eed1e1e45987869f3f018401e80ed02ea3e760388f79818a3de43af479d91261e727c4cf890f713e6e0f281569f3310641994f9791661ee23ccc8b50f31206e459881a9f2b03143a8c7990e9722d43bc400d83321e643ce874b0ea21de441680c5001a12fa7c9c7ab04253e467bc87aa8357022c0d54f8f822e05923c5c78b11261efa7c6c15700e23e2e3c38f8991661d7a7c3c8b911313cb60478f2c9f0b1d543e04883916e220a7c1c7c1018a1d543bf41af811606ba7c0c23504e106be08f81ae9eff0ccc7bec0c51ef71f5c7bcc8b30eed3dde02980a89eeb15bc0a44f6b811606ba122cf6b0ff1090e12182450dfd1d763ae88ae9ee7028c27b4f71832a06f27b7c8a90fcb22dc3f24f6d9e5e00d23f7c8b90fdd3dae45c87e29ed315142b1438782a60e1a44ec89d0de13d9e3d28845915a211242ac85511721e8a7b2c70f0e611d6e2db88570eb6213c2bd47938eba1e4a7b1c85d10d620027b0c8411ebf22e442a4f5d8b6e3d6e3788859115a22727acc841109b22e44264f5786da3d563f5875d1092158a7a9c36d1ea31e943f3c8ad0fcd3d3e39c8b689e9b151c2db4f4b805e00c43124f4984920c8c16d4f478e1a054c2bd4f4586420b6a7a1c46709dd3d06224801b102622cc3a24f3f8a86158217cc23b05f20b6263cc51d18f13cf62c9858b02513cee1b9811b02853c7621b8f1c98f3160c7944c75811e145c21b84d498e331c4639cc730cea19ec63c4c7398fa19dc63b4c7198ea31cc33c8c709e7314740fd85930be5201645988049e6f033c06e82269e6b2084799c8930f153cc606a80d900693cbe11e823f0dfd3cb628c84d48ab704742ad4f2b8a263ca60fa85f29e4f04040f9822690c322cc430422d822e0512114c22d019608a2792c4211e47041c1a44f218a52206c78fc8b310693c760478517099d3c6e13286409e330c8c16e4f1784820b6278ac4bd0d3d21be45b886e9e2712f42dd4f118cc63c2a29ac5350a7a0382787c12703513c362a7855100693c2e120832105113c262e78f078a8e16d2782c32f05d9) (ReplayFast.packedGroup 6 0x21c4442514581fe02b28a1c6f30c7545063f6836a8dd7210c437862d0dd6158289fc54d0ae144f638f8398a2770d541bb513988ce18fa89bc2451fb944d642287fca267185435551318992170a897c619006944b60418087221a1514895c859225321142b1512788ba13da892c44b2247205441b51218c32185c01a51158dea170a10dc21f0436038252dc1ff0c0d295e19782ee9477295c88a8a3b0b56296a88fc135038144763fc87a2a2370b5435651198c2a18ea88bc34f07b1445639f8a56a22708ec16d4a5b8e72296a888c60d0d41443e1e4872aa21b15142dd510b80c6208c7dd8f851f7a00441395109811203ec0705035a06a193a883c057015544161e8840aa2071db440e4dcb81e203940778dcaa20310b487fc47921fb40dc03a504583ea042482248a380c215e44518f3502b943ee1858413080143e601f90f781de01d287ac30b08261dfc4068400a1e700fc23c90f1a06e01ca877c04b015543b618f85150d9d43ae08f90568bcf179c874c5530b85439e0fb811f034d3c3e2df8f0ea1cb17cc871c7170e6143861be8156a1bf07dc0b250dd8826078403850db83d60e0c0ab45dd8aa617742e150d981d6011426f809aa1af069c0d581270b853f1617282331f890bfe17f8f76a0bb188c82e50d58062046c08e84890877196432f86fe887310ec21c86fea1a7021418887b70f020064868c82508ed1d4604283110ea13dee1f881448f6f021418883d11ef51d4e3db8752a19f3e2413950cd807a01da865c41100e143262c38168a18f08c480190c59f1209c2849d09304e9430e28e8488a18306d410850bf89fe21aa85ec02902c942ee39f8a66a1731c5c2f08732a16f00e426f8073216b3fa404c50b383f60592858c31f069142be363872ea15b185431c50ab86861d62826c069209942a606d8224a14f039401c8072a14b0c4c7de50a381fa0bf41a450a187a2079c0cb509f9f9601da84ec61b0d5d426e2148476a13315cc0b3509784e6006423c509586f209da849cfb908f93f367e68212a1230d3c1ea508f89be0262846c74304213ffe7ff8210a11715e40ae4f9390d63e4a80dc86b2035422643386bca10f16140b55085885e1222841c75f200942062b98643091141fe1e68196a0fb3cbc136507b8c6e0aea83cc7570fc5404e32490131f6d41de3249075885211e2839c7170e5d41c61d88a8ca0df147c0704fc5860e3f14168506d906a14a2180c05501f60c04835c1d5015141a67e58072a0cf3f2c8025065a03e1f6a831cf8b00e510d621a84330dfd41860f4886aa09301cc7c58f9aa0871c5c2f0872ea07b1fbc3f15023873a059a7fdcffb0ebd40860ba8f9aa03f3f2c03a50199f0a1d9c03a439d8e3e0e5a1cac3950dee0e7280ac27720273ee423c50018fae3fee402840880f3017c03c400d810e00327fcc08120853e0e0318f829f4b018c7d24fbf81ce3efa7fbc0f720793fae043901e8e8f01943a34f9f83be3e7a7c0c0631f010b3e04282ce9fa303c42944fb589fe3fe245cc30b1ff522d60439012916714342ed48ad862a408a452c0651fa1228e2828fb48f07044c3c148a181023faa44ec06d2091225e0ef9014912b077c800489389fa4062446c081204101d602f807480ef017c03b407380be01ca0cbc083032d09c603182708137020404d42d1810a0b420ccc08303310676041819c88f7019423d447980ca11e204bc081012d130604384c088ef019423b447f80ca11fa23ec06508f9066e041819a84eb018c13a427980c609e213bc06304ed0576030815c82b301840ac415b80c2056a0abc06102ad12fe04384be8133020404c409d81020272169c08505a5130e04384c2910f22b444e487b915a21ea428c8ad10a11fc645687f090e322b4438474d914a1d3243ec8a510f91ed645287b48f0b22943c2486b91663fda3a2c8b30e89209e459888c902322cc41348039022200a3f6c8110fd91f5640887d48f5320443d4479590221e5242ec86b10b9214e4358852909321ac42447a790d61e9a440c897110d20ce44b883290e7225c439475791721d5a41fc8b91101203e407883e9033203c40c486790ce225243fc86710fd1fde43387f68f6f219c3db4865912621923fac8930fe91ebe44987ae8e9322d43a44815916a20523d9c8b50f651bc645186f0913f22843784899913e1bc23abc8990de1006e3ab801a8ea71d4c00d474d8e9a006a3a4c74900351d163a2801a80e303b402f8070a0bf0f440f38311080140c603190309f3704540308f9a9fdb077482f4f49811a3d227a2c08d1e8931e63008c789e77016479d42f9811a0be2267c08f099d02c604480b0815b02240564f1180d63c42268c08f09a10a26035828885c3023417042d9811a0b6216dc08d05b50b7604682dc9e2f023478b42df811a0b7a0b2c06902c905ae034816a82db01a40b640ab811202aa054c089015102be04480ae82d301a40b4416780d2059a787c08b1e1d06a604581a8834f022c0d341ad811606b2785c06b1e1501c67f6807099fb33f40db8ce89f1f01a47c7505f8106044c0d98196a0bb188401a505b8fd21f4e44b87d2a0b31854357505780d207cc0b247bd8f7a229440484089b6f36dc0da81b31b1136de6db81b71c311f6618580f308260cca3e3c7d90f8d3cae3018f2a80f303bc03c48b78ba622dc205505583ea)) (q (ReplayFast.packedGroup 6 0x163c0b6520583960532901c1eb02b9480623680590c7d47fe62c86c318b947f628d86a3087e13428f6c21b0c0d303678a8b9b9102216a444c83f0fc5217638187050e0e1c0437386e50e761ce439e8c0d111221748fe90b917c6310c5108a23194a47c42e685df0bca178c3988c990d9a1b0c2db85b501c232a425984bd18d247b458d8195173547f65f58c9d189e47c42e685e9195e16dc1f68b1f032a47f2606cc0d1982313c39886b10d86331434e83eb16ca0b1c8fec3e1182d303685c8c43194a1cc435886c319521a741f58b5b058e2e6e1f08c0c8c531f8c3f68757116218a43934ac397362b0c538813116252b0e096813515852e6e5448aed025e2e6a8fdc06902ce00a40704f5d86a606547ae51f98b6e215642a81bea3d302548f451f78e2a1cba8fac71f0dfd47ce37386e91ead47c638c873285f3185482c82f90d55479e30991e6a28f18348a3869aa3df1acc307869aa3db14ec05184f2a3d7114c2328034a3d3070c7b38566a3b7015c058509d811e023484e51a38c1a18bc8a0d14110ed26e6044808d0686097c181493d927a26e4867d1a3139537768678074937324f46ee89b90e7e2712726c841109a15ea6eec987217a023c014801f01160fb42d089111366169c4d8814511a2150c0978153238637746f785cd0b62171c4db493da3b616ac49e4d93858e054c7264997825e452a49ed1db07da265c49e85dd12a224bc8df90bd01a6023c044808d0056022c500809523d20b1c53091d1146606546c9909d051147a6044808d011636940ca91d11465476e49e91db2175479e3428638a3cb023c04585c69db31c443954e779de239dc1bf8ed8a3c710b43a551db8bba473e38786930e55265e8e789970e7e268a8e7c93d0b56269a49ec93d0e72268a49ec93d07da473c74085dd217a47448df873901a6023c044808d0056022c4fe8a2f012a06546d28d93058e0a2484e8a5ea37f023c04491e09b471ac439a4d939b4e364c1bf8da29bff227c42485609b3f212444f49459c26380c0da8d80927b1ce44a645dda17a0f246ff85dd23b60fac49983c5126223141a983a1128a24f48f191be928b0fb48dc8941078a24c4462808b120e367c09681951bba054c49f873b0b3225128f1c08f011615042a285c91281478629b84f2a3bf18bc8eec8730fd1476e1e491a31bfd476613083029cfb0d34096836c9c030d341b64d9f8052007c1e281428bbb0f246ff90bd1b3e261c38383a1011e00a400f808d078a23444ab834d07da050c488812d06da1f8c3f5884d10921cec4dc85dd136246e44db85991366054c2a3857b1bc637bc2d88e008bbb023c2b1914b0a8a26cc2ee89b69b3f0fb46cf4da18d7e219c3bf4d9f883e0f246ff91cf0052007c1e2814305c642f40478089011a00ac04591a1058e47647008e7d1b26367c0b788f9118e416413688f304aa36828ecc3c50052007c0a191a101120f446d94e7d85ce0ba40dc8e7d053e39e2700c089011635d417382e91c020a7c6fd51d785d20b946e451d58fca3f6275ccdb905ce3ae28e9c60d0c5d4746047808b0bbe171a8d0c08d234247440da81b71c1d47468d08089011a35f40d98daea39f1ce449451cd8e7229428e5c4bd0d35472625e85b4a373023c04591b892c747244b188c7026a23824b1c12f025a258a8e4c8c1121604c448c51c79bba35cc0da8dde870f1c341c34dff939637fc1f6892f032a28cc4d3808f011646ac2e385c9145217342a0854d142a470c48251c58fd621248a551c38e1a054c097857b1eb2158a8e0c60d058e12f435051bf82623d5a8dec36d23771fb44254dff9bfe0fb449751b98a9a17226ffd1b9237606c40448029003e023404583c5120a050c4c1812d1aea37ec1748dfea37706c40448029003e0234045829f078a24140a18983025a35d470082e71bfd46e61f58950a17b034485e51b78b9a1cca8dad0b9149546ce16383d90d3a46c644087fea17742ec52551af90e618b274cc2c7032a3a628d0c089011a022c6d28e7b037237fa880c503220144a62a291290ff9172e2f485ca9b5302240458db31b513a0639d8739148536ce8d08e15036e36ca6d4cda91d0141a683487aca35b1ce44be51ab811e022c2a985c8a35300e40398fe91119469e39d8970a34b1d0c4dc51a38e7227126d4ce05037236a28d0c1b3036a360a3aac75508ed467e7fe8f8b02ad467602b80aca337091c12486fea3330214183877ea28b45148cbc3f301554656085853ea327452426a5191810e1414435518f862a07bc7de4cd981d203cc66c518d81fa0bdc056518b820e46260fa80e0a30f0c6c17a918584760b628c1cdd7008239128c0c60d0c6145fe26d84d91b0945f639e917b8e823352878d0f108ed45e608480fb1b1545de27e90fd08f93f1634b8fc4a2eb00e426d8098a2e7193423e51718b6212fa8b7c2e7012e3f847f3516d8cc60a228b5c79d0ee202628b4c1e5022a065a8b3c59d02914596807852aa2c741a43b75161822204546ba515f824a3daa8aec7490ec1207e030881ea2b7017401a47bd862208d41c187bd04f1456618383330f8e3f9a8abc30704660b9416851558a16191423c51538db60cea8a8c1f7023e05b28a7c0fd01594536305862ea297150c2b14fc38c163f0a8a4c5530b89053608c81a6828f0534010814685f30c8c17c51478c5a) (q (ReplayFast.packedGroup 6 0x21488b52958a420c8c070529384aa0bc2948c693221d4a3e344872aa51b0d741cb468b87921a2c7a3528b8e7e25ea3bdc77b0006004c878528987be0f947a4506b81f641aa943c86b002611da942c1750cdd4a0e07f80aea5030b943ec527f8a360c8c35386cea457254c9155207846a481a93ec5e9229149ee02c814aa4f30ed41d88a80914300e4450516f824e45ba93bc231062a09c2877c0f921dd49d62a685c4a4e707e40a652718856136425f4f4584823d12937c31506f63e92927c181249d49b6024862b089549ae31084c70d55432e0f090caa4d3023c03483930722090c37f843f0069499e11c82889e3f0c2c07b86e11e3d499602b80a8a4c7020c08a81e50e9549867dd8476a4bf0fac11252238c9a488a3dac76f0f6a095a92ec1c70155496e3dd8272a4b3177c30352578bfe16bc2f952558b8206a2929c1df01e6207a8cccfe70f9a46623aec5450eb949460f6857902b1493e0768072948f291c4f0523b83be03b491d524b8372492a926c085046a1d22925c0e70131492631c92418df215c244ac383112948ee0ba8fcd00e543fe3af8072a04b0bac04d4fbf86f23e927dbc06d00d21be437985969d07212c3f683709caf2174393475d8eba158272ac2351f05393e1878fb69c9b03b401c90489be31b0c3984db58e324902523c73d148d28fe5238739147d36ae3938757114d282e4108fbb1e663ef4007815893af184c31d49a981063efa4c7c8290f7519be18a90248cd719bc379866a9313004c23f495992b23a0c0db8db492b306e40d98daa91bb1e1c0ab48d58e762402053c0a709ed2326118922c90d310b425f48538e761d0c4fa474781ae0324115895881b31a4c2d180d88bfb0f0c2fe40d98b5203646f8856502a6214c0bc80d722ce03241158027003a1d1c434924b131d21a63a189890e260ef492088d48e8f009c00e924b132515968b3923a81b3214c06b9167019237c411580d90a4601b403388690e8e05ec2d484b111ba110c4d4870d0a8639342b2474781e201b403580691cb2395c72784fd0c921d1c4a988c904e5254e00c800721fd21a606c885301e2035c8b380c91be208ac036806b00d221a472c8e571c9e13f4324874704ee232618a8e5490d3035c06488c890a7035c8b380c91be208ac06c852300da01a403388691a061c3c4d4872b0b5212c446e84430a86492403480671a2601b4687806b1a0a19241bc870d141615ec33688530c12227c1c08d0c90d3035c8b380c91be208ac035806710d2054c4d489d71a4921a606b9167019237c41158027003a4934387872b078e0f0c4a985a9131e0524434524d81ae459c0648df1119308ac013801d119216a4925c3bd02920f0c4ac5249878623226f8d1671be1491e01f8073089648fe40a876092b301a40338958a47b1d7c40d8476a473440c04c51678d26394a8a0c80f1eb314a450ec73f0a55282e4cd8a0b143a150c0a98f58a1e71c4c1e0872a9e8f1c3c3954e538e1e443a1dec713077a48f26f9c42921e537be83c836a9bd745048a64cf3a0160cda4acc17f12b233cc67b8d0b82ee33b2679c06900ce05f44b2c16f1a152566034817f00ce340c67881731a5505fe0bf818102ea05ec6f3417f82fe384c0bc8dde82ff05c40bf8e528e5309e43c5815c8bfb1c4c39540d98e1e473c394910f1be217f406c91cf07861c3c394910f078e23244ac820f12de33cc2d4896499e701ac0348067004e0074682816f02a633cc8b38a1692b3473c1e3870f0e52443c4ac83c30bfa232406c806b00ce009c00e85a9029223740988cf312cb01a40338027003a052446e813119da0e0c67c48c99326083c4c445fd81b2035c064870f239e1ca4887822b07860f1c46485a30b5217f44b248c980ce01ac69280691a0623244ebc3831a5903668e7870f0e52443c6f891cf0e520f1c387910f078616a406c89650b4617f24e8c7e506d92596503874313a117f6013801d0292035c064822b0bfa21a609889d68bfb25944b789530a8617f44348f4693af01ac0348ddf1c1a38541c1923881b3009c00e91cf078e16a40a480d701921c3c394910f04560364036806901da168c91f8df102ea05ec4eb8ded1be6127c29f85f31bd6135c01f910100ea37bc3b085c109d21db46b991c7013148fe6f8806d00d601a40ba817b1bc237b43248df49be348fc47549d782ea05ec6f849a9942e083c4eb48d593ae23544ac89a9248b04c433f9243a3763f72920c06b00d20d741cf48dd91ba281c10789d0a47f1d0c46a4f598af63d642b0523d80d601a41aa839aa477285c3a189d6a473264c3a18988a46f01b403592358c2619b2434c84d10d148ce035806907291ece2a1867f1eb23d1a33fc13122950966118881d10461ecc7c2887f04b209d41d3867ea4631d944108477001201ca87dc1e121f548be32d86fea45b0c247c1505382f2414a915c74704e548a617083e505b5489e0fb8fa6a44b08c4911c31704e54886294901fa03e20e290fc817105529a653a8a6f076229a290ec4eb243710c426752198e321cc28b7c5bf1ed51e7e1e882e70f3e065c002801522dd1e7e3cf879d0f9a1dc41678007012d485e207833aa42b16c40ce521383de0c64205516f860e45ba908c1e5022a0572907c06103da1dfa906c0fb038e02a2905c43f0dfd48262e08f1ca40f0c3c13c458f8246) (ReplayFast.packedGroup 6 0x1d0457053fd87620ecc55a53fb8cee19ec5da52dd8e724b725b9c739177129fe3908a7f076a0eb45b953f985d622829fbc3af18b54fd663083af15c14fce26c9220a7df4d9c9f753f18c1a1a6a9f7ca7f172a0ea45bf53ed897a31aa9f5c5450a8632629f4c60d277d4f9e1a693a8968f1cf439c8b46a7cb0eb455a53e38a8a150c61c53e18e724f7e39e8c34a7bb2dc412a8bbca2f745ec62f53db93ea4f663a08a62a76b20a441b53178c1a09541a693b494b706142e68a5aa0f31c3483c9316a7af2e549eac74117794f4e61b8741192d4f462f187349e2715142a38c808a6714ec29980e097372e6c7894a95952a2de41d68a88a30346041b545b98d362e6c2dc53cf8dc23df29dfc707277d4f3622a8570a797096c13180348c3b1c74141861d090219b29e4ccbf278f1cfc66753c59fc614a29e1c8110ed54f06372862ea3330c1c8cc53bf869a0e9c3ab8dff0c52229c1b5862b0e4d37be1a683a71bdd4e4e9c987e2a77b0d349ddc3a5237940f681e836c8eb7151c3ad5181a3ba46029dcc3c72665213e1b6884f0af54ede3be88650ba94ed63ab886d23a54e8e95193a30be541e61a69078a7670d341d2813106d94ec61a6870d110d4ebe306869ca75b09549d5c2f120b60dc29d4c25523454e9e3f28790a74b0f1c8e753a39eca148495153a18a3217ca96dc51b24161352298c53125b54e7e5cd869aa0df01b4837539d84aa4c7221cc4390911321e3a08c869eaf0d342a28f56a733037c1919398a73714842f95399a1c617cc39a5397824605a29cac7150e614e4e7af85b6a72347ac31c538f88ca18f28dec13123794e3625b869aa71714642685389a6e62eb29b8c73b26e14e1e0988f68a7031c6c9c0536184764d829c2c6130c794e0e38e9381890a19b29bfc8a90e4d3d8625e8f60a6fb099c320537b971a0eac5bb537988ba4da63488638a6c70094052846b25d929fe9b38a7f15060eac5475353a6a64d8a9b3d36526d24d9a9bbc16707294dd639d897ea637146428d931aa6e71cfc5de53718e722eaa9b7c60f0d661a725bac7070e0a2dd230cc0cf0be50d8e1b183650069092e30c824aa6db1c1c3828bc8a6d30ec49b4536b8e2e1cca9b4c3a3075e2a629b3cbd7074a2ada9b2c3a707660ec454852eda5da13d29b1cbed074631429b0c31b05b54d7e133863c8883110401a535d8a421cc29adc43109a14d661d383b315254d5e3418ed8a6ab1c7414186130d0e19a29a9c3a707622f329a8c7590961213e3f2884ea69f014c054534d82ca165a0dec20703794d2e04a8f52a6931bb41b753478e3a187e30f86fe952b0e9c1d98a94a68b1d6427b4f53869a04b41d28f5303814d0e30c825d0c750d2e1a5836c90f70dec442887b0c9d4d062a6805d267f01642b8533d8e7a30ca99dc6f70cd936ae2a38daaa6730d741ef53378a8a4cd62a18c9aa66719cc7a35331875e29f2997c86710454cb609885628dd71114375530985064c22995c0fb01514ca62bc8d8ca64f146c39a532590fe208a980d30110e94c8e1a69079255d4c86307931f869a1c2c3ab512f8c8218ec235912ea63b0d341b553058e3a4c128ded1bd0cfd4c6e387872ea6330d341d1836aa62f0d341d1825506d54c561d086730e554c4e02a80b0a6230d341d3836aa41710f4905530f86da4c043f5530d812a138a985c51b01c14c2638e928ca60f47741b75305850619b2981c6ef0acd4c064248568a5ff10fc31252fd826a11142b452fb8ab206942e252f98a1e1342955c13525554bde2228f3ea5eb10dc28b84d0a5e7447494b52f1826a44b2977c7170dfd2f067ee836d069a2f02976c4d50a1e13da975c03109a94ba61df8394a5cf116c0a18570a5cb3d8c1ec52e3832a445a970d2e10e7e1ce464452e1990e1cec64b4c4f989e1d0439e87431991313e970873b0e72313a970cc610e7e314296fc3b1074e2f3a96ec73d18b94b6e29c80e0a5b30a0c1cb52d7887e135296ac24521214b4e2b3884910e919c638a86708493092411d863aa5a311748f352cf8c261a1c33352cd91521f94421836d25971bbc2b152c98a6e181a741ce830ac54b1e1308640a58b0aec17a82b8a587156c37f52c18aaa1bfa7b0c545221a3d842b052bf826a04c453752bd81ee406a95dd117048a3f6295cc34f1b3d4ade44388850d414ad695a87410e862eaa95acb8d25671cfc5c952b188ba18fa957c3a31c014ab629c845f88be13da955c7ed1c014aa65988135192d4a9e0f880e0a54b090419082e0a5471c3c39952a18232052a918c6751bd5488607892208f3f0c2c3cf475183ce1d423dbc1e70f6d432e0c090caa42f03c491851d78616485a75cd1d71d71454e07b9152a31f018c8c747bd83d61ef28bbc0f122ed3e660798f98914707b445151058622441286ac51f21a93e361848f8c9fef14047fb52898df64a22812c04320494936031924ca42b07a490a51738a1645ca847c0eb211d470e2a191c2a1c307ac87050b781d642da167c311059d3ed607a8fb4917303cc45c48b58a0622d2459c1ef1165229618988a48f0705ec3c1527189f649c294fc1f924a9492e020924aa53b07cc0b35227823e489a66cc0ef19b14a6e33a914ca2db0c948b6514581fe451286fc11f21bd2236072888ca2df07e48b74f0f83f23c3a7a4c6a51e913c5e1908f16a533193491552978106)))) (q (q (ReplayFast.packedGroup 6 0x1712a67c37b299153360dc8da6a9973bbc3248ec4a9930c5413b54138dea504aa63c649290d4056324831520293ee67dc8e4ea98b1a9c16d52998a164a62a61c2e909ba29daa60c0e500e952fe36785210e6552f619182e0a9770a0c15a4dfd9bfa361a6d8cdb11af5385e14a949a9bfb385c0da8e069b6337f40da8e0c9b4f36c40d98da6a97329544a882551305248e491894705d246823dac04305d61ed481254b78f5e1f72a5ac02f028552ce08a8158a96304540cc54afa3360b62a56c5190b82486aa55c5af0bad52a62d785192435529e0ef817500e152962d781a8a017402c1994f9186163e42a51c42d0a0611e2a50c12302d9527e25e8e08a6b7143c9ad549d812a29f21ebc35307ad51061d38a8c9a1707ec0b54cf582fa342a51cca39288233d2685c1ff02fe342c4b2549b871a1092a4cc0850106369231ac6351665031618680c4a2b308cc1729158a92f2bdc39c8af8a92b05bc0bb8d80a9270c1c19d4d979b2e0dec6ce5491a9223b241c18eeea9230dfc1be8ed4a91f20643ba542d823e50b2a46c04d0291522e080822aa913145c21b848884b3192412c8478a90f442c23c94858026520e00c8f82a8ef184ca3b525b8a1a1b02926d24d24b551fe2ef85c4a8fb045c0b449d1826227425a2c1351c0129de53b8b4516a533ce1df8396969f03bc6798074969b0c949334b4b869a0e9c8de4b458e722d4259cc4fb0a552cce02e826c94ef4ccc1e48b4514ee2d342d0947e94ef4ccc1d0947d16662d3c5a58543078629dc59c94818262054c1a6870d06da1f8c387884d236e15ea5a7d4810b4e2d3aa40d33307921d0c5a2547d8ce651f43448b52a2870f1c1329142a8ff1d0c5a7547d87d251f22cbd0df0b2d51f639e8b44a8f71be42e285c9087e4e2aa3cc519099d450e8a1872aa8ef1a1c31d4f7f81ee13fc7bf547580ba50a2a39c5b11d1550ee5fa8c5b07462edaa06c42104494ebe0f881a6a6eb10b42818065010e07943c08fef105e3f043b684bf1fce065404e501780be405a8aec0f7066e14ac40787e0a11700ec08981b301da0664a1d8072a07b13649364fb7811a0c840704e678a0610b423b4ded83da422a523c0ff0a1e13a40558025099d28e60bd81751bc9281e348911891ab1a4430a885384c218ea2b2c6150d59035e10680d70aca1cec51245658aca035e51c80d7236e036206bc20d11aa08349ba8853148e054c50383ed01ad27861a182b690a7083473385cd01b2214c73385cd13c203646f64e6794721cca6f6c20d0e7626926f0c7430419377e3b28072947f205c2254a39841a1cec51c4a3d8d4e1342495c2552535035e480820d01ae03240348027003a24ac0a18227040e04b46ef4a398e1e28d6106873f14c5285e1be837b1ccd281e39d820d841a28fa4f0c3bf2465264e0b8816f1a6125be1a7875691d7457403a4747869a40f41c4420d80d601a4013801d041a1d1c2d488eb140e473c1e3896f029204c46f047478d2617f43a38992841b08344c988bb8d2617f2106c20d0e8f168c50b815311d508364758693041a25bc344c3c71e8d08361b485a912de009c00e8a07029204c406c85cd1176035c064806d00d601a40338df519da37b4324850914721c44a06866d0d121a2c51a86090c363edc35889e104561d1c51e8a171bbe0f0c2ba81e3041a264c3bb93b1061e22149d7547180da01ac034871d286e1bec1cf540d8c2601b4035940c8d1301b403586890cd551be2149246a8db11848f3521789fa485a8a9c30d22a544160f391049f1b0dfc7c6546582de5192523c853148d1876346861ca04b03a4812546b822e4a72869c1e721a53e8e0308fa2a1eb078487a4a0b80c2282aa34c37b24ed519e185877f0fbe475aa32c1df284d43c60ba92171e66225c00b800521e14d7e1028f6697ef2fdc2d5935ea8c71c543668730a8c3151c0ca85b6a8bf18e49a191eaa8bb04d47ee545b8bca181aa2cc1091fad515e7b88f511fb93d9e2a2812f0ac63d9c7b85455863e462a9afc73917f12f4e39e8bd2a46f0d841af871d246e184c30e91eb26be5052a29c089011e13d2a28c08b011e1722a27c161073551361cc828d073d512e37a86f70251512648289f9075e260aa23c0f90159511630b84590c71510e074879ea6f74d4c9bd53efa7de4d9e9b38a7ea88305ec0b78d08a87f0e54145863b287b1bec3798398a8771e643b046618cc21bfaa1cc5450acd179e2e185c90bce07e407054378e3a19b2a1ac05b029134ae1b08f6a85db0b1c176496582fe34ac4b28cf69113222434e54338fda22c4393543188b2153c2b84eb59d723b6c6df82eb1d6950a60479428a3eb50548fa5409834250228fac55323e950be18d831f0d5950b60fb8166a11f0114847542b84760b7a9f6cc9b27da32aaa14c4310069509e0888158a833506459b5425887a133a811d02307294cd678993351909508e0cf85c4a8431c74a0a86fea83f20fc34e541d8736506e09186fea8332e1c1638bbaa5831c7c960435b86b20d6c01a541586be5052a0bc5810dfd50561b080348dcf1b9c2b045558e3e15541b086fea8271bf41cb477b80ca1deaa08c1fb07291c4e389940aa81f046c08e86fea81b1a0c388866ca8170d841cb4bbf869e0d345df47b7846a1edaa04c5590b89501e2a385baa80b1c8462754038aae1342a00cab727ff) (ReplayFast.packedGroup 6 0x351c3cf8d4d0a0610b432283130d8233ac44747a181a2023c014808d0c9229744ce87a10ae605b447b81531a0e344468a830f0a0610b434b86c1265e45523d0c6491361176e2ed864914ba1e844d8c5a3143d1e86324899d01a2023c014808d0ae605b447b81531a0e3444281842d1f7211e22edc0d300560a2406880290bb6059468245db81a600ac144808f1a8e10b4281808919ba022c68c808d1a7a019406a80d100fe04540f285db1a96350c18883d1136215cc4d985f30b5e06743d0879d105e1df426180e901d61a5469f90ed1a9126ce2ff86011a92349407581b50ea126c60468d3d011634646a183d10622079408a808f1a8e140c0448cdd00ca0344063807f1cce20744108fbb0f32202c7de8197080e039c0d8840d044a34922edc08b1a3207940478d47085a140c2bc85b10bb64984431479f9a7a1a5c6a64749836a084a12fc71d130d083e32188c50ce61c544a3825f0f3e298410789870e92241e1f583e112791d264d38a5506d227e448383e507461d224c3c2830cda1bec1cb420f928e298452a83690e2a190c06a80d301a2031c046808b074217744fc890707ca1d241bc82830cda241437d839f23f642e4525822b041e349c68b8d2d1f0234923a4c9cb00ca023c044807f011a022c4d3834d217a0fdc6728d6f1a3e34346a98503085a04541668479103a1d2402280432301241e4fc8a6701a6031c00f802b0692254413694b9065e34d22eec3bf0bb91e7e3398f470f3e0f042eec3e10bb91e7e95186731e8e0da432180d301a2031c0448029003e00ac1e18165130e0f9c1f2822502860d241368cd91a1e1e7c75c8da9120d1e7e66c8d0f011e022c188879f1a4634040f589b08f3f33646878311011e02240f389b119d2358c67e879e93633364032807f0a0610b467d498781a200a41e181650b9a0da4321808f00fe02340458ced05260a7c4c389b11a36355c6a98a5f1a7a34cc0f3850304620c547c149b1811e022404589b119ca35bc68f8d0d1a8634dc2168115061e08d4021924c9363023c04583d11a32348c6808503085a0e0c80a498791a2261c2d185a913661ecc4d84ced81a200a40b2864300ca023c03f808b19b2343c6768d5f1ac63474684831103ce0f44281842d1f7a23444c38fbb02a611fa676c64319b2343c068802902ca031c044801f011616ac2d4822b029207644b18ced19de33c466b8cf903ca06d43cf4d0f80ca023c03f808d0116346c6ab8d531a9e140c21681e7061633ee7de8ceb9f7611e212fc7150ce6097c7a383c707920344063802912ba16ac2d183c3045625c40b68969118e255410781531a05097e530898307c6097c4dc83c529d224f212fc64313f2097c1dd8cea84bf022c1f189cb00ca023c044807f011a269c85e83f719ca35bc68f8d0d1aa6140c2168115058e0b3423c8951103a097c3a480431a6d33ae06980c70ce60a0c1f783490575339e4fc8cdf8e82299a66cc0d10112337c6708cd901ee3ecc6754cdf81d203ac0738d651f6634a252fc0d1018e02240468cdf01d6039c6ac8fb11a4d288e4a68a5f058e271250dc74113f1266666f8d3305d6353a4a3c7150c36539a462c999118a022c690808d1aaa034c0638d6d14ce0f444e583e107ca27e41a48951065e358249fc3d11ad924ce047808923a228cc25e91e11401231633987110e5602346aa80890d160f1c49f8293051a24cc6b083031a760b94462493f8c86022c690808d1aaa007c0158d45046a393c3dd8fc1128e34ec13682e3127d251e0468d55046a022c690808919ce0ba449fc2cf1ad924ce06880290786059468783c7011a3554063808905260a346b083031a760b94499894702a618ac49f8d710b42286c1158d2e933354cc4cc9534943700a400f816f1eea33ea4ccd33301a200a44cc933301a200a433a83c302ca23fc4d18d0f02a6168c51149998b460f0c4798165143626640a98d0eaa6b295433a8a66aa67297433980d1018e00a42d185ab11ee059c50f8d0f02a626741e190f31ad208ac0bb8d2eaa6300cc0188366a763151c25e93b1110a1a6a920c467248244e230fc7150c3d54be046808f20b154b639d873917d554ae17b8758aa5317e40f18216aa4f1cfc56955258e822e52a91c73f1759548639c8b92aa3f1ce455a551d876a2e3aa8dc51f20992ebe9fd8baf0cf22ec2a8cc11103da0562a8bc5c11e5154561188274aa271bb41b555118e7e2b82a87c0772a1b40dc7334f878c163e1c316550b986e1ce461a5509a06e01daa83c81b1025541627e8f211ccd540e27f9220aa0313b4883523981d6399c26d9238a9ff07aca1354fd81e23ff2a7dc4db244132265908135191153e633c8ad4a9ef2a3c12a8ad6a9eb2c5c0988af0a9e7322c33b8c8ea9e32cac33a8b30818b03dc06254ef8e3a0e7a2dcc4bd0b7153b61a794e3858e0f62a6fcad129be538c568443d887a16f426a54eba81e00d2a74c35525b149ce2e492730b85539e3618666a9cb1b0c90c426984d2275aa71c68b0e822ab2a70c101044d537e39c8ad2a8ab1484a2a54dd8e2e17c439954db87960ad2a6cc7150d8619a2237c5a508dd535e07786e1292553562fc8214a99b017c07783070ef9402e8059002964719ec591521f8856130490f844aa88f012ca234e7f8a8e47226d3d4cd1b4e06dc73f54d38e8614b2a68c119023a)) (q (ReplayFast.packedGroup 6 0xf8c4dc893c865f0b04069802b0512083c85e809301a2031c206832f2772269c1fb890507921d2c3248e7502a605d45148ead217208aa1e4c20f04ca54d2197c20f058219cc3448a5c8583083c33982c1078e3b62161c6f70df6199a160c673012601bc10783c907c60b044dc8ce6858342f44d389cb00be034c063808f01120234045893d12a227e41fb8a6706920cbc74d8edb1dd237247758e6b05860b04281842d01ca00e493143c987c6272c1dd828307de19aca1b82bb0572254435886090c360c9c1268a6105da0b1ca0f87ce841f024c339820f079218ec4fc83bf04be024c1078a5d079203540698a670cea2954a9787b38d9e486231dc093041e337a272c09509c90f26049820f1306269c0378905074a0f24483801f0052050c0688165018e0f2c11289648793024c1078983134e24141d280d10052059448389f907960f241f389cb07ee3aa40ba8e6c87930f2c4fc8983134e24141d280d1005205941f381d313960fdc73681711c71083e06880290f4205941e486731ca6031c00f820f0286089431d808f011201fc04588bd1aea38247028e071bf2039401c831103c2140c80b420f8052022400f808b041d0f260448029003e022c1e4820f8f6607640a4820f25451ece3398e530f65238630788cd8a8e4c7a3d9c0d1018e08ac30092a2879319cc72980d1018e08941e4863b8b52258a1e4c01f0052050c068808f0112022c339890d0c7636dc1e488c70b4616a42d5816711ca238447791c72296212c3f687b321e61d0c46c47b381a60224015808b119a4abc70088d906fe1a2c1448db087930344044802901160f242d1816712d205fc8e383c302a625521e4c673079203440448029011624442d185a902ce276c4ea817f238e15e43d983c313192446069808900560ebc1028d771c26039401c83c32202190c32482891c19243600f8029028619cc460890b0792245449189110bfa23041d7808d011624341a6836d0fd621241ef86fd25465144107891d1ed224621e4c0d1005243cc1e4816502fd248e06880290bfa059445e83d1124522f604691a11c1e22f46f14923811236cc70a8de9117b05d4460474b80be023c044807f011a022c75f8e8d1b7a3b5c7328ed51d6208cc0728039022a10b4475420f81aa03448dc85a70b3a17ca0c8c50323c506360c681910e95024e04986730bfa083c491879f2a5e29844a888bd127e176c04948bd92b227e410789230f3e254445e8a5d2a5e298406a80d3011202343678a670d660cbc76e8dcd1ace0ba41478eba92b3083c491879f12a222f452e952f14c20354069808d07c2272c16389591aaa19143678d5a92b3083c491879f12a254bc53083e113960b1c45e8a5d01aa034c044808d12b20a3c3678a670d663b746e282eb1d6d256610789230f3e2544a978a6107c224fe4e582c7117a2974107952f14c20354069808d0d9e299c359893f1dc1248e45e8093041e54bc06a80d3011a19cc49190f307c20d0c5308a5d13961b3c5338951058e1acc6ad8ee1052a24fe3248ec0924722f4049820f118b19cc2fe8a5d2a5e298406a80d3018e00a400f808b0d9e0d2453383ef10a60f9413086b31306272c32083f308ba1184a3d892f029628545198135032a382a45ec093041e19cc3099304859b0b3449c4093841e19cc04988bd0c26214c49183e11189248e309892310a624f2491c61310a6231606980c7069122f606380d3117a024c4838348917b083ca9780d501a619cc42986f3118918ee4ac8dfc859b1d044a642cb811202344cc82cb19b60b9467042cb85ce0ba469a4093841e54bc047808900fe02340458673120e26c450d88bd134e29844fc863b124642f44e5893f07ee347c6a98ce51ade357c68682cb058e0b340748503085a079408a93750efa1d2c25e879d01260662491c90713f2269ca978089011a0f8c1f28923130625441d189d7051a354467182e71ab918ee107952f14c227e44d380d3011a00ac045867314ba0a243078a1f13960f8c1ef89830dfa1beca28863b1466093498c87e3263e151c3a191b51451287e49f83f70c92350a50dc20f0ce6286c7b2952f01aa034c367493f811a022c6aa893f1a41286e30987110cda275c146872a936354bc06a80d30ce626c47a38f65054a12949c286ce9363034c015867313620a2414789d69363241c4d386731362297430987150cd926c64fc808d011619cc50d82b5074226c41fb89cb07be1bec31d4a1baa5e190c4fc80d501a60234045826513060e8c4d883f713960f7c37b88c58d9e1cc23cfc089011a4762107c20f0f3e23124d8c089011a532c15289b0918b23144d9ca67120e286a4d8c3031d6a2542491c66b011a022c1ef928926752316068808f011200a4046808b0ce61c3c7a3910f05560a941e385ab0b5212ac25283032916523427881d912c6248c46289b10dba27f2491c089011607640478e251c8e18ac4918d88936302248bf88c4933b02240468d7d1af20b946bf48f79af218ac6c248c5811e0224278808d1c4e38bc6c594c31c911e7e10786730bfa299c2ed86730bfa272c52a87190112023433a8a5d128e261c53082ab054a0eec1df8303297227e44a882c7065e3aca2edc08d01164ce2107c5db041e1e7ca9a87a18ce617f23cfc6730bfa29722edc20f118a034c0158289011e02342ed87a11a7a) (q (ReplayFast.packedGroup 6 0x363c36a83170a161934447864d0a163eec7e784790032488a4b1c87d1b1e25644aec2a919ad256607b83172531139e273935a92af170463a49558d021cf419d48d18c8e2534468458f9b16190c184894d0eee13f428084ff1b0e36446c686591aee360c44a8d7303f6163a4a6c0030022377232cc1f50a3a01b43298d8f01261b3432c80e09293021c27d87768cb3194c6c7810119ae198c6bd864303ea360c2c78d73091a0e0c6c294c91f1243e22c7c481090a024c32c864300da163c1bc94c91f2e1d7c03a803702ce048ca10458f82da163c090843a928b35d40f38d8290fb25148a986db061a191427e887d111f223c35f487d8db6191443e873d0d012516322830d0db613f43eb88270d7d25066bf830d0db613f407b89411b1e25144118767205245524a2c64510ce1afa4a0c30d01ee4a646bd86db09fa0a446bc803d00ea1d9c3b487df101e534c19d493383b624cc6bb9057023e05ac6ba893f83d224e62c28d8c9267077486f8d74921b488c6c34591921a16441d983af185516465c483b51731162e6d389448487162c2c882429263499c15e492381da3f2248ec91d05d20b946cd491d9b2a0b9c72e4919986e2c3409a8b94922b165437f4911a82a44f2486cac1150a0ec4552490b9216392c26e8d8a9217137c26c8d8891f30c2c80b48eb81e2407c46c48e982ea056a472c0e52351236e02d814a91b3136459c48d1862e1dda463cfe30a55231640f8a0b117b005c23b47cf8742285c73b47bd8a8a44ac2da479f8bfe042420f81f504551d2e09281a682ff0fa41f6814682e705fc4b28cf519e205cc681472b82ea3932345c60f239518ee0ca91b28b731c1c6f743d39eaa0dba1e4c28305750cbe3cf8938859b025409a81c28127024c044808b0ce60cbc1e983c92a5e16e431d872b12da25f44bb82cd0cf207644ba890b0c26468442982c7126118ee2dc863b07c61f3c4db463b87a6024c4ab873d07c225722dcc3d30052007c2d785b90d16255c31d83e702851a2e2dc83c9012619cc1f189c50cf226f4344c26513ad16e62d785b90e5618ee1978089011607641e4952f07a61d2c34445b987a616e43de897d07e224a22dcc3cd079254bc0498029003e06c40a1814507de18ec39c894d14461a2c4fe43c98126034401485b9117a231433d873d13e20f241e283550506408a462d1cd012523062a2812f0ac522f61e9809312fa19ec4b945b9812616e45288679149916e62dc809290a3017c47547cf812646e439091d1235616b23cfc91513d2277c4e789ad058e1a2e0478089011a022c04a8dc31b4a12f40ca89be8d1325b4485895f12ee12f40478089011636dc3448e85037236b2344c08f0112022c6db8e0887a7024c39c83d28c77119ca2943d3865e0f4c044808b0256076442843d381260f4c31d87eb0f4e1a244e2879f07da1a2a3cfd1b9145e23fc4948f71040e169452146898e7a0f844f8463b91fe0ecc7ee89c507c21a2a1e9c8ff0766283c0988e8123a228bc2a2856310961fb47ee8e01138a176c4d1432f8c761e7c3de863b011e02241e9832f141d0f4e31d87bd01261cac3a588ff07a628bc52887cf129a0ecc2a281310ac6212c3f68fdd07ca1a223e7c3b304aa1f3c507854502623a0a3e7c08f0112116c27885371d011e7e22e94528e97024c4be867b0cf225cc96889748c771cac1e98093011e0224014801f0ce618ec3cf897d12da257c33d867912e625d4a97861312ee214c25e89310e9608840a1890b0b4a02544b18d888f3f024c345863b0e560f4c049808f0052007c045822102861f3ca9788bd0f3e0ecc1f088c111a223a446d88f9032a527a45ec72b0b4a258a428c8ff025a24a23cfc01f00521cac31d822102860f4c2ee8421011236040478e3f011a38b4a978e350f3e0b9c4a48941097a29da3e7c01f00521cac31d822102860f4c049808b0f7a23fc5178929076604b42ee8e03032a0f8434447bd8e72024a3d0c7a1118e1e841da895c8f430ec41d988d88e971cf44ae472b87d2024c345c73d0e7227c2344c093137619ec4e2463b9d02024a2dcc6770cf629621e9c0c707a6022c04790550b8d0f4e8f2860101a2031c1f6822a859b46e4014801f059705141f88148841f12f49cf85b48127024c10790ba8127024c06a802d0596168c24442cb8d160b2c3888673078e1caa165c5a90596024c242820f0b7218ec06880c70456007c01481490112022c0ec8963059a46941a789711216082c8d083d31bf118ee4ae89db11b2275492289ac8b731c4498a42cd859a25744ed88d9237a2752166c7410e86290a165c2cb07ca0b32165c093041e0344063822b0112022c1f185a9003e00a40a481d905c6034c063834905c612140688029003e00ac2d4849b091a052c0b3896323ce09b4165899d117a15fe17482e71c41083e2d5820f0c86024c238808f011a022c4d98ce7081a0f841f689cb125e4274530921923a247c485c863b0d62198c51985cd1452280449981951cfe151c74b8ea11d1e16e442c87bd0dca21442bf463b8126023c04484f5091613ca197c45b09e90b067b185ba841f024c06a802d0b3e1222049c32f0f42024c10783e913f1024e107809305820cbc20687a1077601bc339863b04ca231415e463b858254d452e432f841e0f8c339832f0d12272a197c20f07920cbc9dc89f88793) (ReplayFast.packedGroup 6 0x33e46828d7f0daa338445c83790fb62a447e58d09a00635e2682ccd719f2360c6828d0786fa340a682cd8301da076c7d7880d08121044681c2931b013386076841319c11fde548837919ae03b40ff8d8303b6198c145828d1afe10946c08faf08262ac43ef87f7077219e48eb4d0181da076c2bc85090ef60c2c1458d7e99fb0a4c6bf841319f71b5419d4a9183fe360c145828d1afe10946c0841306fa2a42521c1150106076c7d1903f06fa00f45214cf98632360a67ac03f19e312346c24ce981e2405a4d8c51f091120fe04980b7060a042c815889d0a2a143c6c38d911b12191414a8cd7051626c46bc483186160c646bf8d910216145481546bb851635e233ec1eb13e1138e083904c862713f401e89a70ed2203c3b3887f0ebe209c40d80f119d23644369864522aa14ac33e901d0852138c418883f0d761afc189911099d313f401e89a70ed2203c07885211b1a1b74819490b81e20604a9444038a460a7414d82970522195466b8d811afe35e401e890b1b0e269c3af87670f8a20143ef88f919ae372c6bf83250d9e1a548ab8d7d1e160de46c1840f0616100c19983cd05c63c5a485c03d0caa148c2478ce91b0a1a544d3875f0f8a20448ab8d7d24fe36244858cef89f610ac2604ced8da61b6c6c78ceb852e35fa674c3250a3e1b3a24ec49d1b1d338e14a829d1afe21f46c749fb8f8e360a4e7c2af1b1d1f1e2558d8b02b7019419a8d7703be05dc27e80f5139e35ec1be841113f6056c3c68fab101a1fdc3d689f1076e084420280830efa0c2c3e3440583821e8c3fc91170809056e19a8d7703be01940ad81570af2003c8b08d8d0efa022c0fc830b063235fc6c881031fa527ee19a8d7701ea05dc0ef87af0bf6085a4e7c37d04620c5413887bf1f9e3ccc7de800f02ad25c614a8424866b12bc6c78015066a361c1478d7912e233924bac37d1ae50cd600a83350f8f0a546bf4335820212bc6c78093002a25d44e78d91094a360c36a87c705320cd42078d808f8f363c6c886d50616361427c851d0a22145c6c68d8b1b1213c448581ef010e27ec59c4335802a0a3c6bc8d83061607cc2578d8f0126040403380e11f6e09fc6be90eb05ca08cc6ba83350f8e0b3a4e7c3252a3525d66b980151b060a6414a8d811afe0df46714015802a096624d8d86802b273c6c684a51b0a25d46bd84af1b1e024c08080670c9210a4284847910463eec7c288391c9e35f419180151ae607cc82694590a36362c6c482591afe266607b86e111b100566bd84af1b1e19242528d850852273c6c6850908f2208c7c288211e66005413ac3831b05005613a80151bd925d62578d8f0956126c6c589751b0d25c64b8899899cb12ac6c54681a64a1a02671c1eb0616103c24d8cd701de05e4670cfaf101a102266fc42b20793376185840f0811336e1908d7d010a0c746bf83251b22018418280f70a021b6c6d0472987a2067213cc1eb00c20e0c3948fbd1f8e3f3c00a82788e53003c008872899b30c1418e8d7b1b0608d41c18b8984f21e2c9084b398db64af2552c5831b192a16090941a8487040c66b803d020e35dc0858d8b01c603340ef8175150a35ec55284fb09fa090c6c48d87051252241bc857300e63e2c4744aa5820e35dc0818cd702ea077c02f80e320063f2c4f88d82848713ec27e84ff1b12361c6c6824329112a160ba81df14ef19bc6c14a6182ea297e0b28d7294bb250466b49ad8ae615e44d64a598b263632528c4ff202129362498d8a948736041468d7894671a5417042a5854a3602511c0670206038250fc379079a360c20884049437020c05d80031aea10040388a17879a28560d881a6941f0784185886a93fb11e481b900493e302141888fbc93d340c46be4659817213f427d84ff0a02361c6c48d8d1b22023ca4494550cb235fa4efc43522b5276e035900300e635e401b8239007e00d421a8d8493ab36041c68d72939f019c08084a503ea361424d84ab1b0e362c21484fd095e363c04989750a4203841828323064a35f48098d7a938b3ef44dfc1e303be07746c68d731aea26f608f8ff4937707ec0b349b984620c2427e806501ee148428d8d8d1b12021c4dc8d7703c617e4916886b0c9220d46c784fd0a52129c8bf49b9810e13f403289b910463eec7c28fbd04e207b40f483791ae643ac6ba49b9885a12bc23c86491b1d23e66bf80f7007a01d43af881b09f225046c885210a3636346c480871cce15cc2bc8d73285a35d46c181e711f126de080917919ae26ce01e89a6936300f488049ad82da35ca4c6c4291b0925c621484fd012625d412c862b1afe03dc37089710c9235ec192898d08ee26b428d8d8911b2448c81e49ad8202019c82680e11ae607d4994498d8c560124214881d102a40f46c488250ed2208c43f89a719ae25d412c851b1afe1b844c6867c934f03c403a498d8c8a36443248d7b064a01ac41287691f76024c27e806501ee43e44c68cd7020203840ed8fbd13470c2c6c1497192e211e212cc4a51b0a10a427e82a11af223dc02482ab1b02096414a8d7a92eb12946c284291b2221f43698d7f054225d24cec0f70dc214b24ccc4a51b09263632180871b1202146be887d24fe36424bec2e5066d25de207949292eb191447b915512e34c9433e496d885a22d44158fbb22a925a60f88d7692cb021472a488f8552))))) (q (q (q (ReplayFast.packedGroup 6 0x540f881f519ae35d46c68d8301e215e445647f7882210223eec7dd0fed290e1588d8093fb12546c347dd8fba25d62548d8e8fbb01e46bd87dd12ea03b46bb81f31ae607d46c68d831a2226361c186490af2405400c909292eb1f7403c8d7b03b6124c6c38649290e25a618a8d8291ef3e2c80248d1862e2342469d19b05c11f7605c83b911a636321dcc0791af6076c0fd81f51ae6360c9428d7680f3076c03c83b91aee0cd40f981f103ea335c6b98d751b1a360c0bc80831b020a4c1468d7f1af203bc185803d1a2a1f72469c5091a210ee603c81db03fe0ee466b8299053a0a546c094951b1e35fc6b9841901e607dc0fd8d83084a35d46c6808311a6362c27f86e113d6519a469c3b90fef12ac66b47dd9b16124c6c38509202d0ee603c81751ae606046c0838d051a35e401e81f71aea020c1498d7f1b060c2c0fd8d8d131a364407681db20ca4a046be8f0b1e22190c6c385090e9d01e60ed89690f0e0ee46bf8297052a0a2c1498d8f19ae360467e80791b0636343b287af0fba35dc0768411042e242c2fa8d8b01ba032c29f8493093e135c6c38d8511ee51ba3eec1f312ea29ba1dcc3b90fb303cc07783fd9aee0cd466b43b992d2076c06d87dd1b020a6414d828d19ae363c6bc805f00f233f43b38d8d0fbe360c18591911b120ee46b981f31aee104c94087d908e635f41718d91048253121dcc7dd1b020a646c1830b19ae01e43b387df0536363c67e8d8d1f96017c1dc828d1af225a43cb878714861fdc6c88d7703e20ff48b0833324a20b946c38f111af90ff60ed81f303e229bc6b98d7522c2360c1fe83f702b2020c0ce85d31f791f763ee840f1b051f764b4878703b6234c3ed87dd1f961ebc03c8cd7066a35dc10b83351aee360c4fe8d8d0bf233924fec1fb03f235cc8b090e091a70e8419383b919ba234c6c389fd1af20af432b8f0b1afa0c1c80649fd84720a448b68d8f08e63642469ccdd19ae01e47e5805f0772076c06d8d8306160ccc469829124ce363c3218cfd1b1a14247de801313f9234e171830b19ae0e841938969104e20141dc81db01b635e415e88d305ca0df46be8d7304823c2c16d81fb0c86195434a8d8d24b6364266ec9690772036c19a829d051e35dc6c78d7908e6364466e8d7d04823c446c380651b061f6417182db0d4e36240438503141d25a63af87d700f225a466b4cdd860e0b947cc4969853a363c14a8d7f066a35dc4b488b91b0525a63708ce488e70c3467d407980f235fc14590cd1af10ee62398cd707720a2c6bf80ef21060ee41458d7f051a36041bc81db100a33746c143b988e6335c6bc803d00ee1d7c6c184731af225a46bf82971b1e33f46c682931b02335c01e828304f60de406e80db100a1e1c5378d7708221fdc9278d730eca07dc1c8839302c61ebc3fa8d750872242c1dc905f1b0e362c6be9229093e341450388f729f129be0f981f11ae63e6c6ba496988e6335c01e837903b603bc039875f100a360c4698d8105360e346c78d7320921fdc4b48d7491a703bc207830b2016100417182e514dd11ce14c828f08e6234c6b94a6f9afa0f3478b49fb956219e455a48d39b0235e424d89fb1b0d11ce147829922760a0c1bc8d81066a35dc14a8d7f083203cc6bc81db01ba07dca4d83910726058c6c18d7503b2234c5418aa914de10e446b8ab10616361c23a84731f5243d412782530319345e0788d1589fe405a687c1f90e65341628481f3071a360c6bb8d8101da10446f990051b0a1d9424f87af1216362a67ec1fb03ea35cc3fb8d76931b343467e8d8f131a35dc0f981f103ea35cc6ba8d8d1b0605e45218d811af60ab46828d14931b343467e8d8f030236044c6829b1af526366868cfd1b1e05d46b984991b0e03b40ed805f1b060c640fb8d7501063ef47dd8d0f0946263423c4d0f8c9a343a68ac8ad0af2343e24c8d8699fb076c67e8d7b062e191c6878d7302ea35dc0f881f51aea45846c68d8301060e0c13b8fa50f7e03c47998d8b1bda34462498d869a1f0c5c0ed81f31aee03b44684cfd80be076c5218cf91ae6360c0fb81f31aea35dc04180ed030221ac6c087d719f9343628585011a0329346c34ce18af211f2521c1db1b060c645218335053a0a5414c8d771b1e35fc6c084130daa03cc1be90010675290e6c18cd71486020c001800f016635d40f88d7702ea1fdc0398d8f0ebe0a6c3c390e11b01290e66b8d830632076c521817902ea36046bb8293051a07d46bf8d791b1a03bc01e850d202d290e66b8d83063233846bb81f103ea35d46c6850d1a0200f46bc828b148634160778d7e9a0307d46c6850d03e2458418c806103b63e740778d7f052636048708f330eca01da670ccd71b060c640ed80ed0fee363c14b829b052235fc6c08d790826400c1be8ffa91d3143414e82950532363c6bf8d81061a1b540798419241e1f7c19d47f799c2360c6838d051b22335c07681db0fee35e401e904900e635d43af876103f21e1c40a8d8d11d2055c2b98579002e361c331848d2912124c6c28d89207a362a3fbcd051b22335c0768d830fee361c68090051b1a1d7c0fc8787204235d2670cd051b22335c6c181db01b635fc1858a9106f23382548ccd71b06104c18580ed152235e401e900b05c60b946be82411e223c2c16d8d870c861a9c8808d889a0b335c0768d8303b6) (ReplayFast.packedGroup 6 0x1df427c865d1b1a1efc0178a4d1b0e140c6c487cb0c86393c6be86a724511f2e36787378d461cb437f465d89fe14246804393804e00a400a80e307fa038428a8d8a8413047c6ba81e7053a35ec41f810f004e00a401780151b220e4c07183fd01c2362c28885130a1e361c6c68d890c9a16c41048891105a496c45a84758d2a48a46be420987fa362c2898d8d0a1e36242d880b90f3a21940cc85d7036217d41048f371aed0e4e6c8811f1aea079c14e8d7b00c6020c41f84750cba3ef47dd83930ae6161c6c3864d290611fa1c9c11f1aea020c41f81e7053a35ec031865d0f0220bc3bf88670e6e36341c9864d0c8e361c6c79489092a36242478d8b0b6249c46c24393907e496c34a83928e6f197401890c31b0e342c14e8d7b0c9a047c6ba8083107e079c7df465d8242047c286850b0a0e36346c38d891e7a522223ac01508ea1c6c38e816a8727047c6ba81e7053a35ec031883f005e0e4a23ac6431b22047c6ba81e7053a35ec0318123024220fc01786ff0c360e4e9148d7d046a0f441c982d30d2e36244b28031004e00a400a84f90a0213442988d8a8727020c41f810f0f963f043ce8fef033a142c28385af1b0e31d46c4429d853a0a0c14e8393004e00a400a847501c60ff40708d8b0a2a144c39b44758cba361c032811f1aea0a746c181e7071a3604090812307261bfc1bc8083107e25b46c884751b1613f43bf880d1466103c6bf828b052a35e466b8aa9807a405a519c1e7107e00bc82f84011afa0f3435294bc88eb047c6ba829d06f2360c1c68d810cba361c4b68d9100ca079c0b08083107e009c014801528b214546bb80e10822042c082949b19ae06045588aa908ea40224b6c06503ce020c41f8027005200bc00a850b0efe1df440687df10ca19946c5896d01c245e40858d771afe3e6420890fb05c6417c1e682d91af925b66c5850b03ce20fc28785131b1236342d884090e86175a332c50b19c6335c4a082970e9e19146c7465d853a048409183930dfe0584018865d1362122428e8736853b048c090802f05120a746c382af8cba199437f429d8246048401782890cb63644321811f1aea20fc690829d19ae0abc285810f005e0ff40778d8b1afe143c28982971b1236346c7842d0b6211e44b6881d1afa1e644149215127f130c1e68a32855f196c14e893f19ad0a766c8850b00ca11c40418335055e0a6414e8d771afe36046c781dd083203cc3bf87df08e534860918121005e0a2432d8d91004e00a400a80e11a42335c67181051b1534860148027002a03840718123024200bc144811f1aea20fc49fc65b1b22142c3218083002a05ac49f874e99f3525414c8cd699bb362c8bc81051aee335c0ba9004907f33e46c88cdd107e268e4d18d7e907f00541458293052a0a5c6bc8cd71b1e101441f8d8a971300c4017916d0cc61a8c1b08b889a3f00f4684d06302ad2e2696089b08cc3057479a8e668cb7196c3304a51891a361a50fc51b0d46464a50ac1ef1b0523de0f18a5090630c5c2bc864d17112026280850b0a0e362c6c38d89011e22723facd7703be0de407180c71afe00540378175021a1fd46c08d831062104c20488091f960a3468447f582ea077c1bc801508323ebc4068a1f0fea23dc0ab490b9af20a446c747f582ea077c087800522c228540384405807a36041fe8015052e363c049840500ea40ac3af8765020e0d14402881b0f0e1ebc6bb8181121635cc0ef87f5002e34741218d7d1e2e287c785490b9b0235dc6c181e10822242c6c6872d1a3e0de450f84091e2e0c446be4d1f864a42cc0178121024648bc14447f59b0243846c143b783d63f2c03083fd13e235f4046875f103600540078017000a04544358315061635ec6bf829519ae34741458f0b052e0a4c6bc8d8f1b0210141bc902b076e041c6bb44058a3e0c4c6c343b78eca1fd43af880503d605d420890cb080a0eda68ec6430cc6224c6c34d1b852e363a35dc03d0d75346628083191f791f1e32687c6939f147c00a831f1446024c4e74d058126363a158c6490562363a537c31f1fad282e3e18f97104a1d7c23c800900ed0abe15782950cd51f766c783131af11f1e14b8d7a877302141728f7c84b3282c23b40799f0a481a00ac7dd1b160ff400a84ff1b1a01e41dc8cd6802b005466b80798f8e096200ac0151aee1f746c583fd00f235ec53780830006003c6ba81f71ae6360c0ba906321b529be3ee8d8b07fa29bc03c8d7b03b625a43bb4cfd8e823ed200ac7dd1b160ff453780791af6076c00a81f119ae35d46c18083062a1dda1fec0f101ea0ff2537c7c71b0e29bc67dc49b19ad29be537807919bb25a46bd4a6f8c861f1c6c381db091a361401f9017010e3624a6e94888f8f1f746c587c71ae607cc6bb80f509fa07dc6ba808303b601e46bd80631b060c54435883503f636342fc8a6f19ae14a426b877d10ca03742eb85af0b62362480b921b007e3612537c7dd1b1613f43e38d7303ee35d404181db00f235ec03181f31aee03d46c183151f7a3eec66e47c78fba362c27e80791af6018c0ed8a6f1aee03d43e385791b1a07e46c18d7522c20c541c180831f7a3e8c7dd817519ae337625784a51b1e41dc6c247c79b061f746c58a6f1aee13f407a90f119ae01e46bd831504f219246c782a91af21f1c5214a6f8fba362c27e80791af6)) (q (ReplayFast.packedGroup 6 0xabc1928393058613e427e80e11b1645e466e810b020a35dc3af8d7f19ae1e1c810817506f22a42161c2090502062c33982af064a0e4c3218d7303ca020c6c38061107e1dfc3c0880d104a0b0c23c842d1b1244142058d7d079a1a9c95242c3841235cc0f280830502361c41f837d1b020a643a78cd6855f512c16186670df204a2140c2091ae6018441f82d308ea190c21e87771af6198c32b8d911b1e0abc6ba808303ca0a043bf88671b0611cc6bf86bf8daa1afa140c4750eee35ec14080270052005407183fd01c21e2e2888d8a855f049409382ae8eef08246b9827505a51b064a68776887b13e416982091ae6124c6c584fb1b1210f43604729841235cc01480150e5111d623a8a4c8e53042c6c1902b070635ea23ac03108ea122455283fd041235cc0f684ff19f60b4c1bc82091ae612346c2803f0b2a1b0613a8d7a8b2b20fc7858d7d010a405a23ac2d306f208246b9802f01be13e428e85110a3e0a246c68d8b1b2235ec0f683fd0936335c46884991b1d0b4e1048d7300c220fc16984f90a3a145c288851f1b1a36246c58d9103da021c1fe8781101e123424c8d851b1e1b4c46c42d38b2a3ccc3b2849b19ae1b046bd82d31afe123487c8d84887b0824017850109fe36446c6916d17120d844ab843d02510b4e014801505a60c7444e880908ea362a360c49b19ae165479987650f1a3e1441f86a50d8235fc05c82d28d8320fc2d9c5b300e91a9687b85b3800e09c22cacd83041235cc41f810f0062009c0f5920302ae15cc24486430936335c0ba848d092612646bb8d851b16363c32c803f07fa0b4c24e8d7f1af61b8480b8283134112764a68fa485a708246b98061107e043c018849d063a0c6c6bd8d831afa07ac04282d31f7a0ff452644ad8f16481a24ec2091ae620fc0878027005200540708a2301c6041c66b8d7702ea077c0ab8fa31e66000c6ef447589f636446c4866317121b3a239c2091a0e35ca169cfab1f9e05748409206854b1e6c7e7823504e70e0c1384209907e043c018811f0242048c6ba8083041211d41528d91063e0c8c1928d7f1b0635f46bd87d907a2018c24e82731b0e20b46c688911b1248542828f9484e708241528d91064a35ec16983231afa08d441f80cd063e35fc13986491b1e360c818837b1b020de408f8d7507a21f6400a816b054e35e48ac840d082642e41158d7685a708241528d91064a35ec031811f1aea360c1918d7d07a208d418f8d7f0fb211d406f8083107e043c01887bb1f9e3f043cc8fbd05a60674281869508e5127610482a51b220c946bd83231afa08d418f8d7f0fb2360c06f811f1aea048c090883f0c8610ec6c385950f8209ca152c209054a35fc18d831d1afa35ec24e87bb095a190c72744ad893a1eec10482a51afe0c746bd831b1afa08d44868209023e048435880df0062122479e9072893b047c6ba8209054a35fc6c1831b1afa0f4418e8d7b046a11d406f883f021e00c47e0879905a6067434a869708e716bc26a8d88854b11cc6c382a51af6082406f80310502161c2444473854a35ec24e8cd700be047c6ba82091b060c846be83d10fb211d40668083107e043c00a850b0efe1d443ef81b108e6103420982251aed11ce3ec915908e6242a24ec11f1aea08241528d7b1b060c846be83d11b060cd46bb84130fb245641478d78854b1f6423a811f1aea020c2568d8d0a1a16cc66b865d1b0e0a94323849c854b1f644648d791b0649bc152465d8fb21934464888f1af116ce23a8063023e35d4041883f1f7a3eec3bf8f85002a16cc6c3864d24463e9400c837908fe15cc0b545b388ea047c6ba8083107e405c468803f1b1e123c6c244ad9a1a018c3ec8475023e35d4041883f0efe1f7c6c185b319ae0cd46bb88b90daa1b6c6c784ad1b1516ce23a811f1aea020c41f820901be00c400a85b31b0e19347d28379210d16ce2c984890c861dda23ac11f12890e1634a86c087030cd494c8cd6841308246c1429d89f2043c017851f0a42146c6c38d8d1b1216c490a842d127d082614e8d7b00c6047c6ba8083107e043c01781e704120e4c32e879d070213e428f85210a361e046c38d8d1b1220bc2d89215085a0f4423a84c2870319743ce82090726047c6ba829d1af6048c090802f0702190c21d8d870b2a0e146be459583ce20fc0878031046a0f444b28e4f033a140c3dd85af1b123f0426a869505a50e163619228870319743ce82090726047c6ba81e7053a35ec0918121021e00c401787cb0b2a0e046c4891524523cb46be85af0e510e0601882090b2a0e4c08f8d75107e079c14e8d7b00c6048409187cb0cba202c3ce810f005e1a949148d7d0e5a0f443a891050dfe06742038385070218242d988870f4a105c0e146a580c61a5439686ff0d4a1eda2cac2090726047c6ba8083107e079c14e8d7b00c600c409081230f961e04417865d0f3a043c0178d8d143e36242d8921507a235f491486a50d2a1bfc261842d1b0e16544d84a1f9aea24544b6c5c509a9245603186950d4e1ede3db8d7c8f971f2c6c685090a0a361c6c488919362287c48a47cb905a361c3e585031b1120b62c989b08cbb08241c9811f1aea079c14e8d7b00c6020c0918121107e1df432e8d8d105a13f427d8d871b12164c21d9488905b04840918209023e35d40f38083107e0a746bd80630726) (q (ReplayFast.packedGroup 6 0x1eac3bf880d1f7a3eac06f810f002a06846bb841305a6207c44b8cf885a707ac2b985f30bea085c0a984088587065c6ba82811b0e16bc2e088b51b1106860a8832501be03341528d8d032e35d400a90550c0206848724151854a36340cb8d75024e04941048d73107e043c01782af02a20b0c6c8865b034a0a241bc843d1f8d0b0e0a882c3054a363415782811b0e08246b9839319ae43c46bb839319ae0a046c380270052250414582970fba462a0a8c2c3054a363415781971aea0a046c382091ae620fc2b982d302a211cc6c8839319ae05d46bb860108163624043866488e708246b982d302a20b0c29182a51b1a0abc0cb8d75024e0494030883f004e00a401780150cb60694290828910d603843af8719289a0e646bc8293053226dc08642d385860a946c682af032e35d40938125041235cc41f810f005e0b4c66b83351aee077c1c98d910cb6069414483791f450e4e1408ce31b0d0b4e1408d87041235cc2b982c3054a3634157883f021e00bc1c982d3087b07ac6c1440b8a32545a1c9c2a51b1a065c6ba8031002a021c0018d8900e614642e084cf0ed217cc26b880f070b17d429442d380c23e8c3c0903f06f2209400482890c86224a161c2a51b1a0abc0cb8d75041235cc030883f004e00a400a8d8b208a144c6bb80e103be041466b8175058615cc2ff85f30b823624043886b0ebe3372161c2811b0e20fc3bd42af804e00a400a80e307fa03842898d8a854b0a946bd82811b0e009c01480151b060abc16980e307fa1f646c58d7f14de0c746c882c30c8a346a169cd8305a60a046c3810f041235cc1578ded0f1e20947d582a51af607b42bc81971aea0494030883f005e3f1c4f880131afa11fc190864305121c641cc42d3855e0a046c3810f041235cc6f6878f104a0a946bd81ed0af220fc1498d7f08ee1f640098fc6855f0a946bd82091ae607b41408d870af220fc1bc847306fa35fc6c087d905320a3466b8d79007a01d43b48595202e20943218988854b0b4c6bf82811b0e0a946c8864d055e0a046c382091ae6043c18d8d7d1b060e0c2568dec855f08246b9840b055d0a961698d7f041235cc0f682811b0e15e441f810f063e0e4c15281a5832e35d4018802f010a021c6be81a51b110dfe35394bc85c3193414e42d38fb20abe1048d7303da0a046c38579032e35d441f8031005e0a743268d91055e02140438d7d1b120c8c0d2c51b0d4e0b840d284d4855f08246b9883f03da0a046c38579021e0a9613a8fc6853b442ca42847e832f065c1bf8d91055e35ec1048d7303ca020c1408d87107e043c0138029002a0c7c1c9829d01c2288c083810b19ae35dc6c5817509fa09d47d1429d86fe36441048d7303ca020c1408d8700c220fc27c851b0a421e046c48d8d104a10b42bc8476832f08246b982af1af609d46bf8d83054a1f641bf8d91055e35ec1048d7303ca020c1408d8700c220fc0178015070a3fbc3bf88ad05a6065c3cc8829101a15cc2bc8d7d079a363414e82e10d2a1a9c6c4842d098616bc2f986010812104c6bb43858502361c1048d73004e00a400a84f909fa03846c5810522f2335c44a8d76854b1f641bf8d91055e35ec1048d7303ca0a046c3883f021e00c406f83231b0635f41c183d1054a0b4c0ce85030b5e362436484d486ff0abc6bd82091ae60dfc6bf87d904ea0e121bfc37f01be0a046c382af1af619341048d7303ca043c00a831b1afa360c11a8cd907a20e0c4188573114a0e146c687bb07fa1e646c5925703390dfe1408d87055e35ec32682091ae60dfc205c27505850dfe1408d870a160abc6bd864d041235cc0f2808300c220fc3bf87811f0a20941c2837f1afe19749118cd70032001c23f81531f390dfe1048d73055e35ec1c2837f1b020a046c3850b03ca20fc04180610efe3e14326829f244a35e21c2c2811b0e142c1048d7303ca20fc04182af1af619347d242c38502361c1048d73021e009c014801501c60ff40708d8b0a26143c6c688a31b110abe1408d87041235cc0878027005200bc00a82af0586038c1fe87d91b1635fc18e902b14de411c144850f1b2236341bc82971b12363c32288a285870abc16182091ae6079404182811b0e20fc1c28d9108160c8418e8d7d1b0635fc169837d1b020a6c14c8d8f19ae19143a7440b870a364404182091ae6079441f806103160abc161877d1e660a046c3810f005e0054144837906c219947e38ded0252362c2b98d8d0ab2100628985ff0be50e1604182091ae6079441f806103160abc161877d1e661dfc406944b0502361c087802f002a0c94144837906c23f1c6f681290ae636342ac85210be618046c183991aee102414984131afd0b0e1408d87041235cc0138029005e005427c850b0a1213f46c88d8d1b160c94a2c90470512038408287f519ad0abe1578d8f05861f6467542c3855e363c67582091ae6190c6c182af1b1e19546c882c300c20a046c3850b03ca20fc041877f10ce0b4c6be8197079a0e1495241978502361c1048d7301060794087883f1f8e15e46c680610efe20347f7879921ea10040cb8d77081a06c47f942d38502361c1048d7301060794087883f1f8e15e46c680610efe20347f7879921420f4482f81b121ea10347f98d76858708246b9837d05363602157cd8303160a046c382091ae6009c01480150ce6) (ReplayFast.packedGroup 6 0xa6451184f9052a35ec19a8d7708e636444e785211b0e363432481e3290d11ce2578d8f012600540ad8d7f0532288c27c82951af6018c1508d79066a35dc32392251f9e27146c78d7b0c8e1ac40438a3b1b12145c335429982b635fc14a8d7b095e363c19a8d77060a0c7c18d8d911b0635f432381e11a1a2592147c38314bd068623981a682b7339424d8d870b2a35ec14c81a11ae636041478d7902b6360a0d0c3351aee12bc6c786e10342360c45c83cf0fc2361c40784fd133916562578d8f00f200542ca8d73034216cc7d38d868b670c2427e8649133a20e47dd8fcf212d165618487d9095e363c19a8d7703be126c6c384fd298d15de28d831f144515d603c801502cd10666c383cf80f200547d341a1866a35dc03c85f903410abe27e90748463361c6bd82af1af208c41e78d9112b221f49118cd71b1e3f3c19a87db1aee454c20c8a42855f0c2403283fd09f201e400a89631b22146c2908d891b1a021c21682af290e1dfc4358fbd0c923e143af8fbb1b1e11dc4d683790b662572157c079002a078c0f68d771ae60cd41578cd71cce208c4128f850ed20e4c2d943cf864e26e447c8cd68773364428d8d890a4236342168087045e01941fe84f904de08e41208d791afa0c1c1728a1507721dfc7de91990dc21f347dd915708ee11e434c85770aea40d41e78d82818b35fc37087d90a3e145c6c88d89018a08e41208d791f8a35f2062c5171b12021c28e8d8d0a3e364437084f90fb201e41448a150b1e335c19a82991aee360447484191ae6031470b89ea8b1f017c043830d09f22ce480b917f006e10bc79844ad851635e401e84ad0a3e145c6c88d89052e363c36988eb19e112b623f82971a09122628e848d0b0636142449489093200fc0168d891b1e11fc6bf86e111d511fe00a8243205511ce1e690fa880b05d40c089d48487041c6bb82430302340a121c28b1af200f40838d770216362c071807908e63c2c14984051afa01cc6c882430ed233b46b9880f1f6a11d68598d8c88e7042c6c581071aee0a4c6c089bf06f20a2c6bc805f01c601e400a90050ebe3f2c4028d830822286c68c84051b21108e071807487270de40b243818a460c243ec805f0c862534435858f0a02363c3298d9085a7185431f42c3a4fe021c6c442af80f2005484c40b9855e0ff46c5801501da35dc7d980930fb235fc1fe8d8b002a01bc140889d1b0e03b46bb80b90846360c6c082c304ee35ea161c6491416533a157cd7301da35dc3ec8d7f07fa362c00a8179055d0a063ec8d7f07fa362c18f831d063636446bd8d7d0c8e393c3e188250502361c8aa84290563127c6c2428199ae1f646bf831d1af60c7c6c88647063635f472787bf10ca202c6c18281041301e400a816702ca15cc2c983791b1a484c4598f81079a16bc104428181da35dc3ec8d7f07fa362c00a8d7305020abe6c082a588463eca140c7d91afe0c746bd831f1b22191c18d8d7d1c9e3e5c3af87bf1e66360c0bc90e1000a01da13cc01501c60ff46c580930fb235fc5378d91113a03846c3850f22aa10b46c4427781261f646bf83fd1b1602dc071801500d60c7414a902b14de411c44e8cd70a1e36446c68d8701da36243228d77085a4554411886724b61a5434b8d7d04820b6c1a18fb284133dac6ba41a5885a141c40d847900ca021c3e38d7f0fb221ac03c81eb03de35cc0d0cff51b19065e0f1919082bb042c53741279aee335c0ba81271b0602e4060806b02a319bc6bd412782a20054093831f208d054604780931b12363c28189fc824f35dc66b8d7f02a213e400a80e1024e35ec3fa8cd702a205d45484151864a35ec093c8951b0501e601882811b0e065c6ba8125024e01e427c850b0a12140c6c88d8d1b12170439b84d480f3065c6ba82091ae620fc0878027005200541528d8d034201e40ae8d91034a148407081511b1645e482781051aee35fc66b817524a5054603c82a51b1a05746c881a5055e06840a88d7b0502361c1048d73107e043c13b8d7703be43c414e881f19ae0ac4a4a42778502361c0ae8d91054a363419a8cd7041235cc41f8061034201e415781a5087a409a0aec079054a36341408d8702a235ec32682af034208246b9883f053a077c1c08d7680f306840a88d7b0502361c1048d73107e01e413c82771b2101e606f81a102a235ec1408d87041235cc08780b507fa1f646c58d7f0e520c7c18d815d1b2235f43c6864d00f109e60d081511af608246b9883f021e0c8c6c18d7d03d60e0c81c42778c9a09e46c141a182a235ec1528d8d0502361c00a857303420ff43ec82af1b1635fc06f85ff0e520c7c18d85f31b2235f43269207131e0b0a0d0c2091ae610f46c182811b0e08246b981511af6018441f8383034209dc6c881a51f7a3f2c7e782d30c92363c93b85b312ba35e2169c83f02a23e946bd427782a235ec1408d87107e19347d282811b0e05446bd864d0d620a946c681971aea00c40428087147635f46c485190b8213543548670834305446bd82a51b1a065c6ba82811b0e00c406f81a1010a021c6be8d890646170426a8d910d5219343388a3a834305446bd82091ae6018441f8fbd1f9e06846c8832313d106861408d87107e193413b4151854a36340a883211afa0c946c88085107e0c746bf87d9041235cc0308d8303d61e0441782c310d6)))) (q (q (ReplayFast.packedGroup 6 0x35ca003c5871b0d00161188d8b041202e40028d7b0612056c66b87d900f200540038d85007e09e480b875f00223e5c1388379051e360a003c2811afa023410480071b0e01b405c80051af60c240ad8cd70fb2017c00a827d1f7a021c6c4851701c20c8c6c882950c86253214ac0071b0e00146bd848f1476191c6c74281841202e40028d7b0612056c66b87d900be02147de827d82b6335c1188d8b1f9609e46c2800714a109e601f89a68463001c6884209800e361c1048d8d09fe2932104c0071b0e12342c18d85149a056c66b803f0182001c6c380b9000a35ec27d89a71b121d7c1c09488818b1064003c079002a03140608006818b03146c5815b19ae02e43ec80051af60c24115922a800f001c84c800700d208c428182091b1108c60628d8b017200146bd83090fb20a74115c64912e908260628d8b002a3eb40628d8b017200146bd830902b6335c3ec92991b2225d419186491afa393c3e18f97104a1d7c23d800921ed001e0628d8b017200146bd830902b6335c3ec8d731f1a360400386430412364491585091b1a049c062879f1b1508260ad8cd7017200146bd83090fb24a62003cd73017200146bd830902b6335c3ec805f04123644326850b05c228ec7c18fa510d6001c0a990fe841303146c580b9000a35ec184815b19ae25d43248feb1b1249fc6be8e4f1f2e1d7c87c82b0818b11c405c80051af60c240ad8cd70fb200544ac823109fa36449158643018a35f4046832301c201a46b9843d0586069602f886b1f7a405c813875f1f9e001c802815304e103166c180051af608d404284fd02b6335c05c83090fb2017c03c8015018a3ef48138fcf0ae609c41c18472818b13f40ad8cd7017200146bd830900f200540f58d73018a09c43e18f970ebe43dc00481670ae64342062c1eb1ae60de44994005800a0c946c880b9034a362c36d8501064235f40428d83060a034c03587d902b6335c03c8015018a35e411c82091b0e08ac6c684890c861214143816d1ae607ac66d422b82b6335c02f807903de34544358037106a0a52104c32702b629720d2c00501720c846be80851b060c946c883050fb2056c66b82090daa363c24a84a11b0e36142858429007e01d480b875f03de079c0f0881b034a36346ba8d7708ee362430185730815082618283251b220c846be8d8304121f6400a822b04f21f5c45c833b1aee10347d94279904e1af2115c305064a36441908d7d1b06056c66b87d9018a35e42858d870916361487c87670fbe08aa104c15b19ae1f640628d790d2a1a5c6c484e71b0a00fc03a875f0ece206c3ef8209045725dc1468d8084131b5435a86b31b1e125483a8d86818b021402f803d05ca08cc03a875f0ece1f143ef91571fce0a0419983fb0d6a21aa002c06b002a00146c58fad1b1208240628d86841300146c5806b002a14440708093041103160028d8b00d600540628d8d0a2603840498974818b00146c5806b12ea02e40ad8cd7002a024c07085151b2219141868a151fd5001603580b90fb20c9c0ad8cd700be005414c8d8f01261b8407084f9045603146c3887d1b220ee4290851b051236346c48379142a021c0028d73071a3604a338d82800b15e43308e67000a20943b489a68457056c66b8d8f01721f6403c80150456361c331851d0a2e121c6c88d8d1b120a0c13e816d04f2163a115c64309f2056c66b80b90dc21f6400a887d1b22148428d86c51b1a362480e88231f761f7c41c899d1f6a17d46bb822b081a535c19e8d7d05c63d1214cc4991b0e02e4193815b19ae25042018d9085030c1c4be427983da35ca13bc03f11d502e605c8d7e841312546c740b9817208246bd89751b16056c66b8d8f054635e401e82ad1b02269c3af8f9728d2360a13aca611aed082668d80b982b6335c00a80930172190c1048d7b00d611fc1458d7904ea361c3228d9102ba0c4a13ac15b19ae12b43c542098172024c00a86470c9236446c3831f20dd02e6104806900d635cc6bd8277017209d44cd40b98412056c66b827700d635ec03480b91ae60de413c8d79053e36040bc88f484f3545401e901884ef08240ad8cd700d635ec0368d8700d202e46b9867300f200546c19471062a07ac915866f20a613f45308d811b160a946bb420985323644049867302b6335c00a8277055635ec335831704f240b40708d7d0502393c6c187bf101621941048d7303d60e0c686849c855709dc049815b19ae01e400a902b0906361c141828b1af20cd40b280b884ef024c0ad8cd7002a0aac6bd847f063a0a2c6bc8277066a361c44e84ad1b150cd60ad8cd7007a44046c4850f06270c4c6c542ab85323644049815b19ae005418b8279205a03846be82811c9e3e5c3af82ab1b0e142c91542ab82b6335c67a807484f30c5c049815b19ae005406f84f904f248ac6c3889d0a3a145c6c58d8d1b1228544a4427982b6335c03c8015017209e44118f85212a059214cc09302b6335c00a815d063e362c07083fd09f2147c28d85211b0e36246c6901d010e3eec880803d1af20a2c6bd918f1b050a5601a842f086e361446c8d8882b7056c6bf82a11af20a546bd8015095e363c049806705320ff46c5815d1b22191c91287bf101602d405b82ab1b020cd46bb8d8306f61fda239c1671ae50a660ad8d7f052a35ec4b484af1b1e024c00a815b1afe) (ReplayFast.packedGroup 6 0xc8c935428f808a039c0da916b03310a06890863c84fb517c9a1912123d64df213ac4450c5909ce234857084e3184c342938e8487121491a4241806200940a14239847204bc0988aee84732c540968b9c80d7023c0358325261508c60478519231108ae598812d1779068629b84f682b707c4a70415783f24e820a8c1f91ed5049e1ae8d2a81930a5c21240c58dea1bf41cc40c3869e0954a7682c7252606dc1b740b9826a490c2b44079a0b60daa036c0ff0151005637d86f3072d00461309476801f13fc0f7886a801303d485f400780ae50a2002c0071ae600240088d7b000a360c185837d1a0635fa002c0091346360c002810b1b1600446bd80071ae6056c66b800f1aee05d400480c3017e038c18c86bb1b2201cc3af83b711b900464b48008801f002400281071345002600280c90012003c6c3801122f2196427f8aa48023056c0088005021a00240078d108023002406080071ae60014071815b19ae042c0838d8b1aee00440ba8a771af500460078d8702b6335c27f85011b1a36443318488801f001c6b9800502b613f428585091b1645e46c881271b1900260038d73000a038c0ad8cd71b0607ac0048d7f020e35dc0ba8151000e35cc0ad8cd7000a00246bf81071aee05d46c180e3051635e401e8f9f00e6003c3af878721c2340a004c00501c6056c66b805f000e35cc6c181eb00123ef47e7886b0ebe00446bd83830d49004603680071ae6360c0f5815b19ae017c00280e3001221ac3af80111b0a005401b803d1af208e400280cd0192031c0ad8cd700f20a243218035285210bc6c48feb1b0d00560038d731b0607ac0ad8cd700be0014071800910d61d7c0d0401182b6335c01f8014801301b46c180071ae60014064815b19ae01e404280870006003c0088d7d1b1200246bc823b28ea361400a875f0f0e3e5c1398d7b051a36040bc90e0802b0014071815b19ae01e400a827900e645e413a4009864e001c6b98d8303d60014071815b19ae093405c8d7722f203146bd838300120adc2518d84818b00146c1806d017235dc8bc815b19ae02146be8003000e35cc0718f0b018a05e46c0829b1b1e1b843b18074818b190c0ad8cd70026003c0038d7303d6001407190031a3e1d7c1be881b104e360468e829b1b221afc6c740b982b6335c0418d750006001c6b981eb000a038c03c801502ea104c86e900303621d7c0d38805079a101a036c0071ae6360c0f5800501c603240ad8cd700f20de40368d7b018a0214043800f1afa362412081571b0a51d46bc80b922f235dc0ba8d1e8173021c6c48005010635d4007800306f2001c6b9815b0a4602e408681a10ebe1e1c9018573091a361c6f68d8d034b180420541a182b6335c211800482af0314007800306f2001c6b981eb000a038c0ad8cd702ae35fc0838d7702ea34220abc0c5010635d40428d7d001e0de40038d7303d600140ad8cd700f200540d291791aee05d420981571fca1e340d8880d034106961938379000e35cc00280e302b6335c291810d034a1e1c0ab81791b0208ac3b387690fbe203c14d8d8f0dc2267419d83370bea1034171822907ce3c5a115c15b04f2335a0d2c15b19ae1d7c13c40c586f2001c6b981eb000a038c0ad8cd700be21ac7de875f0f563eac0d280c504f236120d2c0071ae607ac00280e302b6335c02f8079002a362c8bc810b1aee35fc810841321ea35d450b8922818b001c6b981eb02b6335c00280e306f203240638079017235fc3c48d8107160e3c0628aa91af1031611c89de817302e4002406d800e35cc6c181eb000a038c0ad8cd70cde0de40038d731b0607ac00280e302b6335c0ba8d7722f2041c6bf80091b0a12346c381a50006004486290f6801300fc13c90170ebe00447cb8270800f0014071815b19ae017c03c80150aea15cc00481071aee01b440d8231000e29842028d7b0b0e360c6c381e1062a4a1a003c0c51af625a40628d7b000e0de40028009045615d438f80e302b6335c8638d79053e4a32118c0050012042c6c5857509fa13fc52c8d86845703146bd806d1f2e001c1bc90311afa00248c38d7924ee360a104c5f90bb103160038005001202e60ad8cd70506090a003c007017235ea003c575000e01b440d80050012041c6bb810b1b1615d42b980e302b6335c03c84fd22e6399c23e8d911b12190c93f8d7d061e1dec0f18474817300240ad8cd7051635e401e800502b6335c00482430c86042c6c585750ae645dc003406d800a00240838d7701c6056c66b8079002a1d7c0368a61200901b600280090216362c0838d770aea16146c685f900da35ec3d580e302b6335c1c68405137e360c6c08411042d01b63af80050012041c6bb810b1b1615d42b985870b0a361c6c684fd03c625a405c40098aea001c004875f1f2e206c6bf806d1af60c242ba857300f200542c28d8d0a1211dc00c839304e1002603c801502ca35fc0368d7b0aea15cc1bc89390612056c66b80050a1202e40f18d7722f2269c352800921a21f0a05cc00501c6056c66b805f053a08ac05c8d8a80db35fc2ba8573000a038c063815b19ae017c03c801502ca1c7c1c88d8306160f3c6c3806d0ebe276c7fa84051b1a35dc2848a1522f202e68138003134d01b66bf8805002a01e40b2838d1b02360c207830b06f23fd46c68a150811001600280c5087a)) (q (ReplayFast.packedGroup 6 0x36600e83a101b248cc39c899e81af0ef439c83c5003a035c48083a513350f161de820d8e7e16ac10643bd803a0ef453188fb074a4e944bc43bd803a0eb447d40d9803a0e8491989a480d30254179401d81b225fc39d820d0b4a0072013c153069a213a00ec0d912fe1ce41de8a210e76083406b83ed11f6283406b8069004e00744928145025e17dc8f8899f1696054c4bc83c51bcd17de2e685df145a150c46091c31082267c7af8db50b6e06544e043bd81b225fc39d859f041903662d189750b56083439f80d90bee21b41de8069133e23ec5108f4702a612a4737497f92fe169451a497f946a167c5128901142226fc42587ed138a25fc098836d248a0d344e38db5134927161f480d6937f035c33f899b87d225fa4c7c24d140d25de27e847681af25dc4df8977138a035c10685ab131e4f6206bc99b0bea035c1e385ac938b25dc2d28de0937f167c6f0498d8a1226324dcd30306d926de359862e935b02d403949a383c6084a4cdc9770e7a473c9ed498f8e7a25da436c5a310d925de4bb898f239e27d24c7c73913d92626305882e92ef27b44ba897692fb118431a49758b4625d206cc5ab01b125de39c89f492eb0f1c436c5ab01ad19c630d86c30ce11f5630586750c59030e43688770ff21f543f680c292e31bfc1ee94ae92cb259459049698d561abc19194ae92cb1cfc59849638e7e30924aec739182d25662339248929b117431c494989b622324a2c08b254d25064a08dd301ee371a4a0c0e901d63b9a49fc0950009231626f804508520abca83844a84b323140098258927302040438dac926716f428c9424832f17e40cb492398ae1d04667491d8e7632f2285c50b08f9201e78685708337079c88283d1100e1e640cd49158a8e30ba486c031253d242e37f88f98ab2155c01a48f597f631841fb8c2491d31cf439c8c2891bb140436d852c91b7183c359820e91a749ec46d863e8bfb1a3c2fe4897912e234662b8ad7075e2eca464c51b147922d63a4910321b122ce0469294915b020c830419789f603d40cb906c914b3fd435283b891473fc4393406780ce0134a75489d847229cc09a8a8c8aff15fc002489b967a2cdc1d28a7c912f1e74a8e8a88912b1cc4a2a873291233cd432e488f807603b40bd807290fb02141838fbc90d3426c01f9508907f02140408dc090631d8c8178e66905f11149808274905b13cc93284ee8823151c0ca8410904f146c90d48238e32207e2ef8732901b0fcc1f58b0d0e822cc2405c1951fba1f8c3f587f90f4e3f6c20b8f70901307e40d5480587d6168c3e1c59f189d091695782450f851fde3a08c168feb50cc7ee47e18b3e50123eec45d05a5052e018802502951f6693c87d9075e2a8a199c0f3066652dc10b47b78fba1edc54047dd825a04bc5c047db8e8230923ecd279170d1f5ea908b948f971f2ca7a812f025a2e7a3e5cac714ea04d454747c7982e19e460a422b84562b823e1c3f707ad1f0670e89931cb11efe37d836127211eee53487bb15e20ed457547bb94d20ecc1d78b0c8f6f1edc57e813114d91ede09a812d15390c4618a83111d791e862f4936a8f3f315439e8cce8f3b0ec41d98aae8f171bdc37e88d28f131cec39c8c9c835b06b42e447818e7e31f2330c1dd0cc10f3e0ee83ce8eff1424670477d810a53323bdc0db27311dde0f394428ec7140c434474f89b233ba3a4c4fd213515de04785768e6f042c858472983e63eca378c61b29b118d630a9368847f08fc31a46c58072530214ec1d105390a7e0e2829e8d7f0204a4c41af83ee06ba35dc68f22851ad607f95008d53019486945e78aa6179a352c36128391a663d094488d2f4d9453f468386be4d1a04fc09f255919be07d91068ccf03ec92e41578b82055a332c0591ed9198607387488cbb0794a59465b8a0a13642fc9271276a3f4232cc3230d4e444a32bc1ef1b41195629b845d09dd17ae1d483f70bd518be3178ba90e7e2ee2317cb730b562eea2f5c353070d09f6348827c8bb309fc14186ce8b67184c89c459588ba163e34892c68aeb1a441c5451f85064ba2288c00503fe4a0c30344ad8cee182c22292f7235e211a250c4450a8604bc8f4449d8d0643ca24ac62f23ba1102244c48917262ef41d58b7c891312245ea83b117f512261d183a718c1121e811816488ff17aca11447b8e320e5a23ac0851fa90dee1bd891d1b3111ce0a9838888d3081c0a9829888830d3c1b7443d8d1e43ca217cea31cc605d46a04419832a08141fb8f71223a0f5a208c4bd17361a6a207c3531135102e27e852a88130114224948f0131101e12a886f0fca4d24317440584aa21bc3f295130c5d100e00a866887fb04fc2b7844087f713f487843d583be084a1e7c17b21150ee62c28d0a876f04b40988b028727182c38486f08723041ca06438f8d223c6a1c6c7150bc61b2c397438b88ba19021c0c6771bd506b60d381ad03f2170a1bdc091123a396c1758e68867b00e402180451a710cee011802f02890cde06690a8866b03ec05743218e2a1cca18bc62b00ee48fc22643138a1e133a184c50522e10b964d384fd24790646043819085c30b1c9b742c392e24ba2158c69d23620f52155c639215a185c97642a5823206a214fc11903e206a214ec0fb0537014c0554299825a0e940c293a71c010a569bd9353175900ce01982d905be) (q (ReplayFast.packedGroup 6 0x1854856944508da288c37f93431415049e4c381230e42024c2d2872f04ba099c09386130c3a341a397c987024611842d287210ce64e140934433822e26ea093ccf1189d048e38c8987012619cc0938615223242b4429934308660d8437f8123289910ce30a8432824f049c1dd871906aa261c132837707e219cc78d805b028a119608b8398850b3cb439741279a3629744eb82850e321ccc3988a810bbe0c8c13f812726720a1468d8a5d13ae27ec2324127a85a049c1cf49fb8e320efc67a921919ba1764691446588ca1ce439e8c35188627ec5c9924517fd348e00a818099bb1c64691839488cb119466e8b930cf22e42678c71901262a041f683bf019a036c1138cf099bb337433c8a789a4f1c14381873d187d346e14287210b5933ce39e8bfe88af115c31c49d781260a144eb898714ba184c38c8181050619cc91b94ee97731ce45dc49d7930e19cc38c828301261c844eb825d0f7e33cc62749d7930e19cc4eb4a1b8aca416436384ce8aab22749f5856288cb0ecc1d889fa850b024c4c3855508ca114c51182850e32058451e9416850b024c4c382851a3615542328453144634922aac987050a1c642aa85850e65155668d87190ce61554a2686fb0c71155631e86fb1a490a1638c8987012619cc30984850aaa48d41428a1b23cd349638c839f1a4709fc5404d2188ce18e268ac2651a292af633989590c8204ec55e4d1f91f2170a68ec4b1291213ba68dc71f012619cc30a9119215a2a2c42993430867346452689df08660d744b44d1984ce097401a4d158ce61902688c0cd01be14fa56cc4210c0d2af63399445012618e437c86f315b12a2e30a855494f30ed41d88a8a94bb1c6452e4a7194e22af404a8a789a1b49d428c828688ff154c23f42878a9a49ca0afc71d072e0e64143815f23f534262a686fe9a0f282c5214d0381da37ca680d16f0dfd171e2218f3e8ab3155c2ac84d1275e171a66cc14119b12b663328570951350b494449bf8a9a2e6a4c3c9bf2172261a4dfca890cf619dc4c3885d137e32946808ad907d24fea56cc6770cf62b641f68d031a0b16946474d038cf619dc59483b30c520f8460f4d01951219dc33d89bf0e7a31624dfc987137e0efc141871d23e2147c00a85e5030126fe4df8283151219ec39e8b9306aa0eec23d49bf937e33ee1df82830e3a47c428f88a5802a2292314c34f0a86517431480b8937f2a2433d8c15151219ec4c393fd0b4a19ec141871d0ce61cf455a8c35248a26fc5ff4c158e7a310a4dfd463137e30524c3ca890cf619dc4c38cf98e76330267ad1f10a424862678d1f12432109466b8ceb8a420c7c070498799d606c4a0283bf171219cc4df898699db1cf45c94ceb9512338c33d8ce58e762c7a671c3ed2809338666e8ab507662e4a66ec3b520e1336e5b982b897731cf45854a89951242e459c4a8996722ee439c8b2519422b5439e8c5507d247c41f08bb10b9a177c60d83b3025a2a246594a85950a3f7266cc13d0069335e1df8347084930561ae91f1073e1794a16816707be00bc91444038e3a0c7c2014bbb8e721cf462a4bb98e721cf41f68c5497531c741aa83bb25b11b3636686cb01c12e6e9a0907c97130efc9844b818616003a5b9c61d05061c7403d8a23072d2ce639c891c8737045c1cd49878c3a0a0c38e80930ce647c490c9463130e147c1cb9413281614840fd8f39144603840d6809f25e92c0e141938287a7150c09a83d295fb00f491d4aa586a60b1c5524aeb8a8e3d72554c34d07012a9625e8547032a4b942dd485590aa16ea54ecb9b23812a4612a844095133f742a38a85832a4e4a540d4bf0e6129fe0c0839494ef04a4139803494df0cfc1a280e094db07cc0b54a69819e037411245ef8bde0382418c5b11061009e2a3870d074a009a531c3071d7929862f28a5f8d9e1cd252ec5e50e6528ee1a38a3a900f03f4057401d803a201a459c01d1165251600e89449217007448548f9803a23e2332c01d0cc9225600e88948f7f00743df43fd803a0ff2140c01d050108c600e823094b300748f64a51803a3eb2003c01d000d277e00e89de949b0074a3a415d803a0572488c01d1221290e00e9420947b00748904a3b803a410251ac01d28b128ce00e945484fb007413e45e7803a179a516c01d2851289600e91f486b700741ad4533803a14ca511c01d282914c600e8530944300749e54363803a0d8a50fc01d225d286e00e91ea942f00748164a15803a462a508c01d2211086e00e821a941b007482240e1803a038229ac01d0a6900d600e80349417007478649fd8bbe44c24fac5df28fe500c2e349ed90820d4c3ab489f8c1a21241a9870d113d27ae1a98dfe909f445442749e9831649f24edc2550929275686b85c6939f1ac49f849c789fe14a2375c6eb26fd2716a5e873087af0654460913507ad270602b906a937f0a0c37849a58dea509449990ae933f02c449f499b8e2a37c24bfc46d240215c24bcc0b123b601541694975a85e03f41a44925a3764bda480c255246123ee43686fe86cb0d941ab814290db007482e484f8bbe1cba417c6c90e6117de36191f6859f010c1748233012e3f8416743c5822e059a0c0ca8502cd05e668981811cb105de0bc81771a610ef62148448841b3ccc90b40d98952181a06bc12f105d007606b80d9003a0e84919820d133d) (ReplayFast.packedGroup 6 0x348a17ec2fd17251b0636083010b72172c05c81230e761c945688cc517d62eac098834d261e0db422187e30fd6163c3fc884907ce2d947b48c17195e27a4a7645cb8b961b061808cdc8b970c0409185b90e761e245688beb16962eaa180c26b0172167c39e830107da30d2180c73d02460fb45c98bd5156a0bf65a58c4284d70fc405c426985fa453a05cc0b90602172c18087230e7a02e409186730e4209941f48c4f17aa2c2c55a8c5d186a04bc1348c590c1e167c621914b0a8621043ab835307c62ffa134c73d156a2c2c61a812f071630a4309826904d64e1438a8b47016202545bc940f0009172e2308d1486030c042d280b90b731c842aac3e9189d14c662a867718b10c0605c83e90601113601884d08603048ca02873d156a31545858c3517aa19dc62c827105bb167c62142718e2a46dc8e1426b84d609c2093caef172e2cd44eb8b9c81731ce422685a501722bbc0918b7d089a049c5ce8a8d113a0eb485c82dd17421e44421899685bb167c5d091c302a6296a166c2dd0cf22c8a05cc44d0b4a1ce405c81230d82113205cc0b9089a049c09182cd17ba324c6478ac5074e183c73e87e3263e048c5ee83010b3e31fa180c1530f250b3605c844d024e19cc44e82cd0a620e9c1a68b450fd621248a5930f0886167c2aa85b924b20e2c18084f68b73048c65286770b2d14c622681270ce61e7c22e859509ee1d642cf8d1c859b227422680b9024e16e41d3834d261e110c298858f0b3e22741d38b450fd621248a587a718d215545ad925903fe0b32298c44d0e4231c4222859f0a6116e6091844d19e216e42cf8be28b731cf45ea846d0b9502e639c85b902461134339872501721b0658a8af714e62d2c36040b9828e00449688629016202e45628c6516ae08e449f462984ce09c205cc14725a2004439e80b908864e142cf826701622c7c39740b99a0e02e41a68bc307c22f522dcc739024611342dc8b1515ee2cb4592860d0c521b062cf8b1a8c53150c9df45b9889a048c2cf8597024e11342cf81230e7a1c9436086290b7231fc65493e913f64faa2dcc74719262d5c562860d04aa054c2dc87938532151c0ff925919051d1e5a5854327d22b72360c62907d6310c9ef8b4b156918a642e8bdd17c62f5431485cb87c22f0a2cbcbef0a63322c56a8b4b1941113639c833f089a165c23085cb0e763394660858f0a61172e226946d0b2f0cfc09187210e761c949708ce517d604d45a287eb1092452c7b487890f4232ba226c33f089a34da2a0ccbd0cee3302226c127089a165c2cd845b02462474390873b0e4a313c3c48beb198a1c541f5834d0c1a2d949ce82550fd21fac2dc918111021e4c2a085470ae232bc095947d17362b440a981871cbe00fc47589cf0e61165e321844d02461c8c39d872519ca2fac6628cbd18da1c543068ad10b2e166c3c445979cfa1fac3c987e30fde1fa4440812d069a054c14c8747040608041c38187062a1cc436086b12719113648e867719f20cfc091891d0e421cec9708beb198a1c549f485410a8a150c6578789090a17a42cb9148824f11342d2812685bb2ca433b8b24824f4dc439c812705ba113467c8ce50a63166c39d8cc50c1e048c5f58b650e42313c39287030f122b440a98e7d025a1d1c3f4864711020f8434e82c70f8d0b7639c82dd25a211342cd87150246024c48e94050e66518c2e685310bda0f846728d390e761e245f58cc5195e305c3068aea85bb4dc439c8ce51a22049c941844d02461c8439d8c4f18da2d945f58cc507c2025416e8c17058e166ca6f878902a604b46cc947d000911362e5844d0a6e4dc22e5c44d0a6e172c672c73919c9172e226853702461c8433985cb0e721cec39292e119f22fac6628d37069a2d14307838b08ba18e43f1824d0de64c7c1e987330a8a1e242f48cae8b97113429b872101264b4438a94050e66518c29885f107c21c8c39c873b0e4a1e2448e8c170c524b82226c739024e4a0c2e5844d166a2e5c4eb8aee8b97049c9418c6516ae2c5404a8147158a08e4002444d824e172c2cf87252506113458f8b1b169629ca58fcb45026a1fac424914b16b6275c634444d824e4a0c09181470e5d006e00d88190899172e093928302461c8439d872525c22d945f58bab18da2c7c04a8b45026a1fac00287a71092052c88f8f690ac6452c97c818b195e15042e587888f3f048c5f7867717e50cfe39d8baa824f0fac09383038b4a5012093c1270a6e5012093c1230e4219cc09380110b1e214c13086b50de60c0c19f8a80824f1ce409381230e421e7c39e8c29186a2e4c5858bd50e37111438d4d398e0a1c1c5f14d3799f219dc48e430386063c2ca6d4d35869a2f0a699c4ab0575049e0918721091219ec0934d3188b613da228c143006a114400e4d2f86a646ca5f0c70317c134b62a291c89a5752249a84b7b96f60e9c1d58b9096f72f441d88b7a9a4711fc2a994092699195e0ca8f608a1b143432b4d1b80b200d257ac73b15e91c6e1a68d0684871c6c1214be18e0a1c1c5f04b8f812a2e3a55ec4671579341e09a930e99e32df41d98a9699bb1c849704b8f825e00125bccb0b156a04bc002805b028927ee2ef832093af025444e8987828e0012397cb3b15ee2f6404a8135000911b6a2e81352389049e96f8b7907562e3a091c0930ce6261c38c8123024e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xab415385a51506177c40f80d9066a0dec39a4a838d222a0a67fcd0318ad32a62a28ca898ff0f1c585482f905e0b6262bcb31184a2b8467f8c60950723d43a08b0d1506315a47ac8f518fd341e7b581f90e69340e3a0898998ae316c6158989186d10665a48b4314fa2cf4573841916c133fe5fd841919752a0e55b8c5b18562a0c61b4ce3804a008c36486c705b2133c3574a3d894644fa51cc3c713270fa43e145579a1e06aa1bdc7170dea1cb42e285c322a21c5c93f855706f61d045b8437b86f61d044c940d787de035a2b6c73d0a6110d651c8e111a5205c4728432fa5da014c03680a909de033c96b40d781ae0e2c06b838f19c60d5406b871904ca0eec89d805b19fe0f8c4ef83f102460fa419781450d22045c25282bd1e4605d4344432f886a016c09e856d029a1bfc1978a3c99ff035c679c265140d338e06b826507d2337650382fc99b715bc1bb4cd98e5a51e4355432f8e7a0cba660c8230b59189631292c28cf3151c33c403390da00cc01a49df8e3209fc1cb44f58a9a342427a92ff24e513d68dc8d09227e3d2c4ef4455a276050438c83f106aa115466c827b08f5115622a920b09ea01b4277445b8a9a1324939845a81af035c3908b0b87d21d1a16ed1b91981035e1f882dd06aa336c38c92d907c60b74091872107d2337462787390e7a2eec33493df18922ad45858c590a8a3d9c46081950c1607fc42080d71ebe30a42db85cd259133761f482dd0e421e4a327c60b0c9d1e4e4118c4e85bb0f8c1f883e90f260b72629c4451f0d19a639c8cf28b731a3433442dd87d216e42d282dd177519e60ca85ba8a6314c433d867918a5336e1f494050b4a336a650c7150d861a346504cdb87760fa41f185b917760e841f882dc93fb177c82889fc85bb1ce417e869527be1cf45858ab505ba19cc33b853123fe331638a8ca085bb395c4548843132e0b72146c2a7051a1bc2660c86d1a1132a622292d304e9328630d86ad1e2e19a263fcc2516622fec5708c9707ae32ea5ffcad7191a32d460e8b2726be315a4c9cbff15c11f063e0899319fd31b62589195057931a686f83b924e92de68f288f90b89155e5eb8ab716922de462244cd8346155c26685c885d30ba45b7462184ca0b4a263c621006700cc2634c5d8a12340a620d4f3192d0c7615e831d057130ce19b8f2305660af43468288985b19d45704bff97f6054c65641ad806213340d64bef81b6032c1a44be38c6645342228c7697c3178c363873489432dc42508ae097a7325c5708b3119763d9c61244a198fa325c5988ccf094232b258fc341163d2f0e34990f2898f131c3574ba9a5362b5a2f3c4a509460aea265c445192d11fe25284f682ef11fc26585e682eb05dc6b58eab02ea39ca5cdc73f19612dee28a919495772aec39d8ac08f831f040bd81751be9264e4c98d1296f3054c1bd4b2d97da2c8e39f8bfa8997132c0704b1f96061092323cce9202e03946e946458c8a191c3248efa8c8b3b243228ed296370c8c16c47cf9d5e36ec1748ebc82f31f3c73b8e7107063b3a0bbc17702f12c5639c873b19892c26018802502892c0e06680db044d2bee39c8bd885eb0bd49b04aeb96e21cfc5b34addaa4e2b8256ac03b00720012562c0ed042d2ace6858732954f0c7c3674a9799aa1cfc6634a83825e262633a89888e231c441e3928e92df00c40d3445b88b644fa48ec2830d1a336a44ec24d05e11f86307896e8ea74aac43b42578ea6095a360d3e30d811c8e68c94768dd31c8439c872318851a5e1b586e90e4d1a2639e951e8be330d43758c28876f4afc1db8aa6827f04fc09d8a3c8bdf1cf439c8bd487570c2c7bf42e588520b9211cc89d04722b1217ec7e105f90c0e2f885ee85fb0bf45e982fd123a1a5c05c868917c20bf41d587271152210c181933d0e7a2acc4cb83f11611247639e8c4087570eac1d68ab28d2f0bf41818bd30c5e1a5c05c8707069a1c9c454873d12390bf639e82fc8e5f0cdc508438b8d2209941c5431d863a0a2217ec73917aa1ce4397873906060bf43448a9715690bf639c8c4301724db439388a71152210c39c830305fa30d42a18c59156a183c4cb840f07e20f8c57d42fd8e7230d42a182fd15624c845414a9785fa30d2539c5cd1b45296e34884611e35100e18e8402943f1a3458148dd81ee2372104c4ff0411275e07a89d687f703b41fd4a0f88ae287a4f4c6f7103d090e342824293c30e9473e44578c2e115a49cc0831271153e2a793cc87fb15ac1fe431780ca409a0c6c083031900f601e8316832301940c842c3877e0b0a079c0f3141d00260f180088413078c10449d783c653524e8cb7b2875273e3469236923b30cc4e88ab2922b1cf439c8c55080a2d1a475c73919d91f1e3439384829b0a1c26880dd029a34323a3c5a5189d1a263a386870d111e4e39c872e8aa31bf42a8854f14420dda3a3cba90e8d1cbe39783ab27c91d1e1f494050fc21c5439c873d17aa2ad41d683e31a7202e440f873d18aa2f5462e8bff1886312430683531b551cbe5ea83b5152d1c8e2cc8c4e84e71bf49e6835919b209cc1ad46c1922a30b22e5cb1522962c6a05cc739017112161a994e284d712944f040b9817209ac671430187da313a135c5a50e420c04970826b0b960c0436080b902461cec65e8541198a2fac38a8bab090a4fa42a28caf0bd2) (ReplayFast.packedGroup 6 0x1d7439346bb98c6300c9718b0e829b09040a6412799ba0fac09346ab9c020db49658bdc856f2e747b48ba4824f1aac06b85650e720adc09386c704721c4435d8af7012a2cea35dc34d074e1aec1b64711828e08e400242b78d2202c431482b68dab1ce419f952d074e395c4548ce50fca0e9c3908b4525c11b1e6328bd916220e9c5a286bb9ede395a355c5a501ae159435586571cad1aae2d28ce50b4a22a43f280d70e761ce4a968ad113c22eaa32bc73b0e7254b41d38baa86670c2c20983328c8311841694625a22e0f641a98b7c8acb19cc88c80b881bf159489982d901be486a310c73b11dd187e0ca8e788c3320bc16f455b8e32036c54045598e7231622aac0cb0c31154e28a85130e6915464548e568a6702545b844f58e762b8a265cc2b18be12f462544c98d921b1c070426980aa09a2250c73b16c911be1ec910d057e11562599058889b330c39f8cd288330eec5fd43d78e7e32b21e3c96318310eee3a08bd6871f0e3c5f2870917e90e3e385870d194d0d6639c8c8a85f32d7404a8c6a855b132417c42918f0231ba146c673215a02e2139c0db01ba298209ec77b2309035e1f1813d0e2215542cf813d0e22035a132c6d505d9035e1f48c4f027a035c38e835504ca4b6206bc3f1027a0fbc65080d707d209cc38a881f15660dec2ab846f05220ab419b4273827a0a341f78ca10e2a207c2ab837b156604f4650826501ae0fa419b8ce704e604ac62b8419055b1d045868ab717ae0ab46224273827a153c2a882730c3e29da156cc4b18be06546c9428d87de04f44fd83f101ae0fa409e899b06b109961f883e9189e04f438a881f01ae0eec09e83e9071e0a3413282ac871f04f438a881f01ae04f41dd83ef19420fa41c782ad8b4a4f4c47a8bff266e1d045eb8c4518020ab462f889f0ab10e3ea3b813da74a0f8c09e43778aa64bba09ec3f107de04f219bc7db180104f64c9833707d2035c09e824d04ca2c2c6608bff08de0f5c1e38ba9229a308462d8b2b19224d7c65b413d871e0cdc1aa89df07d204f406b913b06ee11343c98b090e32156c37f860908de313c5ff83c707ae18b4221945314ba14cc22a446f98c22cc4570820517a511565ff812b07ae0f1c316844309ee13bc7bb84b30c0e17343a08c370f7a312a226c0d7066e0e3c09e83e919ce115219bc3e90f860fa419b8c4e878f21d44248741078d0f5e5ff89eb0cea308462d8c91196e4d7c56d43c7855a156219bc3e901ae04f41bb85a5066d0e3e1f48c4f0b3e0ddc58583e9077604f406b85ad066f0e3c2ef89fd0a6e49645348336871f23d45ff874117ae316c6008c3727c60ab42ac870b0c1627b219bc33714bd0e2e01180a886ef0e2c09e42ad961a2adc0978c3685232cf45a18ae716b22d2453e8b6107ee0f5a09ec3f107c64e942aa859f02790a1e2658c7c84c7098c3a087431979098e626873f18a9096e35786ab0d92461209ed3a504b604f41c7826306aa1c64660814d24160a1a12dc38f027a098c411871906aa0ab489d825b04ca13d423d829105bb3d1c2d64263a74a0fa46278263071e0ab41f485df23a20fbca6885a51612288416e4263a74a1554156838f027a035c1f489e9089a47441bb925904b6098c47c947f095645440b99400871f0e3c9d28554871f4e942d2838f027a0ab41e383550e3211ec13d846f16121892237c3c7055a0e3c1f785a501ae0fa489d93131a210f1e1f480d70b4a04f41f788f50e8226221c7c3ef01ae04f435d8a5b04ca0ab41f483c708de0d544ef8a5d0d220e3c221805b094a051415e80291e4a14d430385cd094231f46128c9719aa32ec32b8b3089431d0462d8c2b0d82312c46d8c5e88df0fa406b86bb06b10f1e1f480d70d76099489d835993121d04686413d827a28e41e3813d06b20fa41aa83731472281c09580d719fd0d6651c813d06b20f1e4f493a50b590dd650d843120b10d6609e835906aa1bdc1f7882f14721bec06b83e90d5a338c05893a5078d05063a0873f155904f69d2813d19e605041f480d702560dd41f784a085bb0cec2ef94d1028a013418e8c3301b105069d283e901ae0ab41f78377262604f45c78cf3094104f632083e908de04f40a082dd0e1e1d1a237c6210c820ab41bb913f09463d1c89f854d035a098c1f4846f189d1886156826519b61882320cc7f025621b467993a507de0fa406b864099ff4e9467f486d98fe050409e8b0b0e1e15ac2d386ff10da03449d14c7f87d20ab41f780d706ee09949898a39274a3442250c74109422b8251cd3a516150f1e1e38b8e855b28e41564ba995c22ea456d4b8f971e2ada552c5df038a27d668187328ab331148a58c36855b0fc41f782ac889b177c534855913ea170c22693ae93132d245868bd7185631146008c4b154a317a320d4011a1e0dd64c48c60855b0dd415643c78e8223d2156c3e901ae0f1c1dd82ad056e31fc3208d11a8022e3c687c74109432cc410284a093d72cac33a8b268c830fa406b83c728020994156864108860f8c88c83c701ae31fc1dd82b707d22e3c3a08cd517f6334c6568c97184a183c385854313d52e3e5a48b0d18562e3c61b4d0d99aa31f45fd8cad16e22cc465d8aa518490ade98988070eb202bc05882b7019a008c1444d038dea51fa541c6010e650dee78c8730855b0fbc1f883e307760f1c06b83e9189e)) (q (ReplayFast.packedGroup 6 0x2acc09481a10946129411f831c8253188c37d86f9014a073c0eb8129006513d61f4940489433fa4362446d8a723dca207d2eb1ed50fa61f682b781ae21b406b82b70c4e0fa439e853087d30fa4207834d056e0bf434a846d0e721cf41f28b4704aa0e0462c91ff272911b620782b708da19a425086e90e061a22250c73d0e721dec61a446d856e2ee2207c2b711d50fa62f782b781ae0fac15b86270a8202e433b867b0ce642e41f082cd27f6307c5948ca508da3412166c6c319890ade06b83eb059a0adc1f487390e7654b49f38b6487d34dc4166c5a507c20fac15b82cd07d2103c250873b0ef62d52250d3a90e762efa207caf5069a4ea427a43e9a6e20b363c082b70c1a1a5472b82cd1152177c441832104e627542598da30d350ade1f582b707d20f8425082550e76165a1f4d371056f1c9415b83e10b32154439c8b4115ca2d6c3818a7a856f1c9431782b707c227f42cc8b751cae22a43fd88570e721f6c5c28b7d17422e942a38195081e16ec312860907d11c9639288750e4233943bd92e090eb4dc4392c7250f03154439c8b570ef62b92392c2b70c5e27f4166c7391cae2e745d288a90a8a210c11c8562856f189c06b82cd01720adc390899b18e50b3616682b70e4a1e0413a824d15f60d3439c91a318f51c964cd82cd056e1c943c0c3a715f51c9613a824d15f60d341c0873918ed030e06191d2859b1e0415bc2b70e4a0b32298c0b9133614c2166c2b70a820adc16688750cee19ec05c8275049a266c5f9931d0fd6212497e85a529e521d615b86eb8172266c9fd42b790da0b3413a86eb056e093447f952c8ea70d3c69a42b78b4a09d41268739056e1d4c43a877b17b921d61a6931d23461fa44398633088a266c6494753991e2fcc3a98be2856f1ce41c0914d069a21d443b8bdd10921fb422282b68dd74dc439c85a50dd50b3644f80b913360b3244fc7db113e1f6c13a824d11d223fe1a6870728660daa474c73915ed227e1d383b314d51fd642492f68fb71ce4577479fa8fa36721f4c4b3057e1aba13ac3e9024e09d45dd43b5876a2e322f8ca5d0992486213ac27507d21d7213ac3e90e421d1c13a4551880a154213ac27507d21ce439e812310ba17c2381c12d0e0a1fd22c5c61b148509d613a83e9280909d606b83e90e424d9c13a83e90ab3266c17e427587d223a41f481270ada0fa413a873d0ab109d606b83e90c161cf42f78bb90e722e4c13a85a527c109d65a291dd04e90fa609383e916720fac1f481270b16150639d867b0172266c2a045978e72305c42e86571145162e39d858b0b2e0fa4a6f83b31cae22a420287da8b17165c1f4873b07c21ce46728ad10766162c0968b63167e1c0c3fa459781ae0fa49b8458b84aa0ecc096840506e222a43f4872710e64f021f4c58b0b2e0fa43cf46ab8d5603823cfc71b14ba42e43cf83b30e3642e467a8a5d0d56038439c88fe8f3f1c648f885f724321aac54091ad09911c6e1118cd68b1716942c546ab8e3247c42fb9219077e1b2413f889f14fd17de1df82830a3e502c4dd406780ce014489f458b8b2e0efc1f481470e3247c452e83eb07c2177c2ab8cf50c02335c21280af0682162c39c892901c1165e06b85a50d56049c2cb86e70cf62a522cbc59f024e17dc4c987390b2d17de35581270b3e02e42fb899b0e3517de33d80b927f62a345d08b9d16fa2bbc8e185cd0bed1c6e33d872118e20b343cf871b18811bae42e8b9d0dd62e5a355c0d710da1aaa373ccf1075a287a355c5a501ae049c72b88a90fca210c3738ac30e721aac5d846e781ae395c45487e510861ce411c86ab173a1b9c5cb4a1fa88233c24f6c3470682241c07049eb962a2a5a0bbc02d02ed06b62a681ac8dd31cf4374415f86c2057a1fec13b07f927a606b907c8a1b0c6428648f781ea23da3dbc1b10f6d1efe1af87be851f0774147496f844641521cfc96f25f10a4e149839e93bf076c2f949b984aa2aa24c9c73917611b9e22286e70dd523e6a98920a8f8f1ce411c4127824e0534336c71d0c261f1c3428283091a19b22bfc68711f20a0c9aa82b9020642c20a6c57f029a1d721dac3b315590ec61d883b5150d20be5168d1e8aff15fc2d28a070b3e049c52e814d01ae159472b88a7105e264c411812693271ce496e873d10ba19a43608b930fc31f8462c49899a4e1c9a4b1ca7917220ecc558482f8e320d7490c8d25151206023aec0d70d771ce467045cb8e722ee439e8c350ef62e4a2bfc14d28090ade09a89b8827f1be409f8570829b0fb42bf84610f8e0adc503812701ae47c467a855b07c205342cd85f28aff0adc09387210afe184c50f85ac8aff0adc503812701ae159490c8cf50e422a9c3678b03084a0e8439c873b19ca4b843bd8baa856f169415b8a07024e486467a831f28ee1b3a15bc3eb01ae051c2cf8a07024e159438c91f110461734300842507c20e84a3b8e57150222a406687fb1086215c39c80af04721c4441782b70b9615fc3ae80950d75090e141824291a7503c469414d829a44fa47cc687297523d6a0589bb072923be90c8b1f297d236e2f491f0913f0efc37986fb13be2a02436c86d0e7233c2436c739074e0eb45464127824e281c1f682fc89431ce4250482f96da2d445ab8d2d16bd1f6e39c8b648f2711843e347818e722e5a3bdc1350ebb47cc96687268d8f) (q (ReplayFast.packedGroup 6 0x29f20d0cec90a123b3a06ac063046900ae06b80d5034200ac2fe869881ab098c38e81a100560a0c343923501aa42e48f888db1e72147a06ac0d501a6034406391fb0a3d098e0d0802b2a5e035406987b28057068401588f3061e098c4f3430f875e035c4b9426381ae00ac0d088f312e60ecc5e18a548343035c0d04235846a0c3c23a41a18a8206820b0c71f02c1068613181a10b56163413080110b4a16542c788d50d22049c22188530c120fac299846d0b2e14e427a86b30a860fcc27a853908da1f2c2b38847110215b22c6c1a10b56098c01583eb112d15b634d87411046132a236cce108d914ce4b1856c84c714cc13186ba8aff29c400245338a6615062cf81a08a67150413183a10a661c74141857f0c26099c12e86a50c3a00d2299c5410bfa098c236952504c606842a085fd0b2e163427a85430ada188c2368691014a14cc1f386210e820d3c55b8131265a211c42588810fda0b841b7898f18bd14ce2c8862307421eec0a387cb0a65029634885370caa11742988457224e029431a906b24b23cb4303458d8b4a06822a0c263034200ac2d588d08a634b442984533812a001415ec759100e4c4c15e4243848629f2298c5370caa117469584f684c70c740d042439582051c3e580af127e29d20d0c533048606841d0854104c6153c38f85310b19098e1318c4f074203242a0c02b1672090a299c73b048514c638e89cf25b1090e131802b0a6232fc12182630a6200ac65f83a101921502298c53304c614c4121c54f0486098c38f83a1189e16361f688ee8a9f18d45038a8b08a63462299c263074214cc62780c98d221c6490c8cf504fa03243df93430042502c48586150bb114ce131853180564f1a22dc0552655032667a91f10ab2032422d41ad835a23ba22dcf2903f650fc212428ba3e21c64343828a84c717f40158bc304c506b62a686151a1206b44bf8a22847f1c741cb417d9ea2070a04fcb59026a2b9a015c23f0c4e035c04f801f005222ec48289830d320f844e583ed125e050c09683eb003e0234015808b297209b470f8dfb07a2388a04fc17d063a027a1e4c195174d0a460ca8fda813f05f41f6817d0742027c22d428b8a3e097c2c985f6813f05f41f6854f11b6027a0b0c361289d027e14580d7028e153c0be823f07420f841f5921923e2537436184c919ae03ec08485310f964b84002809f089a0a44305816129e219d4299416199520f2204fc71f098e027c2798911144605842c69269072d154690c855119ae13222a7c28b02fa2f0c2d64535a60e4a6a145c28b0a632f0c0be40c9a3e233d479480c90be51256120854e85170a2c0be83a10a6a116e67d871911dd0b0e2528570851705f411f83a10a6a12541f081758c36537430d853101ba116c06b83eb0e3247c42ab94111e5207ec21282c3052e0a2c226861f15a6332433a81748c3f1cfc5708c25166232ec9ee82070c3d14c606b871d0506504ca05853125cd186e30d845b87c2116a24ac17d0742125431283e101ba036c1f5871923e204a4a0881fb03ea0b64a1e842505861abc14b828b1e3a133c2188c6c8c4b125430dc59b0ab333d42f991f0892b12542a8c5ed23e112561d0817d0a6a08fc033c3e10c4e0fac03380d70e32486467a89bf099228ec03e82bd0ce628f409583c7089a182c24a873f175a276c5b34495977a4f7424a40678a9a1c741418b890c361a0c0d6858b2682019c34682b88a6b0fb40be44078e264dda064c0c928210f265d38cb718262d8430589da82fb05f41d091ce87631d045c64345a5a61f520becc4f0b3e08fc06b859702fa15b4384855908da1d1c27a83a1068a18841d883e707ca1d0413792190f96188c5ca86b1080e21e432743458e12182c2a18741156e2e5495c867e82fb08fc06b846d0b2e313c31383a10e3a04a4a72861d0d1a2974984838d28c627145b9891d0a6a03841e490a3020e0d1492c8b3309aa13c406b85510a8e14e430686210b22134c25e817d0f7606ac0ca8411153a1b643118a6f1d3905f62a884bd0c42086c1f98623058e470475388850e821f9c55b8b9502fa2a42311cb4926622cda310c7d91801165e5d18acd075e31122b6cadb18b60ebc5db455988da0ed433a93f715b515465d38acf075e312a2a0cc5115a60ebc5d645398c5e2b7c1d78c5e8a631a34141871d00f6118c1cb82b90dfa4cfa27acac7186e0ebc5cf446da7ea2ef2061c2550185117e3a08cd2876b2ef433a8bb680db015403643b18e324a32181cf7b227508fe181801f005608fc390862701ae1a6413683b107da46fc13a43b18606035c31083b3234d0c0e181875d063b42e467a8a5d0e361aaa181c0d726e20ecc39d873915a10b5e18191f0847f035c1f586ba83430ec41da412986be09ec1cb40a5814a117a019c2b707e600cc1f4855880670fa406b82d709ea14dc39083cb0bea0adc26b80330c0207540e981a1094a128c7808d6b1e06460ca814033825213d42cf83e901ae0b5c17e91bf0a6e0adc39083cb0bea516c0b583e70066132403e846d0886128c11f42d78c4e15b211fc3e9056e06c44c488a910de18cc7398d6b15fa3aaa019c5370c0e178ca2d86ad1e1600cc0d084a3094a179c8c382b88067028c05281cf03ae038416b8731289600ca094c2b707ce13d41f482fd237e035c39083cb056e188c379859f01ae) (ReplayFast.packedGroup 6 0x3a8c0f18ed3010203fc76684ff01c6032c47b80091f7a1b4c3af8fbb1da2128c2c640138102019407f8ecd01c60c3446e8835001f003c762400380fa3b2476780031d9603e46a080ff1d9a3b3c35c80131d8d1ae627f803f27e5004e765808701f63a8c07e8ec300ca03fc76680131d7a0c1c47b86518dc2128c768401380ae3b2c07d8ea301fa3b0c07c80ff1d9a004c26782fb09c741ec1cc44cf9a8226cc7574013810e019407f8ecd09fe1ae2001c0fb1d46078c07e8ec300ca03fc76684ff01c6000c294899d11ba135c7688ed309c63af443e84cf1f76004a271c8c924fe194490544cf885205b62518ec6802703fc76680fd1d86237476984ff01c614a426b91fd01f63a8c0f180f91a82033c0658477112615cc2bc86431cc649fc75e877d10ca175c2d79425099e1bfc018871902d9000e07d8ea301f2350403280ff1d9a13fc0718839106a3eec2718009000622b4009842f1d1611dc329c5732859138e07e83778e263b0a03ec0ff1d9a3b3c27f837709c63b2c21b87031b7603e407e8d411d860c34183807d1da63af441c88c91f9613ac32947039d9e0ddc2718ecb01fe3b3427f87030ede1dd47e5880f00fa3b0c08381031d463504853872b02f638a2381cecf06ee138c7658437018e1c0c6a0810302023b0c751830d060e3b4c75e88c90d4e135c63a902524963abc71494d10476346a381c4e31d9602fc07f8ecd09fe038c3ae8ec3020e3a8c3818e2902f606e43c0cfcd214d1d7603e88390e8f3f2c362470381fe3b3427f80e30e561da440787028e5701bc065872b214d138e07f8ecd09fe032c2718839106e3f2c3b687131d8603f408381031b763a8c6a084db2496429c714872b885e161c1e2471386163b12329c2791d8d138e07f8ecd01c614a426d84d91b763b1c07e872b1d850dde07f8ecd1d9e13fc03a8dbb01f203f407d8d411d860ddc4ce807d1da23b2c24782971d8d0dde6a0805f1d4603fc76684ff01c620d400188ad085e489c745407d81fe3b34071852909ae01f2001c05f107220d47e58009000601ca03ecf1d01fe3b3446e899d1da63b4432991fd06ee522203ac0ff1d9a3b3c27f80e3010201d4731806103da21ac389407581fe3b3476784ff01c6033c06680c700fa3a8c08084e31a823b0c01c807524421da426f880f1d8e1cae4ce848f1da11c966a0803901fe3b3427f94fa80fb020407f8ecd1d9e13fc392807d00111c9607f8ecd01c61c4e41a87038a521be626f8423891a3b1a03ec05f00fa3502154c0611cc5056671486bb1d95041681282a91d5d03fe07f81051b7635042118159214d1ba61cc8ebc8d7706c40da8e8b023249520acc1091d461a242498ec90eca1ebc3af8787084604146a0805f02123a8c07f8dbb02163b0c07186bb0a06068476586e90ae61614731865d02b23a2c087929f036240ec76246e98bfe055c7628e8b0826430235dc75f01021aaa211c1051a82017c07f8dbb007202040848ea302163b0c065842f02f638a41e285870b0a068421186b98d561d7a356c42f02f616142198e288b1b350475190a7085e05ec71483c50ae6161c2c68ec88d5703cc7624699878a38a2344c1e303ba077c7678e8b137a398a341c5851cc5193e9258e288c9b3a8c6a0842f02f63e3c714428b877e0a2a31ec4571a32283a319c7411959117e9548bbc873b288c1ce43f785fa317c5fc83f718451136226845f18b51896226802b01ae27420bec12d13c2081c0be444d889a18945fa80d7176e16946488adb277a167c65346258c4a02342264455857e11542dd462580560f846108cd10c660fac5b582c70c4a0efc76f8cf523e21c642ec88a525d118ce35892188c4b486438c83231501188e0768f928c432b0c01987ca8c3f2be409a8bde8c3b1704a3c461b8856137418493c3013118262b79434827f118409f863c876b0ed45d945e3804652d22cbc0852149164e35c84c08b231b4c295454faa5e035c2a7807a85af0d1c16b458da13611f477a864d1d8d023685c83bf01ae01ec0468029011e03440b3943d0d5d154e2a985e315b115d61d08f468adb11ac16993628aa34b547ee45418d1e443a29cc12d040e515a299c2c711123f721c1cad500e50a4e37986fb052650f21becd9706fa0e0c6dd44f582ce28940b24475980a2f145808b4326962e1a232c4d911b210ac892446380ca021c2818fbc88a319d42254303860650d221ec02b27dd0e6e1f3942a873308ec06b826c86c3095406b8b7e80ab01548a2430f89be3c8415742c381d221f214bc4fb09b23f4213fc0f71efa406c17184d7288d09ee3c3881b0af2142445e925082eb00fc03994fd01da3a920a6c05f00ca35a2094c2410286288c1cd40c98aea0532062c71911ea47c203dc01d00f60c7421e85ac80f700742d283bf0191019e920814c803b0c745e185ad00ce01ec1df871907da04a4228801d06c2119200ec07b003a09eca0982c2803b129400e4067978616b41df871923e223d42fb812907da0f8467a921907d62f0c015837900ce0d1c44a8a3b154e0a5c2a881f903f60314a1e839912d20d84228802508c651e42b8934f02ea048c7398eab1ad63a7c3958dd682eb0efc1f683e102ea4f22033c3bf0e3247c447a827f07d617dc1f68cf51786109479481f5141a26fc5088d3111de09d403393c884c71f1c3e54235a9ee)))) (q (q (ReplayFast.packedGroup 6 0x3fc76690a70ebe1f140a584d709b63b2c218861d27163a2c34a823d114206dc714811b00b600d433282471d5e455c75e423d8006033406382e305d60b9c7578ebd047a01741b182d88297429c3b0876d0072000c37b86fd01c6033406388e5204a026417182e705ca3abc0d88ebd1d1608f402e89e905b206dc1b1845906ae052c7144059818e033c0668a151d86032c5088dbb0202350400186f70dfa03fc76680e309be0ddc74582d1216e23940db82e305d638a4757811b00b219944f484270c4e491a168c0cb019a033c5088dbb020235040638a151d86043400186fb0dee1bf40c08e6302e21804714855502360b4417182eb05ce3abc75e823d0cca3cec16c84cd07350b4607f8ecd09be0b421bbc0cb019a033c5088dbb01fe3b3426f80c7142a3b0c0808d41021a0b94446876b102218042aa815703d716bc0f542e580061bec37b86fd019a0b8c173837683d749c4765410d85ca04342c18ec8821b07ac76380f91b76011407f8ecd09be15cc3a4881d10521db408642e58ae607ac76380ff1d9a35042c18ec9007e0b920f5c0ff1d9a07ac27e848d1d910dde4b88ebc861f401c6a042599a8200e404080e3202d07ae76280c7019e033412c8ea3142a3b0c185830f1b7604046a080390102038c2c28e6303d6405a12ccec50ae6000c07181e106ee35040818ec30616160c2c28ec91cc609640b78e2901ae046c304437781fe0c0c766430f81fe3b3407c80fb1a823a8c181c583061e3b22152c4fb1d95056635d8e28821b03e46dd81011d46492c71480e3019602640ac81b1036a16bc082c2a51d15000e07f8ecd021a3b2403284fd060636ec00183771d8e137c76281011d46040c761808101fe3b34071830b03c203cc80d876b0dc204147684377894a000e1818dbb021a3b246a0800301fe3b3427e80e306ee1b121e2c5730e910dde8a087688007000c1818dbb01fe3b3426f8ec7018e033c066810d1d92065c7518a150bcd065e6dd8d4101fe3b3427e80e303fe065c0aa87ad10720c9c76383770a52198426b84db072f3a2ca568eca86ef03fc2fd8ecc82b3038c065924b01321d8c0ac432789fa137c7ac4303800603e407d8d411d46055480380fb1d4603f476187670fbe0c0c45c8ec4861f15cc2c283fb1cc50c0e001810d01f203ec0aa82c31d8e03f476180ff0ca23b32161c0fb1d4603f476180f91a8203fc7668ec909fa019407180cf019a00fc6f980730c861d7c3b48fcb1022203c16186db1da61b3c762869503c227c43a78ebd0d4e3b2a161c0ff1d9a206c3a4857301f63a8c07e8ec309fa019407188d90a5a3b2c2fa81571d16020c35541559d461ab46a0410d893204346dd80f901fa0aea086c0cf00061264768848d1d8e160c07f8ecd01c6137c0868ec3020e040c7518d41058609dc76981550e5a10e213bc5010b21055676380ff1d9a137c0488ed10006038c065843b0cbe09dc76584f109f614a42fa85551e8e1b0c2d785bf01720e5c7458c6b29422f6c14781551cc50b0e7518839106e3f2c3b6872b0c9d09de27b8932821b000c2468ec701fe3b3426f8091019e12647688583064e1b8424d8d41021a0c0c3008f2904ee14047658ed3291216f421d400381fe3b3406780cb019a3b3c27f80030bf23a8c0808a11020e35046dd8ec300fa3b241618499060703fc76680e31da21b1437091648587000c03e8ec90196033406780ff1d9a3b3c2fc8ea314221be46dd407d8196033406780ff1d9a3b3c2fc8ea3142236ec0808d410072041c761807d1d960c0c29382c31da60c345a78ecd09be3b1c76182e305d60b9c7578ebd00ba138a181c07d1d96032c06680cf01fe3b342fc8ea3142236ec0838ec309fe0c0c17182eb05ce3abc75e865922263b4c34a830d0db63fdc844883c8607032c06680cf01fe3b342fc8ea3142236ec0808d4105a31284446407d81fe3b342fc8ea3020e3b0c06580cd019e28446dd81011a8213fc21684db00fa25243b7876b1f76204473385cf097d01f607f8ecd09b6033417182eb05ce3abc75e91130d2a13043a3882a80073b3c03e8ec9000636ec1878ea30202004c3928eca802704046a08039002603fc76684ff24420b0e0838ec302023504040806501fe3b3427f80e3019e032c06384d709be0c0c8fe8ec71d7a10c490d830709a21a5416187c91f821f347e58fef241e133c0f48e6300ba3a2c08f84f485870b9c183806505a2455c1178eaf149a1d1c16181e903da3a2c08f8e62861f020403280ff1d9a13fc07181e3061e23dc0048fbd106a065c2948d4109be040c7638ec30dc2129c768430f8412350408183768607135c26f88c908623b1a104c1e301fe3b3427f80e3019e065c41c88630a52135c26d84df1d963b1ca55921a832f01bc0ff80ff1d9a032c0638fbb1f96429c217817b0c9a38a408b83c50ae61c7c2c0874912ee3b1c213805b0ade1994181401380ca03fc76684ff01c63b4c0098ec3020e040c7518d4104123b2c21684db0a52065c41c88370a1620a42c942099da6004c76181031a82041c751806501fe3b34065858d061e3ed441c88351f9621848538209085e05ec2b98698861f004c76181071d46078c0818d4101fe3b3427f80e3019e1adc1878ec70a1620e443185290bae135c35cc5af2435142e0658fbb1f96142c3bf90a70ae6398c0bd86988b1b) (ReplayFast.packedGroup 6 0x58c0a1842703622de40038ebd06220f440048c090b623b2c21b8ec903421d52004c3d1010622dc0cd400785b20bdc17d82b28007014c04486fb0dee055421781170c9a06041ae835f06aa0e742b985871d8a48140a18149084e3b240d08e8b07fa020c23b8fbb13e23ef475e831906fe3b4a000c0c70196000c37b80131d4600046dd80f91a8200240d8800702f61934714835500a604a2003c0011b7603e46a080fd1d86001c76780131d46078c07f8ecd0bf2038c0218ebd006e0b8c1998ec48087017c0f184ff10fa3f2c8034037800236ec07c8d4100be03f476180071d9e004c75181e301fe3b342fc84ff00061bec37b86fd01c603344b88e8b1d8a020c2098f90801300046dd80fd1d8603e46a080071d9e004c75181e301fe3b342fc84ff01c600243d687b10f5e3f2c407877d133a3af4768804302ea400c0398ec71d5e00dc31b82fb0731010e00180011b7603e46a080fd1d8603fc76680071d9e13fc0098ea303c600243d7877d1d7a091c02c8121019603340bd864d1c520d741aa805305b202840a14009800236ec07e8ec3000e3b3c0098ea301fe3b3415489d68003001c76780131d4603fc76685f909fe038c04080750a5220dc41a883b0eda1ebc03889d701320004021803900123abc6a082a11d860ca404e407180fa38a40098ea300e2032c0d881b5020901d607f8ecd09be01d4763407d81fe3b340038ecf00263a8c2fc84ff01c601040dc811b1d8e01d49e2809880eb01c407f8ecd019e135c26d921b1d95004e0038ecf0006033c06580cd1422041c6dd8ec300ea38a4009879b00fa0b8c17382e51d7a3a2c0f4824705b206dc089907e80fb004c3b780cb019a033c5088dbb0202350401c807101fe3b3407190d91292026c7638ecb09ae486a009c0751c52032c06680cf142236ec0808d41000e3b3c0018fbb1f96429c0b88e6302424a740a585731d9201f4733801280eb01c40038ecf053e3a2c0f480cb019a033c5088dbb010204046a08039020e3b0c07f8ecd000e3b3c27f87130c8d01c600380030dfa16bc2e28071036203fc76680071d9e13fc00180cb024a069c76283dd06ba07bc75e80751b7603e407e80fb1a823b0c751877d0bf2104c3d7864d158901d600180710362049406581a707ba3af40428ec50622001c76781ef00ea35040808ea303720b44714407581fe3b340038ecf09fe00e4674407181fe3b340038ecf0006038c0388dbb0102040c7518101020e3504761805f007201d403e8ec9017e052c731815929623a2c17280971d8a2e043b541598e8e1e6a0a5c1210b0e4a7205fc0071d9e07bc762407582063a8c08080711b76001c767814b017e01d43928ec90027004c765414b81fe3b340038ecf09fe01c46dd81031d4604040838ec31d8a0c2c12c410382063b1208dc4df278a423a081c0071d9e078c07f8ecd0bf207fc0388dbb0006038c065811b0426275c2098ec302063504217812102ce161c1048ec88237001c76781e301fe3b342fc84ff0f56043643085d680e303fc76680071d9e13fc07180f901fa03ec6a08ec31d46017c2fc81e300b23b14209830b13ae1eac43088ad0baa194c745405981fe3b340038ecf01f63a8c2fc80f901c6398c21783d50f5a3f2c187400781fe3b3402c8ea30d12001c76382111a82052c0ba803f0ec21db4086908f00e104360038ec701fe0164108814b1a8205d43b287af021a3a8c34480e302b236ec07e8ec3023615542fa82a9042d046e0ac8dbb00b23a8c0f58e8b036638a402980030236001c763821102960b0c07f8d4102ea1d7c40882151d9a031c2d792711d9610dc1ad814283d7001c76380ff00b208440a58d4102ea1d7c408821500063b34065812503524a7c0f54159800e3b1c07f80590422052c6a081750ebe204410a8ea300063b3406581b502b23a2c765812503520d8e2d792708423085402c8ea30006032c07c8dbb042206d40dc8e8b1c521d2c168c04d06c9084607f8ecd01f236ec0038ec7211e1dc43d781031d860854001810d00b23a8c34486fb0dee038c0658ec5084a104c5828211030223d4731815315e508560038ec700b23a8c07f8ecd042a3a2c168810301f23b0c6dd804509be3dcc762842508260c2c4e689a909fa0ce624d8ec885a306c40038ec700b23a8c34480ff1d9a35040a5803f216e01c60388dbb01fa3b0c154c4131d8908f60cc81151cc508560d880071d8e000c02c8ea30d121bec37b86fd01fe3b3407180cd042a35040a5805f02ea42dc7e58dbb01fa0b0c05080a31d8625c49048ebd1d9613ec43e42158362001c7638003021a016475186890df61bdc07f8ecd01c6032c08180f91d8636ec02284df211e0b943b887730f5e1f7c76284130616085419c852503020aa47fc4007800e065e2528d4082b306e40ac40f3879e3a2a003c0591d4608f473181df00de052c02f800301fe3b34071848d1d9213f40cb80fd1d86401c7e5887d1d7a091c079808701063b2c7458125000d03ce762806f00b23a8c2468ec9032e03f476180ff1d9a13f40a5805f01e61d7c187423d8006043409089ba8297016408680030df61bdc0658181085d016608680030df61bdc06581011a820164763814b0302398c0b886011c5215bc2d684a31e8d052e02c8ec7018e033c0668a151d86032c5088dbb0202350400186f70dfa)) (q (ReplayFast.packedGroup 6 0x1c76380091cc6000c7518001094a35040b88e290052074c1124029800e3b1c0048e63094a35040b88e290ade05fa004c0071d8e12946a0807500063a8c0288dbb003207cc0b38029013605ac0038ec70002128c768812300123b2c08186450cd6101c226400989b6002203ac007084501462c38dbb00063a8c0f980511f1e38a402090df1d1606dc00c81650052026c2b980eb1d92019403a92391d9501d60018ea303e63e3c714804121be3a2c0db8165021e00bc0008ec503ce1d4475e831b00ea0f9c1f0822480a303fc6dd80071d8e006406580f9036238a402081610ae6000c75181f3090e0d7c0a58ed10126000476492391d9628b40288d4122ee1914081c31f0a36413207fc00702d903e60018ea303e60e42065c0071d8e031e06b804f822e182200fc0eb118e026200cc0070bce3b1a004c039134e1d843b680eb013248840d885f5044d001e6dd84df008a110c29180090032001c027808f1d9613c4215844901ae1574014801f12be05240988e28809f350426f804501d6000c751809b04f248843b4880f1439001e0048d411b7620640034019801235047618dbb0e8e137c3b7882b107222348128ff705c60b9c7578ed31d7a08ec32c832305b63b2c34a8cee801336ec26f80450012007c010804f1d5e12bc768862b018e3b0c81287b50ede006451f40c78672137c02280031d4611c421488c5089619144098a3310363b3c3a485790ae602fe94e8e62801312bc0018ea31da2024c004809b1b760a8475784df017e205c9368429067102fe26f80eb10721b74295409b8a0213fc7698a331d9d002676880d71b76137c22180eb00063a8c0008ec3056a1b840048e8b03e2026c29588370eda423c0d882270b4a4a8411c8e288137148c27e84fb09fe3b247658ecf086e13dc30e40098dc2137c07580031d46000400489991fee14bc2958ecb1da617d427f8ecf1d8a08c4581832303621ddc75e400989be01140758839106e205c3b6908f013606c40db82e305ce38a475e814707321574313844e8007000c6a080091cc605bc714849b094a01342558ec91d8e3b3421484fd095e035c07a8ed1013a3a2c08a80c71b7606d426f811b211e01c414780bf0bf21dd43de8ec3101e2662063c0091cc605bc71480031a8201342528ec709563b3424d8ec90852035c07a809d1d16045404184af09fa077c030801b014202fe0018d41094a3b1c2558ecd09363b2421480f5095e3b4427e82a11d5e49b440b88390bf614a200dced10002135c05682e300920a848c6801b1d5e3af422284470466095a024ced11d860ad4370827f05f6298a00dc2a1231a3abc75e80490c5608cc00d40a181063b4476186e10e2609fa04ec119028605240d881cb0aba36ec038c4df081100260018d41001212bc76840098012000c6a0807100fb12ac766407181ea50b42b981f7244e12944de8ec91d8e3b3c0d087490bf23eec41c899d1f6a14a476186d309b23b4c2bb8eca8013000c6a08e8b001238a40d98113094a3b1c25584af09363b347688ec901ea10a400980439d92019427e800103f60ee4091804311663b143a88ebc80873b24769864522aa1b4c34040138026126c764806509563b3427e80f5095e3b4401784a51d8e3a2c71481130366077476785f9023636ec76280831e3e1d447618ebd06360bdca9583e705b1004e2528ec71d1638a47fa8ecf0956126c7668ec9002647c40b44013836615cc3a488211f761ebc41c8cfd13ad00260018d41022e035ca4680090b3626ea004cecf022e000c6a080d7291a04ac0a7859b02d216a425785a51da212ac09181871d9a1e442fc847b0fca0d2c5d6400383fe01bc0bd842f1c52045c0aa8ecf000600242c390c902ce50b411f80dd1d164214a448ec71d96124c2d8865b1d990026001806f03fe0554767817b1c5210bc08b80ed1d9200247458043002601642ae856f24ea3b1c01f842901ae050c12080531b7606d430d840909be3b2c26b83131d99016606b81468027035c0d880db01a23b3c0f1811701da1824009847b02d1004e7638ec51d160684764811700be15cc2c08589006e36ec029801311f6466c914404380de07fc0aa81a11d9205ec714842f022e03b40b3857301ae1824763803f21fa426a004c06f03fe000c0bd8e29085e045c0fb8486800701bc0ff81551d9e078c0bd8e29085e045c076805f00021bf437b86fb000636ec040803900b20de41ae835f06aa3b143048ec700e23b240d0804300123a2c04581af21ce07dca1690e9036205dc528857300ea199476687cf1169002601c8ecf03c603b40da861b00123b2a021c0db060a06047de85731f76426a004c08f03163b1401c8ecf00be010c03a8ebd0622002203ac08105b20dfc1718ed3012e0c643dc4071822e161c0b3942d01a23a2c0da861b1d9610dca4486650b723abc1bf82cf1d7901660018dbb00de07fc0aa817b1c5210bc08b80ed0c9a437ca3e90c901a2036c74585731d9206840da80439d163b1476780371d8e016c2b7814906e60d5c1ad8eaf084e10c416784771d963af440e85b10f1620a434a84c2806f10a423b8825000f1da4362400380de07fc0aa8ecf03c605ec714842f01da017c001800726d651f2009cec91d7a1d444f8801724c1001e0fb8e8b01063b1406d805301123b3c0f1811706f20d741af83551446) (q (ReplayFast.packedGroup 6 0x1da077c49f0019026607a80030072429c3b087650eda1ebc04c91750cc2135c1cb409d81ea000c8338838809b045c02682ca811314740ab81f91d960d8c2f9404f9a82000c833400d9d9a001c001804f1d4603d40448ec7001a350424d804d095e3b2406b8429291a027408b8e8b1cc6016c068c8910e9100360448ec71d4603d400194fd0ed2203c06880f9001a3b3c2fc89c6801b0c0c077800c81f3000426b84df053636ea077c007060616b40ef80031d8e53f43b4880f0eca1ebc07a800101de36ec14d85fb09ae2b143a0852e81df000ca7e8769101e03d41938ec909323d1a068c00301123b1c0d890b7018f075c6dd40899d4602240638e628113123476484a51a82128c00383fb00b715cc16e4053800e0162027cecd000e000c00080531d8e016c252848d1a823b240279055028a08b4767810f1cc615e41069250809f3b346a080f11d92000c0d881d1038a36ec7458039214e1d7c3b087970eda02648ba84d71d960fc4304804f021e398c0f2827b033252a47674053800e014c6a0849b095e3b2476880d7085213f40a381b103a236ec02284df211e007c03e876f055e205c2284053800e000c000805f01e253f43af87870f2e014c82a8147044e3b3c0ed81f303e213fc7318e8b07c63b1432e81151f3622b41ff8a9f0b9e0672029c0030362074485b8dba807b10b423194a309820c1435b8695297e3b4a006c4331cc5001e0038ecd0aba000c2b7856b1d8e166c2d4800d09ae00f46a0849b095e3b24768805300fa0154157407d885220747dd8815107249b475782a11d8603dc370840a80ab0124a7c8ad680a72af42c79344809319dc616403d800603c401f94fd0ec21da440a880f077a11242278ec9084e10ac24c8ecb1da2023ca4482770c563b4c75790d50cbe1992006c00d000e3b34001859b15722b242938aca801b001c76680030b522aec2b78ec70ae60034764842909fa01942d480030002137c6dd8089053a014c14d80ad1d4606c40e5813b1d16020c0ee803d1a8212bc00d80491da209f408a82a11cc63abca3e862b02462b5a01ec1dd01ea000ca7e8765006f1ebc2fd8212801b16a42b78ec70ad615740018001093612646a08ed1007e53f4049875f0ec21e5c40a800d09be13646dd8ecb053a014c14d8f1d086e4bd4a448ea30362072c09d85af0b163a2c93a90b303ba08f2006c0031582113c33d8abe800f15bc763800d1d9610ac003855d000612ac25485a91a823b4401e8eaf00aa42b401b40559d96000c05c8ac109ba01546dd40379da23b2c3788c71057613741348dba801b001c004c0010a1e14fa003c4d70aba000c255856f1a823b1c01f800709263b241de88190ed2429c0398dbb01de0bfc76140079d8e12ac6a08ea301da00fc001849300e63b243b088150779000e0068dbb001235040038ecd00063a8c000860500fa089c82a81f31d9e398c249849f1d9206847638579006d01f60d880031d46001c7668605001a36ec0048d410072039424f8ec70952124c3628ed105763b243af87610852206c3b6915501323b4c26b8b7a801b001c766800d00eb12ac6a0400d800e3b3406884e91d96135c0018ea300fa071c74581d11c52044c0d881711cc61ca4028807508423b3c7628ec30a0a16c418580ef0019034600480071d9a12a40688269057103460038ecd00063a8c03e81d11c5200246a084931d92127c763842909523b440b88e6300ea06840e38e8b00a207cc01d80830226022476180ef10a2405c4a98305146a191203ec0071d9a000c7518001209600246a0805f000e3b3435a8ec700063a8c0ed81f103ea07cc7458ecf1d8a398c04181711c520bfc14e8ec309ae13a4077830b1d9610ac28287790611002603e8007800203440018ea301f2001c0048224800f034400380031d4607cc1ca810521de1d642d585a50b2a035c31081471c5104160018ea303e6398c06880071a8205c47148f7707de16940a3400981f217d406880091d9213f400380031d46000410e80ff1a8203c40828f77066a4cac71484d70042015c0b885291d8e398c41c842902ce3eec2b98476820b00040018ea301a203e410e925e81ff497c3ac40f981a200247648065000e000c7518001044e08a40ed81f103ea10347458ecf1d8a020c07c875921560b8c1d58ec281f3000c751800101a2089c0f98e630452001c6a081711c520fac7bb40d1800e000c01440758b0a03141dc405183ce3b12014c1d51d45002624d800700063a8c0048e2900a60744000802903e608b42d282268053001c0018ea3001238a47bb82e303a235042468ec7007e03c402f80011cc6415424c8ecf1da213fc0f6925f03e23a2c762808300523b0c18593ce80530bdc00cc3111a2d00266a0848d1d8e03c40018ea302e2398c2c3929d285a00c474584991da20024861948913623b3c7658ed30b62136493893b504ed00260018ea31a8205c473181f30b0e05ac94e80010906057a003c0071d8e12340038ec7094636ec0018ea3005207c474581f51d9e3b2407c80091cc615e403a8ecb000e3b1c6a081711c5215bc02d81151d8a0064068809b01ba018407580811da2014407f81b104321d445f792c51d7903fe7628e8b028e051419d8b0907c604744b6837f0d2a1aa475e40f9800e032e2528ec680eb136c41840519da61914369850c8053) (ReplayFast.packedGroup 6 0x402e8dbb0096126c76484fd001e3b1c2148065095e3b440038e2909ae02ac33381b11d16020c089801b016a07a40f28ecf0086398a030c00f1d8e000c038875f29fa01846a040718ae6003c763881b0f0e1d24764858302863b3a030c57300ba36ec0078ec7000e38a4001804b093612bc7648ed100ca10a43a484fd00fa135c3338e8b0106044c068801b1cc607a42c28ece80bb003c76380071c5201742b9806100e23b242558ecd001203ac26f874909fa06c40db8fbb1d1620e41c2815a80e3126c030c05d0122003c76380031a82039403085831d9e050c79987651ff901866a08573001e3b1c0038e2900063b241c1875f10361e1c84d80c10342509c341405d800e003c714805d1d1606dc00484ab1a823b1c023800300b6135c08e405d801e3b1c0038e29000601047318111034a3b3c02e84931d92068400f405d8082398c0d28ecf03da001c714811100c202040078ec7008e000c0008ecd01d6017427f8ec90a2e251424d83051ef201da02ec4fd003f49442bc878f104a426a007c0071c52000c00f8dbb001e1234764849f1d9a002407581b9036e3a8c74584a51a820e0c3af80411cc609ec0d28ece8083047c94e401f800213ac8ce8057232d005e0038e2903e607dc0798ea280175434039400980e2002415d80091d8601c46a0801f002e0174001863711420b8c17386e8801301c46a0801f002e01740038e290012044c745808b0222398c005810f1d9a03ac02080030002016c85384d709b63f2c7658431145a187411d8ecf1d7a13fc09d8ea302063b4c76281ef0b2d005e0038e290012044473181131d1607dc045810f01220004757801705c61f3c1758ec306360d24a1682d702c9005e04c80071c5200240898e8b0222398c00b801f1d9a03ac02080970ede3eec2488ec9285a15cc4bb40998132350400188a0813304a46a080071c5200240888e6302263a2c0fb8017021e007c76680eb0082024400180010f9e285c039875f0ec2206c3b691751d96145c28c8ec91d9e25dc09d8573253a3a8a004cecd01d6001c7148041000601c46a080091d96458c8ba400980e2350400f8ecd01d6001c71480410122000c007848d1d920e0c02d875f0ed21e1c40780991d4604dc0048ecf24a20512004c007000603ac048800f091a3b241c18769101e13f421886010012055c09041379d46135c007848d1d9210c404780010a4e05242518ecf0e763b449c581f5099219c47a3864508990266766801f0bf60262038c4a5003f3b34763908f0ede1e147dd8003216e35040038e29008201c42af8139026e0ce4847876f102e3eec3b584df0102019400f84290e920abc22587450e12094433a83511f8504e60038e290222044c7318e8b244e50b41e28ec880e3423c3b7878501d601040388017027104862d781211d15007e27e84df003d05260018fb504f63a8c0a2c1051cc5050e0038e29000615cc2c395191cc504a66a08eaf00064fe4761400f8ae6023c001800101021234252849f09463b246a0814d1d9a3b4407890a709fa1d7c40d847d0c8a04a428d8e630b0a3b3c09d8ea3001e413206fc82701bd04ee0038e29037217e404c400f860a003a094c003242e3ccc0038e29024b53fc7624121800e38a40db81130ebe1e5c0288198823b001c7148e8b036e350400180011d8e42dc766850f022f181429f4105818a29b2073c4e9020a36ec3b787710eda02040738fab0f5e04747458497022d047607380071c5206e400181dd211a198208bc0071c52045c0fc85c1080215cc2c294651cc5045e7648065000e38a400180011d9e06840f180ef1fde509c1828e6303ee294208ac075022a3b240038e29000603b408b875f0eca1ebc08e81b1037236ec52392830b823b3c13d8e6307ca439a08ec50f000214fc00185f50bfe084c0f18ece822f001c4478e28822b001c71480030956350401d80ed20d212ac6a080ed000e38a474581dd0366000c7ff4105800e38a426b84e9249636ea077c5730af250b473140cb800e38a400181fb03ea07e47318ea31d1606cc1ea40c788060aea02cd4fd201e0a5a029d48912ae126437840098a3251e490e84d71b7603ac2944007800e16940048058808b169402c40098012031a01cc4d709d60a942944009800e06c42fa80091d8e01146a080391d46014c766809981ca000c85380990eca3b3c3d789a280a7002424f8ec6807301140048ec70362001c0e28e8b0072398c2cf946a807318146a080e500be02042fa8ecd00723b44029804d09fa123c76440539a82000c3af90a6809b079400187870f2e21ac7cd916907fe3b1201cc1e500720394001805b214e135c26d875f0ed23b2c3cb880f296216bc90d882709f23b4c369852c808b032c004c00901d6039403a8ecc801306c400385f50012398c02284ab09363b3476484fd023501160d885f50006350485b8ecd0c0a3a8c02283d48013001c0d885f50006045c7fa8ecf0012350485b8ecd0c0a3a8c0f18780808b1eb4006cfcb214d00262d2804c800f000c00680ef1d8e001c02981b10012135c2748dbb008a01d402dd0a701ca42d2004c00d0012001e00684a91d9603bc763800d000612ac2498d411d92140c434800700b503e6289803f01260184001800101da077ca538ffd0ebe1e5c43583051d8a03841fc81f922d23a2a03bcd410006))))) (q (q (q (ReplayFast.packedGroup 6 0x15c337866703623a2c00b80f1032d005e0038e29001e3b2c764850300ca021c00184a51a8200ec039804d0ebd004e00d80171d9a17e40078ecb0006004c76480251d8e016424d8d408027004c0128ec68027003c765842d0036005c76685f901ea141400184d900b214a46a0883900263eec4bb4025802e00946dd801b1d9a17e407a81e300060004252804f0f5a20e401b8212802f006c0f1800f1d96001c7148003093e3b1c02380170956124c6a08ec901da01cc7e58462802f005c03a40138036173400380ef0af2004a00bc0b7000e38a424f8ec7008e003c765801b0a0a000c039875f09263b246f9827b1cc612a438980171da23b0c049815d0c89005e0078ecb03ee51cc00b4037836200e4883401b80363b3a012c0071c5206e4004401b80363b240078ecb000e38a401b803d004a15cc2c28e6700a2398a01ec0071c5200dc7638047001e3b2c00d8ec9085a140c00185f50bfe16ac76680f509b201642948d41107212bc7dd88171da20abc024844a806f003c765801b1d9210b42818065000e38a40018001093e12942518ecd1a823b4407a803b00e6013c3af87ad103611e43228ec503c227c475e88b30bf6032a012c00f1d96006c764850300ca021c0038e290006000476380250a2612ac2548d411da203b47fe80930ebe1a24435830501c207e40fd8e8b1cc606cc07c40259d8e003c765801b1d9210b428180031d9a03d426c8025095e3504a7e8df30ebe1da47e586431036204440792710982102c2d786b31da61cb429089df00790096763800f1d963b3426c80f51d923b4425880251d1607e401b840b107220dc7dd8829055e49c432285af273500de04980010dc21b4c7618ceb1da500960078ecb1d9a136407a80071c52011c216850300ca021c0018113036600246dd8037133209dc0128ec31da63abc18f8cdf0c563b14409921f0ea21d1434a8ebd045e0bdc16d40378366077407a8037107500960078ecb13320a84761401b801e3b2c04380071c52000c24685831d8e011c21584931d9a03d427d84d9093612646a08ed100b253f492385f50ebe1da431587971022203c75784c10112266434a8e8b1d860bd408981dd1fda40fc42882c91d79003e0038e2900363a8c0128dbb0372002424980251b76006c75180071c5206e4004800f1d8e011c001811509ae039c02d8d40804b00942748ecd00363a8c0218ecf0bf213fc0208ec901ea135c294849b013a3502021c0411d92006c75180071c52160c021849b093252247458d41079e16bc3788c748087160c029404180363a8c01284e91d9a135c0038e2900060104745808303ba06cc021804b00020c14762831906220c2c7698ec30d4e0bdc1c582da8097001c714801b1d46010474581b303ba020c01284e91d9a135c0078003014e0f9c0218ec506320c4476986a71e31010e27e806501ea406c39f8f928083073c00080410b824a7c404802107ca02a2020c02509d23b340078ec709fa006c75180f509ae001c71480031d9e010c0f185f9042614a40d988391d163eec0778748804b006c751800f1d8e001c71480030002010476680f5004a037427c85191d9e010c0f185f9042606c40d990ef01563a2c6a0802129fa06a43af85af021900960208ecd00363a8c0078ec7000e38a402580250ae6160c2c28ec91cc613f484d80519e6a5192012c04b00363a8c0038e29004a3b2478e92090b5e126c74583cf1a8100960128d4121de0fcca23402580823b3427e800f1d8e10a4032804b0b9a006c75180f5000e38a402384b3000653f46f9875f10361e5c3a48709004a17d40ab8e8b0106044c0ee81b30f0606647f687451e0e151c1a786111eb5009600180411d9a003c76394fd0eca1ebc27e80650096006c75180f5011e001c71480010196038418280511d16170430e84d30062009421f84c91a0e446c0564051810607740d986228097006c75180411d9a03d40018ecf03c617e40218213042e06c48778d41013a33f2021c00f1d8e000c3d68fcb29fa350419c87ab0006003c76387ad1f9653f46a08fbb1d9e006c75180070e9203bc13d80138026398a020c01b1d46124c08a401b800201746dd801b0a1e13a408b401b801e3b1c047800300023b34030801b1a82017c07894fd0ebe1e5c02180411d92145c21b94890932012c731805101c208c44a281db1d9e3a2c8cf8ec509fe22b418c831107fe3b4c353819d0b5e1352028c0010006023c766806100360104764851729121264768804b1cc6190c0078ec71a8253f43b3887f0fbe3f2c078805f060a014476186e112a9014606d80010136285c762867d1d79012e0f9816b018e4132020c003001e3b1c00d8d4129fa1da4407875f10363f2c078805f00c201746dd82af0096398c94e804103e60084745808300a213f404780011f7a0c14070851b1da6165c35b830d1d7a102c76184d72319012e27e80610086000c0078ec700363504a7e875f0f0e3f2c078805f00024944767860102ae08c47458305010607947de4043800e38a40878111017d006e02e8dbb001e3b1c025849b095e3b247688065085213f400d807d027211e432280431d8a1e1c0388ec30dc20c2c8ae82e3241a3a2c0f380a080e3023c0018001020628cc73192511d9d010e21480071c52011c409883524da112c75786750542102c07b8ec28037) (ReplayFast.packedGroup 6 0xe7c86b405d9582527453a405786c22fc2027c01707d6013a028cd9f132d013e027805701ae18bc015889b0ce62dfc00b868d089a01445de4057809e005c1d0805700b2109400b802b01b2154c02dc5e513d9016606b938880af035c02b8bbd01ae548c01580d7002e260c10e82230992410c53680590b4a00ac5bf8ba302a61f2c0a38de50db237da02cc21d27a227b202bc0d7002e08849c4405180a2014e1f08b8680a30b1c1a9870b0c1e1acc170887b0561013e0268025074a0eb406b9372809b009400f857500920e941d680d7175901260158ad326b2035c5434025803e00ac0128049009a15d45f6404d80560ecc06b8b76809700ac1f48a948093035c0128575005601241d98b22809300ac2ba801f26e22dfa012c02b07420124015801f0e762a4a00fc02b0742007c020802500933d1c54c4025803e009402483a100823d1c53a404987423d1c06b801707d6007c020804915ae2a3c1a682350b4a010400f801715c22a3c01287cb06de1fa443987d32536189453e83e1059a2a8c56f82ed0dbe030a024c041003e005c0248ac115c22a3c1a68905004a18f42ca83e12686012c56387cb028e013485c9119159a09341e9404d954629f44828adf05be0b1c71886dd0da21b7c7178e331c56057487685e50641012e010845712b234842338a0b02321854a3f832e809315d402483eb002d0126020801f074201247a38a7c809300941d084d7057a15d401280950082035c2d2803d8f96261a00fc59f01ae007c0208575074a2e8c01e8025007616941388b9e803f169401580410aea2dfc012803b025a2f9400f8bdf132e212c3f6804917e200ac5bf83e1178a0fac2208361113501260128147005601042ba8b7f007604b401e8011113618a4968899f17b5010606b802b10d900f606b802b10da035c01e80250aea00ec00f802b0c4a0e3c5bf8be50b4a2f7c4cb884100820d3c021c3e1178901062a183d30eae0934307860b17f244645f8403d8aea00ac1d6838f074a009401d801f01ae2e8c0a985a5173e1f2c0a38543132e470c420884b0b9a21343ca87a90afa11c401e80d70c4a2ef41f580250056226c0208b99012a14440e140419746150c29b853109622ecc2218344807b035c1d683a5007600ac037818303fe0fac44d8759000a02549648b98807700ec1d283ad01ae2bc201dc02b15f20ecc06b8ae8804b0fb400fc575002f035c21e4013921a1872007c8eb003e2e9400b8b9d001e21141f68aef11822a32007c025170a003c009854f16fa0d4c00f8ba5002e2e7401d803790b21ff42374013802618bc0128b85003e2e94475803d16fa00dc577819500821ff424283eb1669010605c88ab1cad00f647580b9004a2e1400b8b9d003e2e942a291f10b9a395c45488570b6e00ee0ca83ed15dd00e63ee8126806f0fb4475401f803e0fac676401f91d6003c00f8127166a2e5c00b83ed15de4c4c04a87108053110c146401fa6e227f400f802587c223aa00fc01f05fa0fb45c2801f16fa0d4c38382fd170a18bc00b8b9d07d62cd4163873b1756177c1908bb50f4209cc3078ba113aa150c25992b6803f208c9b8400f9762006c00f8ba1002e2e7401288a910864bdc5cb803326e247c441185cd174a14dc00740258e0a1bac393401f8e7642e45d5401b8e4200ac1f484888033118414640178b4a0cfa009c02b0dcd003e2a1884310ae15842da8443096613ba006c73f150d002e5d783b480134b8434992e1190e394c6184007a1be342c9cb85c480070d3c31d4001800e38a40048d41007600040098ea3001e3b2c0438003092612642468ecd1da23b1c07894fd00b2136421592470ebe1da43158811101e3abc3a7927113321a542d78ec305ea31e47678ec50ba20062004c49b000300042558d41000e38a401d8017001e3b2c76480032a1d000600080131d4606c400481d51b75000600b800d1d92004c751800f1d96001c7148003003e3b340008f271a8200ec078800a8003007c766801700263a8c00681f31d92003c76580010bea006c07f8dbb01d6136ca82401b803e3b340078ecb1d92140c00d8d40803f004c751860500263a8c00681f30002089a00dc0131d46003c76580071c52000c01d80f100b201cc7638769101e14a426b84db0cde36ea00bc57300263a8c082800d9d92004c75180011cc6003400b85791d9e41540d880291b7612ac00440179cc6003c7658ec91cce001c714800310423ccc092400d9cc63b240078ecb000e38a40018d41007600340128e66801b007c6a080171cc63b242b985791d9e004c751860103ea001c714803b001e3b2c764842d0a06000c0068ecd01e201cc3af87691036204440794a30ec6130401c852a801b3b240098ea3001e3b2c0018f2b003616bc27687631b760034415401f800e38a46a0803b002e398c088800f1d963b2428180131d46000c763801f006e3b3c2b98601007a3b3479585af0ec6427c415403d80263a8c0fa800f1d96140c00194fd01e21d7c3b48df31022203c3a7927111b200e635985af27363b4a00dc0131d46180400085130a7d005e0038e291cc604440078ecb1d92140c0098ea30006000426b80171d9a006c763801f1d9e144c301853e806f011c84d8025904220947998769135a509a00dce63002e127c766401789ae003c76580131d46136c26c8dbb1d8e)) (q (ReplayFast.packedGroup 6 0x2ce2064c36b0135031e1b5805e81870efc12f40c181721c8405fce5711521f941b880b78e72026a05acfdd000d02b624a832e815719ec22640a9815602a455140aba2ce2a6c3a08aa081531ce455040a7869a2402050c669066d01963908064813b51dc064409b801e2ef204bc6f319b1023e09a8545236e2a12044c12d0379018e1308595024d017e5d580630e1e017a031c7391759017e94883b11755015601583e90529011e12a860d069e0b1c7ec92bb23021fa43f180470fa622043fc929305da1a74350909101d206dc26e83190a0e079c7d040458112013a017cc0d1cfd008e1f08c4e80171ce400740078046002406b8b8300162efc4ae8c190d262a7c02685a3000d008e4ae85a91831002e4ae8c190fee2f0c5fe4007a37a302a000c9fb0b56208c005801701ae025c022805f24b247442ef83cb00020c945a68289004600bc04785a5093e12ac249859f050224c4003873702e601541f980988003017c92c84a901ae002c1e580170002025c02f925900c601142ef809b01b6169424f84930b3e1b3c00390ad013901567228e4319ee38ec71e8e1300aa317204ec1fd033e02647228de71c8638f44c68e388137025c02f925923a2057406b800b0796017c6999258812f177c39a408f80be12a492c406b85f22c72031c5df0a1e14544274045808a207c37a81cd28fd017e02f8aa5008a017e411805e80c31cf49ea405f80be026c30285df2546002c39a87330dea51fc0f891d109920bf422685c3217249fca4480970bbe1cd439986f50b86146c0308305001651fc0f891d109920bf403590b922a212cc35892a301ae17d42d78225011e005c1e581b10346250400080631baa3bfc77c8ef102f2192427e83f717e2046c8a340638002018c4a085f5013a39bc6ce8e6d09fe02040f78fde813b00040318941217217d40f6809d107e3bdca488eef1ba23b9427f811b17ee2fc478f9146813b07b42848579144e4eda04dd0b90bbe1ccc37a947f22a21cd42e1927f29124a8c06b805f012e002c071821f0212040407d80170796169404c80051c8238b471a8cf71bce390c71e808109fe0c1c0f68579062d02663e582b71585025e08385df0e661cd437a831f0b86146c030405f8016177c02f8107012e1cd418f83f314d2018204bd0b10e69017e2ef805f20a2170a02fc5df00be1cd2047c1c70e5d017e8e8851b24fe017c10d806101f6035c00591d10bbe47641fa92fb04f901862ef894513e9017e28d881f0d921bd4a3f805f07e60f949d780310b2a134202fc51b019a207c37a947f00161b2437986f7064a036c93f805f09a200c403081a3044901860e493ae80bf035c00591d10bbe13140e483f525f6018402f84e71a3218fa030c45b138218fa02fd1d10bbe13dc235882f04ba092a005d1d10bbe0f841f5808f0016088410e822313aa0384399873500d61b2418f80d70dea51fc9d7802f004200c405484d100be449c136841f08fe0aca02fc6050017177c39a800b0a7a4962005c3ed24b2177c1f087330dea51fc00580db0d9214dc02f400b8bbe023c04b832124b2026400586cf093e18d2005c5a507d642e42ef91f10e661bd4a3f915103160c8421283a12546035c1f6925907c201840bf82430f9612ac25487c108ea10d40058fdd0fd61b7c4248ccf050e15a464b409993fa1b3a030c425074242e41f4817f00c214dc057406181ae2b0c29b84ab0952001453880610f8231c404a8f4e812f0fb492c83eb0bbe47c48e8810b02ba0c8439980d729ba09cc95186f513fa51fc05791510b4a127c2558635083a051c0b9824307d22b0c2bf4091981e2a8c0a98bc4811f177c1f080dd011e496428783ed13a9023e06e85df07c2088499389d4811726dc5de408980560e945f6405780ae2cf2037c5a90b4a313c037873f00e201642cd8cad01ae299c044406f8b52169402c8c4f011601c42cd8c9f1962025c5f681530e1a0e941a6806f0fd21fcc4f08e01263a0e24590812b049a09bc047913f147a09ac575406f8b4a16a462783eb11021f4c43985a50b52022c658806f198e016404b8bed069a01c41d2859b193e054c6348a49148a332406b855d15d602642268715013632fc4df860d273a4ea412a86310fc61b7436886df0886024472f869b0d3a0bcc2a4854b09561374162833d1e81026e38a854d01ae11843098793227e3424797940f1e760f9c1b3409995d6331c6648c4f05c20f8460c406f8b52169402c809717da0d3403883a51992313c0378cc307d62bac480897d197d01be2cd85a90b4a327c038809717da054c6348cc901ae0164627806f0d1a1c544a386c307d632fc4df849315d6095472f86d71cc1025e2d285a91496035c627859b00f5022e03885a50b3616a462780d70116292c04b807b17d9025e2cd85a90b4a01c40458c9f0a8e01641d2834d01221f8c04b89e11641025e2d485a50601024638681530fde21343ab83890af615f42e6864b06421132047c071074a16942d48a4b263a4e741268cbf0d2204fa045c73f195a299c02c80d7189e0226044807b17f5022623483ed166101f60968b2080e301c42d485a515b901de1b8836f00560d3454c4075a272049a039c02b01ae1b9a038c73b0e721694568406f88c201ba006ca8d0e722a3c2d5800c80df1a1485640658096005a030caed16322bfc9228b1280bf) (q (ReplayFast.packedGroup 6 0x13c022804d00f6293c1f480d712f600ac041808525760f844e1407f809e0114026807b149e0fa406b897b0e3200ac03f8083077e0fac1f683e11296155c12a8e8680f7013c03d8045010e395c06b897b008a048c2b289a1049a0984040894a810f011406b802b009e1c8404383a70135021e02789a081030114040808505e2416c988407f808a0004027873b148101ee02688a90ff6013c022872107c2270c94b805581ae026a027c73900890136022873913dd011602a804d11ae035c0128045126e256c0428081009e04b49d689e500fe01ec3d287e713c217f44c5407b80aa013446b80d712b60204027812d0106070202ac055008a1d044a540558e8201543a18a4080ab01543a088fc80ab015406b804f00fe020c0408085040a00940968741275a06ec3d287e713c226842fe8a4e80ab035c027807f0b4203642d38960809f013c02680bd12250116027804d00aa01ec02a8045009a02ec026805500fe02242ce80830102021c4f189d90b9e151c8fc820711ad021e02a807f01121674041808701021d0c50c854710aa0814476408980aa035c022804f009a020c0438081016625ac4ad890900be02242a2820b10a902ce02a807f0e1e035c022804f009a020c0438085016608a40a380db140a00244e988df0416009409685391bf2383c70c89af07b60b5496d873081b74bc405dc0e5145502ce02a804f016501ee05d891280ab01fc2d3807f0106021c02a87a31ebe1fe403d910d0b76151c2d08a0280f7035c022896b252e0f944da405581ae01140278083010201ec02a891b12d6447c502407b809e013404180811226256c88f89d280ab035c0278083010201540df807b040a237a02ac0d71212245c02a88be817b1d044934045808a000405e83e5000d02f6022804d07ca0372059c91f009e01343a18912808b013c02280b3000202ee3a1891e81670114059808301ae000402f80bb01b6091401589948177000406b805f025a23b2059c7430089022606b8960808b16bc027804d0106011448980d712b64a5c40087a70112235a027c04f00ff01344fb874114c9013e026804f07ce4a8c05980e726360fcc3878083010a02ec7b28e9501c202f403f40e1810a020c74a86bf0d4607544ba80e91cf501fe06b88f90106021435f807f01d617b49c581d5014639ec070831f01d33a4420980e881d74b6ca988f2c817b00ac1e18e9281771c3c05d40b381ce1c3c1f980b301770dec3538f648167039c0e7931b036202cc05e80bb0102021495185c102ae07e48b781af02a2457c207857325de366408c86950d4600140e48dc51b5e51940b7878d1f56219c3d686bd0e7e0f52074c9ef0e7e278a073c3f301ce1c3c06b8083010e02147b280e91d2e3a841bd8b1b1e9208ec0ea89751d123a1474e8413126e256c12a89e50d1e0922074c3f3039e039e3878087010202146e1893906f64a8c7b2916f1e9225a2072c74313b903763a189aa809f0fcc02680d70b4e16841f380dd009e258206ec0dd12b61d044bd40dd81ba0094098912d01b600044da40dd8102021446b88c3119e4a5c3ff87d314ae23f2027c083010a274c46f8a03127626bc1d7929725761ff412a87f1141217ac2fe8990809b01342d5804e81b301ec3d287e7108a036409a85630dde150c1b6802511c50366006899712cd01ee0418081223e0704097800c809f03740268083010e000485c8a31144e151c1f089c905824a5a026c04f009a01ec06c890281bb035c4c040d9809a013c03d80dd040e036206ec04f009a01ec51880d71302015450980830102166c51385470b9e47e406cc3ed125901ee06b80d901ba4a2c07285a90b4601ea072c85f10064a5c2d483e1135d037689680dd001a04bc1f6890881bb021c041910d10be200c42c8845225a4e1c09a9297119e0f9c45f40dba26e4a5a06cc8e712d6020c1f089b5252e20043d3808907da246a03dc083010e44347848a0280ab04c4896404f8106020406b804d009e26041f089c9252e1ffc40087d310661e9c1f6892d223e0704509812b227e01541f5894e80ab110c0438081010a4a4c529930d08ce27fa027c04f01ae4a2a027c0d700aa0b8c1f680d901b6037403d814707c2013c06b8085130a1edc46d83c1018a3c5c716407b81ae01fc2ce83e100f6261206ec05507da036406d870f00fe020c0408085079a4a5c3ff88010fa61e9c949911f011223c446f88cb093a0f040d640db81b21c3c040817d07c2020404288cf252e1ffc3e992930a8223c206cc70f01b20f8448740d98102021494b87ff0fa64a4c2a0892080ab0fb402a873f124d015604183eb07c2230c49a92f30111013e06b802507c2233a026ca49009a0fac4a1404d81ae017c1f6891f0e1e0204042804d11da009409693aa809b09542a08a36808b277400089e280771cec06b872100be015412a940507d2048c20288a9024600ac39386970dca477a012c03b004a0e941d492b3004a0e941d69167009d00ee0268025074a0eb4349804e804b00ec06c83b3004a0114346844c808b1a4c012403b804a1a4c012869101b20ecc0158bfb00761cfc022403b802e036c1f6803a81b700ac06c83b301b616945ef40db81b242e41d9802b17e2005c012867317ca265c4238873229a0fac02b40d9804a1a443498065009d02d605a805e81a30f245c340cb87d2) (ReplayFast.packedGroup 6 0x1b4155403187c200d400a802d07da00640188049017201c406b804b00cd012600a80730c2600d40168617003200741f6873315023cb406685ff105900c601a801d002a002c0248031150101ce01693790029019e05c80d70da9012601a80190091012e2d9807500ce119c05640498ab6156201ac0150c2a4de4016c01d002a006406b812707c200b401a861504b6269447c8f2f0c32286a01ac01507c202e40168127049a0104041402d802a00b4005801d01ce00c6069831c805b00b400c8015024e0f8409e801d01ae185412d8a1b0a9e23e2016c3e1002a049c126872101ae00b401280730e7e0122016c0b901ae395c39d88a900be47544ae401d87da005400e802d006209f200ec015011a049c126804b0e321c5438b86f50032035c01a83e1003a286c13980850c6e15c40958041018102160d5816b017224f4093824d0e42007c05f812b2896346200ec015011a049c00c942b04762c6c00e4035802a0234093804b003200d400f83e1013202f4a154035806a00540468085024d00d600a808d024e099c12e804b0e2e1c6410e816b04421bcc00c80d726d21694229814707c224f40d5944b00690266093824d0e42035c50d80b90f8e02fa046c01500961bcc1f6808d08ba18fc22d860509ed023600a86f3011a18e431f8085854e0212046c45d0029012e1f080150096006404680bd024d025e85682a30c7d023600a80818de64de2025c71901ae195c06b80190e2e1c5438c80b90e021c9c45387210e761ce49b889eb2a5a02043c488e1195d00ee9ae8732803b025c39a401587da005400e808d0075007606580d700960fa400a83e10032266c06b80390e42169404c83591ed2212c42487ed115e2f045d78e56802b00ec00a80d701861c6485c8a8101a60072061c0d707d202e42d2804b01d1005619080150bca00ee1f5873b0e722ce401d8b64802b0fac38a873107c200642ab80b91e321a3400a86cd01860fa407240c38e36030a00ac68d0e2a1cc436589070bba176400a9381018903a639c8b25001e1dec64540e7811a2a02072c739164a32cc60d8ccb1d322da2041c0d70e42395c45487390fca020a061d1f10a3e3ce406140e181ae23e426a401980023a0406b80e10bd20064000801d019503868f883e90032000459c4071849a01c2041c083001d01c606b80708033006400087210f4216b2042c2a3084901c632b80d7010a395a00cc00101ae01c42308019004a0f8489f8e57025622a43f2873b0169037606e8c3f0e82329206ed16701b9037e09a8f5681bb113439c8ca480ff542c61a873f0b56002201fc91511d5002ea36803f0016184c03f873d01ba0f8412680d911521f9401583e7076e0dc206ec02b01b222a43f2824d077e036e7ec86688017035c00540d9824600ac72b404796861ce45a04045808a011a064c0451f79031e022874c812701147c1403f8c261c74342803f012619b414186a5246a120468c403f8d0a184c98293550c261c7424086630d4a00fca978722807f1a14015871d0c264d5433186a5090200fc96892f51dfa031c780848d0d0a4b449c28ef31a3213649ab8a00818f1a14309848b0c7100fe342802b25a2031c2418481092600fc78040c78c261a14982403f8c4e00ac246849b215a3bcc6b584d1007e03c477e873908c9001e003873b078d02a63fc8f5f032a115488b4039815200e465d85ab0e1e4a4465787431891021639d88a90fca021201cc0b307c2036406380d7174a036c1f48cb30e7632bc064803881b700ac1d38be681b31cec65740c98192167c64c40c99822035c5d2824d1fb21fb445887eb1092395c00c828d0b8e320a063ca2f063902ce39e8c48807300e403f81270df61bcc30b865525b60a12054c7390152032405983e1182502ce05480b301b20d3c2cf806f190a035c05d80c681b302a45cd40c98152032203cc0791e0903263a08c4a818f326c8de800c817b097434886150c6a096c4a680de8177009400640b38152035c39c8ba6815316a438780d72522168c45d86931e8e0e843a086c1171630e46178bcb29022aaa044d3b116a5021e65c8b2f18465184655408580be2efc06340838ea60322040c73919f101fe958812680f7323465a8bb31eae2fc203bc001197d013e4f0800d95ba4ffc55b83ed27fe2adc0428077010229f42d28a75009e2b7c06b800d158e00045678195225253b203bc0d7010501761328532809f035c006807f15ae021c054807b009e093403b87cb08821f8c7af808100ba02241568ace80ef013c12680d7001a021c054834f00fe2b5c570890501661f9c03b836b0256099c12e8a0b2a4e007c31b8570816701fc56b8ae1009e01ec53a80870152185442c873f15a60204000859904b62b3c56684b30cf1022603d8a75010e02a40ca804f00fe2b5c30a8ae10e7e2b4c12d90b90966501c566404f80fe2b5c320951115a601fc56b82d3088601ec53a80d7001a021c054834f158e1f2c02781952872211401b405d80f601fc56b80d700ba25e401e4087a7fe0f8455b408587c202a203fc99b00fe2a64226862701ae00341a6807b15c2020411a8535010701c43e54081a7fe0fac55b407f95c24ffc55b80d7001a00aca7283e1089a02a41a7890107d629f203dd3ff07da2ada027c001159d01365cc8af1012a2cda022c0450e7a0134126807e809b)))) (q (q (ReplayFast.packedGroup 6 0x310c2d380418e7e30ea01fcc430e72311201bc55d001616ac6224035800200e2019c70d08e500c603280ba805b035c01240298f4a07040ca83c6801f1694007806e803f18347ee87e90fa60d3c12a805d2751003e390800e8037234c00240158cea02aa007c015189d002e00a8721189e007c1f987390016005400080b28017167c0058035000200a439c806d001e006c05e801501ae1c84236885d05a6110c363401b80da0054005802d1775003e00a80d7001e002c01a899b0036002c01a8001017a1592016c0150e42035c007846d182a00cc39e8b470bde30a4492939c80530f9c00f400b803e0f9c00a80d711d61ce400a80290016036445487e50056049c12680da801742e400a8721014200a4005800110ba005406c88a90fca229c015801f00063f747ec812b049a15b4016873d25ba1b043f0402daa5e17c430a84c7019a033c10f853b0146288c52c8d0103b100a600a80d701b222a4091802b007d007e01481230082007a014c04101ae005400087390e7a23ac2f78bb927c2037c624401f802a035c2e54003803e000c027802d00021c3c38b8029266a1c3c38a844d01ae00c45d9860b0e2e2e8c38c8b7f0e02026ca9280d707da0f845788b87001a0d4c02840318002035c3878ba70e2e2e8c38c8b7f00620fb41f08af1170e03441a98037108a265c006403181ae4f5a014c0d70e1e02dc00fc029010200b400f8015009e000438c803107e60adc3ce873d188e2f3c06f8b06805300a400f804f0e321c5438b804907e609d4126873d002a012c0298bc7179212b45e840538e7a0e9c1a6931107021fac61387f501b9012e00a8bcf187a2d2c5574049805200c600f801501ae1c6438a801b97761ce439e8b470bde006c4dc8c588053007c00a804f005a000406b870f0e321c5c3808127049a01241f387390cd200c49f5846d0ac200a44514049803e00b400a804f0002035c387871917721ce439e85ef026a11b47ab8c488063212c3f693110bdd007e001801f140e1c3c01680010062000c00f8717266a013c06b8719049a098431a80bd08860dd41f383e1057e012422f861f013e24641a683a300f101262b3884b0fda0dc41b7846d069a0eea018c081003f1c3c38c80310832013c033801e8063007c387804f0e3200c40064043909a1fbc1a688cd02a60e24325857c8063035c012924507c24ef45e2401f8e1e1c5c01680010e2a113438c8ca30c160122001c04f005a000438c87150e2e1c3c01a844d266a000c018804b00a6010c339801f195a19d46514043809e00b4000870f0e3200d4001805300961c5422680310e2e4cd438080d7001a009409883eb00aa19fc423884100f621cc98f80572299007e01a800d003e19fc9228841263e010a02acbe51956328c98b8b5c80a71c3c38c803501ae013c00187170e2a11340168001174e012c01893350e0200340298757108223041f68af080a7035c3878719006a012c5bf835300a5012e38c8035000600b4000870f0e2e4cd438a804f01ae0154a928035089a00c4031931f0fc600d40254063806a0eea02ac70f0e3200d438a844d000600c401680010e2e4cd4027870100aa018c406813517f64c8c63040638e1e1c5c38a8719005a000401a9335000601542268031199e2fec6568c6120f22dc201ac01505f9000e016804f0002035c38787190e2a1c5c22693350006335404d8bfb195a183c98f803480071c3c06b800300c601c40398b3707d65492039c02d0e1e1c5c00093350e2a113438c80730b2a2cf2039c60f0e020d3444c888123de12cc32a40718e1e16545b740638e1e018c001807516dd018e387802d0002000c38b93350e2a113406b87190e02018c03a8b3680c7018c359860f000201c41a68899110247bc9f683eb011200e2038c00100e1018e000806300e601c65f4807117b501ce307834d113222048f787410995018e06b9524800700b43878715089a035c38c800316fe022c317860f0002035c3a08b9507da0f8457880d11a5e2e1a001c02d00021c3c38a844d0e32018c5fb8be90d660eec3878715089a183c38c83ed07c22be40018bc480e31acc307868b110a221c3a0834f00862f5a031c34d005a00043878717266a1c54226870100c632ac30788990e82220462282e107c2303a031c70f00c6013e016800101ae1c3c38c87150e2e01c403e806d089a32145cf8c8117be325c0278c950c1e1acc9d880a518cd013e387806d192e013c1f68072809f01c4387806d01ae2e7c38c8bdf005a325c0008c850e2e4cd458b874100fe0f8460380a90fc6013a03ec07100eb1bcc348885280e71d0403f40718e1e01b403883eb27a501c6387871500da11340168001190a1c645ef87171902035c5cf8c8d0c1623343f18b5901764e72036c01527c100b6016801500d9012e9d9800c805b1c3c38c8b2d0e1e012c38b8c9f0012018c016404b8e1e012c970406d8e1e313a025c04b005a019e3878063a77a0032025c7170e1e0f5a01ac8410069012699a8c8117ca4c7c420932d001900d633f800c8063182c3078ccc805b1c3c02c401d97ca32b45ae80a71945006603e805e802b005403180350062006467a91f1243217642c292e8803300c485c8049002a00b401883e1003200d41f680d701720074871804b1e861b52025c51b01c1012600a802d07da006422e809d0d22) (q (ReplayFast.packedGroup 6 0x51341498eb91b7d017603d8033002647c42e692190d6201f403a80bd01ae026c051808300560afc017808b01120002009c08700fa015403d803300da486452e85db010e0194046885910b621c43e98833110203a404a805d019a004c37184e109ca12f4221800129ca0384034892b009501a63e980f505a60afc44e4013812a01ec0d891f10e3201a4177824d04aa0afc025933928ee004c82c8a8080cb021c032408d810e03a403d803300da47c42e6921914ba176c1ae802b010e01d404a8741006e03047a68f071cfe062c0c78193096a12e400083df09920afc071808901160bc419587d101921f9c1b8836b02660d44063408b812a0bbc3e887e701de0dc2044c24d04aa281c025406d810e313a031c087008717d46274033810e035c031808700da01ec03a80870066003200dc00301ae18544bc801a80670d3401689e10fc6015c3f7884d0a8e1c341c3815300661d5c18a8237053215ec02182010406174c049408787c201ea012c0250019004600880e080fb0f9403dc0a1004e001a01cc0ff271600e2036c06d0e82021203ac3e10f8501ce016800c80df00d44cd91c1000101ae38a80e080c3016403080270fad019606b806380c21f5a02ec6b10d9a1324070868b0001016e4cd80e080af039401b40558e8201f2026c035189d011e05b803d8e7e02f2013c0050b4a000c399400587da00d42d58005077e173406b800d004a041c0138089292e178405d8547150a0f840394027806a16ac2e6800d01ae1784013805701661c340a9875b032a0f840454027804a0f840838047007a009c05c4047804e015201ec107150a1694068401d8dba1b7c0078537028e38da002c00507da25bc2124005800a0e3419090b901f2016a002c04d008e00742d5800d01c20fb4031803d0ae60d0c1a380af01ae009408383e1083a017403a90cf012a0c7400280910f3d0136023801d0b56003407083ed00c600f42b98343068e02bc1a080d7004a041c067804d063a0014044841d0bc651f46e7828906f900f61a183ed068e02bc2d580d7007a04242cc80b2807b035c2d58343068e02bc0358065007901ae18e90b9018500f605380bb012a166401e4065868616ac006806521720f8405c4065806a06540358f5280c7035c01a8025020e032c02b831d292e38043f1806321720152031c70b01ae015c01280438a8e010a00ec5ab07da00d407080d7001a009408383e121720074065805700aa019418e87090a8e3f740319496803b42e41f0804701ae0d0c2d5803501c20034012810700de02cc06180b9017a0c747ee801d0fd21f8c44082e1000202a404b846701a101be1f080d7068616ac01a800d020e01bc067808b063a0654044835300f621048a5800f010d01ee04585471ebe1fe47a685bb07b2173425982bf01be0414399406f806a151c070870907c2035c012810700ba433c18e80731c02018e02187e280bb00d42a380e1020e3f741a78a850fc61fb41c985cd00961cd456c80a921d9011e06b83430b560fb401a80e1001a0094083805d00f6023418e806f069a38043f18f5f0fde1fe41f080472172515c1488195222e018c0f082031e9a233401985d30c1e0352035d0b900d504261a185ab01ae0fb4026803c820f16ac1f685a501ae098a082c6f30d5d040e04d83eb01ed04062d784d28073171401c40ff8b9200e207dc00f0b59025e30a809681f31c742fb40f78e821f5a07ac83320b212cc27040f38bd200e2077c12d001903b692280a081d701fc3a0804881d3028c3a080a48017002c644404b8016012a014c00b00510076005801c8033002c00c40e780162592026c00b009903960058632801b002c006405980160162035c00b00d502460058090807b002c01e40e18016113206fc00b2831037600593dc81b7002c95440d980162032069c00b045503460058f12819f002c4c140cb801624ba062c00b1489030e0058a288183002c4f940bf801627e205ec00b195902ee0058be48173002c60740b78016327a059c00b174502b60058c008157002c63040a780162f6a052c00b1855028e0058c7c813f002c637409d80162c8204cc00b166102360058ae68117002c5c3408980162dfa043c00b173d02160058bd68107002c5b8408180162d9a03ec00b169101ee005895080f3002c664407780162fb203ac00b180901ce0058bc480e3002c603406f80162cf2036c00b17f5019e0058b0c80cb002c580406380162d7202ec00b166d015e0058af080ab002c58e400193d6002c06b862f00aa2cbc000803900ba0034016812d06e21f8c7af80630b3232ac2a38057010e17348f88bf906421c34021844c80c7002c06b862f00aa2cbc006802d00ba04b41b887eb109232544cb90b919550176005917d18be003402e83e11845017600580d70c5e0154597812d005a000401c917d18be06547ee87e30fd61fe43d383eb222e0ba40e04057801645f41f08c5e80ab002c1f6917a80a7153401c405186ba1bfa005c00f0015013e1b480308097248c02583e1183a035c9e38cbf00ee00e40288ca30b3200c40274051a78e01dc01c854707c2307406b8bb3069e0034018812d150a0db42e687e30e660c848f88701089a010c5f8404f81ae2ecc6468003011d012e1f68b268093002c64b404184aa0dc201fc5a500fd00de621803f00fe00dc020403f807e) (ReplayFast.packedGroup 5 0x2e0218001801601e42cf800b01ae026c000800d0262012400585a500f100060058079004e002c05e8011010601e401a801301ae026c051846d1fba1fa43f188811ebe005c00084bd058e39fc539869e802f005c005801300f20f340088691005d005e00580bd0022020c03c80350a8e004c06b809b069e028c025804f00821fa43f68881072601bc070401187d60fcc00580d708da02ac03c80350026026c04c80d31015002e00583eb0021005607987328023002c00a8c4f0e8200443e1803680230004008804b01ae03a43a087d7017e00d43068547002e4ec410780850b9a47c200bc035000212f435886b30db21b44070838d23ee04042f28a6f0d1a3bb2008c0e907e600040088013006a183c359874100ce104400d400b8016313c0098019069e003400b85a501d646f400dd0b900ad006606b80f68017035c01283ed002a006c01380010026020406b805f001603841458077058e031404f83cd013a025400c80b50aa21fa43f183ff0fa622043fc802105e20bbc88b869f04a6093c19884bb096e063200cc0d700320032005c01f002a006c01380010026020406b805f069e1acc3078533236604ac0c583ed0016014ca188038803f005400d80270002004c04080d700be0b1c04f801f1116200c88b81950075008635886b300d61cc200fc001097a004c16383cd05c23c5407086b10e2a4b3c343837b25ea1b44771401b8026035c00a80010096006c013805f018a0204022801e8037035c018401581ae009400a8021189d00564cd801b01ae040c070801b006a0084009834f100a0364015804b002a1d0401a80a5006e1c242a38c53007d00ae3a080370a8e02a43f180ef1fb900861f5801b80260084015834f004e020400d804b1202016a00dc0210056009c1f6897d0102027c04e80950016006a01dc3ed013900ce8de800c8057035c013805e8043035c07b8c4f00260f34010802b005f185401a9119215a096c5f086b880571a44010c013069e012c4cd80e112020152009c07b07c2013403d801300420f9c04c402180f6004c01080270e820f9c033402187ce039a009c07d00f601d4043803300561c641ae80130106028c05e80ab012a151c90c91f100761ac42e6802100ba062c0c7819307be0afc7a4802f00a2000449994e5087201f404180ab06520cb4051809501ae026c0d88415083601940e193ad0f4a012c3f3897906e20934031406581ae06c406940639bb636e46ec8253049e064202ec41b23f1008603d803300c6004c03c91f10b9a297403e8075017a151c04180a3012a021c055835d0e3206c402e93390316529478791f90042047c02884170162))) (q (ReplayFast.packedGroup 4 0x1656887430025000600080048023003439f80108007000c0a040018786000200cc5a30001005e0018036802b000c03f401380062ad2008c00317a900360018bcc8017000c00085ab2569001e2d58000800b473c0004003a2ce000600780d700c2000c01380010f86015a001c023001a4b840008003000e011c00a8131005a3f743f58849270d000600092e100020034016924500d90006006800107ce0fb400940018002004429b8607000a035c0a382630002004429b86070b9a003400580eb000214dc01a800d005a035c33f87bd237a211c42584b30dda21cc3f68655105a13bc2798371009603f422180dd003a18b2005c0010a6e181c2e68573006a034401683e501b22a1403880ad040a002c70d4013805a03b4075401180062a0a005c5f5005a135c922867f0f7a210442584b309f63d7c3ca87a90fda19547a681850312012c07880410a5220dc3cc876d22d222340e1400180021cfc00580110026035c04d8049069e01cc019400b81ae009400583f30022005c02480bd01ae026c00980030132023c00a40178e7e0002005c0010bea005c02c80010e7e028c0058083012a00440d880db0026035c00c80251fb900660088003000217d400983cd0fce00a400a400b8002002c2fa83ed01cd005e01e8000802300042fa859b01f5) (q (ReplayFast.packedGroup 1 0x52004c007000200440078007000200163a1800d0011000e00280070005001600380048017035c005400d801a1d045f593bd1939003600b93bd0019) (ReplayFast.packedGroup 0 0x3c00380010032000c0058009000a003c1a680172776)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36349 : (runProg 6 (evenMask 217) (s36349,get4 s36349 0) p36349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  intro h64 h76 h84 h94 h95 h100 h108 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s36349 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z759,Z4548,Z759,Z759⟩,⟨Z1574,Z5519,Z1574,Z1574⟩,⟨(R u108 Z2487 108),Z7057,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3801,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z950 84),(R Z4785 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u100 Z1794 100),Z5759,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7298 u95 95),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4042 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u94 Z1119 94),Z4977,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u7 Z1987 7),Z6748,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,Z7761,Z3018,Z3018⟩⟩,⟨⟨Z563,Z4307,Z563,Z563⟩,⟨Z1352,Z5330,Z1352,Z1352⟩,⟨(R u108 Z2219 108),Z6891,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3647,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z800,(R Z4610 u120 120),Z800,Z800⟩,⟨(R u94 Z1646 94),Z5579,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u121 Z2550 121),Z7084,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z287,Z3840,Z287,Z287⟩,⟨(R u84 Z1008 84),(R (R Z4823 u76 76) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u100 Z1856 100),(R Z5804 u120 120),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7364 u95 95),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),Z4099,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),Z5040,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),Z6772,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3071⟩,⟨⟨Z632,(R Z4359 u120 120),Z632,Z632⟩,⟨Z1394,(R Z5387 u120 120),Z1394,Z1394⟩,⟨(R u108 Z2274 108),Z6918,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R Z4663 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z5621,Z1706,Z1706⟩,⟨(R (R Z2612 u118 118) u122 122),Z7132,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3976 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1025,(R Z4857 u76 76),Z1025,Z1025⟩,⟨Z1894,(R Z5844 u120 120),Z1894,Z1894⟩,⟨(R Z2851 u63 63),Z7577,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z486,Z4224,Z486,Z486⟩,⟨(R u84 Z1213 84),(R Z5232 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2083,Z6808,Z2083,Z2083⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4410 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1427,Z5425,Z1427,Z1427⟩,⟨Z2336,Z6975,Z2336,Z2336⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3750,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z903 84),Z4716,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1752 100),(R Z5650 u120 120),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2657,Z7214,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z333 71),(R Z4012 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1075,(R (R Z4901 u76 76) u120 120),Z1075,Z1075⟩,⟨(R (R Z1948 u46 46) u54 54),Z6720,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2897,Z7672,Z2897,Z2897⟩⟩,⟨⟨Z535,Z4275,Z535,Z535⟩,⟨(R u121 Z1277 121),Z5290,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6832,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3352⟩,⟨⟨(R u7 Z713 7),Z4442,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5476,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R u127 Z2433 127),Z7040,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3609,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z773,Z4567,Z773,Z773⟩,⟨(R Z1578 u63 63),Z5551,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2507,Z7062,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3808,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,(R Z4793 u76 76),Z969,Z969⟩,⟨Z1817,Z5772,Z1817,Z1817⟩,⟨(R u100 Z2700 100),Z7314,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z369 71),Z4059,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1135 7),Z4987,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z6753,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z572 u44 44),Z4318,(R Z572 u44 44),(R Z572 u44 44)⟩,⟨Z1365,Z5341,Z1365,Z1365⟩,⟨(R u108 Z2225 108),Z6895,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z807 u76 76),Z4616,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u1 Z1663 1),(R Z5605 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2563,Z7097,Z2563,Z2563⟩⟩,⟨⟨Z294,Z3859,Z294,Z294⟩,⟨(R u84 Z1012 84),(R Z4829 u76 76),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5811 u120 120),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2764,(R Z7444 u95 95),Z2764,Z2764⟩⟩,⟨⟨Z436,(R Z4112 u120 120),Z436,Z436⟩,⟨Z1184,(R Z5048 u120 120),Z1184,Z1184⟩,⟨(R Z2052 u36 36),Z6782,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u108 Z3117 108)⟩,⟨⟨Z647,Z4370,Z647,Z647⟩,⟨Z1400,Z5399,Z1400,Z1400⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z6923 u95 95),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),Z4667,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1734 u36 36),(R Z5629 u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2623,Z7147,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z319 71),(R Z3990 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1034,(R Z4869 u76 76),Z1034,Z1034⟩,⟨Z1905,(R Z5850 u120 120),Z1905,Z1905⟩,⟨(R u127 Z2866 127),Z7590,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z490 u76 76),Z4240,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1232 u120 120),Z5245,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2097 57),Z6813,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3319⟩,⟨⟨(R u94 Z681 94),Z4415,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u84 Z1438 84),Z5434,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6983 u95 95),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3758,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z908,(R Z4735 u76 76),Z908,Z908⟩,⟨Z1756,(R Z5722 u120 120),Z1756,Z1756⟩,⟨Z2661,Z7227,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z337 7),(R Z4020 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1082,Z4937,Z1082,Z1082⟩,⟨Z1954,Z6725,Z1954,Z1954⟩,⟨(R u57 Z2941 57),(R Z7698 u95 95),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z543 u76 76),Z4280,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1288,(R Z5300 u120 120),Z1288,Z1288⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6841,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3359⟩,⟨⟨(R u7 Z720 7),Z4456,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5486,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R u127 Z2439 127),(R Z7044 u95 95),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3620,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z779,Z4582,Z779,Z779⟩,⟨Z1612,(R Z5563 u120 120),Z1612,Z1612⟩,⟨(R u57 Z2522 57),Z7071,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z247,Z3822,Z247,Z247⟩,⟨(R u84 Z1000 84),(R Z4800 u76 76),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u100 Z1848 100),Z5781,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z7332,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R u1 Z389 1),Z4068,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),(R Z5009 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),Z6758,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3046 121)⟩,⟨⟨Z605,Z4331,Z605,Z605⟩,⟨Z1381,Z5347,Z1381,Z1381⟩,⟨Z2232,Z6900,Z2232,Z2232⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),Z4643,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z5610,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7116,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z298,Z3864,Z298,Z298⟩,⟨(R u84 Z1016 84),(R Z4833 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u100 Z1867 100),Z5821,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2825,(R Z7492 u95 95),Z2825,Z2825⟩⟩,⟨⟨Z456,Z4192,Z456,Z456⟩,⟨Z1198,(R Z5054 u120 120),Z1198,Z1198⟩,⟨(R u100 Z2057 100),Z6791,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩,⟨⟨Z652,Z4384,Z652,Z652⟩,⟨Z1407,(R Z5405 u120 120),Z1407,Z1407⟩,⟨Z2310,Z6936,Z2310,Z2310⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z873,(R Z4684 u120 120),Z873,Z873⟩,⟨(R u100 Z1740 100),Z5636,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2644,Z7191,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z324 71),(R Z3996 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1046,(R (R Z4886 u76 76) u120 120),Z1046,Z1046⟩,⟨Z1920,Z5864,Z1920,Z1920⟩,⟨(R u64 Z2883 64),Z7595,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z500,Z4248,Z500,Z500⟩,⟨(R u57 Z1244 57),(R Z5265 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2119 121),Z6819,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3324⟩,⟨⟨Z689,Z4430,Z689,Z689⟩,⟨Z1461,Z5438,Z1461,Z1461⟩,⟨Z2405,Z6994,Z2405,Z2405⟩,Z3530⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3778,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z938 u20 20),(R Z4745 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1765,Z5738,Z1765,Z1765⟩,⟨Z2665,Z7254,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z341 7),(R Z4027 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4950,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1973 u118 118),Z6733,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7738 u95 95),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z548,Z4288,Z548,Z548⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5310 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6856,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3376⟩,⟨⟨(R u71 Z733 71),(R Z4460 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5497,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u127 Z2446 127),Z7048,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3641,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z787,Z4595,Z787,Z787⟩,⟨Z1623,Z5570,Z1623,Z1623⟩,⟨(R u121 Z2542 121),Z7076,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z269,Z3833,Z269,Z269⟩,⟨(R u84 Z1004 84),(R Z4811 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5793 u120 120),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2738,Z7341,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z418 65),Z4084,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),Z5023,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),Z6766,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z621,Z4348,Z621,Z621⟩,⟨(R Z1390 u95 95),Z5371,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u108 Z2269 108),Z6905,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),Z4654,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z5617,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7128 u95 95),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z306 7),Z3881,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1020 84),(R Z4850 u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1876,Z5833,Z1876,Z1876⟩,⟨Z2838,(R Z7513 u95 95),Z2838,Z2838⟩⟩,⟨⟨Z462,Z4204,Z462,Z462⟩,⟨Z1206,Z5211,Z1206,Z1206⟩,⟨(R u100 Z2069 100),Z6798,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z663,Z4396,Z663,Z663⟩,⟨(R Z1419 u20 20),(R Z5412 u120 120),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6950 u95 95),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z888 u20 20),(R Z4700 u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1746,(R Z5644 u120 120),Z1746,Z1746⟩,⟨Z2651,Z7200,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z329 71),(R Z4000 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1070,(R (R Z4895 u76 76) u120 120),Z1070,Z1070⟩,⟨Z1925,Z6716,Z1925,Z1925⟩,⟨(R u64 Z2887 64),(R Z7602 u95 95),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z515,Z4262,Z515,Z515⟩,⟨(R u121 Z1270 121),Z5275,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),Z6824,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3328⟩,⟨⟨(R Z700 u110 110),Z4435,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5461 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2426 u63 63),(R Z7002 u95 95),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3546⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3786,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z943,(R Z4778 u76 76),Z943,Z943⟩,⟨(R Z1788 u36 36),Z5745,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2671,Z7293,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z361 71),(R Z4036 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u94 Z1107 94),Z4964,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1977,(R Z6739 u95 95),Z1977,Z1977⟩,⟨(R u121 Z2961 121),Z7751,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z554,(R Z4302 u120 120),Z554,Z554⟩,⟨Z1341,Z5321,Z1341,Z1341⟩,⟨Z2207,Z6887,Z2207,Z2207⟩,Z3384⟩,⟨⟨(R u71 Z746 71),Z4464,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1555,Z5504,Z1555,Z1555⟩,⟨Z2463,Z7053,Z2463,Z2463⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z769,Z4555,Z769,Z769⟩,⟨(R Z1575 u63 63),Z5532,(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨Z2489,Z7058,Z2489,Z2489⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3803,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),(R Z4786 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u100 Z1797 100),(R Z5765 u120 120),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2694,Z7300,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z366 71),(R Z4043 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1125 u118 118),Z4981,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1990 7),Z6749,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),Z7766,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z568 u44 44),Z4308,(R Z568 u44 44),(R Z568 u44 44)⟩,⟨Z1358,Z5333,Z1358,Z1358⟩,⟨(R u108 Z2220 108),(R Z6892 u95 95),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3649,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z804,(R Z4612 u120 120),Z804,Z804⟩,⟨Z1649,Z5582,Z1649,Z1649⟩,⟨(R u121 Z2551 121),(R Z7086 u95 95),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z288,Z3841,Z288,Z288⟩,⟨(R u84 Z1009 84),(R Z4824 u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5805,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2757,Z7413,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z428 65),Z4100,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),Z5042,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,Z6773,Z2030,Z2030⟩,(R u64 Z3076 64)⟩,⟨⟨Z635,(R Z4360 u120 120),Z635,Z635⟩,⟨Z1395,Z5388,Z1395,Z1395⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6919,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),(R Z4664 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,(R Z5622 u120 120),Z1712,Z1712⟩,⟨Z2613,Z7134,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z316 7),(R Z3983 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1028,(R Z4862 u76 76),Z1028,Z1028⟩,⟨Z1897,Z5845,Z1897,Z1897⟩,⟨(R u127 Z2862 127),Z7578,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z487 u76 76),Z4227,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u84 Z1219 84),Z5233,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2086 57),(R Z6809 u95 95),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4411 u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1429 84),(R Z5428 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6976,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3753,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z904 84),(R Z4722 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1753 100),Z5709,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2658,Z7217,Z2658,Z2658⟩⟩,⟨⟨Z334,(R Z4015 u76 76),Z334,Z334⟩,⟨Z1076,Z4930,Z1076,Z1076⟩,⟨(R (R Z1949 u46 46) u54 54),Z6721,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u64 Z2898 64),Z7676,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z538,Z4276,Z538,Z538⟩,⟨(R u121 Z1279 121),Z5293,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6833,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3353⟩,⟨⟨(R u7 Z714 7),Z4443,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5478 u120 120),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u127 Z2435 127),Z7041,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3610,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z774,Z4570,Z774,Z774⟩,⟨(R Z1579 u63 63),Z5552,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2509 57),Z7067,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3809,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z997 84),(R Z4794 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u100 Z1845 100),(R Z5776 u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u84 Z2701 84),Z7322,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z370 71),Z4060,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),(R Z4988 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),Z6754,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3033 57)⟩,⟨⟨Z599,Z4319,Z599,Z599⟩,⟨Z1369,Z5344,Z1369,Z1369⟩,⟨Z2226,Z6896,Z2226,Z2226⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z809 u76 76),Z4623,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u1 Z1666 1),Z5606,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,Z7107,Z2576,Z2576⟩⟩,⟨⟨Z295,Z3860,Z295,Z295⟩,⟨(R u84 Z1013 84),(R Z4830 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5812,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7451,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z440,Z4114,Z440,Z440⟩,⟨Z1186,Z5049,Z1186,Z1186⟩,⟨(R Z2053 u36 36),Z6783,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R (R Z3119 u122 122) u128 128)⟩,⟨⟨Z649,Z4371,Z649,Z649⟩,⟨Z1401,(R Z5400 u120 120),Z1401,Z1401⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6925,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z859,Z4668,Z859,Z859⟩,⟨(R Z1735 u36 36),Z5630,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2629,Z7158,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z320 71),(R Z3991 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1038,(R (R Z4873 u76 76) u120 120),Z1038,Z1038⟩,⟨Z1908,(R Z5857 u120 120),Z1908,Z1908⟩,⟨(R u127 Z2868 127),Z7591,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z491,(R Z4243 u120 120),Z491,Z491⟩,⟨Z1235,Z5258,Z1235,Z1235⟩,⟨(R u57 Z2099 57),Z6815,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3320⟩,⟨⟨Z683,Z4416,Z683,Z683⟩,⟨(R Z1443 u76 76),Z5435,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2347 u125 125),Z6987,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3763,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z910,(R Z4736 u76 76),Z910,Z910⟩,⟨Z1757,Z5723,Z1757,Z1757⟩,⟨Z2662,(R Z7239 u95 95),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z338 7),(R Z4022 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1088,Z4939,Z1088,Z1088⟩,⟨Z1957,Z6726,Z1957,Z1957⟩,⟨(R u57 Z2945 57),(R Z7699 u95 95),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z544 u76 76),Z4283,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5305,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2166 108),Z6846,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3372⟩,⟨⟨(R u7 Z722 7),(R Z4457 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z5491 u120 120),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨Z2440,Z7045,Z2440,Z2440⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3632,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z780,Z4583,Z780,Z780⟩,⟨Z1614,Z5564,Z1614,Z1614⟩,⟨(R u121 Z2535 121),Z7072,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z265,Z3823,Z265,Z265⟩,⟨(R u84 Z1001 84),(R Z4806 u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5783 u120 120),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u100 (R u84 Z2712 84) 100),Z7333,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R u1 Z392 1),Z4071,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),Z5015,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2012 71),Z6762,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3048 121)⟩,⟨⟨Z606,Z4342,Z606,Z606⟩,⟨Z1387,(R Z5349 u120 120),Z1387,Z1387⟩,⟨Z2233,Z6901,Z2233,Z2233⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3675,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),Z4644,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),Z5613,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7117,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z302 7),Z3866,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1017 84),(R Z4834 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1871,(R Z5825 u120 120),Z1871,Z1871⟩,⟨Z2826,Z7501,Z2826,Z2826⟩⟩,⟨⟨Z457,Z4196,Z457,Z457⟩,⟨(R Z1203 u20 20),Z5197,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2058,Z6794,Z2058,Z2058⟩,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩,⟨⟨Z653,Z4388,Z653,Z653⟩,⟨Z1410,Z5406,Z1410,Z1410⟩,⟨Z2313,(R Z6937 u95 95),Z2313,Z2313⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z881,Z4687,Z881,Z881⟩,⟨(R u100 Z1741 100),Z5638,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2645,Z7192,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z325 71),(R Z3997 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1049,(R Z4887 u76 76),Z1049,Z1049⟩,⟨Z1921,(R Z5866 u120 120),Z1921,Z1921⟩,⟨Z2884,Z7596,Z2884,Z2884⟩⟩,⟨⟨Z503,Z4254,Z503,Z503⟩,⟨(R u57 Z1248 57),Z5266,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),(R Z6820 u95 95),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3325⟩,⟨⟨(R u94 Z690 94),Z4431,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1464,Z5439,Z1464,Z1464⟩,⟨Z2412,Z6996,Z2412,Z2412⟩,Z3531⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3780,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z940 u20 20),(R (R Z4748 u76 76) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1779,(R Z5740 u120 120),Z1779,Z1779⟩,⟨Z2666,Z7255,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z342 7),(R Z4028 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4953,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6735,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2955 121),Z7746,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z549,Z4292,Z549,Z549⟩,⟨Z1322,Z5314,Z1322,Z1322⟩,⟨Z2189,Z6884,Z2189,Z2189⟩,Z3378⟩,⟨⟨(R u71 Z736 71),Z4461,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5500 u120 120),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2449,Z7050,Z2449,Z2449⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z788,Z4600,Z788,Z788⟩,⟨(R u64 Z1626 64),(R Z5574 u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u121 Z2544 121),Z7077,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z270,Z3835,Z270,Z270⟩,⟨(R u84 Z1005 84),(R Z4813 u76 76),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5794,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7344 u95 95),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z4091,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1158 71),(R Z5026 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z6767,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3058 121)⟩,⟨⟨Z623,Z4350,Z623,Z623⟩,⟨Z1391,Z5376,Z1391,Z1391⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6906,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3692,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),Z4655,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),Z5618,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7129,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z309 7),Z3947,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1021 84),(R Z4852 u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1877,(R Z5835 u120 120),Z1877,Z1877⟩,⟨(R Z2846 u63 63),Z7521,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨Z473,Z4215,Z473,Z473⟩,⟨(R Z1207 u20 20),(R Z5219 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2071,Z6799,Z2071,Z2071⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R Z673 u30 30),Z4400,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u84 Z1422 84),Z5413,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6961,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z892 84),Z4703,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1749 100),Z5645,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2652,Z7203,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z330 71),(R Z4008 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1072,(R Z4896 u76 76),Z1072,Z1072⟩,⟨Z1928,Z6717,Z1928,Z1928⟩,⟨Z2888,(R Z7634 u95 95),Z2888,Z2888⟩⟩,⟨⟨Z518,Z4263,Z518,Z518⟩,⟨(R u121 Z1271 121),(R Z5282 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2131,Z6828,Z2131,Z2131⟩,Z3331⟩,⟨⟨Z705,Z4436,Z705,Z705⟩,⟨(R u94 Z1479 94),Z5462,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2427 u63 63),(R Z7003 u95 95),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3547⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3787,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z945 84),(R (R Z4781 u76 76) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1789 u36 36),(R Z5747 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2677,Z7295,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4038 u76 76) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1108,Z4966,Z1108,Z1108⟩,⟨(R u7 Z1981 7),Z6741,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z7753,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z557,(R Z4303 u120 120),Z557,Z557⟩,⟨Z1346,Z5322,Z1346,Z1346⟩,⟨(R Z2212 u44 44),Z6888,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3385⟩,⟨⟨(R u71 Z749 71),(R Z4541 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1556,(R Z5506 u120 120),Z1556,Z1556⟩,⟨(R u64 Z2474 64),Z7054,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3606,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z770,Z4559,Z770,Z770⟩,⟨(R Z1576 u63 63),Z5540,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R u108 Z2498 108),(R Z7059 u95 95),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3805,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,(R Z4788 u76 76),Z958,Z958⟩,⟨(R u100 Z1799 100),Z5766,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2695 100),Z7301,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4044 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1129,Z4982,Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z6751,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z569 u44 44),Z4315,(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z1359,(R Z5337 u120 120),Z1359,Z1359⟩,⟨(R u108 Z2222 108),Z6893,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3651,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z805 u76 76),Z4614,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1657 u95 95) u128 128),(R Z5584 u120 120),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨Z2556,Z7089,Z2556,Z2556⟩⟩,⟨⟨Z291,Z3854,Z291,Z291⟩,⟨(R u84 Z1010 84),(R Z4827 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5808 u120 120),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2758,Z7418,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z430 65),(R Z4110 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),(R Z5044 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2038,Z6780,Z2038,Z2038⟩,(R u64 Z3089 64)⟩,⟨⟨Z644,Z4362,Z644,Z644⟩,⟨Z1397,(R Z5394 u120 120),Z1397,Z1397⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6920,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z853 65),Z4665,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1729,Z5623,Z1729,Z1729⟩,⟨Z2619,Z7135,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z317 7),(R Z3984 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1030,(R (R Z4865 u76 76) u120 120),Z1030,Z1030⟩,⟨Z1902,(R Z5847 u120 120),Z1902,Z1902⟩,⟨Z2863,(R Z7588 u95 95),Z2863,Z2863⟩⟩,⟨⟨(R Z488 u76 76),Z4228,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u84 Z1220 84),Z5236,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2089 57),Z6811,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3317⟩,⟨⟨Z679,(R Z4412 u120 120),Z679,Z679⟩,⟨(R u84 Z1431 84),Z5429,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6981,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z905 84),(R Z4723 u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1754 100),(R Z5714 u120 120),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2659,(R Z7218 u95 95),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z335 7),(R Z4016 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1077,(R Z4934 u120 120),Z1077,Z1077⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6722 u95 95),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z7690,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4278,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u121 Z1280 121),(R Z5295 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6834,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3355⟩,⟨⟨(R u7 Z716 7),Z4447,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5479,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u127 Z2437 127),Z7042,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3611,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z775,(R Z4578 u120 120),Z775,Z775⟩,⟨Z1606,(R Z5556 u120 120),Z1606,Z1606⟩,⟨(R u57 Z2512 57),Z7069,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3818,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z998 84),(R (R Z4796 u76 76) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5777,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u100 (R u84 Z2702 84) 100),(R Z7323 u95 95),(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨Z386,Z4064,Z386,Z386⟩,⟨(R u7 Z1139 7),Z4989,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),(R Z6755 u95 95),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3034 57)⟩,⟨⟨Z602,Z4320,Z602,Z602⟩,⟨Z1375,Z5345,Z1375,Z1375⟩,⟨Z2228,Z6898,Z2228,Z2228⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3666,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z810 u76 76),(R Z4638 u120 120),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u1 Z1672 1),Z5608,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7108,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z296,Z3861,Z296,Z296⟩,⟨(R u84 Z1014 84),(R Z4831 u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u100 Z1863 100),(R Z5814 u120 120),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7454 u95 95),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z452,Z4115,Z452,Z452⟩,⟨Z1196,(R Z5051 u120 120),Z1196,Z1196⟩,⟨(R Z2055 u36 36),(R Z6784 u95 95),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u127 Z3254 127)⟩,⟨⟨Z650,Z4372,Z650,Z650⟩,⟨Z1404,Z5401,Z1404,Z1404⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6926,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,Z4676,Z864,Z864⟩,⟨(R Z1736 u36 36),Z5632,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2632,Z7176,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),(R Z3992 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1041,(R Z4874 u76 76),Z1041,Z1041⟩,⟨Z1914,Z5858,Z1914,Z1914⟩,⟨(R u127 Z2869 127),Z7592,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4244 u120 120),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u57 Z1239 57),Z5259,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2115 121),Z6817,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3321⟩,⟨⟨(R u94 Z684 94),Z4425,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1447,Z5436,Z1447,Z1447⟩,⟨Z2401,Z6991,Z2401,Z2401⟩,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z915,(R Z4737 u76 76),Z915,Z915⟩,⟨Z1758,(R Z5735 u120 120),Z1758,Z1758⟩,⟨Z2663,(R Z7248 u95 95),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z339 7),(R Z4023 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4946,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1963,Z6731,Z1963,Z1963⟩,⟨(R u57 Z2946 57),Z7721,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z545,Z4284,Z545,Z545⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5307 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2171,(R Z6849 u95 95),Z2171,Z2171⟩,Z3373⟩,⟨⟨(R u7 Z723 7),(R Z4458 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5492,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R u127 Z2443 127),Z7046,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z782,Z4584,Z782,Z782⟩,⟨(R u64 Z1615 64),Z5567,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u121 Z2538 121),(R Z7073 u95 95),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z267,Z3824,Z267,Z267⟩,⟨(R u84 Z1002 84),(R Z4807 u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u100 Z1850 100),Z5784,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2719,(R Z7334 u95 95),Z2719,Z2719⟩⟩,⟨⟨(R u1 Z398 1),Z4072,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),(R Z5018 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),Z6763,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z609,Z4343,Z609,Z609⟩,⟨(R Z1388 u95 95),Z5350,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2235,Z6903,Z2235,Z2235⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),Z4650,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R Z5614 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2596,Z7118,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z304 7),Z3868,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1018 84),(R (R Z4835 u76 76) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1873,Z5826,Z1873,Z1873⟩,⟨Z2828,(R Z7503 u95 95),Z2828,Z2828⟩⟩,⟨⟨Z459,Z4199,Z459,Z459⟩,⟨(R Z1204 u20 20),(R Z5205 u120 120),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u100 Z2061 100),Z6795,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩,⟨⟨Z654,Z4391,Z654,Z654⟩,⟨Z1413,(R Z5409 u120 120),Z1413,Z1413⟩,⟨(R (R Z2316 u46 46) u61 61),Z6939,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z882,Z4688,Z882,Z882⟩,⟨Z1743,(R Z5640 u120 120),Z1743,Z1743⟩,⟨Z2646,(R Z7193 u95 95),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z326 71),(R Z3998 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1058,(R (R Z4891 u76 76) u120 120),Z1058,Z1058⟩,⟨Z1923,(R Z5869 u120 120),Z1923,Z1923⟩,⟨Z2885,(R Z7598 u95 95),Z2885,Z2885⟩⟩,⟨⟨Z509,Z4256,Z509,Z509⟩,⟨(R u121 Z1265 121),Z5270,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2125 121),Z6822,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3326⟩,⟨⟨(R u94 Z692 94),Z4432,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5440 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2423,Z6998,Z2423,Z2423⟩,Z3534⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3782,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z941 u20 20),(R Z4749 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1782,Z5741,Z1782,Z1782⟩,⟨Z2667,(R Z7258 u95 95),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z343 7),(R Z4030 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1103,Z4959,Z1103,Z1103⟩,⟨(R (R Z1975 u110 110) u118 118),Z6737,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2956 121),Z7747,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z551,Z4296,Z551,Z551⟩,⟨(R u94 Z1326 94),Z5318,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2200,Z6885,Z2200,Z2200⟩,Z3380⟩,⟨⟨(R u71 Z740 71),Z4462,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u94 Z1547 94),Z5501,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2454,Z7051,Z2454,Z2454⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z794,Z4602,Z794,Z794⟩,⟨(R u94 Z1643 94),Z5575,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u121 Z2547 121),Z7080,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z271,Z3837,Z271,Z271⟩,⟨(R u84 Z1006 84),(R Z4816 u76 76),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u100 Z1854 100),(R Z5799 u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7347,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z4092,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1161 71),Z5027,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),Z6768,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3059 121)⟩,⟨⟨Z625,Z4352,Z625,Z625⟩,⟨(R Z1392 u95 95),(R Z5379 u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u108 Z2271 108),Z6907,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3694,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),Z4658,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z5619,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2610 u122 122),Z7130,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 Z310 7),Z3966,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1022 84),(R Z4853 u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1879,(R Z5840 u120 120),Z1879,Z1879⟩,⟨(R Z2849 u63 63),Z7568,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z476,Z4216,Z476,Z476⟩,⟨(R Z1208 u20 20),Z5220,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u100 Z2074 100),Z6806,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4404,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1424,(R Z5415 u120 120),Z1424,Z1424⟩,⟨Z2332,(R Z6962 u95 95),Z2332,Z2332⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z894 84),Z4704,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1750 100),(R Z5647 u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2655,Z7204,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z331 71),(R Z4010 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1073,(R (R Z4898 u76 76) u120 120),Z1073,Z1073⟩,⟨Z1931,Z6718,Z1931,Z1931⟩,⟨(R u64 Z2895 64),Z7642,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z519,Z4264,Z519,Z519⟩,⟨(R u121 Z1274 121),Z5283,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,Z6829,Z2136,Z2136⟩,Z3337⟩,⟨⟨(R u7 Z707 7),Z4439,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1490,(R Z5470 u120 120),Z1490,Z1490⟩,⟨Z2428,Z7037,Z2428,Z2428⟩,Z3548⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3795,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z947 84),(R Z4782 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1790 u36 36),(R Z5750 u120 120),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2689 u20 20) u36 36),Z7296,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4039 u76 76) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1114,Z4969,Z1114,Z1114⟩,⟨(R u7 Z1984 7),Z6742,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),Z7757,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z558,(R Z4304 u120 120),Z558,Z558⟩,⟨Z1347,(R Z5324 u120 120),Z1347,Z1347⟩,⟨(R Z2213 u44 44),Z6889,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3386⟩,⟨⟨(R Z754 u95 95),(R Z4544 u120 120),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1558,Z5514,Z1558,Z1558⟩,⟨(R (R Z2476 u44 44) u46 46),Z7055,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3608,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z771,Z4562,Z771,Z771⟩,⟨(R Z1577 u63 63),Z5549,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7061,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3806,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z961,(R Z4792 u76 76),Z961,Z961⟩,⟨Z1808,(R Z5771 u120 120),Z1808,Z1808⟩,⟨(R u84 Z2696 84),Z7310,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z368 71),Z4056,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),Z4985,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),Z6752,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z570 u44 44),Z4316,(R Z570 u44 44),(R Z570 u44 44)⟩,⟨Z1364,Z5338,Z1364,Z1364⟩,⟨(R u108 Z2224 108),Z6894,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z806 u76 76),Z4615,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1659,Z5603,Z1659,Z1659⟩,⟨Z2560,Z7090,Z2560,Z2560⟩⟩,⟨⟨Z293,Z3858,Z293,Z293⟩,⟨(R u84 Z1011 84),(R Z4828 u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u100 Z1860 100),Z5809,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2761,Z7428,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z431 65),(R Z4111 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,Z5045,Z1182,Z1182⟩,⟨Z2044,Z6781,Z2044,Z2044⟩,(R (R Z3095 u44 44) u58 58)⟩,⟨⟨Z646,Z4364,Z646,Z646⟩,⟨Z1398,Z5395,Z1398,Z1398⟩,⟨(R u108 Z2280 108),Z6922,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),Z4666,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1730,Z5626,Z1730,Z1730⟩,⟨Z2620,Z7146,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z318 71),(R Z3988 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1032,(R Z4866 u76 76),Z1032,Z1032⟩,⟨Z1903,Z5848,Z1903,Z1903⟩,⟨(R u127 Z2865 127),Z7589,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z489 u76 76),Z4232,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u84 Z1225 84),(R Z5244 u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2095 57),Z6812,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3318⟩,⟨⟨Z680,Z4414,Z680,Z680⟩,⟨(R u84 Z1435 84),Z5432,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6982,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z906 84),(R Z4724 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1755,Z5715,Z1755,Z1755⟩,⟨Z2660,Z7224,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z336 7),(R Z4019 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1079,Z4935,Z1079,Z1079⟩,⟨Z1951,Z6724,Z1951,Z1951⟩,⟨(R u57 Z2940 57),Z7692,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z541 u76 76),Z4279,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1282,Z5296,Z1282,Z1282⟩,⟨(R (R Z2161 u46 46) u58 58),Z6838,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3357⟩,⟨⟨(R u7 Z719 7),Z4448,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5485 u120 120),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2438,Z7043,Z2438,Z2438⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z777,(R Z4580 u120 120),Z777,Z777⟩,⟨Z1611,Z5557,Z1611,Z1611⟩,⟨(R u57 Z2518 57),Z7070,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3821,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z999 84),(R Z4797 u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u100 Z1847 100),(R Z5780 u120 120),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u84 Z2707 84),Z7326,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z387,Z4067,Z387,Z387⟩,⟨(R u7 Z1141 7),Z5002,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),Z6757,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z603,Z4330,Z603,Z603⟩,⟨Z1376,Z5346,Z1376,Z1376⟩,⟨Z2230,Z6899,Z2230,Z2230⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,(R Z4640 u120 120),Z811,Z811⟩,⟨(R u65 Z1689 65),Z5609,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7113,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z297,Z3863,Z297,Z297⟩,⟨(R u84 Z1015 84),(R Z4832 u76 76),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5820 u120 120),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7491,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z453,Z4116,Z453,Z453⟩,⟨Z1197,Z5052,Z1197,Z1197⟩,⟨(R Z2056 u36 36),Z6786,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z651,Z4383,Z651,Z651⟩,⟨Z1406,Z5403,Z1406,Z1406⟩,⟨Z2295,Z6934,Z2295,Z2295⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z869,(R Z4683 u120 120),Z869,Z869⟩,⟨(R Z1738 u36 36),(R Z5635 u120 120),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2635,Z7189,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z322 71),(R Z3995 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1044,(R Z4881 u76 76),Z1044,Z1044⟩,⟨Z1919,(R Z5860 u120 120),Z1919,Z1919⟩,⟨(R Z2874 u120 120),Z7594,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z493,Z4247,Z493,Z493⟩,⟨(R u57 Z1242 57),Z5261,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),Z6818,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3322⟩,⟨⟨(R u94 Z686 94),Z4428,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1458,Z5437,Z1458,Z1458⟩,⟨Z2402,(R Z6992 u95 95),Z2402,Z2402⟩,Z3527⟩⟩,⟨⟨⟨Z141,Z3776,Z141,Z141⟩,⟨Z917,(R Z4738 u76 76),Z917,Z917⟩,⟨Z1763,Z5736,Z1763,Z1763⟩,⟨Z2664,Z7252,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z340 7),(R Z4024 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4949 u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6732,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2947 57),(R Z7734 u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z547,Z4286,Z547,Z547⟩,⟨(R (R Z1313 u30 30) u58 58),Z5308,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 Z2177 108),(R Z6850 u95 95),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3375⟩,⟨⟨(R u7 Z725 7),(R Z4459 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5496 u120 120),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u127 Z2444 127),Z7047,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z783,Z4594,Z783,Z783⟩,⟨(R u64 Z1616 64),(R Z5569 u120 120),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2541 121),Z7075,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z268,Z3830,Z268,Z268⟩,⟨(R u84 Z1003 84),(R (R Z4810 u76 76) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u100 Z1851 100),(R Z5786 u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2735,Z7337,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z415 65),Z4083,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),Z5019,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),Z6764,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z620,Z4344,Z620,Z620⟩,⟨(R Z1389 u95 95),(R Z5370 u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2241,Z6904,Z2241,Z2241⟩,Z3441⟩⟩,⟨⟨⟨Z35,Z3690,Z35,Z35⟩,⟨(R u1 Z827 1),Z4651,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1698 65),Z5615,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,Z7123,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z305 7),Z3875,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1019 84),(R Z4836 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1874,Z5830,Z1874,Z1874⟩,⟨Z2832,Z7511,Z2832,Z2832⟩⟩,⟨⟨Z461,Z4203,Z461,Z461⟩,⟨(R Z1205 u20 20),Z5206,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u100 Z2067 100),(R Z6797 u95 95),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,⟨⟨Z657,Z4392,Z657,Z657⟩,⟨(R Z1415 u20 20),Z5410,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6940,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z887 u20 20),(R Z4699 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1744,Z5641,Z1744,Z1744⟩,⟨Z2649,Z7195,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z327 71),(R Z3999 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1062,(R Z4892 u76 76),Z1062,Z1062⟩,⟨Z1924,Z6713,Z1924,Z1924⟩,⟨(R u64 Z2886 64),(R Z7599 u95 95),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z514,Z4260,Z514,Z514⟩,⟨(R u121 Z1268 121),(R Z5274 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),Z6823,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3327⟩,⟨⟨(R u94 Z695 94),Z4434,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5441,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2425 u63 63),Z6999,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3545⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3783,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z942 u20 20),(R Z4773 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1787 u36 36),(R Z5744 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2668,(R Z7262 u95 95),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z344 7),(R Z4032 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1105,(R Z4963 u120 120),Z1105,Z1105⟩,⟨(R (R Z1976 u110 110) u118 118),Z6738,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z2957 121),Z7749,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z552,Z4300,Z552,Z552⟩,⟨(R Z1338 u122 122),Z5320,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2206,Z6886,Z2206,Z2206⟩,Z3382⟩,⟨⟨(R u71 Z742 71),Z4463,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1554,(R Z5503 u120 120),Z1554,Z1554⟩,⟨(R u64 Z2462 64),Z7052,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z799,Z4604,Z799,Z799⟩,⟨(R u94 Z1644 94),(R Z5578 u120 120),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u121 Z2548 121),Z7083,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z286,Z3839,Z286,Z286⟩,⟨(R u84 Z1007 84),(R Z4819 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5800,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7360,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),Z4095,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),(R Z5039 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),(R Z6770 u95 95),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3060 121)⟩,⟨⟨Z629,(R Z4358 u120 120),Z629,Z629⟩,⟨(R Z1393 u95 95),Z5380,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6917,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3696,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),(R Z4662 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),Z5620,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7131,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z314 7),(R Z3975 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1023,(R (R Z4856 u76 76) u120 120),Z1023,Z1023⟩,⟨Z1893,Z5841,Z1893,Z1893⟩,⟨(R Z2850 u63 63),(R Z7569 u95 95),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z484,Z4220,Z484,Z484⟩,⟨(R u84 Z1209 84),Z5228,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2080 u120 120),Z6807,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4408,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 Z1425 84),Z5424,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2334,(R Z6973 u95 95),Z2334,Z2334⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3741,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z901 84),(R Z4712 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1751 100),Z5648,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2656,Z7210,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z332 71),(R Z4011 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1074,(R Z4899 u76 76),Z1074,Z1074⟩,⟨Z1937,Z6719,Z1937,Z1937⟩,⟨(R u64 Z2896 64),Z7651,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z531,Z4272,Z531,Z531⟩,⟨(R u121 Z1276 121),(R Z5289 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2145,(R Z6830 u95 95),Z2145,Z2145⟩,Z3351⟩,⟨⟨(R u7 Z710 7),Z4440,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1499 u95 95) u125 125),Z5471,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u127 Z2430 127),Z7038,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3550⟩⟩,⟨⟨⟨Z194,Z3799,Z194,Z194⟩,⟨(R u84 Z948 84),(R Z4784 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1791,(R Z5758 u120 120),Z1791,Z1791⟩,⟨(R (R Z2690 u20 20) u36 36),Z7297,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4040 u76 76) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u94 Z1116 94),Z4973,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u7 Z1986 7),Z6746,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7760,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z560,Z4306,Z560,Z560⟩,⟨Z1349,Z5325,Z1349,Z1349⟩,⟨Z2215,Z6890,Z2215,Z2215⟩,Z3388⟩,⟨⟨Z758,Z4547,Z758,Z758⟩,⟨Z1564,(R Z5518 u120 120),Z1564,Z1564⟩,⟨(R u108 Z2485 108),Z7056,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3594⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36349 ok36349)
