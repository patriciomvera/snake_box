import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s9371 : Store4 := (node (node (node (node (node (lf 155653) (lf 7181492323) (lf 8191147093527231856678) (lf 155653)) (node (lf 14295474325) (lf 3195205) (lf 14295474325) (lf 14295474325)) (node (lf 7046766629) (lf 15301640232) (lf 7046766629) (lf 7046766629)) (node (lf 12819218590) (lf 15704342630) (lf 12819218590) (lf 12819218590))) (node (node (lf 13221666949) (lf 7315742821) (lf 114356591984720) (lf 13221666949)) (node (lf 88521223397525) (lf 3391851) (lf 88521223397525) (lf 88521223397525)) (node (lf 97318390292645) (lf 98967589650476) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362498449544) (lf 6124994647185017716744) (lf 114362498449544) (lf 114362498449544))) (node (node (lf 774704907479523460) (lf 1040507) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 14966579355) (lf 3473789) (lf 14966579355) (lf 14966579355)) (node (lf 1450033) (lf 12080627764) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 747674509863337996) (lf 14966972619) (lf 14966972619))) (node (node (lf 9731940489) (lf 3244301) (lf 9731940489) (lf 9731940489)) (node (lf 125905692565637) (lf 116558702215196) (lf 125905692565637) (lf 125905692565637)) (node (lf 20938407988) (lf 7516979254) (lf 20938407988) (lf 20938407988)) (node (lf 1654938) (lf 747685506053357600) (lf 1654938) (lf 1654938)))) (node (node (node (lf 1597573) (lf 1876164) (lf 936839987864404006) (lf 1597573)) (node (lf 10256777044239291965446) (lf 3359063) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1400875) (lf 116555078336552) (lf 1400875) (lf 1400875)) (node (lf 11953940561512599404548) (lf 116555749572692) (lf 11953940561512599404548) (lf 11953940561512599404548))) (node (node (lf 319495) (lf 62129856929895) (lf 319495) (lf 319495)) (node (lf 86321998758028) (lf 3375473) (lf 86321998758028) (lf 86321998758028)) (node (lf 96768634470540) (lf 954862082686631988) (lf 96768634470540) (lf 96768634470540)) (node (lf 15772262603) (lf 738665111585325064) (lf 15772262603) (lf 15772262603))) (node (node (lf 1302673) (lf 893021) (lf 1302673) (lf 1302673)) (node (lf 53328528777233) (lf 3408255) (lf 53328528777233) (lf 53328528777233)) (node (lf 11879694508) (lf 704566) (lf 11879694508) (lf 11879694508)) (node (lf 5839167571) (lf 6494001593950499291158) (lf 5839167571) (lf 5839167571))) (node (node (lf 11879587985) (lf 3293463) (lf 11879587985) (lf 11879587985)) (node (lf 56628540153895) (lf 12080021544) (lf 56628540153895) (lf 56628540153895)) (node (lf 12752216234) (lf 116561923440716) (lf 12752216234) (lf 12752216234)) (node (lf 6241820749) (lf 6494001601647080685604) (lf 6241820749) (lf 6241820749)))) (node (node (node (lf 873787397950718084) (lf 62129454243941) (lf 792726998811541546) (lf 873787397950718084)) (node (lf 10805747849) (lf 3490145) (lf 10805747849) (lf 10805747849)) (node (lf 129205167038635) (lf 6845890600) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295867589) (lf 116556689178708) (lf 14295867589) (lf 14295867589))) (node (node (lf 1630343) (lf 69826438291535) (lf 1630343) (lf 1630343)) (node (lf 4228128799) (lf 3391859) (lf 4228128799) (lf 4228128799)) (node (lf 4228259887) (lf 98963563135028) (lf 4228259887) (lf 4228259887)) (node (lf 114362968260804) (lf 747672310840082440) (lf 114362968260804) (lf 114362968260804))) (node (node (lf 1433759) (lf 1720444884832075838) (lf 1433759) (lf 1433759)) (node (lf 11208532131) (lf 3539327) (lf 11208532131) (lf 11208532131)) (node (lf 1482805) (lf 15704342582) (lf 1482805) (lf 1482805)) (node (lf 1745092) (lf 855766398478565398) (lf 1745092) (lf 1745092))) (node (node (lf 10134659219) (lf 3309863) (lf 10134659219) (lf 10134659219)) (node (lf 95668720124038) (lf 116553870131240) (lf 95668720124038) (lf 95668720124038)) (node (lf 4094124077) (lf 128657088397396) (lf 4094124077) (lf 4094124077)) (node (lf 14966964382) (lf 792723700276658212) (lf 14966964382) (lf 14966964382)))) (node (node (node (lf 9463472261) (lf 109412288176133265261609002) (lf 96764405940272) (lf 9463472261)) (node (lf 10537361555) (lf 3424613) (lf 10537361555) (lf 10537361555)) (node (lf 26941055131685) (lf 125352782102568) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630279) (lf 128650377511008) (lf 1630279) (lf 1630279))) (node (node (lf 1187977) (lf 13651140117477859147826) (lf 1187977) (lf 1187977)) (node (lf 10805829783) (lf 3219847) (lf 10805829783) (lf 10805829783)) (node (lf 12819243183) (lf 12080300084) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 792708308187611144) (lf 5436465223) (lf 5436465223))) (node (node (lf 1140957193) (lf 3178761) (lf 1140957193) (lf 1140957193)) (node (lf 88253503491431971867082756) (lf 442379) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228309031) (lf 1053958868151468086) (lf 4228309031) (lf 4228309031)) (node (lf 12617996333166656897046) (lf 747682206444732442) (lf 12617996333166656897046) (lf 12617996333166656897046))) (node (node (lf 12147925139) (lf 3473723) (lf 12147925139) (lf 12147925139)) (node (lf 2751782921) (lf 13690830888) (lf 2751782921) (lf 2751782921)) (node (lf 69823216705567) (lf 15301640288) (lf 69823216705567) (lf 69823216705567)) (node (lf 12986944728738600517712) (lf 90166933520420) (lf 12986944728738600517712) (lf 12986944728738600517712))))) (node (node (node (node (lf 286725) (lf 107598678076773038304280644) (lf 792724800862027814) (lf 286725)) (node (lf 14295408773) (lf 3391821) (lf 14295408773) (lf 14295408773)) (node (lf 3288670217) (lf 835624) (lf 3288670217) (lf 3288670217)) (node (lf 13356277955) (lf 1032294) (lf 13356277955) (lf 13356277955))) (node (node (lf 13221798021) (lf 7584194661) (lf 13221798021) (lf 13221798021)) (node (lf 88521223397517) (lf 3441003) (lf 88521223397517) (lf 88521223397517)) (node (lf 97318390243469) (lf 102266124582956) (lf 97318390243469) (lf 97318390243469)) (node (lf 13960265864) (lf 693629115311538184) (lf 13960265864) (lf 13960265864))) (node (node (lf 918820095555379332) (lf 1007723) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819095703) (lf 3506557) (lf 12819095703) (lf 12819095703)) (node (lf 62125695672361) (lf 12482723894) (lf 62125695672361) (lf 62125695672361)) (node (lf 1712209) (lf 765688908372852748) (lf 1712209) (lf 1712209))) (node (node (lf 10805715085) (lf 3162383) (lf 10805715085) (lf 10805715085)) (node (lf 810742502000967812) (lf 10469769244) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1531963) (lf 116560715481146) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 792721501253402656) (lf 6510321749) (lf 6510321749)))) (node (node (node (lf 1335443) (lf 1876132) (lf 91266445148198) (lf 1335443)) (node (lf 86871553228934) (lf 3424599) (lf 86871553228934) (lf 86871553228934)) (node (lf 58827831877675) (lf 1053958868151468072) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295802051) (lf 116556689096788) (lf 14295802051) (lf 14295802051))) (node (node (lf 1122439) (lf 69826572574827) (lf 1122439) (lf 1122439)) (node (lf 87971467526284) (lf 3441009) (lf 87971467526284) (lf 87971467526284)) (node (lf 95119165653132) (lf 98961818304564) (lf 95119165653132) (lf 95119165653132)) (node (lf 15772246211) (lf 738665112659066888) (lf 15772246211) (lf 15772246211))) (node (node (lf 1433745) (lf 761917) (lf 1433745) (lf 1433745)) (node (lf 1297089471455674384) (lf 3441023) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 11879694480) (lf 786486) (lf 11879694480) (lf 11879694480)) (node (lf 51132995625029) (lf 747680007421476886) (lf 51132995625029) (lf 51132995625029))) (node (node (lf 14027202705) (lf 3244321) (lf 14027202705) (lf 14027202705)) (node (lf 88858040197222780681601030) (lf 954862082686615592) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12752216218) (lf 13690994764) (lf 12752216218) (lf 12752216218)) (node (lf 6241820701) (lf 747687704002871332) (lf 6241820701) (lf 6241820701)))) (node (node (node (lf 872488965) (lf 62129454243881) (lf 855777393594843178) (lf 872488965)) (node (lf 10067542152) (lf 3514795) (lf 10067542152) (lf 10067542152)) (node (lf 129205167022243) (lf 128649974775848) (lf 129205167022243) (lf 129205167022243)) (node (lf 15369609413) (lf 128649974825056) (lf 15369609413) (lf 15369609413))) (node (node (lf 1122313) (lf 13577312605488510992464) (lf 1122313) (lf 1122313)) (node (lf 2080595991) (lf 3252619) (lf 2080595991) (lf 2080595991)) (node (lf 4228243495) (lf 98964502659124) (lf 4228243495) (lf 4228243495)) (node (lf 114362968260748) (lf 747672311913824264) (lf 114362968260748) (lf 114362968260748))) (node (node (lf 1695903) (lf 1720444884831944766) (lf 1695903) (lf 1695903)) (node (lf 11476967587) (lf 1105960) (lf 11476967587) (lf 11476967587)) (node (lf 4094074917) (lf 917558) (lf 4094074917) (lf 4094074917)) (node (lf 1745044) (lf 855766399552307222) (lf 1745044) (lf 1745044))) (node (node (lf 10403094675) (lf 3309873) (lf 10403094675) (lf 10403094675)) (node (lf 2751782949) (lf 6442893352) (lf 2751782949) (lf 2751782949)) (node (lf 4094074925) (lf 14227996756) (lf 4094074925) (lf 4094074925)) (node (lf 53332690051161) (lf 792723701350400036) (lf 53332690051161) (lf 53332690051161)))) (node (node (node (lf 10000375941) (lf 1925322) (lf 104460584681534) (lf 10000375941)) (node (lf 12550643867) (lf 3359079) (lf 12550643867) (lf 12550643867)) (node (lf 26941055131661) (lf 7517028392) (lf 26941055131661) (lf 26941055131661)) (node (lf 56630687883331) (lf 128651317035104) (lf 56630687883331) (lf 56630687883331))) (node (node (lf 106507) (lf 958565) (lf 106507) (lf 106507)) (node (lf 12819112095) (lf 3375485) (lf 12819112095) (lf 12819112095)) (node (lf 11745452199) (lf 12080382004) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 855758701897170952) (lf 6376005711) (lf 6376005711))) (node (node (lf 2214731785) (lf 3227913) (lf 2214731785) (lf 2214731785)) (node (lf 99517413499043) (lf 10469310492) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228309015) (lf 116555749425206) (lf 4228309015) (lf 4228309015)) (node (lf 53332287348821) (lf 855768597501820954) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 14295408787) (lf 3522875) (lf 14295408787) (lf 14295408787)) (node (lf 7046766631) (lf 14227767336) (lf 7046766631) (lf 7046766631)) (node (lf 11732412989545260630046) (lf 15704342624) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12986944728738600517664) (lf 765703202024013862) (lf 12986944728738600517664) (lf 12986944728738600517664))))) (node (node (node (node (lf 286739) (lf 107598678076773038304280612) (lf 855775194571587622) (lf 286739)) (node (lf 14295670933) (lf 3375445) (lf 14295670933) (lf 14295670933)) (node (lf 7046832169) (lf 917544) (lf 7046832169) (lf 7046832169)) (node (lf 13624713411) (lf 15704391786) (lf 13624713411) (lf 13624713411))) (node (node (lf 73735) (lf 7584194637) (lf 73735) (lf 73735)) (node (lf 88521223348365) (lf 3457387) (lf 88521223348365) (lf 88521223348365)) (node (lf 96768634470564) (lf 116559775957036) (lf 96768634470564) (lf 96768634470564)) (node (lf 13960249480) (lf 720650713075810312) (lf 13960249480) (lf 13960249480))) (node (node (lf 81605370723245044590002182) (lf 1007675) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 14966841503) (lf 3359103) (lf 14966841503) (lf 14966841503)) (node (lf 11216124826914795094032) (lf 13690830902) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192783) (lf 792710506137124876) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 11879456909) (lf 3162391) (lf 11879456909) (lf 11879456909)) (node (lf 1026915284114751620) (lf 10470015004) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 34638576050203) (lf 12483035194) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321741) (lf 855771896036704288) (lf 6510321741) (lf 6510321741)))) (node (node (node (lf 1597587) (lf 13208364209916567371846) (lf 91266847801382) (lf 1597587)) (node (lf 10805764245) (lf 3490135) (lf 10805764245) (lf 10805764245)) (node (lf 129204361732267) (lf 116555749425192) (lf 129204361732267) (lf 129204361732267)) (node (lf 15369543875) (lf 1053958868554301524) (lf 15369543875) (lf 15369543875))) (node (node (lf 1237127) (lf 69826572574823) (lf 1237127) (lf 1237127)) (node (lf 2214846491) (lf 3457393) (lf 2214846491) (lf 2214846491)) (node (lf 96768634421388) (lf 1026919677798301748) (lf 96768634421388) (lf 96768634421388)) (node (lf 1053955576194228418) (lf 6494001586253917896712) (lf 1053955576194228418) (lf 1053955576194228418))) (node (node (lf 1695889) (lf 14020074998952721350716) (lf 1695889) (lf 1695889)) (node (lf 88521290514576) (lf 3473791) (lf 88521290514576) (lf 88521290514576)) (node (lf 11879678096) (lf 15301640246) (lf 11879678096) (lf 11879678096)) (node (lf 102762974726248130400632900) (lf 747680008495218710) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 1543675923) (lf 3277089) (lf 1543675923) (lf 1543675923)) (node (lf 11208507526) (lf 98963563118632) (lf 11208507526) (lf 11208507526)) (node (lf 12550750362) (lf 14227865684) (lf 12550750362) (lf 12550750362)) (node (lf 69825498701911) (lf 747687705076613156) (lf 69825498701911) (lf 69825498701911)))) (node (node (node (lf 2483101701) (lf 62129454227497) (lf 855780692129726512) (lf 2483101701)) (node (lf 10738647176) (lf 3375461) (lf 10738647176) (lf 10738647176)) (node (lf 837765199746654370) (lf 7516979240) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 15369674949) (lf 7517028448) (lf 15369674949) (lf 15369674949))) (node (node (lf 9740061023700435124228) (lf 13577312605488510992432) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4228112407) (lf 3449251) (lf 4228112407) (lf 4228112407)) (node (lf 11879702699) (lf 102266661453876) (lf 11879702699) (lf 11879702699)) (node (lf 112713499443340) (lf 765686709349597192) (lf 112713499443340) (lf 112713499443340))) (node (node (lf 1695919) (lf 3318163) (lf 1695919) (lf 1695919)) (node (lf 11476983971) (lf 327691) (lf 11476983971) (lf 11476983971)) (node (lf 1482916) (lf 1032246) (lf 1482916) (lf 1482916)) (node (lf 52232775720983) (lf 82470352125974) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 10403111059) (lf 3178809) (lf 10403111059) (lf 10403111059)) (node (lf 22542605918217) (lf 12482723880) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216705591) (lf 14228111444) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018337) (lf 855774095059959844) (lf 53332690018337) (lf 53332690018337)))) (node (node (node (lf 11074117765) (lf 1925290) (lf 108858631192646) (lf 11074117765)) (node (lf 837756402579759250) (lf 3424615) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 24741897609229) (lf 128650377510952) (lf 24741897609229) (lf 24741897609229)) (node (lf 113263053914246) (lf 8456634464) (lf 113263053914246) (lf 113263053914246))) (node (node (lf 80999653353768227677749252) (lf 958549) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10671579287) (lf 3391869) (lf 10671579287) (lf 10671579287)) (node (lf 12819226795) (lf 12080431156) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 855758702970912776) (lf 7449747535) (lf 7449747535))) (node (node (lf 3288473609) (lf 3260681) (lf 3288473609) (lf 3288473609)) (node (lf 125905692565667) (lf 10469425180) (lf 125905692565667) (lf 125905692565667)) (node (lf 3691307031) (lf 125351037239350) (lf 3691307031) (lf 3691307031)) (node (lf 1818826) (lf 6494001599448057430048) (lf 1818826) (lf 1818826))) (node (node (lf 99516339626131) (lf 3244351) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288670245) (lf 704552) (lf 3288670245) (lf 3288670245)) (node (lf 12819316910) (lf 917600) (lf 12819316910) (lf 12819316910)) (node (lf 6913040483) (lf 7010555472807673069606) (lf 6913040483) (lf 6913040483))))) (node (node (node (node (lf 1204357) (lf 107598678076771388835266596) (lf 855775195645329446) (lf 1204357)) (node (lf 10256632915856606773254) (lf 3391829) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7046766601) (lf 1032232) (lf 7046766601) (lf 7046766601)) (node (lf 1613893) (lf 1053958868151615572) (lf 1613893) (lf 1613893))) (node (node (lf 188423) (lf 7584194605) (lf 188423) (lf 188423)) (node (lf 87971467575436) (lf 3285391) (lf 87971467575436) (lf 87971467575436)) (node (lf 792728653582860428) (lf 11543511084) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1663051) (lf 6125057697579801018376) (lf 1663051) (lf 1663051))) (node (node (lf 1187975) (lf 958557) (lf 1187975) (lf 1187975)) (node (lf 1318945) (lf 3383707) (lf 1318945) (lf 1318945)) (node (lf 97318457409680) (lf 14227767350) (lf 97318457409680) (lf 97318457409680)) (node (lf 62128917192781) (lf 855760900920426508) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 11879456905) (lf 3211543) (lf 11879456905) (lf 11879456905)) (node (lf 1026919682161262724) (lf 11543085096) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 94905178124558541550665770) (lf 12483084346) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321693) (lf 87967910264864) (lf 6510321693) (lf 6510321693)))) (node (node (node (lf 1597603) (lf 13208364209916567371814) (lf 999890383721447462) (lf 1597603)) (node (lf 10134659209) (lf 3318163) (lf 10134659209) (lf 10134659209)) (node (lf 129204227498147) (lf 116556688949288) (lf 129204227498147) (lf 129204227498147)) (node (lf 125907840311491) (lf 1053958869493825620) (lf 125907840311491) (lf 125907840311491))) (node (node (lf 1368199) (lf 69826438324327) (lf 1368199) (lf 1368199)) (node (lf 2214846487) (lf 3482023) (lf 2214846487) (lf 2214846487)) (node (lf 3288719399) (lf 98962892046388) (lf 3288719399) (lf 3288719399)) (node (lf 100344827939109294114947140) (lf 7010510420318724866056) (lf 100344827939109294114947140) (lf 100344827939109294114947140))) (node (node (lf 1433735) (lf 1720444884832075870) (lf 1433735) (lf 1433735)) (node (lf 2617548835) (lf 3506559) (lf 2617548835) (lf 2617548835)) (node (lf 3959873587) (lf 835638) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632852) (lf 792716004769005590) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 5570224147) (lf 3309861) (lf 5570224147) (lf 5570224147)) (node (lf 11678310534) (lf 442408) (lf 11678310534) (lf 11678310534)) (node (lf 4094124085) (lf 125358553464916) (lf 4094124085) (lf 4094124085)) (node (lf 69825498701903) (lf 765702102512386084) (lf 69825498701903) (lf 69825498701903)))) (node (node (node (lf 4630683653) (lf 109412288176133265261609034) (lf 96764003287088) (lf 4630683653)) (node (lf 10738630792) (lf 3391845) (lf 10738630792) (lf 10738630792)) (node (lf 1417261) (lf 8456503336) (lf 1417261) (lf 1417261)) (node (lf 15369543813) (lf 8456552544) (lf 15369543813) (lf 15369543813))) (node (node (lf 1188972292932182022) (lf 811091) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 10805829787) (lf 3187075) (lf 10805829787) (lf 10805829787)) (node (lf 11879702695) (lf 116560312827956) (lf 11879702695) (lf 11879702695)) (node (lf 114362968211596) (lf 792708307113869320) (lf 114362968211596) (lf 114362968211596))) (node (node (lf 927837191354318982) (lf 3482023) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1351717) (lf 442375) (lf 1351717) (lf 1351717)) (node (lf 1482900) (lf 1026937269984591926) (lf 1482900) (lf 1482900)) (node (lf 12617996333166656897094) (lf 82470754779158) (lf 12617996333166656897094) (lf 12617996333166656897094))) (node (node (lf 10537312403) (lf 3227961) (lf 10537312403) (lf 10537312403)) (node (lf 3288670247) (lf 102261024309288) (lf 3288670247) (lf 3288670247)) (node (lf 69823216705583) (lf 786518) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332555800657) (lf 855774096133701668) (lf 53332555800657) (lf 53332555800657)))) (node (node (node (lf 11074183301) (lf 7584194667) (lf 114356189331536) (lf 11074183301)) (node (lf 18143888236557) (lf 3457383) (lf 18143888236557) (lf 18143888236557)) (node (lf 26941055082509) (lf 8456634408) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027382921) (lf 96764875882544) (lf 14027382921) (lf 14027382921))) (node (node (lf 112711552966797) (lf 958517) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819095707) (lf 3416479) (lf 12819095707) (lf 12819095707)) (node (lf 12819226791) (lf 12080513076) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 738667310608580620) (lf 7449731143) (lf 7449731143))) (node (node (lf 5436088337) (lf 3293449) (lf 5436088337) (lf 5436088337)) (node (lf 99517413499013) (lf 102265050841116) (lf 99517413499013) (lf 99517413499013)) (node (lf 3691421737) (lf 128649974775862) (lf 3691421737) (lf 3691421737)) (node (lf 1818778) (lf 747685504979615776) (lf 1818778) (lf 1818778))) (node (node (lf 12147990677) (lf 3547567) (lf 12147990677) (lf 12147990677)) (node (lf 2751766537) (lf 786472) (lf 2751766537) (lf 2751766537)) (node (lf 12819316894) (lf 1032288) (lf 12819316894) (lf 12819316894)) (node (lf 7181475939) (lf 792724799788285990) (lf 7181475939) (lf 7181475939))))))
set_option maxRecDepth 524288 in
private def p9371 : Prog := (q (q (ReplayFast.packedGroup 6 0xaa133c31b06f108861af81e306b107861bf81e306e9070616e81eb068d063e0c78208835f0c440f1830883570c540f1830c830b077c0e08083810601cc0f040cd830a0b2203dc1ab0435012e02580cc805700ac03d41138056044a095c02b044103ae01580ea802300ac0084069807e04aa027c1a7035d011e0348135029500be01f812c8057013c023802f00560b4c0a5814c84c3056c0ac83cc840b0814203420383fa084410142398472081a0c4c26704c20622122c2ef05ea05d4183423f81fe0aba11ec10f043908ce1148398840b05741e941e7848605f20eec2df05ca05d416e41a5847a08fc17541a383ce07ac161408383ba078203dc07b010600420b7c211040904fe111831c80c7045c0b7404380c6010a045c13f011500c60d28031034508be0c581d084030804117820e840b07f415c81cf040905fe0bf8232800709140a7800284df107c07d8408831b09bc0c640d9851209b406c426f81f607da0c6c1f701f203cc1d541138226063201ec0d7007909a606281f0828f04d40a3417184d2097a02bc02b00ad05be0b78171066905be0b9816f064507de0fb83ed020e0e9a0fbc0ff02020eca0eec26f03b907ce16081f0822309240f981f7052d03960aa8157003e044408980e481830304171431d84220ac6116829685530e0c1b38175069d0a9e1538105020203ec1f442a7854e03cc07e8402854f0fcc07b83ec801b0034016426f81820272129c15f06750886008807902ad0356051815901a9073e13782cc81ab048c13980d480df0c1c1a0815f06a901b6037806d039d06161438184836b00fc0da42078442081a10bc221042d086611082a6823f07e414c825281bb0374105411d83da086208dc16b0176090a08cc11908220f1408e83f08233046c08c811f0785046e1df811b07dd079619281e3064d02a60f181e480fb01f404cc09901510a3620a83f50232104a0a6c14d020e041407d83ac849f012c0248180840f07fc1034237827206020ecc1d9049d020604081d283b30a340ec417f846e0aa201dc03b02fd08a615882290739085e0ff82168637078c1b74225828608d20d8c1a7030e06c204dc09b044a0b8c121c16d048605aa114c229072d064e0c98208833b0674164824e83cb07941b442e3818a05aa032c01b00ca010215ec05505790b86117824e858f07b412742c383c60b8a0f3c36d03ce0b820c6c18d04110b0602a8180857f0a640fc42bd80a60602004c00901cd0aee079820e857308b412742b5856a0e32035c06b02950ade1c2822d07010ad6116838685670c140af8352856308ac1178394854708ac11783888537016404a413784520e2a091c22d04a1000607c80008147084405140cf802a033a043c0b5010d00f6110803c81ab0844091403583c60a6a013c0270069034609b808a80cf002c00380e680c3034406a405980e2025a012c0670295004e009802480770a8c11a401980c20062012c05900760092157c05b00490a561a4834b03b60d1a106c0c30301028e0fe8123045a0a52021c0a300850816116820c81b3036410641cd83fe088410241a98352086a0c2c1c90399051e09081468043011c0c2802100210a9e0ff8202854b06a40da4197807e04a20c6c18d032e0042151c283055508de078825082ff07fc10240f587b60f9404f83c681db05fc07640d9846e075a067c0f5019e036208ac1350242034c08a414d829a0ee407c8402829b041407b81030765048e111829c807b07fc01e403b824600ea03ac0bd00ea00b20a4c14d00960522055c03f01550a7e0ad83ca853b07f4102429b8392076c0e74295841e09b414a429985020b3a149c07f02ad0a46039809c849b08ac1284243827a060211cc2830545089604d81de832b065410440198032010a0c1c0bd00ea0272043c15b010d02de03980b701420272038c071005900c60c180308433093414081f8815f01a41124035815e08e2012c0250069085e1218218840f090c10b403d8476081a01dc03b007902260138088810f009c04341af838e06ba0e7c23d039d093e120824e82cf09140b341cd847a0732128c24104a1080e11d8202840b08ec102428f856a0a72145c2b505150a0e15a8298833b0afc0ce427f857e0a0a13bc2b304ed00de15b803684f709fc13d428185260a42138c2af054909be157829e84db0b1c14d4269851e09ba131c2a704d9098615c8280849b0b0c126419d857a0932077c2bb049903b6160824c81ab00bc076408b805e03ba016c02d011502ce01780d4806300c40ce40018166057400041f582ba03dc17741d583aa07d41bb423980da021a02bc06700ad03ae09a8056809b0c6c18e822f063d0116026814a806f098c0224005804a00da001c2bf056208e2000c02500020a3c13880eb000a000c2114001804a097c134800084b7034c094412384b6098200ec06502460072146c28d05260b3a143c2bf050d0ab603182ac84b70acc12d427381e20a5200ec01d0081000601a8001010d095612a8272855b02941564265856e0992211c087006a099415b825885430afc15042ad8036010212bc23502ff095c156417d82fe01440be419183220742129c24104a50b16042815685130b1c14442978482093c11982c5058e0aa2112c14b019b0144066413b857e0a5a078c2c70589035606a813b01e106be11281e5035d) (q (ReplayFast.packedGroup 6 0xbbc18382d505b607cc042818305f60f6c0f580ad000a096412e825f006e098c12a80cb028a07bc0e2811e8027007c003800f002602340104013800e003c00d801f048a10140a883e5002a0f1c02481490522045c07a8012802b007403283f5022e033c00a400180ba04bc04680b707a200041ed4023800e003c047802183e60bba00fc00f003e040c010802300fe02ba010c00f000e007c010801b00fe031c08181dd004a0ec407f83eb003a02541e08183013e0f62012c0f302b203e41a183a9022a0ed40b283a30306025200fc007001e007c20280fb0835007e048801f004a0f9a00fc01f00fe01e4003800f011e07cc00d834301f604041f5811507f605941ec804901390096003800f011e07cc03f82dd005a0094064834a804b006c003800f011e07cc1a1835502f205dc042807f05b20b5c0a8803107aa00940df802e806306e4012402d811e003c018805f005a0f52018c031083900b600d8007001e023c0f9834306aa05e40bb8085068e01fc0e082d905ae0544012802d005e08c41544031833e09ba017c007001e07cc0e0835502a2058413a827704ca09ac04480f1019500b60de81bb02c209d4132834f010e022406c806c803f003c00f4025806e09d40b0402387be03e41d24021880a03e41dd401b800e05a40aa801b0242052200dc007001e006c20a83ff02b20bbc003801b082a003c1ff813302b2055c0b18151020602441f180b10041006e01180f702ae001c0b5800f05de006c0f9402382ae001c0b5816302a2003c20281310036001c007840503e60f2c05a802182f609f413b8160803702f40384007801e093c0be800702aa002c00d801f82e2041407d83fe80370c1c00381570036023c061808d00b1006e0be8007003e093c0aa800b043a013400d401f849e05f4003815502ae01e4005801b009a044c072401b801e10341eb81f50831002e0a380be800f001c061817d00ea090a003c00700de003c00d801f0042002a00dc06f001e006c181822d081a0f5c0ae82ee804308b4010815f069d0086037801f045a0cf200fc2b3067d006e15982ec8017002c008c1390049002e20680f70831001e0078011027a04e4081800b045e006c00f80070059007e117800b002204e409e801f024a039c0108077009500860088139003e05f409e8051045e04a40218242803f05f4008813d0272003c081800b049e038c17381190136010200dc01b003e038c0e682e6803f04a4052804a8037007c00d81270041002e0058011045e00b402881e70142012a008c181041a02ec04a400f81160184068800f01660044146812505cd004600780110489008608c82e6802302cc0b4400f81a2003c08080fd082d003e03083f1020a0fe2004c23b044603ba001c1a3013605b415780dd029e068c001800f0136078403980990011003e0d480468013042c125816704f60b44126400383ca003c00181a3008e00fc03b802101ae0024033802f0022008c15281b5034e04dc14b82c10152088410a81b0805f068c02380770042035c00780d3032e08740a0813704920a5c16080a90442085401d400f8006003a010c069005e011409a804900d6015c018400f801e094c086400f83c604340af83368007068c023807704ce03740d18047013601dc123824b00f606ac122800f03c60bdc18b814f00420c4c0ff822b049a02ac16481090276000c03481cb0079003e0d18047013601ec12281ab04920c3c010830b001e08440d7407b855e03740d18047013608540d1824903c202640078073004300fc03e802101be036c03d40dd830a0d1a054c2f103c60bca023c0a9008e0daa04cc17502d901de0c7803f01ba01dc04c40f183da0afc16340e184c20812055c16704f209ec13882d1042e094418c405b845a03c4136812302b2080a02ac24f03bd00d607d8107075d001602d8004804f02ac15c40178392078c0f681db058e03140ec82c905960b3c143828b050200d40eb81fb002e009c0cd818880930144024814a808b015402240bf817e04e40b4404d809a08ac15b40dd81ba0044070820a81b3036414240ed844e084c11680ed0449025e0f681f905320ae2049c223042a08b404982ab046a03f404b410d85f6078c17f40a78476088c05340cd84820472062c0cd058d02e60f6816e814f08b405340ab84e60312053c1ed0339028e0f6813e80e70dc40f1837a808f07a41b64021807e011c034802f0156029c086810f00d601cc0a581b3004206da007c22b049a05fc0d682c88013003c004409781ee028a049c1fd05060a3c15d829c805b025c04980b90059077e09c814a83a301840aa418b8522077a029c1d10316014a03dc07b0021080e0fe820e835b070c0d6416d86ca078c1b140bf82d206040b480bf02d904de09b81e3046608a4101829a826f04dc15182b4826f0e4409b838e833b09040ce4203845a0e4a0b8c40b01ee105a067c171019d040e08180f701f20eda081c3b102060ffa0f9c1f302ba05641e841f3853e10120e6c2ad023106c611c81cc82ff08ac0bf41ad82760a8410c81b1040d06160f1834a808f00bc0238068818b088c1014015802a08fa041c0c503e5014e04181ad00a60a440c242c186c2078c1ad42af86fa078c1b9429b8736078c1c7429786ae078c1ae417385d205cc173428984560b1a117c29b01860252015c1d3045e) (ReplayFast.packedGroup 4 0x57407b80fb001a00740ab814d011e0f3a006c0170016056407d80e10046004a005c00b006605340248237001600cc00b810701c205340228049029207dc002800d067207c419d834103da103a005c017000a002c1d9801f06820ce419d81ed081e020c070808f0816074c0ed8336803f002c1d98017004203841e682bd02ae024400083e104d2007a010c07500160ecc0108023811e055a010c00b002e03841e6817d02ae046c121800107c2030400fc1d5081d002e00f800500420554082803902ae0a4c04780910002008c0248045001607c40c54023802e0f241ee815b07fa020c0ea8400803f005c0fb814d003e004c0ad83a1000a0524024800d00430cfc109833c801b036c06f800d0255007e02a814c803b05f4127800a802f005c1628157052a000200bc005065e0ccc1988093045a0cb40ca800306520cac19d81db012e071c00b400582be0d5400e834f06920d4c0f68093000a0ae41a683510592064c104821b04fe0d140c3804e803b05440034005842608ac10f81ed0512001416680f704ad006e12d812c802b0904076400981aa054c120805b0011004e01a83bd01f2101a003c2ff04a60d2a002c2e1039e0802000c07f000e006c00f82450002008c1dd4001800e003c00d801f048a10140148013082a04bc02e800107ca))) (q (ReplayFast.packedGroup 3 0x82200ec0050605006e000800d032a002c0ed800680130ba400282ef00120c0a00cc0050601005e0f682fe802b00540028001060601bc182822d0841005600a8001032a00340028303060201bc18280a3000d00460158191003200e400d823d008a012411b80eb02d20042000c15700020b1400ac005001600340ed82fe80270014183401180a6074a007c18703b6078c062400d800a0bf2005c2fb000b00140e8800a800b00141a0800b001e0cfc19d80b301a2022c030833d024a084c116832102d204440a18063073e0052005c0170016056407980fb001a0a9c0c6801107ed003600b800b01d2001419e80170016) (q (ReplayFast.packedGroup 2 0xc0d280cc80170054004801300020014006801d000e05cc18281c7001606440c98003014e0062005c00505f10026000801d001a00140098305045a002c00c82230422003c0cc80170562009c0e181870342002400180810021002600e8211000a0022007c0b9000d002e000800d002606540058007001e) (ReplayFast.packedGroup 1 0xb038600240098001000a0034173801d000e05cc182822703da04fc00c81950036))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9371 : (runProg 5 (evenMask 217) (s9371,get4 s9371 0) p9371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h84 h96 h100 h109 h116 h119 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u108 := (R u124 (R u100 (R u76 Z2288 76) 100) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u123 := (R u124 (R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122) 124)
  have u128 := (R u124 (R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122) 124)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u124 Z3291 124) 126) 128)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u115 := (R u124 (R u123 (R u121 Z3046 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3047 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3048 121) 123) 124)
  have good : Claims4 f s9371 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2518 57),Z7585,(R u1 Z5 1)⟩,⟨(R u76 Z479 76),Z3633,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z985 28),(R (R (R Z5121 u32 32) u84 84) u96 96),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z5643 u32 32) u96 96) u115 115),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩⟩,⟨⟨(R u65 Z70 65),(R u62 Z2777 62),(R (R Z7845 u108 108) u119 119),(R u65 Z70 65)⟩,⟨Z679,Z3803,Z679,Z679⟩,⟨Z1103,(R (R Z5195 u32 32) u96 96),Z1103,Z1103⟩,⟨(R (R u100 Z1866 100) u108 108),Z6751,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩⟩,⟨⟨(R Z294 u69 69),(R u62 (R u57 Z3125 57) 62),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z746 71),Z3877,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1182,(R (R (R Z5351 u32 32) u96 96) u127 127),Z1182,Z1182⟩,⟨(R u71 Z2018 71),(R Z6967 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩⟩,⟨⟨(R u71 Z361 71),Z3375,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z909,(R (R Z4981 u32 32) u96 96),Z909,Z909⟩,⟨(R (R (R u28 (R Z1417 u12 12) 28) u32 32) u60 60),(R (R (R Z5491 u91 91) u112 112) u120 120),(R (R (R u28 (R Z1417 u12 12) 28) u32 32) u60 60),(R (R (R u28 (R Z1417 u12 12) 28) u32 32) u60 60)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z7421 u116 116),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),(R Z7623 u108 108),(R u65 Z23 65)⟩,⟨(R Z518 u12 12),Z3716,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1023,(R (R Z5152 u84 84) u115 115),Z1023,Z1023⟩,⟨(R Z1735 u36 36),(R (R Z5780 u115 115) u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z2826,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z703 u94 94) u110 110),Z3826,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5317 u91 91),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u109 Z1905 109),(R Z6802 u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩⟩,⟨⟨(R u71 Z320 71),(R u62 Z3191 62),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z773,Z3882,Z773,Z773⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R (R Z5434 u32 32) u91 91) u96 96) u107 107),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u57 Z2086 57),Z7216,(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩,⟨⟨(R u71 Z368 71),Z3428,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z926,(R (R (R Z5075 u32 32) u84 84) u96 96),Z926,Z926⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z5598 u32 32) u96 96),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R u62 Z2365 62),Z7490,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2667,(R Z7639 u108 108),(R (R u65 Z34 65) u69 69)⟩,⟨(R u76 Z583 76),Z3762,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1058,(R (R (R Z5173 u84 84) u112 112) u115 115),Z1058,Z1058⟩,⟨(R u100 Z1749 100),(R (R Z5787 u120 120) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z2842,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z713 7),Z3835,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1137 7),(R (R Z5324 u91 91) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6814 u108 108),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z3233 u59 59) u64 64),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u65 Z840 65),Z3886,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1288,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1288,Z1288⟩,⟨(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),(R Z7261 u108 108),(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122)⟩⟩,⟨⟨(R u65 Z415 65),Z3505,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z969 u91 91) u115 115),(R (R Z5092 u84 84) u91 91),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨(R u62 Z1509 62),(R (R Z5613 u32 32) u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7518 u108 108),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2741,(R (R Z7729 u108 108) u119 119),(R u65 Z62 65)⟩,⟨(R u109 Z632 109),Z3778,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1077,(R (R Z5182 u84 84) u127 127),Z1077,Z1077⟩,⟨Z1765,(R (R Z5847 u112 112) u120 120),Z1765,Z1765⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R (R u57 Z2948 57) u59 59),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u71 Z736 71),Z3868,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5343 u32 32) u96 96) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1984 7),(R Z6837 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩⟩,⟨⟨(R u7 Z335 7),Z3351,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z885,(R (R (R Z4319 u32 32) u91 91) u96 96),Z885,Z885⟩,⟨(R u28 Z1346 28),(R Z5469 u91 91),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2212 u59 59),(R Z7328 u108 108),(R Z2212 u59 59),(R Z2212 u59 59)⟩⟩,⟨⟨(R u76 Z469 76),Z3594,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 Z978 28),(R (R (R Z5116 u32 32) u84 84) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1569,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1569,Z1569⟩,⟨(R Z2475 u64 64),(R (R Z7562 u108 108) u116 116),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z2581,(R Z7586 u116 116),(R u1 Z6 1)⟩,⟨(R u76 Z481 76),Z3672,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z987 28),(R (R (R (R Z5122 u32 32) u84 84) u96 96) u115 115),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u65 Z1689 65),(R (R (R (R Z5646 u32 32) u96 96) u115 115) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩⟩,⟨⟨(R u65 Z71 65),(R u62 Z2783 62),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z680,Z3805,Z680,Z680⟩,⟨Z1114,(R (R Z5222 u32 32) u96 96),Z1114,Z1114⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z6775 u108 108),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩⟩,⟨⟨(R Z295 u69 69),(R u62 (R u57 Z3129 57) 62),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z748 71),Z3878,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1195,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1195,Z1195⟩,⟨Z2030,(R Z6978 u108 108),Z2030,Z2030⟩⟩,⟨⟨(R u71 Z362 71),Z3382,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z911 u84 84),(R (R (R Z4984 u32 32) u96 96) u112 112),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1447,(R (R Z5511 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u62 Z2360 62),(R Z7440 u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),(R (R Z7628 u108 108) u116 116),(R u65 Z31 65)⟩,⟨(R (R Z545 u91 91) u107 107),Z3719,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1032,(R Z5153 u84 84),Z1032,Z1032⟩,⟨(R u100 Z1740 100),(R (R Z5782 u115 115) u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z2827,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z704 u94 94) u110 110),Z3828,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5318 u91 91) u107 107),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u109 Z1914 109),(R Z6804 u116 116),(R u109 Z1914 109),(R u109 Z1914 109)⟩⟩,⟨⟨(R u71 Z321 71),(R u62 Z3193 62),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z783 u12 12) u32 32),Z3883,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2141,(R Z7223 u108 108),Z2141,Z2141⟩⟩,⟨⟨(R u71 Z370 71),Z3471,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z938,(R Z5078 u84 84),Z938,Z938⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z5601 u32 32) u96 96) u112 112),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R u62 Z2367 62),(R Z7497 u108 108),(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2673,(R Z7656 u108 108),(R u1 Z36 1)⟩,⟨(R (R (R u76 Z596 76) u92 92) u108 108),Z3763,(R (R (R u76 Z596 76) u92 92) u108 108),(R (R (R u76 Z596 76) u92 92) u108 108)⟩,⟨Z1067,(R (R Z5174 u84 84) u112 112),Z1067,Z1067⟩,⟨(R u100 Z1750 100),(R (R Z5843 u112 112) u115 115),(R u100 Z1750 100),(R u100 Z1750 100)⟩⟩,⟨⟨Z141,(R Z2899 u64 64),Z141,Z141⟩,⟨(R u7 Z716 7),Z3854,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1146 7),(R (R Z5326 u91 91) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6816 u116 116),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z3234 u59 59) u64 64),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z843 65),(R (R (R Z4138 u32 32) u84 84) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u28 Z1299 28),(R (R (R (R Z5440 u32 32) u91 91) u96 96) u120 120),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),(R Z7263 u116 116),(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z3550,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z972 28),(R (R (R Z5095 u84 84) u91 91) u112 112),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u62 Z1518 62),(R (R (R Z5614 u32 32) u96 96) u120 120),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2455,(R Z7520 u116 116),Z2455,Z2455⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z2766 u113 113) u118 118) u119 119) u125 125),(R (R Z7792 u108 108) u116 116),(R u65 Z66 65)⟩,⟨(R u109 Z635 109),Z3784,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1079,(R (R (R Z5184 u84 84) u115 115) u120 120),Z1079,Z1079⟩,⟨Z1779,(R (R Z5849 u112 112) u127 127),Z1779,Z1779⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u62 (R u57 Z2970 57) 62),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z739 71),Z3873,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),(R Z6852 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩⟩,⟨⟨(R u7 Z339 7),Z3353,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z895,(R (R (R Z4908 u32 32) u84 84) u96 96),Z895,Z895⟩,⟨(R u28 Z1347 28),(R (R Z5470 u91 91) u120 120),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2243,(R Z7366 u108 108),Z2243,Z2243⟩⟩,⟨⟨(R u76 Z470 76),Z3596,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z979 28),(R (R (R Z5117 u32 32) u84 84) u96 96),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1574 u32 32),(R (R (R Z5634 u32 32) u96 96) u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2477 u64 64),(R Z7574 u108 108),(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2582,(R Z7601 u108 108),(R u1 Z15 1)⟩,⟨(R u76 Z482 76),Z3707,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z988 28),(R (R (R (R Z5124 u32 32) u84 84) u96 96) u120 120),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u65 Z1692 65),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u62 Z2786 62),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z689,Z3806,Z689,Z689⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5237 u32 32) u96 96),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z6789 u108 108),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R u62 (R u57 Z3131 57) 62),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z751 71),Z3880,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1207 u32 32),(R (R (R Z5432 u32 32) u91 91) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2038,(R Z6988 u108 108),Z2038,Z2038⟩⟩,⟨⟨(R u71 Z363 71),Z3422,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z913 u84 84),(R (R (R Z4990 u32 32) u96 96) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1461,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1461,Z1461⟩,⟨(R u62 Z2362 62),(R Z7457 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2634 u59 59),(R (R Z7629 u108 108) u119 119),(R u65 Z32 65)⟩,⟨(R u76 Z573 76),Z3722,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1053,(R (R Z5154 u84 84) u120 120),Z1053,Z1053⟩,⟨(R u100 Z1741 100),(R Z5783 u120 120),(R u100 Z1741 100),(R u100 Z1741 100)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z2830,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z707 7),Z3829,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5321 u91 91),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z1920 u69 69),Z6807,(R Z1920 u69 69),(R Z1920 u69 69)⟩⟩,⟨⟨(R u71 Z322 71),(R (R u62 Z3194 62) u64 64),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z808 u96 96) u112 112),Z3884,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z5437 u32 32) u91 91) u96 96),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2157,(R Z7225 u116 116),Z2157,Z2157⟩⟩,⟨⟨(R u1 Z389 1),Z3472,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R (R Z5085 u84 84) u120 120),(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z5610 u32 32) u96 96) u112 112),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2407,(R Z7499 u116 116),Z2407,Z2407⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2679,(R Z7701 u108 108),(R u1 Z38 1)⟩,⟨(R (R (R u76 Z597 76) u92 92) u108 108),Z3775,(R (R (R u76 Z597 76) u92 92) u108 108),(R (R (R u76 Z597 76) u92 92) u108 108)⟩,⟨(R Z1070 u69 69),(R (R (R Z5175 u84 84) u112 112) u120 120),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u100 Z1752 100),(R (R (R Z5844 u112 112) u115 115) u120 120),(R u100 Z1752 100),(R u100 Z1752 100)⟩⟩,⟨⟨(R Z162 u12 12),(R Z2900 u64 64),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z722 7),Z3861,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u71 Z1158 71),(R (R Z5327 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6825 u108 108),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩⟩,⟨⟨(R u71 Z332 71),Z3326,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z849 65),(R (R (R Z4139 u32 32) u84 84) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z5442 u32 32) u91 91) u96 96) u127 127),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,⟨Z2196,(R (R Z7288 u108 108) u116 116),Z2196,Z2196⟩⟩,⟨⟨(R u65 Z424 65),Z3581,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z973,(R (R (R Z5102 u32 32) u84 84) u96 96),Z973,Z973⟩,⟨Z1566,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1566,Z1566⟩,⟨Z2461,(R Z7535 u108 108),Z2461,Z2461⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z2767 u113 113) u118 118) u119 119) u125 125),(R (R Z7828 u108 108) u116 116),(R u65 Z67 65)⟩,⟨(R Z646 u69 69),Z3787,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1082,(R (R Z5187 u84 84) u120 120),Z1082,Z1082⟩,⟨(R (R Z1817 u107 107) u115 115),(R (R (R Z5851 u112 112) u120 120) u127 127),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩⟩,⟨⟨Z268,(R u62 (R u57 Z2971 57) 62),Z268,Z268⟩,⟨(R u71 Z742 71),Z3874,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5347 u32 32) u96 96) u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),(R Z6854 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩⟩,⟨⟨(R u7 Z340 7),Z3355,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z897,(R (R (R Z4953 u32 32) u91 91) u96 96),Z897,Z897⟩,⟨(R u28 Z1349 28),(R (R Z5488 u91 91) u112 112),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z7412,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩⟩,⟨⟨Z472,Z3609,Z472,Z472⟩,⟨(R u28 Z981 28),(R (R (R (R Z5118 u32 32) u84 84) u96 96) u107 107),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R (R Z5635 u32 32) u96 96) u112 112) u120 120),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R u57 Z2509 57),Z7579,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2585,(R Z7603 u116 116),(R u65 Z21 65)⟩,⟨(R Z514 u12 12),Z3708,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z990 28),(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1712,(R Z5779 u115 115),Z1712,Z1712⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u62 Z2787 62),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z702 u94 94) u110 110),Z3823,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1125 u118 118),(R (R (R Z5240 u32 32) u96 96) u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1871,Z6793,Z1871,Z1871⟩⟩,⟨⟨(R u71 Z319 71),(R u62 Z3189 62),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z758,Z3881,Z758,Z758⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5433 u32 32) u91 91) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2044,(R Z7005 u108 108),Z2044,Z2044⟩⟩,⟨⟨(R u71 Z366 71),Z3424,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z914 u84 84),(R (R (R Z5060 u32 32) u84 84) u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1469,(R (R (R Z5516 u32 32) u96 96) u115 115),Z1469,Z1469⟩,⟨(R u62 Z2364 62),(R (R Z7484 u108 108) u116 116),(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z2635 u59 59),(R Z7630 u116 116),(R u65 Z33 65)⟩,⟨(R u76 Z574 76),Z3756,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1056,(R (R Z5156 u84 84) u127 127),Z1056,Z1056⟩,⟨Z1744,(R Z5785 u127 127),Z1744,Z1744⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z2836,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z710 7),Z3830,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1135 7),(R (R Z5322 u91 91) u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1945,Z6809,Z1945,Z1945⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z3232 u59 59) u64 64),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u1 Z814 1),Z3885,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5438 u32 32) u91 91) u96 96) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2159,(R Z7246 u116 116),Z2159,Z2159⟩⟩,⟨⟨(R u1 Z402 1),Z3495,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R (R Z5089 u32 32) u84 84) u91 91) u96 96),(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,⟨(R u62 Z1507 62),(R (R Z5611 u32 32) u96 96),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2409,(R Z7508 u108 108),Z2409,Z2409⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2740,(R (R Z7728 u108 108) u116 116),(R u1 Z44 1)⟩,⟨(R (R (R u76 Z598 76) u92 92) u108 108),Z3776,(R (R (R u76 Z598 76) u92 92) u108 108),(R (R (R u76 Z598 76) u92 92) u108 108)⟩,⟨Z1076,(R (R (R Z5177 u84 84) u112 112) u127 127),Z1076,Z1076⟩,⟨(R u100 Z1754 100),(R (R (R Z5846 u112 112) u115 115) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),(R u57 Z2945 57),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u71 Z733 71),Z3866,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u71 Z1161 71),(R (R Z5342 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6835 u108 108),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3335,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z864,(R (R (R Z4317 u32 32) u91 91) u96 96),Z864,Z864⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R Z5467 u91 91),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,⟨(R Z2210 u59 59),(R (R Z7289 u108 108) u119 119),(R Z2210 u59 59),(R Z2210 u59 59)⟩⟩,⟨⟨(R u76 Z467 76),Z3583,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 Z975 28),(R (R Z5108 u84 84) u112 112),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1568,(R (R (R (R Z5618 u32 32) u96 96) u107 107) u112 112),Z1568,Z1568⟩,⟨Z2465,(R Z7537 u116 116),Z2465,Z2465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u62 Z2774 62),(R (R Z7844 u108 108) u116 116),(R u65 Z69 65)⟩,⟨Z654,Z3789,Z654,Z654⟩,⟨Z1088,(R (R (R Z5191 u84 84) u120 120) u127 127),Z1088,Z1088⟩,⟨(R u100 Z1851 100),(R Z6529 u119 119),(R u100 Z1851 100),(R u100 Z1851 100)⟩⟩,⟨⟨Z293,(R u62 (R u57 Z2972 57) 62),Z293,Z293⟩,⟨(R u71 Z745 71),Z3875,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5349 u32 32) u96 96) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),(R Z6955 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩⟩,⟨⟨(R u7 Z343 7),Z3357,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z907,(R (R Z4966 u32 32) u96 96),Z907,Z907⟩,⟨(R u28 Z1396 28),(R (R Z5490 u91 91) u112 112),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z7419 u108 108),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩⟩,⟨⟨(R u76 Z478 76),Z3620,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z984 28),(R (R (R (R Z5120 u32 32) u84 84) u96 96) u112 112),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R (R Z5637 u32 32) u96 96) u112 112) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R u57 Z2512 57),(R Z7584 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9371 ok9371)
