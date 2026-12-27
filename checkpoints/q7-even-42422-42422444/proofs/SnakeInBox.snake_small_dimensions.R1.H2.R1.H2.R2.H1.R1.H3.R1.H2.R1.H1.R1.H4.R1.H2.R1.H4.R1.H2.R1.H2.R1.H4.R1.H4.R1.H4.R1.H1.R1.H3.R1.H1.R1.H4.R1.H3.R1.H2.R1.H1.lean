import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s27271 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 88859811120685952419553286) (lf 1117018059967332392) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 117111747322053) (lf 1103512765085892696) (lf 117111747322053) (lf 117111747322053)) (node (lf 1630363545428901930) (lf 6789122479731647971354) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 106507) (lf 9060220980) (lf 106507) (lf 106507)) (node (lf 1351106279510409228) (lf 1035944469373550644) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 936859236700815496) (lf 7674593206973476683784) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8121147447) (lf 7305676356389798494246) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 7516930059) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 109957203165248) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522515988) (lf 7305604284502109274124) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3440925) (lf 7674728344649111994430) (lf 3440925) (lf 3440925))) (node (node (lf 18143888187405) (lf 9150638988642703196188) (lf 18143888187405) (lf 18143888187405)) (node (lf 32439015923739) (lf 9150639012831959007304) (lf 32439015923739) (lf 32439015923739)) (node (lf 15772442787) (lf 792714905257377812) (lf 15772442787) (lf 15772442787)) (lf 3244363))) (node (node (node (lf 1138823) (lf 85767946993675) (lf 1138823) (lf 1138823)) (node (lf 57727649128487) (lf 1026915279751872556) (lf 57727649128487) (lf 57727649128487)) (node (lf 56630151028807) (lf 5903624711100845686792) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906676909) (lf 6789149504627947126816) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479126669) (lf 100063074762763) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488437388) (lf 918834384642506806) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 7231952413996934955016) (lf 1679437) (lf 1679437)) (node (lf 1121531563521802424) (lf 891803992664358950) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 116558702747794) (lf 136347495825419) (lf 116558702747794) (lf 116558702747794)) (node (lf 93696104703966975552176150) (lf 1053958868151468096) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511405016791359471638) (lf 6789194529629104635916) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195179) (lf 936857581124190278) (lf 3195179) (lf 3195179))) (node (node (lf 8117414157133615939732) (lf 5771788328) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685107357) (lf 136347495645270) (lf 12685107357) (lf 12685107357)) (node (lf 61029942616135) (lf 936830093333495828) (lf 61029942616135) (lf 61029942616135)) (lf 3359063))) (node (node (node (lf 2483134469) (lf 125351036780555) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 1116987273641639980) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 7010438362724686807048) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856913489) (lf 7674755349754201849888) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1433735) (lf 112155286831115) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 8486529194683838267446) (lf 11745452199) (lf 11745452199)) (node (lf 8707800064226900869260) (lf 7969885227341442498568) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3195139) (lf 7305739412282139934768) (lf 3195139) (lf 3195139))) (node (node (lf 3825475607) (lf 85767947190300) (lf 3825475607) (lf 3825475607)) (node (lf 9076626847213796245654) (lf 1117018059967332416) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 50033349713947) (lf 6493929535256949604372) (lf 50033349713947) (lf 50033349713947)) (lf 3391797)) (node (node (lf 2617548835) (lf 112155286831144) (lf 2617548835) (lf 2617548835)) (node (lf 35738356228145) (lf 1117018059967430756) (lf 35738356228145) (lf 35738356228145)) (node (lf 1071983720075411622) (lf 738672809240461334) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539301))) (node (node (node (lf 319495) (lf 900814492534374444) (lf 319495) (lf 319495)) (node (lf 102816082649251) (lf 5771886644) (lf 102816082649251) (lf 102816082649251)) (node (lf 57729796874249) (lf 7305631303900850290696) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023669) (lf 7453277329477995986980) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 109960491614280) (lf 14026940557) (lf 14026940557)) (node (lf 91882494582086001678942224) (lf 8412616119798322495546) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12396716465226405969936) (lf 7010429357724455305228) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3162383) (lf 7305766438277950718008) (lf 3162383) (lf 3162383))) (node (node (lf 10330573028833030733832) (lf 900805693153017884) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 3825639465) (lf 954873079682203720) (lf 3825639465) (lf 3825639465)) (node (lf 1712289) (lf 6493974571253223391252) (lf 1712289) (lf 1712289)) (lf 3309887)) (node (node (lf 55528894308389) (lf 954875276826345512) (lf 55528894308389) (lf 55528894308389)) (node (lf 15235342531) (lf 1103483074781839396) (lf 15235342531) (lf 15235342531)) (node (lf 62129454227497) (lf 855766399552307222) (lf 62129454227497) (lf 62129454227497)) (lf 3342703)))) (node (node (node (node (lf 548871) (lf 85771235426332) (lf 548871) (lf 548871)) (node (lf 127005875364007) (lf 136347495825448) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907571875973) (lf 5903588682303826657288) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407411962027) (lf 6493992588950267789338) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1155211) (lf 116553870114827) (lf 1155211) (lf 1155211)) (node (lf 103915460059301) (lf 136347495612468) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 6494019600652427411464) (lf 1663051) (lf 1663051)) (node (lf 2040055) (lf 792724800862027814) (lf 2040055) (lf 2040055))) (node (node (lf 7748434236364146507923) (lf 1053967666459263076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387139475112869924) (lf 109958679560256) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311307530389) (lf 6789122472035066576908) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178789) (lf 7674737355146901635140) (lf 3178789) (lf 3178789))) (node (node (lf 1279038238836817932) (lf 918828887084204072) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105016045559979) (lf 1117004865827717196) (lf 105016045559979) (lf 105016045559979)) (node (lf 1603338648727339076) (lf 828743702276407316) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3490125))) (node (node (node (lf 1204363) (lf 94560953106443) (lf 1204363) (lf 1204363)) (node (lf 31339370061861) (lf 7527172396562072010796) (lf 31339370061861) (lf 31339370061861)) (node (lf 98531217821732469624815622) (lf 6789068426640514777096) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856929895) (lf 792721502327144480) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 6346382602072256233604) (lf 102263910039610) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 1026920777310011446) (lf 4228259887) (lf 4228259887)) (node (lf 44535388872717) (lf 828737105206640648) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941725) (lf 6789194546121779052586) (lf 1941725) (lf 1941725))) (node (node (lf 1237015) (lf 954848888546983964) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 125351037157440) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973401685) (lf 7674674273965792755724) (lf 5973401685) (lf 5973401685)) (node (lf 3375405) (lf 1071975465952804952) (lf 3375405) (lf 3375405))) (node (node (lf 2214846491) (lf 100059853537320) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244535) (lf 126451354222678) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029808136231) (lf 6493947550754970746902) (lf 61029808136231) (lf 61029808136231)) (lf 3391835))) (node (node (node (lf 9463472261) (lf 128652189450280) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 9150611975841031946284) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120453641) (lf 7674521149379438624776) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856716849) (lf 972865487422292000) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731789) (lf 9328836672) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 1053942375879884854) (lf 16040452263) (lf 16040452263)) (node (lf 5436465227) (lf 7969930263337716285448) (lf 5436465227) (lf 5436465227)) (node (lf 3547567) (lf 828759095439196208) (lf 3547567) (lf 3547567))) (node (node (lf 5973155863) (lf 85769423585308) (lf 5973155863) (lf 5973155863)) (node (lf 35737953558581) (lf 1117021358502264896) (lf 35737953558581) (lf 35737953558581)) (node (lf 1558295504352788506) (lf 7305586274501646270484) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3522869)) (node (node (lf 11476967587) (lf 125351036977192) (lf 11476967587) (lf 11476967587)) (node (lf 4362592289) (lf 1103483072902791176) (lf 4362592289) (lf 4362592289)) (node (lf 62129454243941) (lf 765694407004733462) (lf 62129454243941) (lf 62129454243941)) (lf 3309929))) (node (node (node (lf 1368199) (lf 94564040146955) (lf 1368199) (lf 1368199)) (node (lf 8633859947400709554314) (lf 128649974513716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614661) (lf 6125057697579801018376) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023635) (lf 7969822192339821985828) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 1026932871938015243) (lf 11879587985) (lf 11879587985)) (node (lf 11879694508) (lf 918836586081779770) (lf 11879694508) (lf 11879694508)) (node (lf 14027399313) (lf 7674512144379207122956) (lf 14027399313) (lf 14027399313)) (node (lf 3293455) (lf 882806689014251576) (lf 3293455) (lf 3293455))) (node (node (lf 85231410240267290920763402) (lf 7822338307344378200092) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 66524816023593) (lf 1117002666804428872) (lf 66524816023593) (lf 66524816023593)) (node (lf 1859683) (lf 7674566191972782178324) (lf 1859683) (lf 1859683)) (lf 3195205)) (node (node (lf 125905692565637) (lf 1026937269984591912) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412161093) (lf 1103483075587145776) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642313) (lf 882787997316579350) (lf 66528037642313) (lf 66528037642313)) (lf 3424627)))) (node (node (node (node (lf 286739) (lf 837755301926486044) (lf 286739) (lf 286739)) (node (lf 1035927981531652230) (lf 1116987273641361452) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125908377182341) (lf 6493884492663606050824) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071986469458690218) (lf 7010591495007622332442) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1155085) (lf 9060614196) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 125351842578484) (lf 130304007577765) (lf 130304007577765)) (node (lf 99739700883462732043010058) (lf 6789194527430081380360) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023607) (lf 7453313359374526644262) (lf 2023607) (lf 2023607))) (node (node (lf 5704491029) (lf 126453166243942) (lf 5704491029) (lf 5704491029)) (node (lf 1387139475112755220) (lf 1035940071326974016) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9003002018649834406084) (lf 6493992581253686394892) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211559) (lf 909834883848290372) (lf 3211559) (lf 3211559))) (node (node (lf 103914386186381) (lf 1026915279751708712) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015911211163) (lf 116555749441620) (lf 105015911211163) (lf 105015911211163)) (node (lf 125909316706469) (lf 882786897804951572) (lf 125909316706469) (lf 125909316706469)) (lf 3293521))) (node (node (node (lf 1597587) (lf 100059182333963) (lf 1597587) (lf 1597587)) (node (lf 57728185999397) (lf 8486421102795223040044) (lf 57728185999397) (lf 57728185999397)) (node (lf 109964519030918) (lf 7674512142180183867400) (lf 109964519030918) (lf 109964519030918)) (node (lf 13503521126143398363182) (lf 7674674284960909033504) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 253969) (lf 102260621656075) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 1116992771199598646) (lf 7449468971) (lf 7449468971)) (node (lf 114912724082885) (lf 7674701293364533772296) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023663) (lf 792726999885283370) (lf 2023663) (lf 2023663))) (node (node (lf 100065692762246) (lf 1116978477548240924) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015642841255) (lf 136347495612480) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865737) (lf 7674728317161321299980) (lf 66526426865737) (lf 66526426865737)) (lf 3506477)) (node (node (lf 4228112411) (lf 102258876825640) (lf 4228112411) (lf 4228112411)) (node (lf 11732417495893935505438) (lf 1117018059967332442) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 131407143526567) (lf 6789122477532624715798) (lf 131407143526567) (lf 131407143526567)) (lf 3539291))) (node (node (node (lf 10000375941) (lf 136348502523944) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 900819985864507444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852101) (lf 5903651732698609958920) (lf 48933703852101) (lf 48933703852101)) (node (lf 7583965233) (lf 8781397866791225835556) (lf 7583965233) (lf 7583965233))) (node (node (lf 3288473609) (lf 128651921014848) (lf 3288473609) (lf 3288473609)) (node (lf 35737416605737) (lf 954865381221597242) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449731147) (lf 5534689831825006821388) (lf 7449731147) (lf 7449731147)) (node (lf 3227913) (lf 7674728336952530599984) (lf 3227913) (lf 3227913))) (node (node (lf 3825377289) (lf 837755300114546716) (lf 3825377289) (lf 3825377289)) (node (lf 4362543159) (lf 8412634141893413404744) (lf 4362543159) (lf 4362543159)) (node (lf 1810589) (lf 6051225691885624573972) (lf 1810589) (lf 1810589)) (lf 3359035)) (node (node (lf 12013854883) (lf 136347495432232) (lf 12013854883) (lf 12013854883)) (node (lf 5033730115) (lf 1103483073708097556) (lf 5033730115) (lf 5033730115)) (node (lf 66528037642343) (lf 792716004769005590) (lf 66528037642343) (lf 66528037642343)) (lf 3441003))) (node (node (node (lf 4899282953) (lf 94567060602924) (lf 4899282953) (lf 4899282953)) (node (lf 1417261) (lf 954873077803057204) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 7305649318299359805448) (lf 114912455614601) (lf 114912455614601)) (node (lf 1728691) (lf 882795693897973796) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 116554273030155) (lf 1204243) (lf 1204243)) (node (lf 11879678096) (lf 102262098280506) (lf 11879678096) (lf 11879678096)) (node (lf 6107603027) (lf 5903633720499123699724) (lf 6107603027) (lf 6107603027)) (node (lf 3293463) (lf 8781541992974418231352) (lf 3293463) (lf 3293463))) (node (node (lf 85772310036618) (lf 954848890426392604) (lf 85772310036618) (lf 85772310036618)) (node (lf 16644513974) (lf 1117002666804461640) (lf 16644513974) (lf 16644513974)) (node (lf 15504023779) (lf 738671709728833556) (lf 15504023779) (lf 15504023779)) (lf 3227975)) (node (node (lf 125355399856260) (lf 1117009263874179112) (lf 125355399856260) (lf 125355399856260)) (node (lf 97926090784102505085681668) (lf 1103490772705525816) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108807751488355205487820872) (lf 7674755344256643710998) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 954848888546885643) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 900814488306450476) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 7453115184498247565320) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726117) (lf 891797395594592282) (lf 15906726117) (lf 15906726117))) (node (node (lf 81000833945388945089052676) (lf 100064618348598) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486564) (lf 1117021358502264884) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112163810721930) (lf 7674638242969750470664) (lf 112163810721930) (lf 112163810721930)) (node (lf 13872496543862660726840) (lf 8781478932684030279718) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 117108525670547) (lf 128652189499498) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307581975) (lf 116554004594752) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 6494019602851450667020) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326247) (lf 972885278631592004) (lf 3326247) (lf 3326247))) (node (node (lf 121506840682637) (lf 100059182432296) (lf 121506840682637) (lf 121506840682637)) (node (lf 855787295844155546) (lf 1035944470044786772) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1099004218327990436) (lf 891794097059708948) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424597))) (node (node (node (lf 872488965) (lf 9328656424) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 8412670155297269645356) (lf 57727649128457) (lf 57727649128457)) (node (lf 126457193447558) (lf 6124994647185017716744) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040943791) (lf 882793494874718240) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187979) (lf 1116994971498381370) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 9150539923744552026166) (lf 11879702699) (lf 11879702699)) (node (lf 130306155323589) (lf 7674728314962298044424) (lf 130306155323589) (lf 130306155323589)) (node (lf 991345) (lf 882798992432857130) (lf 991345) (lf 991345))) (node (node (lf 1543675913) (lf 774704903854850076) (lf 1543675913) (lf 1543675913)) (node (lf 135801968320663) (lf 7516930112) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368585) (lf 891789699013197836) (lf 14564368585) (lf 14564368585)) (lf 3244337)) (node (node (lf 10625612834976808796176) (lf 1035930175722176552) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12819325111) (lf 1035953266137808996) (lf 12819325111) (lf 12819325111)) (node (lf 131407143297191) (lf 7674566193072293806102) (lf 131407143297191) (lf 131407143297191)) (lf 3391845))) (node (node (node (lf 13221666949) (lf 837764098019508268) (lf 13221666949) (lf 13221666949)) (node (lf 129204361732267) (lf 1116994970222805044) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933166948361) (lf 6125039683181291503624) (lf 48933166948361) (lf 48933166948361)) (node (lf 811091) (lf 765702103586127908) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 9329049664) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672337) (lf 7527172404258653405242) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396576851988690042896) (lf 6124985642184786214924) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3244301) (lf 909823888732012592) (lf 3244301) (lf 3244301))) (node (node (lf 5972959241) (lf 1053928081825726492) (lf 5972959241) (lf 5972959241)) (node (lf 8120639543) (lf 954873077937373256) (lf 8120639543) (lf 8120639543)) (node (lf 1810649) (lf 7305604288900155785236) (lf 1810649) (lf 1810649)) (lf 3522875)) (node (node (lf 8338730055520019054755) (lf 1035937872303685672) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 1103483073842315286) (lf 14161584323) (lf 14161584323)) (node (lf 66527500754985) (lf 7674674279463350894614) (lf 66527500754985) (lf 66527500754985)) (lf 3162479))) (node (node (node (lf 900799099506311300) (lf 1116987273641295883) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055082509) (lf 954875276826345524) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502109321) (lf 6494001586253917896712) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007253) (lf 936838889426518052) (lf 2007253) (lf 2007253))) (node (node (lf 10403094675) (lf 126453166162006) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 1116994970223247418) (lf 3959873587) (lf 3959873587)) (node (lf 116562394103954) (lf 7674521151578461880332) (lf 116562394103954) (lf 116562394103954)) (node (lf 3195163) (lf 936849884542795832) (lf 3195163) (lf 3195163))) (node (node (lf 1286173) (lf 85769423896604) (lf 1286173) (lf 1286173)) (node (lf 2031801) (lf 9150611991234194735176) (lf 2031801) (lf 2031801)) (node (lf 15772475619) (lf 765693307493105684) (lf 15772475619) (lf 15772475619)) (lf 3408201)) (node (node (lf 30239321546787) (lf 7516930088) (lf 30239321546787) (lf 30239321546787)) (node (lf 125907571876035) (lf 134703328591940) (lf 125907571876035) (lf 125907571876035)) (node (lf 1925227) (lf 936831192845123606) (lf 1925227) (lf 1925227)) (lf 3473785))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 126451354222632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840344261) (lf 134706147213416) (lf 125907840344261) (lf 125907840344261)) (node (lf 1630361895557480490) (lf 7231844337501482516506) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 221195) (lf 4295393291) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 1053958868151468084) (lf 97318390292645) (lf 97318390292645)) (node (lf 972888033719779464) (lf 7969741112153366380552) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986798679) (lf 8781415882289246978086) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 136348770959450) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 1026930672914726976) (lf 12550824083) (lf 12550824083)) (node (lf 1531270608053633044) (lf 7674539165976971395084) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3490077) (lf 882809987549134910) (lf 3490077) (lf 3490077))) (node (node (lf 10477894764999764770828) (lf 1116978477548830748) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1414164371814629418) (lf 1117002666804641864) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8634112179769926238370) (lf 7453313349478921994260) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3293515))) (node (node (node (lf 1204359) (lf 1035913685531148316) (lf 1204359) (lf 1204359)) (node (lf 31338833174537) (lf 1053936877918748716) (lf 31338833174537) (lf 31338833174537)) (node (lf 56630687899719) (lf 6124985639985762959368) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906480301) (lf 747685506053357600) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552868493) (lf 1116992772206690358) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 954863182198341686) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 7305739390291907379208) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007277) (lf 8781541983078813581350) (lf 2007277) (lf 2007277))) (node (node (lf 116558232961156) (lf 136348770959472) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015777091763) (lf 116555749425216) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777753) (lf 792710507210866700) (lf 1777753) (lf 1777753)) (node (lf 3244331) (lf 972886378143219782) (lf 3244331) (lf 3244331))) (node (node (lf 8117414157133615939724) (lf 6040223784) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12684992669) (lf 1035953265466703958) (lf 12684992669) (lf 12684992669)) (node (lf 61029942616103) (lf 972858890352525332) (lf 61029942616103) (lf 61029942616103)) (lf 3408215))) (node (node (node (lf 4630618117) (lf 125353654517800) (lf 4630618117) (lf 4630618117)) (node (lf 32438747504683) (lf 94565516918828) (lf 32438747504683) (lf 32438747504683)) (node (lf 40136939708425) (lf 7231799291609604079624) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856913457) (lf 7969903254934091546656) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 95667176423558) (lf 116557292929088) (lf 95667176423558) (lf 95667176423558)) (node (lf 12819226795) (lf 1026920778115612726) (lf 12819226795) (lf 12819226795)) (node (lf 8707854109071898132620) (lf 891787499989942280) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3318163) (lf 7453313364872084783152) (lf 3318163) (lf 3318163))) (node (node (lf 5972959255) (lf 1026906483658752028) (lf 5972959255) (lf 5972959255)) (node (lf 9076653869361651826838) (lf 126451354222656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 190221619183690) (lf 6789077440436839301140) (lf 190221619183690) (lf 190221619183690)) (lf 3424565)) (node (node (lf 2885984291) (lf 116553870213160) (lf 2885984291) (lf 2885984291)) (node (lf 35738356228129) (lf 9150639029324633423974) (lf 35738356228129) (lf 35738356228129)) (node (lf 1108012517094375590) (lf 6789149499130388987926) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3408231))) (node (node (node (lf 581639) (lf 918828887084204043) (lf 581639) (lf 581639)) (node (lf 129204361715875) (lf 6040322100) (lf 129204361715875) (lf 129204361715875)) (node (lf 57730333745161) (lf 7674566185375712411656) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007267) (lf 792723701350400036) (lf 2007267) (lf 2007267))) (node (node (lf 10805715081) (lf 1035937874786959432) (lf 10805715081) (lf 10805715081)) (node (lf 91882494649641645491191824) (lf 8486403096093294919738) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14027432137) (lf 7231790286609372577804) (lf 14027432137) (lf 14027432137)) (node (lf 3211535) (lf 855785091249979448) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 8486403079600620503068) (lf 1269787) (lf 1269787)) (node (lf 66524279119913) (lf 9150539933640156676168) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832836817) (lf 6789122476433113088020) (lf 14832836817) (lf 14832836817)) (lf 3350935)) (node (node (lf 55528894341157) (lf 1026932871938015272) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 1103500666968145956) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738633) (lf 7305793441184017317910) (lf 66527500738633) (lf 66527500738633)) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 85765396856843) (lf 155659) (lf 155659)) (node (lf 819750800901554310) (lf 94562295382060) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125908377247941) (lf 6051162634893771505672) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407411765419) (lf 6789149501329412243482) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1269899) (lf 116557561364532) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 7516930100) (lf 95119232770189) (lf 95119232770189)) (node (lf 50033081294923) (lf 7010528434717234380808) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712130791) (lf 7010591501604692099110) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 125351842578443) (lf 1220629) (lf 1220629)) (node (lf 1387139475112869908) (lf 1117002666804314176) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 117112149942421) (lf 7231844329804901122060) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195173) (lf 7969885260326791331908) (lf 3195173) (lf 3195173))) (node (node (lf 1279039888305586188) (lf 954857684640038952) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 103916399583387) (lf 9150639015030982262860) (lf 103916399583387) (lf 103916399583387)) (node (lf 1603338648727339044) (lf 7453367392674450538516) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3178833))) (node (node (node (lf 1335435) (lf 94567328481320) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 7822320301741961707564) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821735768226848774) (lf 7010429355525432049672) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13503521126143666995246) (lf 7231952427191074488352) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7526974222789667537028) (lf 900822184887795723) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 1035927976698970166) (lf 7449485359) (lf 7449485359)) (node (lf 1495239061920104516) (lf 7231979435594699227144) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1941693) (lf 7010555475006696325162) (lf 1941693) (lf 1941693))) (node (node (lf 3691241495) (lf 1026906483658653724) (lf 3691241495) (lf 3691241495)) (node (lf 101717107859607) (lf 126450683002944) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882121) (lf 7969822179145682452492) (lf 66526426882121) (lf 66526426882121)) (lf 3391789)) (node (node (lf 2214846487) (lf 900819985864507432) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244527) (lf 1117021358502264918) (lf 35738356244527) (lf 35738356244527)) (node (lf 108203214782563847118798918) (lf 693636812966674454) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440987))) (node (node (node (lf 10000343173) (lf 7516520455) (lf 10000343173) (lf 10000343173)) (node (lf 58827831894059) (lf 9150638997438796218412) (lf 58827831894059) (lf 58827831894059)) (node (lf 57730333745223) (lf 7969669054559328321544) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584161873) (lf 6494001601647080685604) (lf 7584161873) (lf 7584161873))) (node (node (lf 3288473613) (lf 6040322059) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 9150639002936354357302) (lf 16040583343) (lf 16040583343)) (node (lf 5436465223) (lf 936823496263729160) (lf 5436465223) (lf 5436465223)) (node (lf 3383707) (lf 8781478938181588418608) (lf 3383707) (lf 3383707))) (node (node (lf 2214764553) (lf 1116978477548339228) (lf 2214764553) (lf 2214764553)) (node (lf 31339772813353) (lf 136347495825472) (lf 31339772813353) (lf 31339772813353)) (node (lf 1558295504352788506) (lf 7674521155976508391444) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3359031)) (node (node (lf 12013838499) (lf 126450682822696) (lf 12013838499) (lf 12013838499)) (node (lf 35737953509409) (lf 1103463281961631756) (lf 35737953509409) (lf 35737953509409)) (node (lf 66527500755045) (lf 6789194535126662774806) (lf 66527500755045) (lf 66527500755045)) (lf 3342697))) (node (node (node (lf 1630343) (lf 1026915279751708683) (lf 1630343) (lf 1630343)) (node (lf 8633913991695816810634) (lf 7516717108) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 119310502125765) (lf 6272631650169745866760) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023603) (lf 828752498369429540) (lf 2023603) (lf 2023603))) (node (node (lf 14027071633) (lf 1053954470104891403) (lf 14027071633) (lf 14027071633)) (node (lf 97318457409680) (lf 9150503897146556252218) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912656949392) (lf 7969660049559096819724) (lf 114912656949392) (lf 114912656949392)) (node (lf 3326223) (lf 7674737348549831868472) (lf 3326223) (lf 3326223))) (node (node (lf 85232590831888008332066826) (lf 8412670146501176623132) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120705081) (lf 1026930672914874440) (lf 8120705081) (lf 8120705081)) (node (lf 6913040483) (lf 720657311219318804) (lf 6913040483) (lf 6913040483)) (lf 3227973)) (node (node (lf 94569074278532) (lf 1035944469373550632) (lf 94569074278532) (lf 94569074278532)) (node (lf 55530505183301) (lf 1103500667773452336) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642281) (lf 7674737329858134196246) (lf 66528037642281) (lf 66528037642281)) (lf 3473779)))) (node (node (node (node (lf 548899) (lf 85766202163211) (lf 548899) (lf 548899)) (node (lf 8486322024707295297670) (lf 9150404810258172526636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172896167502018) (lf 7010393326728413020168) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1071986469458493610) (lf 828747000811290650) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 42333143932933) (lf 7516618763) (lf 42333143932933) (lf 42333143932933)) (node (lf 103915460010125) (lf 1117018059967332404) (lf 103915460010125) (lf 103915460010125)) (node (lf 99740291179273090748661770) (lf 7010555456314998652936) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781943) (lf 7674674288259443916838) (lf 16577781943) (lf 16577781943))) (node (node (lf 3556941829) (lf 1117019160754192486) (lf 3556941829) (lf 3556941829)) (node (lf 1499191) (lf 1053954470104891456) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 738667311682322444) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227943) (lf 8781560013969997512772) (lf 3227943) (lf 3227943))) (node (node (lf 88521223348365) (lf 1035922479140667432) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816351084699) (lf 1117009263874195540) (lf 102816351084699) (lf 102816351084699)) (node (lf 130307497435301) (lf 8781532965983954173972) (lf 130307497435301) (lf 130307497435301)) (lf 3342673))) (node (node (node (lf 1597603) (lf 102263909990440) (lf 1597603) (lf 1597603)) (node (lf 57727112224777) (lf 918828889500385324) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035937878814244998) (lf 7969660047360073564168) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13503516619794991923246) (lf 7969822190140798730272) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647185) (lf 1026922978950807610) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 900819988549009462) (lf 4228243495) (lf 4228243495)) (node (lf 130305886871749) (lf 855758702970912776) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023615) (lf 7010591503803715354666) (lf 2023615) (lf 2023615))) (node (node (lf 10134634630) (lf 774704901304713244) (lf 10134634630) (lf 10134634630)) (node (lf 105015642841239) (lf 125351037190208) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973385289) (lf 882782499758440460) (lf 5973385289) (lf 5973385289)) (lf 3522861)) (node (node (lf 4228112407) (lf 900822184887795752) (lf 4228112407) (lf 4228112407)) (node (lf 11732417495893667069982) (lf 128650377511002) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 127008828350631) (lf 7010483406417541988374) (lf 127008828350631) (lf 127008828350631)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 136348770959400) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 100061329932340) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 57729796874309) (lf 6125012661583527231496) (lf 57729796874309) (lf 57729796874309)) (node (lf 974947) (lf 6494019616045590200356) (lf 974947) (lf 974947))) (node (node (lf 5435957257) (lf 128649974513675) (lf 5435957257) (lf 5435957257)) (node (lf 26941055115281) (lf 102260353269818) (lf 26941055115281) (lf 26941055115281)) (node (lf 7449731143) (lf 5682263784414951669772) (lf 7449731143) (lf 7449731143)) (node (lf 3293449) (lf 882802290967740464) (lf 3293449) (lf 3293449))) (node (node (lf 5972860937) (lf 900805692213428252) (lf 5972860937) (lf 5972860937)) (node (lf 66524816023607) (lf 8486421118188385828936) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832804045) (lf 6125012668180596998164) (lf 14832804045) (lf 14832804045)) (lf 3391803)) (node (node (lf 15235080355) (lf 918844280247222312) (lf 15235080355) (lf 15235080355)) (node (lf 5033746499) (lf 1103496267847827476) (lf 5033746499) (lf 5033746499)) (node (lf 62129454243913) (lf 7010591492808599076886) (lf 62129454243913) (lf 62129454243913)) (lf 3457387))) (node (node (node (lf 79791760605864921497911300) (lf 94565516541963) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 1026930672914726964) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502125705) (lf 738665112659066888) (lf 119310502125705) (lf 119310502125705)) (node (lf 1108019663920054450) (lf 7674737337554715590692) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1543675923) (lf 116557561593940) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 1116994970223034426) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 6493929530858903093260) (lf 6107619411) (lf 6107619411)) (node (lf 3473689) (lf 7674755362948341383224) (lf 3473689) (lf 3473689))) (node (node (lf 102265051635850) (lf 9150539909450900865052) (lf 102265051635850) (lf 102265051635850)) (node (lf 16644513974) (lf 8486529204579442917448) (lf 16644513974) (lf 16644513974)) (node (lf 15772459235) (lf 6789149498030877360148) (lf 15772459235) (lf 15772459235)) (lf 3260743)) (node (node (lf 1026915284114751620) (lf 7516897320) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 1103496270263746616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807456308923179341512744) (lf 7969903249436533407766) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 954848892238331932) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 918828887084367916) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 7674476113383164837896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906726093) (lf 6789140497428692369440) (lf 15906726093) (lf 15906726093))) (node (node (lf 81000834017446539126980612) (lf 100061598367755) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 136347495825460) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128656552321162) (lf 7969786148149640167432) (lf 128656552321162) (lf 128656552321162)) (node (lf 136905708437720) (lf 882796793409601574) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 117108525670533) (lf 1117021359777448042) (lf 117108525670533) (lf 117108525670533)) (node (lf 65425170161703) (lf 116554273030208) (lf 65425170161703) (lf 65425170161703)) (node (lf 47834326425623) (lf 6789167508031340363788) (lf 47834326425623) (lf 47834326425623)) (node (lf 3408169) (lf 1071964470836527172) (lf 3408169) (lf 3408169))) (node (node (lf 103914386137229) (lf 4295393320) (lf 103914386137229) (lf 103914386137229)) (node (lf 846779546229620890) (lf 9150639019429028773972) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9003074083391570215076) (lf 7674755343157132083220) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473749))) (node (node (node (lf 2483101701) (lf 109960223064104) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999369) (lf 954857686519414828) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646665) (lf 6272568599774962565128) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 7674737335355692335136) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187975) (lf 109960223064128) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 1116992771199778870) (lf 11879702695) (lf 11879702695)) (node (lf 130305886822541) (lf 7969876220142187741192) (lf 130305886822541) (lf 130305886822541)) (node (lf 991297) (lf 8781541985277836836906) (lf 991297) (lf 991297))) (node (node (lf 3825393685) (lf 8412490002516081475612) (lf 3825393685) (lf 3825393685)) (node (lf 7010591510958326464662) (lf 136347495645248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885013) (lf 936825695286984716) (lf 16711885013) (lf 16711885013)) (lf 3309873)) (node (node (lf 10805813393) (lf 102262098051112) (lf 10805813393) (lf 10805813393)) (node (lf 12819325103) (lf 9150621013826612281444) (lf 12819325103) (lf 12819325103)) (node (lf 135805189808295) (lf 720658410730946582) (lf 135805189808295) (lf 135805189808295)) (lf 3424613))) (node (node (node (lf 13221798021) (lf 94567060209708) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 109955995140148) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729259970569) (lf 6493974564656153624584) (lf 57729259970569) (lf 57729259970569)) (node (lf 811059) (lf 6789194542823244169252) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 136348502523968) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446953) (lf 7822320309438543102010) (lf 62126769446953) (lf 62126769446953)) (node (lf 101553901283135817486237712) (lf 6272559594774731063308) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3260685) (lf 936845486496284720) (lf 3260685) (lf 3260685))) (node (node (lf 5973155873) (lf 85769423683612) (lf 5973155873) (lf 5973155873)) (node (lf 35737953542185) (lf 954873078205808712) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810641) (lf 7674539170375017906196) (lf 1810641) (lf 1810641)) (lf 3211583)) (node (node (lf 1351717) (lf 1053952271081603112) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 134700241584150) (lf 15235326147) (lf 15235326147)) (node (lf 57731273269289) (lf 7969822184643240591382) (lf 57731273269289) (lf 57731273269289)) (lf 3244399))) (node (node (node (lf 109960357789828) (lf 1116987274916986924) (lf 109960357789828) (lf 109960357789828)) (node (lf 1351106279510458404) (lf 112156226453556) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119311039013001) (lf 6789149491433807593480) (lf 119311039013001) (lf 119311039013001)) (node (lf 2023543) (lf 1071946878650482724) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 9060614230) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 918844280247222336) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 675616916899020812) (lf 1744981) (lf 1744981)) (node (lf 3277083) (lf 972878681561825336) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236565) (lf 9150611967044938924060) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 1035937872975020104) (lf 1531963) (lf 1531963)) (node (lf 15504007363) (lf 6789194534027151147028) (lf 15504007363) (lf 15504007363)) (lf 3457353)) (node (node (lf 56628540153895) (lf 136347495645224) (lf 56628540153895) (lf 56628540153895)) (node (lf 117111747289283) (lf 134703462809670) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076604459) (lf 972859989864153110) (lf 61030076604459) (lf 61030076604459)) (lf 3506553))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 100617059360931) (lf 1117019159478976552) (lf 100617059360931) (lf 100617059360931)) (node (lf 112713432342661) (lf 5460866824533992112136) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407546245291) (lf 7305631313796454940698) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 352267) (lf 9328656436) (lf 352267) (lf 352267)) (node (lf 103915728511147) (lf 116555749425204) (lf 103915728511147) (lf 103915728511147)) (node (lf 972891882211819656) (lf 747672311913824264) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7986798647) (lf 6789194543922755797030) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 1035953267949748324) (lf 12013756563) (lf 12013756563)) (node (lf 837769598262853778) (lf 1035937872303685696) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1531272257522401300) (lf 6051252709085342334988) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3522845) (lf 936853183077679166) (lf 3522845) (lf 3522845))) (node (node (lf 1279039888305635348) (lf 94562295316520) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414164371814629402) (lf 954875278705459276) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1876069) (lf 7674674278363839266836) (lf 1876069) (lf 1876069)) (lf 3342667))) (node (node (node (lf 1335431) (lf 85769423388683) (lf 1335431) (lf 1335431)) (node (lf 57728185999399) (lf 94565516705836) (lf 57728185999399) (lf 57728185999399)) (node (lf 98530627489893313900199942) (lf 6272559592575707807752) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1067481769849749676) (lf 6789167519026456641568) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 95118293049477) (lf 1116992772475125814) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719403) (lf 100061330014262) (lf 3288719403) (lf 3288719403)) (node (lf 44535388921869) (lf 7674674271766769500168) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007261) (lf 8781559997477323096102) (lf 2007261) (lf 2007261))) (node (node (lf 954848892909928580) (lf 85765396955164) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957927) (lf 1117009263874179136) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603593) (lf 7231952416195958210572) (lf 48934106603593) (lf 48934106603593)) (node (lf 3309867) (lf 972888577166475338) (lf 3309867) (lf 3309867))) (node (node (lf 8117414155484147122316) (lf 7516618792) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 103916332482716) (lf 125351842578518) (lf 103916332482716) (lf 103916332482716)) (node (lf 57731273252903) (lf 1071938082557460500) (lf 57731273252903) (lf 57731273252903)) (lf 3473751))) (node (node (node (lf 4630683653) (lf 126452897726504) (lf 4630683653) (lf 4630683653)) (node (lf 32438613270563) (lf 1116987273641672748) (lf 32438613270563) (lf 32438613270563)) (node (lf 48933703852103) (lf 7305586267904576503816) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584211025) (lf 7969930276531855818784) (lf 7584211025) (lf 7584211025))) (node (node (lf 1187857) (lf 116553870213131) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 9150611981338590085174) (lf 16040452267) (lf 16040452267)) (node (lf 8707854107422429315212) (lf 8781541966586139164680) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3350935) (lf 7674674293757002055728) (lf 3350935) (lf 3350935))) (node (node (lf 3825393673) (lf 1035913683047710748) (lf 3825393673) (lf 3825393673)) (node (lf 9076653868811560468630) (lf 1117019159478976576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 190221619183642) (lf 7010438369321756573716) (lf 190221619183642) (lf 190221619183642)) (lf 3473717)) (node (node (lf 2886000675) (lf 5771886632) (lf 2886000675) (lf 2886000675)) (node (lf 35738356162593) (lf 1117019159479058534) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720617126) (lf 7969741119849947774998) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3457383))) (node (node (node (lf 1122439) (lf 954857684640038923) (lf 1122439) (lf 1122439)) (node (lf 129205167022243) (lf 125351036977204) (lf 129205167022243) (lf 129205167022243)) (node (lf 99135754527527676485877828) (lf 7969714090555602108424) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2007219) (lf 8781442902787499622436) (lf 2007219) (lf 2007219))) (node (node (lf 11879456905) (lf 109960223391816) (lf 11879456905) (lf 11879456905)) (node (lf 91882494649641645491159056) (lf 900822187572265018) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 114912724066449) (lf 7305577262904345001996) (lf 114912724066449) (lf 114912724066449)) (node (lf 3244303) (lf 7453367412465659838520) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 900805694897848348) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639541) (lf 109957203279944) (lf 8120639541) (lf 8120639541)) (node (lf 14564335777) (lf 7231844334202947633172) (lf 14564335777) (lf 14564335777)) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 1117004865827602472) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15235375299) (lf 134701181108260) (lf 15235375299) (lf 15235375299)) (node (lf 66527500738601) (lf 7453367393773962166294) (lf 66527500738601) (lf 66527500738601)) (lf 3359091)))) (node (node (node (node (lf 286731) (lf 85771235524636) (lf 286731) (lf 286731)) (node (lf 1035923583015338118) (lf 954857684640104492) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747289221) (lf 6124949611188743929864) (lf 117111747289221) (lf 117111747289221)) (node (lf 129207851638955) (lf 7305658335394219212826) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1400971) (lf 6040223755) (lf 1400971) (lf 1400971)) (node (lf 103915460059277) (lf 136347495645236) (lf 103915460059277) (lf 103915460059277)) (node (lf 50032947060803) (lf 7305676339897124077576) (lf 50032947060803) (lf 50032947060803)) (node (lf 16712130743) (lf 7231952430489609371686) (lf 16712130743) (lf 16712130743))) (node (node (lf 3556941843) (lf 1117018061242564708) (lf 3556941843) (lf 3556941843)) (node (lf 11363446580124630417428) (lf 954875276826345536) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 119311307415701) (lf 7305631306099873546252) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227941) (lf 891820485338775620) (lf 3227941) (lf 3227941))) (node (node (lf 88521223397525) (lf 94563771711528) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276715) (lf 1117004865827897420) (lf 105015911276715) (lf 105015911276715)) (node (lf 1603336999258325028) (lf 7674728321559367811092) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211601))) (node (node (node (lf 1597579) (lf 3489988619) (lf 1597579) (lf 1597579)) (node (lf 57727649128485) (lf 8486403088396713525292) (lf 57727649128485) (lf 57727649128485)) (node (lf 98531217821735768159698950) (lf 7231790284410349322248) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110620845065368920025317422) (lf 7305739403486046912544) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7527046280383705464964) (lf 954865381221548043) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 1053942375476887606) (lf 3154468903) (lf 3154468903)) (node (lf 1495239061920104460) (lf 7305766411889671651336) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1810621) (lf 7305703380186586021930) (lf 1810621) (lf 1810621))) (node (node (lf 5838921751) (lf 1035913683047612444) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669479) (lf 128649974693952) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401673) (lf 828739304229896204) (lf 5973401673) (lf 5973401673)) (lf 3440941)) (node (node (lf 4228128799) (lf 100063074762792) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244511) (lf 136347495825494) (lf 35738356244511) (lf 35738356244511)) (node (lf 108203214782563847118798886) (lf 6272613643467817746454) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473755))) (node (node (node (lf 11074084997) (lf 7516520459) (lf 11074084997) (lf 11074084997)) (node (lf 58827831861283) (lf 1116987273641852972) (lf 58827831861283) (lf 58827831861283)) (node (lf 48933166964745) (lf 675614717875765256) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584161841) (lf 6789149506826970382372) (lf 7584161841) (lf 7584161841))) (node (node (lf 5435957261) (lf 125351036977163) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 1116992771199991862) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449747535) (lf 972852293282758664) (lf 7449747535) (lf 7449747535)) (node (lf 3178761) (lf 7305793455477668479024) (lf 3178761) (lf 3178761))) (node (node (lf 3825475605) (lf 9150404801462079504412) (lf 3825475605) (lf 3825475605)) (node (lf 3825655861) (lf 7822338331533634011208) (lf 3825655861) (lf 3825655861)) (node (lf 1810645) (lf 7969669061156398088212) (lf 1810645) (lf 1810645)) (lf 3408183)) (node (node (lf 15235063971) (lf 128649974513704) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 134699570495500) (lf 1597507) (lf 1597507)) (node (lf 57731273498697) (lf 7305703369191469744150) (lf 57731273498697) (lf 57731273498697)) (lf 3359083))) (node (node (node (lf 1122313) (lf 1026915282369413164) (lf 1122313) (lf 1122313)) (node (lf 8633913990596238000266) (lf 136347495432244) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 110514274869385) (lf 6493992579054663139336) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859795) (lf 7305793448880598712356) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 112157702848523) (lf 14027202705) (lf 14027202705)) (node (lf 97318457409680) (lf 954865383100809274) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728595) (lf 666609717644263436) (lf 1728595) (lf 1728595)) (node (lf 3227927) (lf 7969885253729721565240) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897410068490) (lf 8486457122796149047324) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120639529) (lf 1035937872303833160) (lf 8120639529) (lf 8120639529)) (node (lf 7181475939) (lf 6493992585651732906004) (lf 7181475939) (lf 7181475939)) (lf 3162439)) (node (node (lf 125355869642914) (lf 1053958868151468072) (lf 125355869642914) (lf 125355869642914)) (node (lf 55531042054213) (lf 134701986414640) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129453998121) (lf 7969885235038023893014) (lf 62129453998121) (lf 62129453998121)) (lf 3506547)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235622940) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 8412553061706957799468) (lf 26940786663461) (lf 26940786663461)) (node (lf 7822338331541218279556) (lf 7231754255613330292744) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1062978719843958954) (lf 882790196339834906) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 42334217805837) (lf 136348502523956) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 126451354222644) (lf 130303739076749) (lf 130303739076749)) (node (lf 99740291233317385855918090) (lf 7231916385199915925512) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2039929) (lf 7969822193439333613606) (lf 2039929) (lf 2039929))) (node (node (lf 5704687637) (lf 128651921064042) (lf 5704687637) (lf 5704687637)) (node (lf 34638441930791) (lf 112157702848576) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002017000365523092) (lf 6789149493632830849036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260711) (lf 7969930296323065118788) (lf 3260711) (lf 3260711))) (node (node (lf 103914654638229) (lf 94565516541992) (lf 103914654638229) (lf 103914654638229)) (node (lf 855787295844221098) (lf 116555749474388) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1099008066820260036) (lf 7674737328758622568468) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3375445))) (node (node (node (lf 7158066364012550996100) (lf 9060220968) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339370061833) (lf 9150503889449974857772) (lf 31339370061833) (lf 31339370061833)) (node (lf 1035937878814244998) (lf 666607518621007880) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040943847) (lf 828750299346173984) (lf 16040943847) (lf 16040943847))) (node (node (lf 647199) (lf 1053944576715079738) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 9150503894947532996662) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 7305793433487435923464) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958079) (lf 7969822195638356869162) (lf 1958079) (lf 1958079))) (node (node (lf 12215050374) (lf 7527046286976412385308) (lf 12215050374) (lf 12215050374)) (node (lf 100617327796375) (lf 126450683035712) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901717) (lf 7674737324360576057356) (lf 8120901717) (lf 8120901717)) (lf 3178801)) (node (node (lf 1318945) (lf 954865381221548072) (lf 1318945) (lf 1318945)) (node (lf 11732412989545260630046) (lf 1117021358502264922) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 135805726941383) (lf 7231844335302459260950) (lf 135805726941383) (lf 135805726941383)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 94567328546860) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 1116992771199516724) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120437257) (lf 7010456377123196321800) (lf 44535120437257) (lf 44535120437257)) (node (lf 974931) (lf 6789167521225479897124) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 9060614208) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672361) (lf 102262098100282) (lf 62125695672361) (lf 62125695672361)) (node (lf 1712209) (lf 5903624713299868942348) (lf 1712209) (lf 1712209)) (node (lf 3178765) (lf 7674737344151785357360) (lf 3178765) (lf 3178765))) (node (node (lf 5973155861) (lf 954848888547180572) (lf 5973155861) (lf 5973155861)) (node (lf 3825655849) (lf 918844282663174216) (lf 3825655849) (lf 3825655849)) (node (lf 14832803997) (lf 6789095454835348815892) (lf 14832803997) (lf 14832803997)) (lf 3473723)) (node (node (lf 12013887651) (lf 954873077803057192) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 134700107366420) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243881) (lf 7231952421693516349462) (lf 62129454243881) (lf 62129454243881)) (lf 3506539))) (node (node (node (lf 79174032212100) (lf 94567329038380) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055131661) (lf 1035937872303685684) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311039013061) (lf 8781388844198808289288) (lf 119311039013061) (lf 119311039013061)) (node (lf 2040053) (lf 7969885242734605287460) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 1117009265149542484) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 102262098313274) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 7231799293808627335180) (lf 14295916739) (lf 14295916739)) (node (lf 3490073) (lf 7969903268128231079992) (lf 3490073) (lf 3490073))) (node (node (lf 837755303000948874) (lf 1116978477548617756) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 16644513974) (lf 8634103157169387765832) (lf 16644513974) (lf 16644513974)) (node (lf 15369789635) (lf 747678908983590932) (lf 15369789635) (lf 15369789635)) (lf 3293511)) (node (node (lf 125355869642884) (lf 136347495612456) (lf 125355869642884) (lf 125355869642884)) (node (lf 97926681115941660810297348) (lf 134702523285560) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751456828358694338600) (lf 909809595080851478) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 85767678558219) (lf 1335429) (lf 1335429)) (node (lf 31339370061863) (lf 954857684640202796) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670172896167501956) (lf 5534689829625983565832) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906726061) (lf 738678306798600224) (lf 15906726061) (lf 15906726061))) (node (node (lf 81000834017453136398098442) (lf 1035927979182309430) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8707709976289488486540) (lf 9150422830154240180278) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1053954476615417994) (lf 792708308187611144) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136905708437688) (lf 7453376409769309945894) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 85771907383428) (lf 136347495825415) (lf 85771907383428) (lf 85771907383428)) (node (lf 93696104730989123407855654) (lf 1026937269984591936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419557713788998) (lf 7453250294686092181516) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3457321) (lf 8781560015069509140550) (lf 3457321) (lf 3457321))) (node (node (lf 6936696433977169445004) (lf 109955995041832) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 855786745484361882) (lf 1117009263874408532) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1099008066820014244) (lf 7969903248337021779988) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3490133))) (node (node (node (lf 4630585349) (lf 112155286634507) (lf 4630585349) (lf 4630585349)) (node (lf 89464347826477860678582308) (lf 9150539918246993887276) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 44535120453701) (lf 6493929528659879837704) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407344877742) (lf 7969885240535582031904) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1433745) (lf 109955995140107) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 100063075057718) (lf 12819243183) (lf 12819243183)) (node (lf 8707854109071898132676) (lf 882780300735184904) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 925761) (lf 972870984980430890) (lf 925761) (lf 925761))) (node (node (lf 5972877333) (lf 9150359765465805717532) (lf 5972877333) (lf 5972877333)) (node (lf 9076653869361651925158) (lf 1053967664244621376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885001) (lf 972854492306014220) (lf 16711885001) (lf 16711885001)) (lf 3326257)) (node (node (lf 10805805200) (lf 1116994970222805032) (lf 10805805200) (lf 10805805200)) (node (lf 12819292335) (lf 1053967664647323748) (lf 12819292335) (lf 12819292335)) (node (lf 1108016365720846534) (lf 6493992586751244533782) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3457381))) (node (node (node (lf 73735) (lf 94562295316491) (lf 73735) (lf 73735)) (node (lf 129204227498147) (lf 112155286831156) (lf 129204227498147) (lf 129204227498147)) (node (lf 57730333810761) (lf 6789122469836043321352) (lf 57730333810761) (lf 57730333810761)) (node (lf 679987) (lf 7010555471708161441828) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 136347495432203) (lf 10805715085) (lf 10805715085)) (node (lf 62125695639569) (lf 900822185827434554) (lf 62125695639569) (lf 62125695639569)) (node (lf 12396716465226540220432) (lf 6493920523659648335884) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3293453) (lf 972874283515314224) (lf 3293453) (lf 3293453))) (node (node (lf 5973155849) (lf 1116978477548437532) (lf 5973155849) (lf 5973155849)) (node (lf 4362543157) (lf 8412670170690432434248) (lf 4362543157) (lf 4362543157)) (node (lf 1777873) (lf 6051252713483388846100) (lf 1777873) (lf 1777873)) (lf 3244351)) (node (node (lf 29140078370853) (lf 109958679560232) (lf 29140078370853) (lf 29140078370853)) (node (lf 13624729795) (lf 1103483074513403936) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642341) (lf 828744801788035094) (lf 66528037642341) (lf 66528037642341)) (lf 3285391))) (node (node (node (lf 109960827576454) (lf 100064618266676) (lf 109960827576454) (lf 109960827576454)) (node (lf 1351106279510458380) (lf 1117004865827602484) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 972891882211819716) (lf 7010510420318724866056) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8121147495) (lf 6494019617145101828134) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 136348770959446) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 954873077803057216) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 6789095450437302304780) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293467) (lf 8781623057767711047736) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236557) (lf 1035913683719208988) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576115739) (lf 9150620998433449492552) (lf 34638576115739) (lf 34638576115739)) (node (lf 15504007331) (lf 7674638249566820237332) (lf 15504007331) (lf 15504007331)) (lf 3162443)) (node (node (lf 88858040197222780681601030) (lf 1035953265466703912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907840311491) (lf 134704133898320) (lf 125907840311491) (lf 125907840311491)) (node (lf 1630363545429098570) (lf 6051252716781923729434) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3539321))))) (node (node (node (node (node (lf 548869) (lf 136348770959367) (lf 548869) (lf 548869)) (node (lf 127005875298467) (lf 128650377510952) (lf 127005875298467) (lf 127005875298467)) (node (lf 125908377215173) (lf 5682227753418909384712) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407411962059) (lf 7674566195271317061658) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 614411) (lf 109960223064116) (lf 614411) (lf 614411)) (node (lf 130304007577771) (lf 1117009263874179124) (lf 130304007577771) (lf 130304007577771)) (node (lf 972891882211803272) (lf 8781397851398063046664) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7986667575) (lf 7305703377987562766374) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 1053967664244621323) (lf 14161240211) (lf 14161240211)) (node (lf 31339638579237) (lf 1053952271081603136) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307530437) (lf 6493974566855176880140) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277089) (lf 972881980096708670) (lf 3277089) (lf 3277089))) (node (node (lf 1279039888305635340) (lf 900814488306286632) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1414162721943142426) (lf 1117004865827684428) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731139018789) (lf 7969822183543728963604) (lf 57731139018789) (lf 57731139018789)) (lf 3375437))) (node (node (node (lf 1597575) (lf 1116978478823964700) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 1116987273641459756) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217785703672605851654) (lf 6493920521460625080328) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 7969786161343779700768) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093893) (lf 102258876825611) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719399) (lf 100061598449718) (lf 3288719399) (lf 3288719399)) (node (lf 42336231399437) (lf 7969822176946659196936) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007229) (lf 1071947978162110502) (lf 2007229) (lf 2007229))) (node (node (lf 116558702747780) (lf 900805692213231644) (lf 116558702747780) (lf 116558702747780)) (node (lf 105015777091751) (lf 6040502336) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882133) (lf 7453313345080875483148) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326251) (lf 972891875701358672) (lf 3326251) (lf 3326251))) (node (node (lf 8117414157133615890572) (lf 136347495333928) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564735) (lf 1117018059967332438) (lf 1564735) (lf 1564735)) (node (lf 65428391780423) (lf 5903651740395191353366) (lf 65428391780423) (lf 65428391780423)) (lf 3359067))) (node (node (node (lf 4630814725) (lf 126453166161960) (lf 4630814725) (lf 4630814725)) (node (lf 58826892337187) (lf 8486529189186280128556) (lf 58826892337187) (lf 58826892337187)) (node (lf 57729796874311) (lf 7453160220494521352200) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584210993) (lf 936836690403262496) (lf 7584210993) (lf 7584210993))) (node (node (lf 1140957193) (lf 9060401216) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 1035927977370370102) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898083468) (lf 7674755336560062316552) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3514795) (lf 7969822198936891752496) (lf 3514795) (lf 3514795))) (node (node (lf 5972877321) (lf 1053928081825628188) (lf 5972877321) (lf 5972877321)) (node (lf 1515577) (lf 128650377510976) (lf 1515577) (lf 1515577)) (node (lf 190221619118106) (lf 7231799298206673846292) (lf 190221619118106) (lf 190221619118106)) (lf 3506485)) (node (node (lf 11208532131) (lf 6040322088) (lf 11208532131) (lf 11208532131)) (node (lf 4362592305) (lf 1117021358502314090) (lf 4362592305) (lf 4362592305)) (node (lf 9076870067985174806694) (lf 6494019608349008805910) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3228009))) (node (node (node (lf 1237127) (lf 94563771711499) (lf 1237127) (lf 1237127)) (node (lf 6862972516324592599178) (lf 126450682822708) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99135754527527676485861384) (lf 720650714149552136) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2023651) (lf 7305739405685070168100) (lf 2023651) (lf 2023651))) (node (node (lf 14026940553) (lf 1117002667811340360) (lf 14026940553) (lf 14026940553)) (node (lf 97318457409680) (lf 9150485882748046737466) (lf 97318457409680) (lf 97318457409680)) (node (lf 14027432081) (lf 7453151215494289850380) (lf 14027432081) (lf 14027432081)) (node (lf 3260687) (lf 7674728341350577111096) (lf 3260687) (lf 3260687))) (node (node (lf 50031738740763) (lf 9150485866255372320796) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362543145) (lf 109958679674952) (lf 4362543145) (lf 4362543145)) (node (lf 120960776274080) (lf 7305631310497920057364) (lf 120960776274080) (lf 120960776274080)) (lf 3178821)) (node (node (lf 125905692565667) (lf 116554004594728) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 1103483074916057126) (lf 1613893) (lf 1613893)) (node (lf 57731139051561) (lf 7674728322658879438870) (lf 57731139051561) (lf 57731139051561)) (lf 3391859)))) (node (node (node (node (lf 548875) (lf 837755296490422283) (lf 548875) (lf 548875)) (node (lf 1035927981061849222) (lf 94565516607532) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840311429) (lf 6272523563778688778248) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071986469458690250) (lf 7231916395095520575514) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1663115) (lf 125353654517812) (lf 1663115) (lf 1663115)) (node (lf 103915728511141) (lf 1035953265466703924) (lf 103915728511141) (lf 103915728511141)) (node (lf 58829979623499) (lf 7969759126551875895304) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023655) (lf 7305739406784581795878) (lf 2023655) (lf 2023655))) (node (node (lf 3557007381) (lf 126451354222603) (lf 3557007381) (lf 3557007381)) (node (lf 1387137825643986964) (lf 112155958018112) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510330671253) (lf 7674566187574735667212) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162407) (lf 7674755369545411149892) (lf 3162407) (lf 3162407))) (node (node (lf 86322065875085) (lf 94564040146984) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911276699) (lf 1026937269984608340) (lf 105015911276699) (lf 105015911276699)) (node (lf 1603338648727093284) (lf 7969876226739257507860) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3244369))) (node (node (node (lf 1335443) (lf 9328558120) (lf 1335443) (lf 1335443)) (node (lf 31338833158153) (lf 900814490990870572) (lf 31338833158153) (lf 31338833158153)) (node (lf 127007083520195) (lf 7305577260705321746440) (lf 127007083520195) (lf 127007083520195)) (node (lf 13503521126143666798638) (lf 7453313356075991760928) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7527046286980775231620) (lf 102260353220619) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243499) (lf 100063074844726) (lf 4228243499) (lf 4228243499)) (node (lf 1495239061920055308) (lf 7453340364479616499720) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 134156258083004) (lf 7453277332776530870314) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 84023517546408279781031942) (lf 85769423487004) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669463) (lf 7516897344) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901719) (lf 7305793435686459179020) (lf 8120901719) (lf 8120901719)) (lf 3457325)) (node (node (lf 2080595991) (lf 1116992771199516712) (lf 2080595991) (lf 2080595991)) (node (lf 96111964126363120197550110) (lf 125351842578522) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407143526599) (lf 6493974572352735019030) (lf 131407143526599) (lf 131407143526599)) (lf 3490139))) (node (node (node (lf 13221568645) (lf 9329049640) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 100059853537332) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259986953) (lf 8781325793804024987656) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454063665) (lf 747687705076613156) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214731785) (lf 126450682822667) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 900822184887844922) (lf 1450033) (lf 1450033)) (node (lf 5302214727) (lf 1071931485487693832) (lf 5302214727) (lf 5302214727)) (node (lf 3211529) (lf 7453367408067613327408) (lf 3211529) (lf 3211529))) (node (node (lf 5972959253) (lf 837755298638151708) (lf 5972959253) (lf 5972959253)) (node (lf 66524279136309) (lf 918844281186779208) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810637) (lf 675621314945531924) (lf 1810637) (lf 1810637)) (lf 3522871)) (node (node (lf 11476983971) (lf 7516717096) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 1103478675661520916) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498665) (lf 7969786155846221561878) (lf 57731273498665) (lf 57731273498665)) (lf 3391851))) (node (node (node (lf 2751602697) (lf 1053936877918584843) (lf 2751602697) (lf 2751602697)) (node (lf 8633913991695749628042) (lf 918844280247222324) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311039013063) (lf 6789140484234552836104) (lf 119311039013063) (lf 119311039013063)) (node (lf 1859763) (lf 7674728330355460833316) (lf 1859763) (lf 1859763))) (node (node (lf 7674638256168252833928) (lf 1117004867103031372) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879694480) (lf 9150539925943575281722) (lf 11879694480) (lf 11879694480)) (node (lf 5839167571) (lf 8781316788803793485836) (lf 5839167571) (lf 5839167571)) (node (lf 3277079) (lf 891813888269008952) (lf 3277079) (lf 3277079))) (node (node (lf 102814874558611) (lf 8634031075386093895708) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515702) (lf 109958679707720) (lf 1515702) (lf 1515702)) (node (lf 7181492323) (lf 6789140490831622602772) (lf 7181492323) (lf 7181492323)) (lf 3211591)) (node (node (lf 1026915284114751620) (lf 116555749425192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 55531042086981) (lf 1103489673193881656) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500509225) (lf 891795196571336726) (lf 66527500509225) (lf 66527500509225)) (lf 3539315)))) (node (node (node (node (lf 1106053) (lf 900805696709787676) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 9150422824656682041388) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412634141899923931268) (lf 7305541231908302716936) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1071985919098699946) (lf 7969885237237047148570) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 80999653353768227677749252) (lf 136348770959412) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 128650377510964) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129206375243971) (lf 7305703361494888349704) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121032761) (lf 828753597881057318) (lf 8121032761) (lf 8121032761))) (node (node (lf 46732801187861) (lf 128650377510923) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307680295) (lf 1117004865827602496) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834291348) (lf 7305658327697637818380) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3309863) (lf 936856481612562500) (lf 3309863) (lf 3309863))) (node (node (lf 103914654638221) (lf 1116987273641295912) (lf 103914654638221) (lf 103914654638221)) (node (lf 855787295844221082) (lf 1117009263874228308) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1099008066820260004) (lf 7969885233938512265236) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3391829))) (node (node (node (lf 1089541) (lf 4295294987) (lf 1089541) (lf 1089541)) (node (lf 57728186064937) (lf 954857684774584364) (lf 57728186064937) (lf 57728186064937)) (node (lf 126457260597382) (lf 5903633718300100444168) (lf 126457260597382) (lf 126457260597382)) (node (lf 131407411994799) (lf 8781478929385495396384) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 81605370723245044590002182) (lf 102263910432826) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 954863184077553718) (lf 7449600047) (lf 7449600047)) (node (lf 130305886871693) (lf 7453367386077380771848) (lf 130305886871693) (lf 130305886871693)) (node (lf 16510730430) (lf 828755796904312874) (lf 16510730430) (lf 16510730430))) (node (node (lf 2214780949) (lf 7822194192156302082076) (lf 2214780949) (lf 2214780949)) (node (lf 105015642742935) (lf 128649974726720) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901705) (lf 7969885229540465754124) (lf 8120901705) (lf 8120901705)) (lf 3211569)) (node (node (lf 4362346525) (lf 1026922976333217832) (lf 4362346525) (lf 4362346525)) (node (lf 105015911309487) (lf 136347495825498) (lf 105015911309487) (lf 105015911309487)) (node (lf 135805726941351) (lf 7305631311597431685142) (lf 135805726941351) (lf 135805726941351)) (lf 3375461))) (node (node (node (lf 11074183301) (lf 837764092583575563) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 102262098051124) (lf 102816082665643) (lf 102816082665643)) (node (lf 57730333745221) (lf 7305604282303086018568) (lf 57730333745221) (lf 57730333745221)) (node (lf 974899) (lf 7969759141945038684196) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 7516717067) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446957) (lf 1116994970222854202) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 6051198665889813790732) (lf 62127843418185) (lf 62127843418185)) (node (lf 3195149) (lf 891809490222497840) (lf 3195149) (lf 3195149))) (node (node (lf 3825475593) (lf 85767678853148) (lf 3825475593) (lf 3825475593)) (node (lf 66524279136297) (lf 9150503904843137646664) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832738461) (lf 7231817312605183361044) (lf 14832738461) (lf 14832738461)) (lf 3506491)) (node (node (lf 15235113123) (lf 1026930672914726952) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 1103512760522489876) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755017) (lf 7453313350578433622038) (lf 66527500755017) (lf 66527500755017)) (lf 3539307))) (node (node (node (lf 900799099506311300) (lf 1116987274648551468) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 24741897609229) (lf 109958679560244) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 6272640657369000624136) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007269) (lf 891802893152731172) (lf 2007269) (lf 2007269))) (node (node (lf 10134659219) (lf 125353654517846) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 1035930176393625658) (lf 3959857203) (lf 3959857203)) (node (lf 14295916691) (lf 7453160222693544607756) (lf 14295916691) (lf 14295916691)) (node (lf 3522841) (lf 909828286778523704) (lf 3522841) (lf 3522841))) (node (node (lf 102264984453258) (lf 1053928081825939484) (lf 102264984453258) (lf 102264984453258)) (node (lf 16644513974) (lf 1026930673720262728) (lf 16644513974) (lf 16644513974)) (node (lf 15369789603) (lf 7969759133148945661972) (lf 15369789603) (lf 15369789603)) (lf 3342663)) (node (node (lf 1368103) (lf 125351037190184) (lf 1368103) (lf 1368103)) (node (lf 97926681115943860034904068) (lf 1103500669115629636) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108807751488355205487591464) (lf 7969930271034297679894) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 85771235803164) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 94563771875372) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 5682263782215928414216) (lf 1630279) (lf 1630279)) (node (lf 15906676941) (lf 6494001599448057430048) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293082253) (lf 100064618741814) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 900819985864589366) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128656485138570) (lf 8781442887394336833544) (lf 128656485138570) (lf 128656485138570)) (node (lf 1121531563521802424) (lf 7674737338654227218470) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 954848892909928580) (lf 136348502524016) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93696104730989123407855638) (lf 1035944469373550656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419557713788950) (lf 765688909446594572) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3162411) (lf 7969930297422576746566) (lf 3162411) (lf 3162411))) (node (node (lf 8117288054694580748428) (lf 116553870114856) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107373) (lf 7516930134) (lf 12685107373) (lf 12685107373)) (node (lf 1892455) (lf 7969930269934786052116) (lf 1892455) (lf 1892455)) (lf 3539285))) (node (node (node (lf 1409392645) (lf 116553870016523) (lf 1409392645) (lf 1409392645)) (node (lf 89464347826477860678565896) (lf 94565516886060) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 48933166964805) (lf 6789077433839769534472) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584211049) (lf 891800694129475616) (lf 7584211049) (lf 7584211049))) (node (node (lf 1433739) (lf 109960491499584) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 1116992771199811638) (lf 16040468655) (lf 16040468655)) (node (lf 8117504253868195217548) (lf 7674737322161552801800) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3187075) (lf 7231952435987167510576) (lf 3187075) (lf 3187075))) (node (node (lf 2214780937) (lf 900805692213329948) (lf 2214780937) (lf 2214780937)) (node (lf 9076653869361651925142) (lf 125351842578496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354006204616) (lf 5903633724897170210836) (lf 136354006204616) (lf 136354006204616)) (lf 3375413)) (node (node (lf 1335331) (lf 109955995140136) (lf 1335331) (lf 1335331)) (node (lf 105015844192430) (lf 9150639028225121796196) (lf 105015844192430) (lf 105015844192430)) (node (lf 1108016365720846502) (lf 6789140491931134230550) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506533))) (node (node (node (lf 188423) (lf 94567328645164) (lf 188423) (lf 188423)) (node (lf 129205167038635) (lf 116553870213172) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933703852041) (lf 7231844327605877866504) (lf 48933703852041) (lf 48933703852041)) (node (lf 1666396739890462770) (lf 7305703376888051138596) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456909) (lf 136348770959424) (lf 11879456909) (lf 11879456909)) (node (lf 91880723694654925561987088) (lf 900822186095870010) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396716465226540187664) (lf 6789068428839538032652) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3326221) (lf 1071953475720249392) (lf 3326221) (lf 3326221))) (node (node (lf 10330573028833030750228) (lf 7822320292945868685340) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 66524816023605) (lf 8486457146985404858440) (lf 66524816023605) (lf 66524816023605)) (node (lf 1777825) (lf 6125039689778361270292) (lf 1777825) (lf 1777825)) (lf 3277119)) (node (node (lf 55528357437477) (lf 1117002666804314152) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161600707) (lf 134700912672800) (lf 14161600707) (lf 14161600707)) (node (lf 62129454227529) (lf 7969849206241004863510) (lf 62129454227529) (lf 62129454227529)) (lf 3309935))) (node (node (node (lf 1138699) (lf 102263909990452) (lf 1138699) (lf 1138699)) (node (lf 1351104630041640972) (lf 1026937269984591924) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7969930299079227113608) (lf 7453232278088559411208) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8121147479) (lf 6789167522324991524902) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 125351037190155) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 109956934729792) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522516036) (lf 7231817308207136849932) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3375389) (lf 1071957873766760504) (lf 3375389) (lf 3375389))) (node (node (lf 15944730714125) (lf 9150620974244193681436) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 1053952271484534856) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772442819) (lf 7969786154746709934100) (lf 15772442819) (lf 15772442819)) (lf 3195211)) (node (node (lf 88859811084653856798556166) (lf 125351842578472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377182403) (lf 134704670769240) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630363545429098538) (lf 6493974574551758274586) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p27271 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fb63f6865e8fd71fac32f47e58fca197a816c37f03620abc1d7500580c240127f0c0691fc13de60468f789eeb02347ba4f77811a3dda350c6750d413dae0468f6a9e7f01ac79f40af811202ba056c0890159165e33b8596841701a4105449d811e1272109c0690425083e034820e841b01a4106421180d20842137c08d04dd099e046826684d30234134426b811a09aa79bc08d1e6d09b6046826c8a2719e4289407d80ca01f2055c089015502a604480a88b2b19dc2ca459d8cee16722ccc6770b31166e33b859a8a2f19e428b45118cf2144228ac6790a2901e603280788d3f19d434f4f3381163cca0b8c08b02e105d60458174886b01ac21a443780d610da815c68b0d3540a61ee84309e8f01347a34077809e01da796c0691e59067e0c9819ea04f0a4c35750258596030a811c57f0069408607b8130a03f186c357501d8e8a1cbe3f1872e833f03740de413580ce04d20cec19f0d5a0672098c06702610b7e15480d5078a0b7a7dbc04900ce3eda7cdc0671f35406e31184bc887301ac21c4fa9873e0e623b0c7b30ec11c4e15981b106fe3ea41da87130fe21d723c2c7630f094066045900ca02f01a41958130a02b071c0f747218e42095279cc08d1e711b9e032804d00f102de37380b6a02701240328fb6a02301347a7500f809a3da2806c0ed018501d6012801d00e91c5e38b809a9f3704c400d8f9aa017192426d5009810a1bb2803c76d0d991d7e3af80b6a00b0ab47d4477f90021dfa801c08d0572030a24dc08f09351b8602e80b70dc21ffc3668073000a3fb2800c64909bd3ffe03482bb01853ff622a84d89ff306c40418ff89ff70f144a94ff981ea0c643764ff78b0a07ba7fac03901353fce264805d07a6112421346e58dca02da7f8c78b09b51b9637286d100e51bae37580b69fdf1b8405b4fed9f5a07fa3f3c8030fce197a7e3c05702393ee61e282e48ebf3f1c10046c18fba1d7a00ac015016e3ee436047258f661c92099c06702651dae3f8876a8eef1d8c3bb4feb9f2a3f7238bc717016d3fa60e481ea8dc71b8c05b4fbb86fe02dc7dd81689e8b02dc26f8f450dc13f9e0e38fc09fcb015c0e381ea849f0dfc1274fa180d23e827f1c085049d1d4e4018752950701940258f9a92df1e4c3b186de8dbb1c943d986dc8d871b0c3c9494792de2a0c088894692df043c08a896e9fc30aec105471d8e8a1f8c38e46c78d8e1e727d0c2bb1f411ea640187a88dd31ba405b479790061e5a7efc2f706150e1617b83849fbb0bdc1844fa581ba3e92387c0db0e1d3ebe0338fae8e4302dc7dc87208e3f1ffc38f4fdb8fe21c4a368c7f10da11bb602f80b70dda04ba3a8c8050ea11cde390873705c11b5e40086d69fb33e9c1704fd78b163ece32f8fb30f6d3f360428061038a3f3412887111fab20043904fc79f8e1c4a7e1c0611f991c5e37087ff0da91c3e044804901511b163bb86c3816e1b1437546bf8e1e1c5c35f86c30d9a1dd47e14fd38dca02da7e1cfc300e53f4605b84270dca1dc63f887709f9f1c5c3d987749f9b07140ff4fcb940e09244dd4fc59f8a02da39bc8010e6d3f2604780c28ddb1bb47e3c7f10dc93f1637482e30e771b0c39d4fc3800e109a7d2c08903263e927e0c2c71f7f01a4193820a8df71f7437d4fb59f6a1c3a7dec7ff0e1d1be640086f88edb1ffc3b64fbb8df23ee640086e282e7022c0b94fb781b601d2377c6ef0fba1c527dac7ff0d993ece40287e483eb02340fa449f811e127a7d8c6c30e2d1f3e40187ce9f5f0ca40984fad8e2e02dc36186e883eb0b0c13541ed83da00740fa4fab88f201ea0bbc08b02ed3ea60e281fc82ef03fc0bb4fa7816e1cd43ff86e09f4b01440544fa380d20b1c7d0c1c7041501ee032807a9f3f01a416381c704193e7600f803303d511de02784769f37038c03a4f91811605da3a7c6790802154c28846c98d921d3a3fdcf910ea107460e881d30ce51b1e36387fa9f3302842634f9782ca06127cac7f50e83200c3a04f939eae00d23a5c8050e953e46402873e9f1f13c4280431f825a0c7a3f4c7e90cbd3e3638087998fee1e627c5c6890d6d3e26344869d8cea1a7237ac74702c21b1c37a47a78d121a6a365c6cb0f4e150a7c3c4ff0a863e163ca8f83900a1e9a34dc6750d351e8640287a09f031c043a1c7f70e853dfe27985449efb00bc01885829ef7155c05081bb03453de60eb82c504d13dde16182669eeb0b041344f738aa6187c20584bc9ee314947b7c4ef09fd3db600d803108293dae0e4828904cd3da603280e500e93d9e1ee84989ecb023c1ee849e99933d94664844719813d967ae8ccb089632fa7b1c2e11ec31c3c3ff87349ebf0e7c1cd4f5d88ba11146614f5b8ee63d663ee86ee9eaf072c0e68672886301ac2184f55949a0e7c57c4f53857e030a7a8c54f09851a8634586a09e9f038c7a6c06500e901de071806508f201da08fc0f7023d3d2e2a784c69e9319d4344869e9e8f019407280789e8b1ffc3c54499811e12627a0c08f07ae3d02219c06b08d20f542194f4380ca11c4219447780ca039c23b80769e8312c424c4f3f88e210c279ec55707461aba79dc5570d5d3ce6162826a9e6f073c13347b990061ee279ac54f0d5d13a627480c29e67041c0b84f3189ea13dc01a4f2f85f20ea41c14f2d839e0b041094f2b89e6150a232c42308c9) (q (ReplayFast.packedGroup 6 0xac1054f498a763d228a8c4e30acd453e3f6914d8f3a13fa8a5c79d0fd945262ab84c29aab358c6aa817d19bd451e29c8510a28b1ef43a2514385ea043c185514185ea0c2a89fc4d1227b18c482ac7b30dd1223e6ae817d19ad1236245848d0029210e05c9054905f20bc0ee81e3108520be41781df111d44ee2b6858aa273123c2fe51378bc2162a89ac56d049217fa445c48f0a85206e40d8111021e222a40dc80d022a206a18fc687063d44ce27785290a0144c60b28902a25f1404896c30b22571d243cf506f811200a400c808b20de0672894c5e110a5421e843829ea24f1ef42c4512583be4362846c4cf2119448e05f80b905d5340e0c0817b1a05448616081cf0419447e15d9118a23b015405649e193d227841f589d483ab07540eb8672a237021415286e8a233071c1065117a19a0e8c055511589a20f4c2d4842ca22708e48858e96a223032c06a8c088967153c25986aea21f03a4061428385720a0c886c1c904cd1f9e1c087e6a217442c64e82231d11442e11b821d046a3212884c5e30bba2dea883c5d10bae172c5bb51058ada1632881d0ef0186022c1cd5101894a128c67150ff8d7a2eda87ecceb028e334287dc6170c36126287cc0eb01ba33a287bc4a501311b7613a86dca1eb015c09146dd812e1b747f150f38b72084a878c1af01ea05a2004c4d10bf60ac406684a501321b5438f87650926125400480132132059c12a462f8bf618ba877c08d0586030a876cf651ece186c30850eb820a3e42874c05b0069439e3498672a1cb0a940e1827304a1438e26985a1084d438632482e4a1bf03fc09850dd87220b0c1df42f187223dda174c2f1017a0ba286dc56f0fcd43662b5858a9faf15ac7eb50d78a9a1aba093c68d0d390486093801b024143563368594a1a70b147b550d18c421aba867c5890f761f4220ec57703ce165a209c413003e1072866c0e10159432e3a48308a1931e5c3dc85890cb213fa863c4070a2d0f6633685970b2a016c1ec8414a18b102c2cd50c38ff63f7a860c25f1ebd42fe2b9860ea17b020c043909d09e242ee3d587990a0142e620184c6a16f0fcc3b4878ca16b046c28a490f8aee15d401a48cf921e1af446750b3873e1aba858c1bb018542be16b827ca15b13cc2a550ab822e0622854c73304fd429e12f8610a14b097c1ca438785ee0e1a851c1c904d142860438085213f15b4301509d89e2152284dc0610eea1dc47d88fd3001a07fa84cc08709a21ed284bc08901ba030a84ac6ab0d5a12f2849c3d508d610c2848c37f0769423e24d849f07ae3d2a846c3d3089e401e213900700e5422e0dd8f32a11303ac06143af85520f141d750878cee07c2842c03d01a208e422d8072a10715e4307508185520f143748761075d41fe2a881a6a0fb19042d0862ca0f7033402184a90135410630c9040852709cc0e182928e470ab40e2837f06321c8a83cc47b00f9408e2c090228b6b16bc2da8672a0ef1554357507587c20f7c3394fbb810a0abc7dd4721810a0abc1bf8720a0e73ed40ff5033a0660e0a838cfcd082941be0918555034541b63ec906b8f56150a834c69b06f11c8e3918254a0cf03a40de5065857e1ada831c031087141860148130a0bf00bc08e505d862604d282dc79309bd416630d8614a0af006c7a6505580323d32829c5730b29414603380c2a09f0af4806504d8af21852825c3130261412609980310861411e7e68418a08b07fc0098426a0870a9c2d186430c5941062b986149f9f00e40638fcea07f0bdc1c1503d8952026281dc4190c3e3d4281cc3d5086140de1ea8414a06b19d43574f63854e168c3218f6303fd0fd60ff87110e321da43bb87cb07ea10a429385f49fe31ed47f850338eb2197a818c3d5087140be017801b03d5409e2cf84389ffb154c3574ff98da201ca7fac3d5086920063ee873e8e47200439147378b4a0a6e1e78426852f0a6c355829685270a9439b8250832f014c06e8293032e02a2364c6c90cbd3fbe1ea84189fdb187414e4fcf812e1b741284329865204d20ccc19703321aba7e6c3db07b219ca14ac295204d3ee63a5873e9ebb012c7a6480589e20fa427f4803809a3d32400cfdb20091d6e7ea875a868703dc099433b867619ac1a147ff9f9e109a38bc0810e2d1fde0308fec8ebf01843af46bf80c61afa389c0610e25093e042824e8fe3034c7fe47ef85523ee23f4c2b31ff11f96035900c8fc702047fa47e1855a3f323efc45f1eb901ce02e807282d3020c0b441fd80c207f204dc08101350946042825082d7020c0b5416d810605b2214c0630851109e0318426812f020404b4493810e124a212c063084910b6031842c8857018c215420380c2080a0ffc06103fd08060308200825f017c0974491810e124224ac087092902660408098813b020404e4255810a0952129c08504a51f663fb87e88f771fdc3dd472b90061caa3e3c7f10f8d1c363f8870c8f6b1ffc7f7477d8ffe1f623b2c7ff0ef91d663b287588e931d943a447338eca1cca382c7650e091bde3b286f68f5f1ed43d7479d8f6a1e723c4c7b50f111c0e3da87028fa71f8c3e947c58fc61f123bdc7e30ef51ef63f187bc8fbb20143f247cd900a1f323b1c7630fc11f2e3b187ca8f271d8c3c947b38f661f7a3e4c7b30f911c1e3ee87068ed320043b4470b90021c2a32fc7ef0cbd) (ReplayFast.packedGroup 6 0xfca8e8c61b0afe125c30751cb81d20bba8e4c5c50b7a0ce409851c584be0a628e1c2bb04193d1615480d90c9e3d128d4c0550151353661981451a99462e3c784d89bf701ec00f84308fbf16a48c5450f80ce1f7c28791a9238611342278dfaa387019c0328c4b089631328e0c557034d46a62ae806700ca143c8d491c318911c3636c870d03c946a63ef850f00ce11248d44f1f8aa614525fbc4f109fd143e78f8bf70a1e01948e081390abe157463151c1826e143a78fc50f026e3c7a7b5c1c123a53c7e3ef8bf70892157c8e045638ac61aba78bc3891ed538ae2218f168d8f13c43634c6589f219ca5fbc50f0272143c09e8bf6981319a4338834497ef1f7c2878065026e31942b08bf68fbf3c7c60487df00d615847154f1f8abe30226f6cded08aa116c7904c098a1e3c7c0858c090fbd3c7e287814b0fbd33060c080c901311f7e032806b1e3e32fc8e287df19814716032806b0a1e019c62281370abe318278fc06500d6019c622850f0ac204dc6304f198b2a3c5633685149e17317c631843d18c13c2621e8c489c0b111c7024e3d84f2026a6f6d1cb1e111b0e09f8de889bb1b0c26e4d95a38a36526cbc3a102e133363cf8749062133268bc86988d8f1b1c27f44578896115c65a4bf780d6019471e8ccc88b3116478584631e19116622c8f1e8ab7110c227844d1e31143e21d8d97239233246f68449088611345fb850f0ab63c525fbccc91bda365c8e48bf723a247542b351d7838a1fda8e8d1c9199237b42268561089e019c724813f1bf547368a2858e97ef10ec221844d17ee474471e4bf7a39a2fda8e8c44d089e110c21d86af23ae3c6271ec44d089e11247934deda39233240358e2b2392332403580670ac247446f6813f1c793f0e1568fc2a3a33324231856100d6474471f51d7817612e427551d180ce01ac09f8dee99934724035806523a23324661806b00ca33366648ccd00d601946648445199547560118017032a0472287c027002e143c2a78414a3a3472403380650ac2474461f8ca70286317238bccc3087e32f2210c2a7038209e438b809b08421b647ed81fe997732ec66051d3842a46528e8d1c90f4e0de28e7c6350d6d473601380170cf219dc20c51c98aba365c8e691cf23a2474c21e8065239232f28e9cd97239a473c8e880651995331e66384a71835474603284470882472465c51cfa39a365c0358065197e473c22991c91969467e348919ea39f4734032806b198547360358067239a1154221855d1bd6157c09f8e3aa39b365c2ae8db10a1a01ac8e68f09089e3c5a8e6c06b0892472e2308f0ca39314346d84cbb997611046664f1f88b63c8a715ce2b08be11847914e2b9e3e118c7904d979c5601ac6cb8d9500d601948e2cc2f08c236626cbce2b00ca01ac6178d9908c615746cb4e2b9c561124227844d1b4615746d04e2b80ca38ac2258c349c570194619855d238a30c2702c441197137562b88596993b327464245c58b8a199c2e04d0d889a3bba680cdd5027e38aa628cc511c0a05fc6864c51830205ec6804c0980d6019c6db81391acd301e6038c0902fe3142603c18102f6301a8e3c1e30b1d47160358065186a111c61750078026001480351c380d6019c0328c4d088e31128e0c06b00ca319c2238c60a37f0fcc3b486cea37b15ac2c451bb985e10f461651b990020c22865d0cb21b146de17a81e10ad643643428fb2a36b050460e51b3826e30fa6d8c023002e048a6b1cd6302ae04fc0a58d429ac736c46b181451a7d36c609c81511b6146c610186ef025d46be62481371861327610a8c9ca35b1d0418551ab827e052c6a551a9889e37e2611c5a51845469e1108c6ca34b31641108c5a9c3f089c11c8e1ea34704547ef87470f3a44ca8d0d12b1fbd467e034806707720bec1a2519d843e086472d519b8ae2170a8ccc017004a07c2843c6a7210d465e7a6801d04150ebe0d683aea32b0a9c3fb46bf8d7e07fa8c9c26f04d20bec8c8c39f072d463e1e7843f084946360e0918b856a07fa7fcc5550a213eae7fc878e85b3012416c4e29809e3eaa711ce29043e388a8c4c4b5230f0f5c24c46fd8d221ada36ec1d10415000e1bf82750dfa05a400180110db91bf637e86fb0e4a1b6c1278005012d3cee1d08f3a8dbb0a9436e5185835e03d4097505587ca19ca3f0c2ad04051c9e081813085bb06cc09742d981b601e2169c0870bf6071416987f703fe1f8438c82d90ec618b2169c2d304a21c9c7ea87630dc60b7431642d385aa0b4c82a862ca3070d9c1ae89a6a3032d0c31a8b46a2ff1f4c3d6517da11e3d428bdc133068945e633f8a7f8d7225ae35d8b2e9287250c087811512d5250e4a1811114fd45de034820d0056030a8bac439090545ce025807aa2e30fb4282879b0f3e1ef43a4858d0cb60c3232bc56d0b11195632a8657225d45be1f585e30b11434e2b9904121a6183a8b6c5710b2945ae25591698f121efa867c56d219e17f28b3c6290ade17f28b2c54f09ce02847bd86ab0985458e1fc84090069458602a80aea09b023c046904c86af0d5c0fd8e96a2bf244c2ea8852a2bb15b42c590cba1961f02839d07300e5456e75b8d2d04ea3b228acc7950f42147a81dc08f011200b400c903b097d455e2bc86350c2d33e61d386b699eb455c67c84a319e9455e25284a71bcd4556345869ca2a7))) (q (q (ReplayFast.packedGroup 6 0x49b2919c36506ba48ca19dc1330675294e340867f14a54a9e0608268a54b4a942f485eb13394a964d285ef14ed4a8e1cb8399011a4a72950c3a1253a00d494fc16f24d94a4e1d0927902de0e840999292a53b0c041818034a537022c04481a493530d341b089a8a5331a0433f8aa4a46748cc5585297893e131234fc36f0d3d4a5616286b6a5270bec1dc869124de0d12948c3950c0219ca947c6710cd20ee419f528d8cee0c042bb8672a51713b432e92190a294a260ee8308a50f0984798528583b60c42941c4310b85480e30f9202a50319dc30f8f3aa4ff3d5c0f5527d8d1a0bec1d08395072e3dd40b7917aa4f7024413e527985f60ee41cb527785f60ee41ca47a38e821e8a5dec3d709392dd65de85dd0bd22dd25decbbd0bc62dfa906d20d09392f0e5df8b4914962e045e18acb03c6173492090d9a28a436293aca45167648fc55f5273831e0e62938c031003e0472937cf75072949b61cd8397058609a2935c12d03c636fa4c7c1e3131d49a602c8416a4cf016c02b8514a4cb19d417d868d0ce5498e33585c2a4c30bec1ce514d8cae45343df525f89e249762778ba0a4b748f4184498583c607844c24f998aae3e6292cc7b30ee9495e08a8500a4ab0d2c184525380b61062864c3ef2191494633086630b7924060728900a49f090484f524d8a6645c2925c7c90ee9492629187a6a48f0bd44009112a48b0bd434287dca4870bd4184512da25a4812920c2f506920c2291fc2f50692078c184523d868e3e2291dc53d0d3548e617a834f061141561f19054a46f014c0555235a28a0c3a919c34b13a148c60f090d8a45f0fbc7b7522d87ba1272915c1711ebd4826904826ea4530f8c24f52278d16171a912c5dd0bc629da85ac5dd0bbe2e02473c553081a42d2210c0cb0841228e47388a30692143a83ec8db113241f445d52239532488635d8a68a43f00c400f8122a43b007c0f8521ba25613fa90cc10b0615485e35d8b4689cb1394061521587ca127a909c54f206948463ce87bea41f1a3c2e3520d87ca482e1eb8594a413075c0e48596a407100c8b651ff867e47e607f8170a3cb1fd43a0879706161974280519d8ae24672870c68521c1471607682eea33b1a2c2de5197a32e0d6c1a489aca32f273c1a58aae9f0b13c484e8f8509fd460e33086ae8ff70e1c3fd8fdca28f297c35e8a84a26f108c2d5503385ee1a0c2b59032a22f100c2cd511386924502888c40f221307a42cd50f39306045c5ce50e18fb21f42869ca690d7a2a5a85fc40f098d3cbe3a98f2ea1533e0418850a1839e0b04137509188de1712843c0f9024941f61a7850ea07b172486540038552000a81dc06d22253eee0d88fba8e4306c43904f798d46421a711c0e300f9387e70f8e2286af17641ab4f6381b2438279bc2af21213c5e269907c9c7b08847b14e058cde47e2660c4d523c9245e30e91c49217010471e490784464672480c2bb232d156e2278e0488b3156c22c48ff8a9e40ea476c6ab21a523ae1b5918291d3172c88448d3819a40f2466c2bd221d093e157824e8fdf03543f748c18a9a451a43cc03f198121be07f813290d7034488848638b924362420c2c921e51f8e07091168faf031c3f147298c3242fa323c2c31e2d18063048f78895b0b0479b427f8c8e12b430c890b23fa020404380850c3a21cc0f1827f0e523e0c04186008b8316a42e088ce8f9b16a435f4789810602141c34647895a245c8fe84ad0c8d1e1e16280c28c8f191c041808710e61e1c3d686008f0f0204042872f04fe077442646478106021c310890b21421f543d786018a8e2402256d1fd0d7a12b4041808711a6187430c86010e523e0c3c446018102021442e88cd03c609fa256c7cd0c8e020c0438081010a1f5c850860122ce180c31388cf0ad219644208645095a1e1c47f8f830a91210634786b70c4221e441ec69d0d3616fc2de82c7064e424c2cc8829838e082a3ebc0870faa1af43d780830f13151c46547338a7a1e9a323c0870102021432386010fae1f54399878923fe09f2323c081010a20a4323827c9053021c04087310f12191425647cd8f9a187c47686bd11811f364148081010a23a4311861b10d6242c48387cd04fa0b5442047cd8106021c04287291f061f3430186590a9223fa414c081010a20a441e88ed0c36245c43990a103c642a43eb483d8c4623b2414c8631052187431188eb214215b43e887bb226e20f2431c0850102078c13f87290f9a428435e92029053218c30d886f214215b43e887bb226e20a243cc6b910f1481e17d833ca40b0454899513783c244da901c8d30c362302900c53b0d3d47fe32884aca3fb224c35e8882a24b173c89251fb857608428fcc397073a0e7c7bc51f7838e083a8fac499208147ce2b986190b2d43ee87d8610a3e3034435f50078ce20d02214c3cf08510b7e13982de8d7f401c35f51ef8382085c0fe47e1838a1f828f6c057024947ae77b8eff0bf63ada8f4c54d0a2530760aa8c1ca3b7177c8ed51e78bbe174c2f48bbaa3cb11246f651e38d2615c42de51e1a3c217442f589d8a3c3277c2ea8b7ca3bf039417751dda3b62de42f589d6a3b717b42f48a0093a70fbc1f689d2a20f17242ef85dd16f92dce5bc910716e547660838f90823f012c08f51d5839207ba7bac1cf1ee9474e15983150ebd011e02384530b0e) (ReplayFast.packedGroup 6 0x29c25d84b70a2a4a1c9874bc3804e14ec2a89293260a152c1d086790d5e189429c88950fab157c1dd85510742069c05091028a97009c29c91730a1a14240f683a10aa219e435786250a764a4c1b989a1229a0e5c1ca931302c606340c782410d1e2f0c6df93010aba12fc244909f0fa21f543a187af0a9613cc9458a889b7f31bc6df813f1c35453601385390a1a142429d83a10aa219e43578625252622541dd86b3228d2f0e5e18a98a28f0e849548673242a4c3a89bc5cd178943fe2f185e50bba27727c2c7f50d3137ce0128268976704b46ed4027804e2ecc35d917914d62c8c59c8b47144a078c278856d23724a4c5574bb587721bf25d9c6b9004d2e8634985be97371aec35c8a24971317944e74abf89e213bc59345838d721aec5914027804e2afc17d82f30b06227e5e386bd1691160e42d889f0ada160c98a923325d648cc39f87dd022a19522c1cba109de160a44fcb93147a2e6c55c8b25172e13cc44f4b3786de1a7255fc2fb25992ade00c812325352a9e08a917095472d9c1ae912c952f18a489b4a698c4a1aba451ca4d03c62a6a44ac8a31129263e346923a922b1a2c91d47a58f8a1e92468c56d03c60bd497948998a7a4542013c0270d1e1a44344867b10e24c544688899169215b448a48998d7a226248aca2715622d2c5a281e305ea218e7d9886291a31a2443888d111f71af453648d18d121a3c5e28a4d262a23440b185450f5628243dd912491a30e84359839690e343fc59d40278742009c43888d1262a23ec48a9293131e292c5a48b8b15960fbc90d923e931f15b47c28b17146a2e1c4488ab4922b2e4c51e8b9b164a15b44489293157123ee013887111a20e845438a7d1f0a488a468cbb5172e29145d08b890ada13bc1f784ff0f361ef42c681df13f5231e27f88c3a5821e52438d27d2599197e1f79318804f009c32f931510b621c435e92931131227e2b6889091332f1c5268bad25fe2b342b692f091231a1c977923e90e3197c98a885b16922cc42b6931702c64a4c55892e90f56151242dca6d0d7a2a6a400cb250d7a2e7232fcbb5172e2e842b684ef151a4a4c2c1cabf25e249d21f2c3a1072e0e6c7bd90ee804f4a7c1d092a90cea49f46f98027262619cc1dd865f118622441f285830d7a21c447d89151002227a2c1c85b11a2226440088c687cb19d493e83a125520f949508a690b06007420c9310912313c44c786bd11222a5c1d0867526260eec339927d25520f949508a9514d229dc1f685cd229929a629e92d0931f22045358a6909e219d4339856907424c4c1dd816325520f9495092df14cd230e32f867524fa451c4618a3b0d7a2872461c3a125524a7c01386730ad2078c46186bd156e4bd45c848c387424aa494f80270ce615a498983bb1646230c5518b1907ca1a1c17a84f325421fac58f87bd10c5197e93e931d263e2a9c4c7865e954f2cdc35e8bb28cbf2a9c35e8b9f0cbe2af2553caa70cbe2c9a98fca630d7a2a2a98ecb1b0d7a2e5298dd0b10acd4c661f68b4e9147228c46d531787420e5c936839b1ef6009487752df8b9218a48a692df07ce122498752a1874215f495080a7216248548e08059261d4c5627884f317250f967e683e5261d22ee28788baa6274a4435b5311893e4c3a013c3a10cd213e40138fcd07c64c3c94ac3bb252a0e52987c551261a12fc05080c2a61b139c06152e58ce24b9291ad2e50a2944160f19235220945fe2fe917f0a8d4c2e3278fd8a6130fec28a53078cba1512937c3b90d2249ba982d233260723ac5365301931e2a324b7c96f09b14bfe54d923f15994bf606c864905563f628dcc2f5069e46e22ffc2410c4e17fa97dd12b0a054be6960873e8fdb1a1c17a87eca5ef0fbc1f68b54a5ab0bd41a6912ca4b71e9c3df85230f3a2fda400c1e30cbf0bd42b684ef0d0e197c3a4925a8f472a845878a5d0d0e13cc17a880125a91b2e36587b68a3f0c2c3d1851ea297452c281524d822a4932937c2fb24de481a94fc3a1005e4a7a97ac1e305ea13cc343880124814bce3ee87b722754bc634392ef85ea2002976c2f5069a4bae08a830a931f07844c752e985ea1a1c3ec49a1a1be04c4017830324d926664cc812d134126a61ae89a8a5cf15b42ff52e591ce0fec94e52e3a482451489d4a5186aa2942970c0e3034d16b62b786850c5207ec2d652dfa13a4b768bf85fca5b701ac06152d9806613e296bc5032422195a255c48f09554b5650d8aa125a70d34927c1e324853e1624783ef17ee3e143cd81630fa6493c1cd52d18d121a7a6f9d26d073600bc6f94e43a0ea10e26f9c03309f207526cecd9d1be604dc721512f85ea13c4897528d80664a32967c2c90db94b361b78f88a597165402d81eaa29f1a0c277914ea2b313bc8ac483d8ae220f2964c68f0d6d4b1e16b82d513854b1616d8a18a587143c47252c19f06151292ac2f503ba495295fd2b300aa069295ed1630b294aee7ba92b9864e0e5295bc4090b3144b608a912ca4fb0ee493e4f7187d23dc295ac5710b314ace0d081a501ba02b2958c01d00661052873c6770ae2439a1b4c35913320da452750bf8aae187c05390bea55f155c30f801f014e103c94b52ad85aa09ea951c3a1072e0e649518301254d221e2878886a547022c01092a2a51b00bc27c928ca5574a741ca52a7a54e4a82954c08b0056)) (q (ReplayFast.packedGroup 6 0x4a6e0258078a5271ee42c7528b8d124a1e2ae869aa4fb1a3c31d86b6a4eb045c7ef527380b21052935cf971f023f7a92ec6b7058a4a541cc8f8d820a05c2564c6bd1591140627881110a023e347cb523f857e443a91ac6bb1559376e6258d87194e04e46ed52338112023c2624cbb88b232ea912c6690cd60422056c0db0159488e2ba83ff0b294886124903ea17342e42ce521b829604dc61e52178a5e14dc47052158b6e19ca905c4f10a05473634985c2a373069c0d180f921e92ade17f8f9091d72adc1b6c8eb06d946ce124827aa35b39ac69682771d6d31766b18c5d236630a28cfc3791cb545c63a487fd0d3145be20584c69cab0ffc27a85149a373aa472a82791a35440e0479102a2a309241c1514d809e01ea469c04311a5451e0e4826c839719bc0e592ca9a9b0d8452a4c4b9a9a054409d8c4aa2170f64339510580b61652881c3d7006942e620a85750b2d2a6654c8a10a13f0f8c24c507d82660d027bdc2c704190db61b2836d13353bf664c8ed108863b525cbd31524ba2e5a77ac3a111013ad63498dbf0ce508f60ee823c9cd307747ee4e1b868237ce0818672953329641248a989baf111c2308ca29b7f0bf417f80349077143c41d486185920832169c2b505a5215642a88609a5732a45e1cec9043e3a5a5d5c5551e6200d408c851288cb135c2324b69860a19ca565c05902452ade98188eb06c22742534d10b047608dc1128c7894a7154481a40fb81f603f43394a4f8c3a1aba520c557217128de17f833c91cf239c742822719211c860e28720934328244ccc35b1695241e1bc833a91cf088411c8c7a91a30da49824895a50215cc30e825f0c2a482c24c48878c3a0e8c440c5510d5d0da61b2836884c32204299826091032c642968afc90c3218459248558a6a2202130c52915fd009e13080270a462152440c52f1631142628485330a522da243bcb9d0a522eb2430c529166121561d082fb255249dc1dc86fd058a2b2a3ead08f0985098601382610a460fec30187a38a5e14dc35d8afe8d3f00a455b454b8a6a14bc51b43fb8a6a14bc35d8b1884c3009c291855107f6152c43b887b0972098497286710a210fee013854b0a460fec2a882610ce20bcc3a785130a22225408583e725ca246c88288968a97009c29192d084c3386c1304509972614b45b144b9947a14a452043fb900214a45d683e58d7a2cc21a9d1cd061106366f38c430892378a013c02707f606342a886710972144428983530d2a0bec1b98301023607cc1b28e6903c60f941d086790aa229a21f2c365080214241f292e48a131aec42f4353831a0c0401385510ce212e4289811b03e60fec34a82fb06e614441d083691cd2152c1a989a10a110d4e17d840106a64b922a5c08d0112215475a82771a5514261b4869506e61aec9118a63149e298434f849b025a375a25cc0270a72063417983fb0cf215441d086af0c4a1e8c1b284b90a961f543fa86bb22f2142434c47d5821646b23d1c2fb0a7219ac2a8835314a60da49128bc30a961a6435b850d0fea157431387cf24420e845d5469f8ada123c3d1435f8ada45ba0c6c027031a21843ea818d07f61a5401386790aa20e8435786250d3e180c83e835f09711f560c6802710c21f5243ec5cb0bba2a52430c6790aa20e848cf869f14d11f5601386790aa20e84534818d07f6009c30183530d3f0e849548261077636fa301c5510802138c3a7851709ea15442b38193093e12fa0c6c0270cf215441d08a6925260632284c5e30bba2c220c6c3fb05da0fec0138539031a142435c86bb22f22cbc59c8aaf144a13cc46845098ada178c2ee850916ce2dbc58492f51565063694983fb0d2a488c013818d0aa20fec29c922514a60da434c87f50f72195c1f385150cd21f3c1a983a10faa0e5435b82410c4e4b9a0c6c0270cf215441d0818d14d114262f185dd145d0f962878860831b4a4c1fd818d05db1ae490b418d8742009c4d083fb0d2a0dcc2868509023614e433c82ed06ca12e4301868f11d237741f2818d1c6a04fc03d8ca889731ae496142ed87f60da401385390cf2142428683fb06a6180c52992250ada1a541b9811b0742154434c87f50f721f3c89d81db05da063c359855d072a12fc12084b885db0e844d08ddd0a720e5c1cd8f7b07763dd403c82ed13323a5c4838ca88c070e8498983bb228d0d4e43e888706a6220225cc4890c0512de0f181e1132d0fee25b8551004e19e41d086af0c4a1a7c13086710a26144447383fb09724a8c0c6856684c315441d092a9072a2b2c13082c50d6e19a428888e707f64a9a565cdf31b7d1a7e2a880270cf20e843578625096e0ee470d867106020c0c1c6851111ce07cc09884b30d6a1a7c1b993051d6a2b2c77e85fb1de91a7e335869e9c370eec1dc855107424aa46df802524da427c0c691e90a2e19a42008e1aa13f159c35984e31c371a6c44a4dbf8aa24c3498d44b7804e14ec2a89293260a0dcc29c88950742268433c86af0c4a12dc33882f30cd60c0447381f30a96042c2868bc30d6e15743138acb1b7e2eae70d92e70912090493984be9597292c54c8acb24d62eaa70dc56d0bf936fe3e887430616216a5e1c3a107760e3c7bd855f20de030a2a5c67107424a6c91a44b787424aa42a880270cf21abc31285390a764a4c44a93050a962f0c1ca855f034e) (ReplayFast.packedGroup 6 0x157c6408c59019a05f47dd40c9811a31dc0458c5318fa0dfc15781af01ea023c63f84cf0112303403180b900fe22dc21d92f10ede1dc437c8fd302d203240bc81bd18b122de47085cd11ed22ce63b85fb190d20ce3b88426905722cc415886c905f02340458fa890573e24955882a800706c40be8002905702fc05c808900320234015808b03e20bbc14b836f24c220cc6358c89105e08b441548b39f7e3e24436d129121921ae46f86bd124521260448849182221ac06c85651835212606580cd019232642b28c5a906702240468297116e20cc2f0890910da0924459483390924c0c1248832916f21d448c8249116d3efe05f802b1f7e4d5e35a85c4a25344a44914c0f981e31ac13c8c88a5571a3c2bc92aa995b0dfc6564c718416170a60bc089017e02e400c808d005607c46388c1705de0a5a60bc089182e02346468277224620ac1168c96860b00cc0188304a6ab187c2ca45fd89e6123c97487d10bf93c562a9840b1e2a42029a9c03104be47d2884c08d011e410248bc62108224422055c25f073e245c14f80df01554d462bb81e721014d3e35c8b2e95230fbc32b4a8f8d7229aa43ec87d151e174454852e78d762ca2257c4af22d2163a4f3c65b061105564f381550cea0de45fa4fef8ad63ece7d9858896c72c9435c8b228edb2d8435c8b628ecf1db43b34b938ad649125c7c04f1fdd25ce4b9811512952a2635e8b4093cf2a2433a867913ce2e4a544c6750a6a045454449e78cee19e45c785e513cd011602292e69f4f03647d3517f891e45fa9a6c61d0af218420f7c25f04ca07ba11ec71d04794d2e2bc86350c214d2633c83a320ed4d1e0f0834b05ea45729a2c5c7268a0cc43395345858e1b729a1c67926830d0470d813299f3189c67c4ea383a23a8a955c6350b793a8e163833104153a7e16383270db93a263108f9c9d0f18842cb44c189823e2a68bc5530816144254bc5d3152d327668b8c9d18e5345e68b821f0432398a68bce4f04563a22004ce9f1d463a1c0048d16a19b1aa435581a29f1b00cc0158025003a0e8495547258aa205c2056c5550e49012602480ac9e3b014c86646cb89e215b41f78589091e1b2a445c4f31115380612f83991f1a0e525ddcf1d177605fc70051bf8c3e16728a9c5550a293c760c08bba9d4b3b842d28e8a9d3b0acc10047cd89a61f32701c03d07a2129c8df8d5f818e01ca114c2c504dd08761148d5f043a3b2410a8e969abf357c116821b1d09357e72d82211c9908a61148237046208947254229843a085c1148e88843b398c727821d1cd535662a985169aaf14ec34d4d0b9a163a742d08ea49a1716942d18f1c99ff33fc0bf817b1a1533fe67f81811c0533f667e8ce48fff1ffc66c4d53803e01e2684cd5702fa359267ecd6702fa35623ffcd5302fa357a21fcce319b2339426981c1079e10fc3ff4bbb9a1205ec67e4a05a2a62eec5008a090b92281299fca01134e078c4cb4a9383ba077c5495153a2a64cfc4ff85d113f94cfe2e585dd1405454e2ec85e50bd62ee25ddd153178217545dd51538b9e17845e24dcf8bce2f02386c04104f21c344854c9ba2a6030a61ecc3d02b204fc6e74c3d993630f299ec0f902e1326e0a18c9aa6770844106832d03a14ce607d811c9f2b075413343638a5619fc2f783630d323e5494453379b4211246cc5335827e353a999c1d51eed13ae07684eaa6630f4c2678426a36b01c461a44178036105a0a6c14d2369486e972921b184d46d60da8d63236a31723c2c5910f093e9e1558fa71ec5105e01884168e4733846688cd319b21c8c66d532f806600c41828fcca65b04dc0a08cdea6570a941725329809e11dc03c84790acd41e60739078a64f01340f881eb264b18842ca5323874618745295321839e0b04105531f90524c760269319817a3d3298bc04b02454c4e1ee8438a623168c8c687190f9617ca96fc00f00261fda8f8c44509b1402e30c92de9f730b241084bc3822e45024c4c2f5069e44b22a5c54b146a26242f58a329463132426d478580b607ca2a5c9890f0a152c91d4785945217b4519454b8d16152a3c1cfb924811d9610381ea8a9728c42ec85db146a1ccc51444b98a9612e2392cf310a21125602d9102892301b44738bc284a716a42d18eee84a30a9c8f8409d87a6133c0318087035e1bac37187851faa1b5c2488fe302ca027204dc0d9201500262fd82ab09a212940048275000e001424982510e4a1e0a004c4a504ea17ec15580d909a2002404d86d50e3e1d94129816509291b9602e86e4a61f07441075303811a022414b882a808f128c023518f899614648c7530181ce4bfe03280c2a5eb0f747b290ed0af210e2979c08d0582030a978c4cf07a61092977c4692071075e135826703ae183a973c3cf087e13f41f852e5829604fc6a052df8ae61842965c0d100e540f60f0903ca58718848b652c18ed60fca954c579214d4a9e09c813718cd4a8e17b87dca54301ac03480670d2647343378344a14b0e7c852529f8c423c542cd50a78c3a429a89fc40722d944462dc88609ec70aac7b14f3783623cda44cc54f113143163119110a103187c8624917873e245a485c0cb12151076310841c8843018c210448d810e1232564c087227d20f60d6908089831a2c41e44bf89821aa425f47ff8b521ffc3ef4aad95922ab2280c1b70a01)))) (q (q (q (ReplayFast.packedGroup 6 0x3a5c10c8ca8847708ec113821b18dd08ee726823318f508be1178e4f047631a2117c22f04623212411c96d022a251240dca6911ce34aa40bce1f234a319a40ac21b044e31d2404c4f12176150a0b4c10502e9008664e8809004205a2408c0e7253520364cd89851391202664e822d0466086c63c414d9ac631740a68c21027630da403c449087a32f23ffc0e500f91e0e2b791388923187c24846c5880e435446044918aa6102c9194003848e000a1d5c54d0a72431a147c53923d1091e35d86b911b105ae2df8a0481eb123c96e85428193118422d8d8c818f09dc13a8d6c8007000c016886b0862245421c409d8c463cf203fc66b0cde16f200ac44f1bd900262af87a68007000c004801500fe0274044808d07560a7203fc16b259a02e405f82e7047608cc11c805d011e022403f8019011a00ac04581eb0192396c7308e091cbe3444729820d06560c9c26783d3089e031c2cf8dbd1cba109c0d782af0d8900560b5823304724b3434680bf01720064046802b01161a7400a80f505ce07ac0648e091ca60c9c1bf8e5c81eb1a3434e8239044e02e404480290032022c1d1811d037a03d41478491048e20340db8d611a0e05fc6ff42478472091c00c8029023a06dc0878d60892302e40de801900520474044808b110a205408787ff1ac20cac97240f5817206f400c8029023a08cc044808b01ea221440a810f111e354207ac019005204741198089011603d440681b71a0a37f40bf8d5c81eb08cc07a824780e248ec40b40f5803200a408e81b7021e357200ac6ab046608e405c80290032005412683a3115221fc08e81bd102206dc0878d61051e357200ac2330472017405f80b9011e022403f8019011a00ac04582e703d603247048e5f1a22394c730820d06560c9c26783d3018e00e48268dbd24c2397445a81af01ea2164157824700290eae0448019011a00ac31081f1052d05ae41c86bd109d032605f80b9003200ac17381eb0043089c11c82331c95002600188530476008446f80c910a6002448d80030472089c02e80bf0172023c044807f011a00ac045816b24c222e424882e710f6092473e8eaf1d5a3464755820d089e133c1e980c7075a0eac2cf8fd0892302fc248416b8192000c4298227047208ec004891b017e093c45c816b09230e8c05c82ef0112023414e862110d905ae05f80b9011a0b9c43d82491cfa0c9c75440c98006214c11d82330472089c05f80b900320234015808b019222e40b59261049a0b9c0f58e4b064e396a0b5c00310a608ec010c0bf004202e464d837105de1242064c82710a6000c11d8233112e3f7439f8f83226223f47bf8902812739a480e91b28013442448685e11245000e001802b017e083404e80930192442404480290032022c31e88070d1a210c91d8d570d36048c3c180090aca06740b588088f07211c48885ed11c500260048783190d0026046881b011e342c044808b0b4616840048e0c9037206c2d185a11d01206e75d85a51d051e0e2d28cc48a0f0e8c837424d811a022c17d8f5e82d702240458c071846092a04ec0bf01720bba001c093019202fc05c8571239a0bbc42180030139032e1248c88813b006401581eb013a032c42f40038d2615c405c8089005202340458621052e0a742ca83a310d63e2434d8327064a3f1c42481bd21ce141c40d8c2b184e30146128c210006307a049c0c902d6024c89180c90c424b34044808d114a244c4298371112e4c1446f868503f6093417a882f073e0e9c14f831d03b61e0a403d15f1245093605f83bf0056084c45288df112e22e4489834907523a92049c8430125092e6288cfc81270324049824b049a022404686211139093600c802b03d60274966887a849702fc1df416b817e00ac105868f2335032e35e8874813b02240468c0f013a302c1398c10813b09d413b8c6c81270324884808f011201fc046808b108622dc40388a51236237c470882320c222e445983a918aa322c6098caf192631041258249049a032c26783d3035e03d404e80b7002a123c37d809302d5208e88480bf011a022c1cc882b0d56208a470c0c92212246c46f88a5017e0234015808b1226084c2b788e111720e741cc88970cde1aac2cb890303b6490439f924509e623f2470c8b30752169463e48b7819202fc0158689116e15c463848b79f16442405f863c916702340458c8d195a315a411c8291ba9202640488230bb6205a44ec39f053920ae2e2808d01160e7470292628eb7335c2c38ce28193210c064424f811a022c1dc9260819303244158c17113a16842d28313017e022400c808d0056022c10681f118d231dc6298c0d190e070c13b86b518fa3cdc3ad824e913b1a444828913108e179c91d88e282d3469c63440c99056305c05f802b0426023c04680c902d231dc63f88b3190e133c1e985a1056218cc48287db0ee224442ef842682d3023c014808d0b4a241444e88b7026205a40968c3b188e313c15684cf07a617ec319925921c522de2d288f8819303242d2890511f2169444e808f005202340988169025a30ec62384cf07a6109c3ba8fb11f86178448840c9817e00ac10980290192227447c8131025a30e20b4c5e7108d032605f802b042603248308c38819302fc0158213011e31fc2678089181a022c629808d18ee018c07a86b518fa032428c8c830aba) (ReplayFast.packedGroup 6 0x3d3a2f8c5f108fa251261cc2c700ca038c00c80c2977b10ec22d843507aa338a3c3c0e300ca1c7e04687868e17167c1608cdb057633741648cef00be0a8c88d87b30c621bbe3218cec80230b0466d8085057633741648cef00be0a8c06c84cd0c9244f2005c1b300be0c640058fd30dda3f6c00882028017002c00691b08d9f0a8c15d82bd19b233840e2831904061bbc8c242d389a20b4a258c1ab035a334419b8ce0838702142dc8ce500c633b406280bd0172070c60280e701c6305c6748cd519ba132c32782a504e608b45de8fd88387070c0ed85b919ca33b42cf80c50076113c1198073211a1b3436786d319ce1c7c61c870b0e763374152827321ca079417085f90eb6193c1eb8ce90962127261cc0ed19d230e426584cd19ca16e46774c3981d233540628085189e0abc61c4c53866e04c4628c1011be5313e02e813f0f6a33440d481ad19a6338419b90de988f03a466a80e5188304fc6024c39856230e261dcce72626339261cc8e319c130de09f8c2b82623342613c337064e33440a28cde86530b3c26a81b501de308c2398cd119d60ca40ad8cde984b33a487c80e708de3354602815919d518de2748637099a33a231bc2ab087613a4674864909be18dc3164c2381c6308666a8473028633aa60dc5a319d9305e03280e5018505de8fc907f074205da226c449089a33a42ae8cea982706b415487b4982302141578fd2816702cc05a84cb099213346728ce719de023c989923f080a3372607c0b3016a43e407484cb0992133466e8ce519ce33bc2029312981b0f7479f4c0b9f9a43a2603c32719bd2f4606c843d0f1e211c3278cec977b06ac0d48cd110de334a518c33719b126462d28cec80eb071c66b81d300e9246666d8cd719ba0a5c139899083a7074c0e78cdb03b6039466e829704e624642368ced0b321d6c4c8c22d1321246601984308be30f3c4b684cb000617c4518858719ba193c48c85a519b20b2407192fe977708cc1168c0514623372534c0d300e5246648c8426946317c40328933800648fa2f8c47d19d601dc67183cf12da33bc17185a121c6190466e8775201e1f2466b875b126617c4118869506f2337a23ec0e3083e13542918a3108fa01f2518c04f1e9d283606c864f09bd25b62248445087a30144a2cceb00ee338a49bc273042a0b8211ac23507824caa499c5a119c61d6c22090e31233492c2f94913810a475a486c0e7121a10ec373490d99da190c15a84d30b52244448687db0c6124461108cec921b16a426987711fb6109c00987de9213036415a821f08921f32482c4b11779240e0018cec8ec7158466a43918722336c7e187190ec6240c316439180ca43bc1c880e319aa06ac0bb8cd08c57168c1108fc30e321d8c31589038bf217ec3fbcf6519cd191e321822100060a9c03081bf001a004c00281c519b60b0c134826f04e20e441708cd30e721dc436890e300e63394602806b05864c048778ce901c6133497e81a919a918ae32185a3054e18aa135c6430b46088415382f1010a020c0068cdb19a638f40ff8391058609c438c826b0ec617e431642f1854e01843fb86e91ed63f640df81c50f66335c1388cdb0c5a191c1788f770bf20e3493648f9816a33a41718ce507ba190c7b3849f094217e426d90430c6f1ecc3c845af99d2167c1538001000601b41678bcb0dc2132c2668ce519de01ac2028cd501de4094670813f19a216bc81440018002003483944058b3e01ac2dc8cd919da0a9c11080030c6e42240618ce901c63014230872719ce10148144727810e1324370440599da33a40718c0508c216e466c82210b3e2f2c35a8ce10b5e3344202831919c63a747da90848b5f10bc00182210b5e167c035872706263a747de86cd00e600dc09988f782063ad231bcced0b72336411082a70b3e0b1431b8cdb010a07147e187f70e321e4c47b856119d213248148ce691ef10ec2b08ce90c9e13242708ce7094248b2473c1b310de3342202c08f00d6424c1eb8bcb1ece127c202863721fa030c0718c04880b40e42d7806b07ae023c20284010e4e3ad408184f88e4f04c439381010b691f1e67682e38996018c22388e70f8e3d8c11c8237044208b46028cdf19b2335c8088fe719aa33840d682e321c6003c7a242e391ce1f1c7b1822d19ae08e4602823719be404466a822119b23f9c67081ad0c92036415582e304e2132c03187750ee21ecc7e98f17010a17e47ba8cda8f8f1f1c11c8237044208b46028cdf19b2335c8088fe719aa0f1467047c78c92036422384cb0f8e1e3c26f47c78c92168422387c70d7617da473c4470c920364265905b0e79238e35a8cee91c333b410d900f19ad237e00186410c8633a466e82bd0fc923662d483cf09a610b2468c38907463dda45bc3a3013e069a45acbbb1aa922ce592895d022e29b2454c3a50d5d22964528937022a24ca452c10f0222283244ec4f301e9225e2ab84bc911f34040ab81451b6922168808d8c90ff21fc6cd84a719d121fe25484a319cd031e68d80c719bd21d60698fab108d21b633b885f838e07c242cd1110b7200cc21c48538996111426f484f803e10d20aac51902a91dfe25188470bf61e343bf8492909317e424f412580b20492423c4a31461210e33a837911d62f4241cc67506f223ac5e4482b86e223445fa462f856218ba11dc23b1cd6)) (q (ReplayFast.packedGroup 6 0x339c18d8cef0052008c06180c5055e33640308083038600c437487b3109218ca2a0c31b19de0abc60d8cd886730c6c67782830052008c06180c5055e336407f8cd3038616a4269833887870c6c67782830052008c06180c5055e336407f8cd3038613441e18ce50b520ce62a08cd503520ce22a0c0c5006e43e44b687cd18090f0e18d8cef09a20a0c0148023018603140b68ce1055e336403080ff19a6040c08081c300622f2c21c84310b3e1a3c21d86730af233b446f8ac90c6206a43ed8cd51fb624040ff864719b90ce6041832fa0ba1d7a18dc16d18e10a0e01482af19b207be18a8cec82db07bc67e80ff19a60e9c1578cd902060404014802f179605b42cf85b519ca33b418a83170506336a18bc1b1038600c40e2837f12263f0c267871119ce3f5424f85f904a90c56110822719ba305c60242838672182418a416d83de33f407f8cd3055e3364081810100620cbc0b68ce70c0e127a0b6c03103de33f407f8cd3038606c41578cd900c20404081832f05061b0437d83a701e200bc5e583c30672336c358837f1f763cdc339816d07620c6c18b85690a821f6438083c903150f0e0308bcb0bf21ac433986090785181e03085f90c160f0e3908cda865f2f2c21c8ce5065e133c673428383de33f407f8cd303620abc66c80610106040c08081c3179602dc14184cb0992339467385b526250a0e0188101020607bc07f8cd30362020c0e182af19b2018467e80b70052008c0618715074e00bc5e58ce9201a039c66e8c05043e0a0c67284cf19ce0cbc2cf8fc319b6182c19c432f8c7a181c18ac6b10ce50a0e5e585b5184a10d20f7c0230052331467783c3055e336403080ff19a6020c0e181b118763f4c3b886e91f6200c421c8ce50b5207bc66f831523a6080c8f789110446004c66b8cdd180a109c21d8f4683df04d41578cd90b52018407f8cd30106070c0d886e91f620e9c0818101003600bc5e58313065e1f84101875f0ce6336c0e089112326335c66e857303de0a0a61dc4d309a230ea657d31319cd0f0e1e1869302690f0e67780ff19a606c41d382af19b201840818101038600c40178bcb0ce615e419c8cdb038a0dfc1e18255191b17ec3fbc49f19cd1396018802300521334269849d19d2339427284308787020c0e18fd50dc6134c26887f719c90ce6137919104d10abe07f8cd30106040c08081c3179632341898339066e0cac3398ce119be06c46578ce500c63274649857919de0abc85084d319b633f43748761205a0f041e18cdd2396335267ec0230052331606280c2995f3234080810317960ce4339802f0b6608322ddc5b30b7619ca656cce921f2322607382b7988233520e1c2b719de070c31a8c8905463276017820c856f0adc67082a3191200bc10580290556337401188cd18ee322419b83270299326e2dc8438991b00bc10541c399120a8c017820b1912070c67782b119b6428415b83b919c1309e0978f5b25e10abe17f80ff066e322a0e1cc890546008c014802f018632341378cdb054a0abc66e8ce1182e301410681c319ae309c7d04c8d80520a8c0118c890062006c0178bcb253a323464cc20d192716c490a4c8d806200a4011801b253a322408386b5191746447ba839c991333641598ce1056a238a642c13319a128c602f806114623342641c4cd09a613446748ce519ce023c3f24c81827e335263fc4cd056e3f4a419c21f259511fe6718ce5079e132c031808f087631ac63f8cef08fe3354640806501ca305c7ff9003057a336466d8ce10b5206b44198c1099031354240447f89aa00dc2af847e98ff135415f8c17090131f626484d892070afc4818c16808f0a9c0e081ff0e221da481490930862339c67183cd008d31e6073807c98ef0a8c1558c1719b931c635a8ce098df3ec43f04c6d88c233b2635c0d301ae315a634c22719d91cde21d847919da1cdc6714c5d83aa09ba62cc5790c1616fa068c0d501a2315e66a80371809315626984cd09a233946748ce708de40a2627c313041518ae0358003018643bc16382bd19b633643158cdc988f43ec9144c399e9a30120e7c1cf19b600ac01282b119de40941528c4719b92eee07282bb128b33b400180690185240607490508be301a419a86731f9a040c79884f8892713241e88492865b0b2431e4047808e33b2118c3d3084d00de2f8823119ca00dc676800300ca404466b822d1776337467482bb211108c601b8ced01c617c4118901100fa335c239822d19ba24041969068846317c461c8037128a33b400180e300ca337c118823719ae3374026911f1f421b9c2dd833f085e36fa61cc03719da3e6c808832b19ae08c466f49339ffe33722f8cced006e0194071800301860b246778fff19ba190c9798cdb2022335c14b8273132910a62388d531e850fd618c90050e321ddc28c8428806f336467680e307ea33bc01b8cdd201e01f47a68cd70876013c10d875b0be24c446758641087e1e1e2388ce8806f00dc6728ced0c860884071807d202210ec236847d99ae1d6c98843f599b233b4071893319ba088401b8ce50f0e336c03e901108e2335c14b8ce904e6193c4ca403799da08842f88ceb08fa33a423b8ce3079e112c2d282a701c63d34808803719ae1d6c0e083f48be333b4071907900fa4044674847319ae17c4672493380ca24cc67649459872) (ReplayFast.packedGroup 6 0x2dc66c80b319ca134c0d781c30106017c37587770dd21ecc2d480310c6617e48ef8c05238a33a424f8ff319cd05b60598ce509a601bc66881af0386020c02f86eb0eee1ba47d880b719b216a43af82031222004c0e08cdd084e335c21d80711e8e301205bc02f016e05b406891c319b905b605b8541005e16cc16082c70576336c6708cdd02da0eba2d9c0b7193915060598ce500de3344011802909a6132c6778ce90592422464480c2816f00bc05b82c704160c9c66f806f19a205149968c5688fb157c67540b7816e33b21d7c0b319ca01bc6688083035e03c40e186ed0a3233ac02f837f107a04ae2af8cd4816f33840b180b319ca01bc6688023005202dc164812b0637132c18bccad018504ae03780b302c602dc1648cfd0b3e33440d7808319ca017c0e1802300521ba437587610eee0c5c0618cad088e109c1e98ce71e6e0ed466d837b0c16428205bd22500fe16f43368108816702cc0378cd1025602dc66c847d180a31a4018802900de3344059831919c2070c831859f075e11f460284e50626150466e87e519d231ac489831b19b5150623e8c05075e418c2cf81c30062034410f843108760004370431ba1ba334c21880830635139615e82c319ba336c068821f122502de23e8c05075e418c059831300de334402f802f0b723f84990820b19de33b466e8cdb058e190c068823919c206cc05b911b07521cec995447da0c6167c059831300de3344017803719aa06ac2728ce10632336423e820b08e2004467444e588fa01bc668803719aa06ac1d78023005211c46118ce919da030c63582cb057a0b1c6778cdd04d6336223ec01b00f50ebe0378cd1003611f460283af00f511f6059831300de33440118029005e43f409f8c5519aa33bc4208cd9063233841658c0f018511367ff8cd8878301bc66880230052413c0768ce11ffe0c6466c42f18aca3352059c031016610c2169c03702863352002c21f106600140fe40b3887601bc668803117960f0467080b3016202d40d581af05a633546698cdd006e04140838c0505e2336410f8439089a16d487c828319dd11361698cdd038600c45e584390b3e16d41008cef0e32192482d42f1858e0bc2059c3c119c210ec0378cd1038600c40118029075e10e4602859f21fa04fc0a2909308de335466f8ce319d233b4466803d18d602cc66e83b10c9e08e466c86e5064e22821e0c43b00de33440e1802303660ebc60290fd027e424c2378cd519c633a467680b3007a31ac1698cdd0c9e08e442686e48763089c000875e875f00dc61042d380de334402f81c300620ebc15d82bd057233646708cdb036602141698fd318d633a4218846f08e243f460243af80de3344011802906730ce406142f18052008c061806f19a200bc5e581ab035e3354669908b020a16ec10640b780de334401480b719ba0bc466c82bb1ffe0ce660b80e9056d0c5e0178c4e816f02dc6698107020a00c45e582f106723362178c06f19a206cc0e1803106320b4c3ae83b485a73f6c81387e0816f01bc1d3824102c602dc66c82d319ce3d942fc89110e450b4e0378cd1036602dc66c831900be00c421c859f05a61f846778715080a1b041d78cd4816f070c0378cd10366017c12080b722361ecc0188c9b19de418c2cf85b321da33b467386430bf618b212ac6ed02db0c4c10740b78062326c67784d125ea339a037c031016e01bc21c8ce480df05b40378cef0592336412a82c519b607140e1801b017a0afc66e82af132207fa157c21f187109560b6806f19de0b2466c806101fe334c1658ce1058a336c1bf81c5057e337406882af0106070c01887111fb63f547e98255099e17e43fb40b782da01bc67782c919b20b1466d82bf19ba03441658ce101fe334c08181011796167c2da8ce519da088418b406f82da02dc66e82b90576336c66c82f10e2201bc2cf8fc311c231a4602406f85e21c440b680b719ba0aec66c806101fe334c15c8cdb038a0abc04181c318761b8c8318ce50fbe23840378c0485e303fc669816d016e337415e8ce10572336c1bf82bb19b207140e180311faa09542fc8c8c816f040c080803117960bc466c80b719ca0ce62dd8438816f03fc669816d05e233641638ce10582336c1bf82af01a2020c0e18339180a017426980b70d82113466f83c1076111361958134878708e4676433982da02f482b42f192220bc2197c0d10b523dac66b87c7121a33a2178c0d1038600c400d802f05e2133426984d1187633a46728ce70b3e10c49778c0d0876338c6028ced0c86421423e86d30e761f2417085f304e23fda178c06101a20abc07f8cd30106070c374873b05e233841978c05006e335437787ee865f0abc07f8cd30106070c018833919ca16a41974339887210c42cf831b88761b82178c0d104d633b2157c16d017a03fc66981c3004600a405881a9036233546709025006e23341638cef180a337466c821f0506339422687cc850718ac676416d8062008c01482af19b2030c062831b19de0f0c673833919ca139466a80eb120233740b68431087623e4676416d8052008c06184e519aa43e418d8cef1202337432484cd050603140b68ce1055e336407f8cd30106150417844e5867233941e18ce7063633bc01480230186031401885410c0e320c2728cdd0bf218dc218460781fe334c0d485410786))) (q (q (ReplayFast.packedGroup 6 0x189c0018fff0b8906a64238ce680eb33b40018065001601d40d48cdd044208b466c8cd7009a071c01a83d507c24c9a0d4c07519da000c0728fff11c2336203acced000606a466c807519ba03947ff40758352336403a803719aa080c67081ad078a095467484cd04250956073847100f9084e676864319d221344258fa6840733b43218003006e33541639301041633a425883271462133466f884d07963e9a0d4cced000631dc01b8cd5040602d40d681a919c2334c46f8390840733b40018c77006e33541018cdd01a2190c10987ef025e3384668826b18aa09461698cea84270184676800300ca002c39c87351fb642640ff918d19ce06fc66b83dd009a00d2101cced000631dc03280e52006305c66d82bd19c2080c18c80b719a1080e7e187150d82002c38983b519a60dec7c8412f81a200dc66a800b05ca1fbc1e5812f19c1080615384cb088e1694506878f0ee23f6c82241f9803e01ea0bbccd5035205dc66941ef809a01ea0e1c4cb087a0a6a0abc1c30576055c8bb41c399ba10e40e18ceb08be31ac01983cd07aa0f746718ce7099244844308cdb19de19243bf41c3a12631b46718439262600f40168ce719da05b466e82390c9e21d20b6cfff02af002c0748cd5186e055c66f832b027e3342097cfaf19bd0016153800b0da23f6c002904b21f904ae26a821f054e03442cf872719ce16bc67641058ae6166a067cc05016702cc05bc00b026502ce0678cd518d633a42b290fc816310ec22d903919c501be03492f319b61b343be800301863ffc1648cdd19de190c268862e80470afc806400b806201bc66880b319ca002c26784cb19ce33a424c856119aa138c63c8c40801701bc66880230052002c0618cad016202dc66a40b1816633940828cd912da00a401180b119de48fc66e812b006e30144c88250825702c4677810519b2008c01480b719aa00dc91f8c05043e337205bc00b016233bc18d8cfd020a33640598ce500de334402f81c3003606ac09f8fd3180a050c3b8832e816301bc668801b0162337405b8cd5027e3da460240b78016008c0588cdd0052443a058c0b319ca041466c85a9001633f405b806f19a2070c0118029122205b40d58cd5006e4224602890919d1002e05b810519b202cc672806f19a2070c058812b19de16a40058ce1057a0b0c66e8cdb12221f1c7e18ce90e321ddc88a88d9067102c605b810519b202cc672806f19a203c40588c6b01a233a466e83c1057e0ae40978cef19b61bc42d48c6e825702dc0828cd900de33440e180f105960b146708cdb03660c6480440b7816633940378cd10a3233ac2d980b319ca01bc668851919d60ebc0828cd9016633940f78ce1016e0af416182cb19ba336c6778085038a16a44889194816f02dc18d820119dd02de0378cd1020a3364095831303de33840598ce5016e334c02f81c30dc63f544c8820303f2244466e90dd077e336c1bd8fe304e20ba2101c10519b202dc66981c31226437466d412b81663394082812b19b107be0598ce500de33440828cd9063204ae095820319de0c6c4c881c3020a336401481ef0ebd080e095810519b202dc66980b319ca01bc668805f0386008c2d482011fa61d7c3b88fdb1222080c66e8013038240642138cd719d211248078c04840302cc672810519b216a43138031010a021c4678cdb19ce127c306920e8257041466c80b319ca00c40958085010e336c67382c5093e33bc30685c0825704ac66e80bd020a33640378cd100be070c00d8fd31fb6080467782c519b60abc8024201816633940e185a912220802095c10519b202cc672806f19a2017c0e182bf057233bc66d85a9010a3eb43f04105820a04ac15d8cdd01a201bc66882c719c206cc385412b820a0b0466d808503860aec66e80d100de334402f82c719c206cc374876101e200bc0958cd5078a09540d9812d076504ae0378cd101663394095851908f904ae08282bb19ba03440378cd1058e33840d982c119b602140e180f1005e0952082c0b719a6041c082806f19a2070c078802f179633f409582dd19de324c18d821306261bb40d98c7085bb04ac18b80b319ca01bc66880f1005e10b46028449193a167c21587731eb2082c18982dd19c20514603412b862e02cc672806f19a2146467584e519de10b4602813f0255139605b8cd3020e04140178bcb193110b60598ce519da2eec1718cdc875f06ac095431780de33440118029062d0ce66738f4119c50c6e0188085010e336c18d8ce6865f33ac39b807a8637182c24f416da1364b7c21640b7816e05b4677806f19a2008c01482bf067102de0378cd1016e336418d8319065d0c6e66e831b065f33840b688e286370cbc06880b719b201bc66881af010602cc672805f03860c6c37487e90ec21464675855f07660f1466a431b816633940378cd1004600a418d432f81a205b467780b719b201bc66880b319ca00c416582c519c2336c18c83af099e339c31c849e82db02dc66c806f19a206bc04180b319ca070c2d484d30a8216ec66e80d1065e05b4602831909ca33822ddc5410166339405b8cd90b5201bc66882b9057a336c67086cf063214640b68ceb0b6731ac2ae8ce88a8333f40598ce509a602dc66c85a900de33440d7808300be070c37486eb1f621ddc0b6854119ba24443ef8013025a10b22a0c06f19a2) (ReplayFast.packedGroup 6 0xb1c67080d1001e301400580b101661cd411a87ef19be33542b2901721f902ce04280d1001e301402e8c130ec502c61648cef058e33840078c0509a6339423480b319d901be4a282c119b60b24677804701a2003c6028ced0472190c0378cd7052602c42fc85fb0e72339c3688905210a338a037c047128a0b246778ced0c86003c6028239058e3384034800b038e01bc24a80b399c64214369873b0fde1d8a037c1c7008e003c6028239128a0b0466d82c919de02fc034800b19ce17ec037908519c6016c01a83d507b6339430b844f13b502c61528202808f33740238cec80e7338418c8c2a80c300f422a8874808f003c602800302da011c00185a30b4a33bc67282bf25b5011e0078c05008e01a466c8227108a011c030806b00d24d5a030c00f180a01a466c822700d6339403380b30016338495082b321fa01842658c3705e233a2023c003001e301402382270899011e0238cef0006003c602807302ee33642e282b50186033c15e8ce1016202dc66890fd03660c6462a83b08163003c0588c0482ef000c7ff40738006003c602807302db05b466c407583a20832039c04719de003c60282b52006336c0678fc31f7a1b340398ce509a60182039c00f180a2ef40078c0500e600f405b8ce321fa0f54235843480c3113c35f404780063d4a007c00f02ee3372007c00f00c2167c0238ce500ea33bc676800300ca002c0df8ce908ee030c67182c9058a0b2c2208cd919b6338483c8221035106fe007807519de33b400180650c9e074c01bc2c90185003e030859f008e339403a8cef19da000c032800b179602f407280e719ba33a42658447037e33642db800f045a08dc66b8cdf009a20a40e38325006a324c60583cd07c6338c2138ce70ee22f42007c06100ea33bc0df8cd90b6e16c467680e519ba039c674864f008e339422384cb006e33545e5800f19a228343c8873b0fde314c670400f837e336467680e519ba039c674864f008e339422384cb018a01842cf8063006e3354032800b035628343c787910f161dc439d842703861fbc00783d319c633843da8ce7009e073c88141bf808e339467680e719d2039466e80bd00060c541004061808e3394676800300c233640df80bd01ca039c18a8cdd040233a20dfcced00c201d4677800300ca06fc0e98f5319b9074e66c8ced000601940618ced0442011c67285a500ea33bc01b8cd5058a0b2c66d8ce11f863d843f741bf808e3394676806119b2169403a8cef00060194005817719ba193c1108ce908ee030c67182c50596110466d8ce120f206a667583f5190905de03a890319dd04be0278f4c80c301d4677803719aa0b247dc912110c244642588cdb003a335c7a68085008e33940318ced018a03940738cdd19d20a94139822d09964c2a023cced00ea33bc4818cdd00c2039c674864f025e335c116803719aa06a43c8873b0fde33840238329086d04be0238ced00ea33bc4818cdd00c2039c674864f017a013488c8cd9054e08840d487910e7604bc0bb8cd08353011c676807519de240c66e806101ce33a432780d1035210e2023cced00ea33bc4818cdd00c2039c674864f01a2000c032800b0b3e16e466c82a70442011c39c873d1fb61e4c0ff81bf0382335c026803503530f541ee8ce319ce114c42340478352336c03a8cef1206337467685b919b20884153859f00c2039c674864f01a200dc66a87ef025e0b846708cd104e20ca40e98cd7008e09420e9c04d1fd106a603a8cef1206337467685b919b20884153859f00c2039c674864f01a23f0c7ed8739126e04bc66b8cd1009a05de611807a80c301d4677890319ba33b4001803719aa019406182a305920b141658cd919b6338411081c500c2167c0ff8fdb0e720b7c3f78cd70c9e1e1c3734061806e335403a8cef059633840d682c519b602144818cdd19da0b2466c822100c20a8c068817719d2193c3f787350f6a1324657407599da000c032800b00ea167c2d185a119b233948908cdb02ee33a463584cd0c82074c66b804d038e446401a80bd079a0f541ee81a919c6339c21d877e83a733b403a85a119ca168c66c859f042602f40e9820c842733b403a859f0b4233940bb8ce90c82133463585a319b2448466d82b1000606a421d84df0f221cec7ff8cdd045a080e13982e08353213c03c417781ce10a203acced00ea05dc674847720f233ac0d48cd90406335c10d843e840705dc674807519ca134c676847719c611041e784270eea3ec40d48cd901ce01944868cdd2006336c4708fc2835306a4467807519ca134c676817719d211dc6718441079e109c3bb80e700c6000c01b8cd52242336c158820309621bac06889328407448466d8ced23f647dc66e829719ae08b41398992835301d467284d319da05dc674847719c611041e784270ee2018c3138003006e3354032800b0b8a06a402681c7006a15ec2de91c90d2633447d093211f4606ac66e8cdb19c2034460841a98c4e01d42e2817719d211dc0738065256a4bcc676817719d211dc3ad80e700063ffc48c417780ea339467682e319ba1ffc0bb8ceb00ea339467682e319ba111c3208c6b08f2338c0e187710f1e11fc0d441778406233c03a8ce519da111c3208c6b09a6018c001803710a61e3c3c9877108561464668817718ee1baa101c07519ca33b41718cdd01ca)) (q (ReplayFast.packedGroup 6 0x472316cd170cda4202315c25d0b0207621e4c1651fbe1cfc3a387510e060e141e48f968b671a6c29185b30d39183635686ab0fa9182e8b88fde8c0f18d484141cf8c6a1bf40e7934c8c07100c08245f392b6043c53545c581120a5a2e0c20d22420aec14b45bb80520472194c16524ea3e0419443e9883a4af2163c0d1058e0fa20c2c1850e021bfc3a18f83260e0c2a2d9c3470b5f46847c745ad92e604440878a868b5335ac9538dba837f0bdc0df45418cde0bfc95e4509a0f2131a272caed12a2045c52b4417882e145226fc3a30d4e245c99c44d58a0a44ac17244d3a2560c3a080c10102611346337866b0ce2075485082290b7d133e337866b0b7e0cc435b431b8af20c6a111c5d30445080611082008963111c40344ad873e380204dc4cd0135125630f8a40804f1614013442d8a72180a10fc21f08590f0e2a683c2846b198c11a432d8b720cb223fc553261107360e68784807300e46af447d8c32414a22fcf6d159511361dd925c88430854210443f85fe386a219c68b0b7d10b6167903a88530c5c284442787aa0f7c28a440d80ae3e4a202c54f0acd02b602b8035023a43d40f983ff01590fd6162860b21450fa63349006846b199c337823487c3153c30f84e3080612f21a9c2c704210d462b585cb0a4e0d4a17cc35107520be21eec6231e750f6e106911f0aee165a1e9c68b233a466c6ea82c910510d4e1a98f6e879b121c81884848797081c0ec42f985f20c7a1e1c53b0a2503de29d813301ee040c8f443c18d2249e417d83b923fd0ed62b89080876714c440243b18c4642ca1d7c52f17650e4633c90d687070ef437e4353a24e1e6a19cc5db03f63a82197c9270baa258a194c11703090c9e2c5914505c90c6e31a90830c2e187425643198d2241f218bc5370a5e14d45ac43158aa61442178c5d50b59048e02c850d1eda048a172c2f7061d0b861a182e085c7436418842e1867e0d04163807485bf38846e1813f18f507460e8886085bb186c79d41058c3204120e7c3a7039d0b4e26584da859b078c3dc874113ce162a112cd711c3a04dc6e04217844a085a165d2f716c20fac5c242c1821e04544aa42b785ee0d4a15ac403237d0ace2e590ca855f48fc35b429f9972129465b428399ea379213bc2770506278a14dd07508610a4e5398a6f07de29c2141c9e104ee0fa44eb427793a62782135c4cb1f7509564118111021e2a02128c49f097d08ee02b8053034908de12f9353112a48aa11ad075086908be30a9189053d089e11385c90ba6275a112c23b044a08ba113c9d90bbe27f2111c5cd0bb627fa005c00b23ce088c2f185d71771088e8f382271781085e11d822f0446085c63942278b0a479c89b421b8066099c13682c523a1084e48785988407187412f839f053d07fe0ff8ea71cf6086466741ff902a321c1198e5083fb103478f41d38ae24ada0e7c241070506fe0f0915c83530f5c24f41779b2e0e520b6c16d022204544a4416d92e2043c5424157822204544a04037811e01a401b400f801e348c68982731a3d05464c1810f153505262718f4a827704ec6a58dd902a2312209dc13b186205146c2413b827604e4652412b85f62ada008cddb002204ac6a18153187d04ae0a3813d185103463348671067d033e33b90d0816f01a400640b5822e468428240b388023562058c527245d01ce17a912c80df187412f861480d703840544047874219e483b4011989605240ae8c1c801f003c75882771cc5003e13c82751cb1002e5b988e9220e2e0a002c4b52239000605b8cd10002003c6028011000202dc0078c0509aa002c00280ee802343e4640400d838e302a005c001001e301405b8cd101d23202000c001001e301405b8cd103563354002c55f21f900060598ce9016201bc672806b008e004466c82a7001e301410f80d10016033c66d800119c600f422a80b50dca1b340068fbd03fa0c4c87780728003033c66d808d016201bc672806b008e004466c82a7001e301410f80d100ba0f540028fd3010e339c06182c519de04ac2cf8001087640a2095c01119b2306c467400580de33940028430819f02cc67480b100de3394023801119b20a9c0078c05043e034402e808512263f4c2cf86d1016a338c1ea8435000b003c60280470022336410f80b319d21b4405a8ce300de339421d846b000902d601e845514d102ce058806f19ca01ac023801119b20a9c0078c05043e034402e80b319da000c06182c519b6021405a8fd312261b442cf90850866338a05ac0b300de33940358ced0006030c1658ce10362239c66940b399da02cc6738cef00de3394023801119b20a9c0078c0501a2017432185a30c562b2467081ad0ec502ce0378ce5262600440378ce500d63f2402382cf19de02cc166800f180a002c05a909121fa04c43498c591ec902d6037902919c902ce037828319c902c60078c05016e43f462a8cef016e334405a806f19ca011c068800f2126338c0588ce908de0adc20284368163003c60280b500de3394023801119b2132422a8ce702564c4a037c00b026633440378ce9001e158415b406f808e004466c82a7001e301410f80d10892132c4c886be802325141648cef008e01bc67482c719c2003c602800b0f8e33940ab859f041204c466881b3002101be4a28047001e301403783c3059233bc37782c119b6) (ReplayFast.packedGroup 6 0x99c2c086b50c1e1a8c3ed47e98fb2187430387d508261db400587b307de38540b287e595ca1f8e35e8ace83af0b0c0eb86a30c3a1f6e3598f948fb32d5c35c8b548fab2dbc3e6c6b916e11ece5bc86b916ed075e16187b30d6a075a3d9c25d0f6619d435788d10f8f254c35e89648f671ecc33186b50c1d1ece12e86af11a218dc35d89528f2319bc35a86108f1702bc8b0805302091e1e181811c8f0b005c811477f8c6a4aa23bec3ef15f91dce1dd87638c721ada3adc22713b9147e30f8f4a87e3081c5d043cf98a204ca14fc29f18290b9e2b78a9685030f3c1f840c18c3a184205dc095050101a609682f50a3d019e2e791b680cb14a47b7402598b636bc0a38e26802f009400b80670ec601a403280bb01820b9c0f580208a1f355c29d866923d1019e3b983470a1e019c4728379131e0dba033c06900ca1d8c06080bb05de1dcc3ad806705b61df41bc877f102e30f490d853b1b611dfe05d877503791df63b1806900ca030405d82ef233200823b1c75b0d7621443be853d0ec51dbe31093488ec71e9c3b1876f0eb51df63b9834710751dde0d087e303391dd61d1862114a51dce3ad86bb0eb63e243b7c6bd123d1d9e4478ca08ec71aec3ad4761911e310c3afc14118bd1d6e3ad80c1017601a4032883505de206a3aec3ef06a11d6e46a834711761ae439988da8e7b15ac2e48588873709941cd43938ce60e4c7ca44b18962332c7158f2080ff19bc33586710b864b3c03f44b1998212c466141f78d0e04b40fb83208e7718d426047398c3e102c2a98f188e6f100c9aa4735820e4aca393c20f0e4715dc0e3859682ff47042ab86ab098d05ee0bd817f02fa35a20bdc00102f6343a390cb75177e42d45e3471d8e4e391a38acd2d030238d2389c0b900f11c2e38590ff23ba2ddc2f789fe8e171c2c5c18dcf14111c2e8ed91dd0bc2277a378c095000117c620c84150c3e37522dbc5b716121ae458545b78d761af45c145b1800a07ba2bdc4a9008610f41e781c30ece0fca095c12b02ee3e42123c24710d510ae5a086bd17810ea61cf8394866b0b4416d8a4c854b2c8c5a38b39162a256c088848f10110a0e35c8b3e84d714e42a6851684173cc428a41f18d72273a0adc2c90415053e2798b1a81e71ae457440f1959a2d2c1d48af8800b01347a680bd223200140e381f10ae24c9a006ccf5050633dc2548df0800b013443681c700ca0014001931f1e9a02f488c8693085600342bd931f009a3d3405e91190d2600140018065038e10ac23682a501e2217c19f86b523c503c60028003009a3d3405e9119054a03cc2d8931f0d2621b403281c7085611b4807800d01e20314809901108f211dc7f385b70e160cd4649810725561e9c2b391930a9e053c0ad8cf11a7e36dc6d38dad00c6132c0bf8fba82b7056c32783c5168e2c5442a8b39091e36720adccf302b637346d48d411b8e0604135414f9a8a36cc0a78dde8b6f01940268479000a000c0e38f3123d116c60268f4d017a44642d8857110bd16c60268f4d017a4464236800500ca071c001931f08561a4c09485bd0b621ad419f45b188f24c7c0268f4d017a446434990688af703ec2b881f088570bfc38a4335838e478c0f8428b93422a6a0adc05f00c63732079c43b08da11e4002828b02b611dc8088003054a0cd4079931f06261c2c09b8e071c8a38ec72081af0e250cd66fb814f1b710a96026931f0d2621b40e38065066a0034081872282b7404423b8d9f1ad20a946a586f102b63612152c1431b3d0a2e0028003009a21b40e3806503e216441fc9163020e4c7c7a680bd1d6a4462118ca09132e0b5c4e8413d967e2e245a5400588f211dc0268721000a36847938f4f029e391a002c04d038e07c409e82c91052071c43085b10b3e16dc807870b087611b423c8721000a1c74265804d10da019420182a5011a15ec2f88d4f1bea37446d5823101b21dbc36b842b19f60a2c024442b807e05fc87b42a5854a013405c8f4c854b0fe409e82c91052071c43085b1201e1c2c23684790e42001438e804d10da01948b188f710c216c42cf84cb00c610ec6fa8dd11b9215ec043823101b20a946d587711fa606c435a8de0827b01340e3931f085604f2385d18708061c2a38ec04d1e4636647a7814f1c7d1bee2669000827b4c641064005800a1c8423c90111ad604f4724457b87f2022c8b181071d69001621d846d08f21cd4002931d22321a4c390869b11d60de409b8d8888571a4c390847908da01348f186fb0b7a405435486230cda15ec289841a800b035c0d5805f038e4c847d0820b1f4647dc05e82a30592167c38e81431e463af47838f29099602141e2864918fe3f143b8827104ea10ac0028d3c8e6b1c8423b8727826e3682390d31f0e4203f417f81c7009a3d3405e91190e47439c0f84721809a1c847a6442b885608c428c8f248e4301340e3806501721c5238ec1431db91c568b181f08df71bec38547138a32309a385c04d10bd1bee8f1846d22d91bc6195931e8ddf15bc31480f4824b47b4092859a8bff1aac1dc92770bfe1ada376c39f04be3fb20bbc17707391ba67f586988dcb19e47fe46e385d23b12370c71d047d1b3e335866f0b7d1b3626191a909791b0608b84ef07de452a31bc3a30c6e257235fc1e10bc20ada323cf83111518de35e89828c630ef493e462f89ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f0c25284a31a491f0e77284a91a4d0a7e14f8cc7094612a460c47bf9a523bcc2538ee68f6f3e440d2420b8d96082a032c5b70d12355c0324305860a0a6a3d9c9670a4e25823d0cf3302e20c0c948420b8aa2134a00bc01704151c7e00b871e881b005c20642af802e0aba1f4c01707d1150600b8540815b005c0564213802e084a011c01700451e1600b8eb48edb005c487475b802e48fa39ec01722051c8600b8baa8d97005c98646c1802e36fa32fc017253918ce00b91628c4b005c8874617802e43ba2d9c0171199148600b909689df005c85840c3802e030a274c01709d100d600b80348597005c79841d78f9e1f0a032c80500ca2c2458185b703ae296c2908a5b12a6045c581867503ae0b2c2a783b115fe286490281e30f3e1d2491e83108597048452d8953022e2c0c0eb841315f60fbc165879b0f7a1cf458284ef160e1dfc31a8a191b2618fc8e3452195fe0e8452992050f3e1d2429093230c1228649698a9e8a4319d42a8848b15f62c1c277c2b116010b2e4a9811122662bfa032c0650b6e19d40eb86bd16ee259453b81170596153c1d88a2f16ce078c1bed20506ba3332165c0650d7a2ddc20982cb16ce259453b8117024206dc2948d8f0abe3592032c1d70b6e19d42a8837d09161af416586750aa2122c5b384ef0742294c03285290f361e543de87a10b661894517860915661a1c0968521083e4aac4ee912516f516ce33a8551091616cc5aa4609877249dc3028f8a8b674c8c5bf82b116dd169e437833e89ab1e1485344d3802e4c6a245c3b105ba009a219d0290b8d0e068648f84865313c408a84d324ad0b0e137822905861ada193c5230acd0c6e1d3867c83af075c402430f8c36181c81492aa83af16dc0eb87e506360c3c5848a7705ee2a8a187c7e90d7a286452d81e305ee045418787470f3a481457f431b902a19d404e8327161229dc18d8964864f13c419381650d7a296c57f88c324090c9e33a809d0d7a254a18dc35d036e0ca2149cf831e55075e40b88150fde0a4c0eb88050563123c19341d783ae2dfc35e8b0685271f643b681d70f660a4c5b78b7f0e161b2a149c7cd002e075c20987b307de0a4c0018721091e126c325864d0c7e3c3c76780231e250a4e1f78293091e195c867864522d50a4e35c8b8083af205c0eb8afd0b4e075e0eb82b106360a4c1f7838116de2db439e87bf0f3a1e9c291922f16c90e0614983ef03ae0ac40b184f10f4e148c4634293856213540eb82b106360a4c56c431b8d1219d42bc91d921d619ca158c1d7056218d42bc868f23b23e4487580310ce61264351860e85631f643b681d70016058c3d982b107de2dbc5bd831b23790ac615883ef02c61cf43e6831b8f6e3e0c278854483af075c33685b7213e0e0431a831b08650e0640b880503ae13b43f783ef07021fbc2db8b6f16f618cc2b5848a86a300bc96c429395c2197c56d41d783ae1aa414983510af2181c7b3861686a30a4c3448351169e2b645a685b314dd0d4640282930c120fbc360835116dd1b0630483ef0eb61b045b6475b8c121d6c2f082268eb7075c14986090cbe0fbc20987a71c2a148c0b28bf70f361ef439e855112c5197e1f78adf15ca2b8c92d873c8c130a4c57084d596d61a24304437d8d7a2dda149c1d70d4a1aa4149868f0af218d430386b71ece4d12149c7d903ae1db400584130f660fbc70a829316de2b940b2855112c90a4e3e683ef1c2a0df40b286b90aa2259a0ebc1d70526135440b46178cea1a243398635244e3a8c7c544d589aa20122d3c6bd16c1135626a881489174c8c24544d589120c9c3f7435196f61e9c2918bf70f361ef48de85cf0eb50c9e1f784f10f4e148c7c3429383ae3d9c955829285631ae45be42938eda1f6c5c18b7b16ee0b2c1a88b6683af075c8ab82b10b4e185c5a78ad916aa2d345148b5116a617242b584d50526078c08a83268c2f455c2d3861716d62d6c5b78b6d0cbe1b0639e87bf0f3a01945b24617a2ae185c3198adb16c22d7c515856b16b213cc3418a7105ee078c431463387de13545178b7b0f4e148c5fb879b0f7a44944ee44d58f4e148c5fb879b0f7a1cf45718a2d14ea078c08a84d48c2f1a245708b5d0c1329cc2d9c1150b65169e33a861d0c2a1abc2b483a3102e122e2458b6b16b62dbc5b2865f09de0e02245c7ef100a13c41f7838115ca2dec4b28a7716ce0bdc34186c087031f8c41985c910461af417b8a5a8563075c3ec915708261f5400587b30eda17e427883ef1d723854788848b06fa0dfc1c08f030d6a185c78d85690afe0ac47d984351e1a169c319933086fb0fbc5738ae306a22b720ebc24103ae19f41be86750d123e2c0ea86390c0a182413386af0ce60a141d182f3102e104c40a87ef0f8e1fdc40284f107de20d45728b0902ca0f1c70748359066172441148338d7a2c12411c56b1f661af43418afe86fb1f640eb87d506fa19f634791ce86fb104c00587b30eda13c41f78f031c2a1f6c1be4633a4b218ca1becae517062dec1be867d1fdd1f6e35c86bd1615075e12083a703ae1f6c33a86892666187430387f7102f2d5435e8afa8fef1fdc40acb6f100f1af458047f78fde1fdc402cb610d7a2bf23fbc4f10fee1af45728b7b14ee2d9c341856b05ee1b023fbcacf14b62c148198afe8fdf2ddc3f4c6bd16051f6e0eb87e90586) (ReplayFast.packedGroup 6 0x1df67788e990b4a3bfa070c5e90d2d005e78a84910816154c30f8e55252e014c00b93510152038424f8f728d0315bc95146598cb2140a304cf1508164d440f4801687672c8c5848b1507662ce2295c3eb0ef909465c8852b16c1053e55f814e833f1534059874f0802138c27a8567033e0942141c6bb050614bc9a74283850648d435d860900e60d6434086990fea1d0414189590666434a304c6bb00e60d6434086990fea1d0414189cd0c12288c92a90d28c130a0c4e6807306b21a0434c87f90ef61fd43a08b471022434c304914124862c8408581db0aaa4a7c78a83e7080e2c4c4708b069023273403986810d321fd43a08b3d21a60784921428390d61ae4039828306b21a0434c87f50e821aec40842838d760a0a474c2d1147d0a0e039868106b21a643fa874105061ae44e78a2524aa29aa141c28311cf19dc1d188e58c422202471c2d5143d238603884d708cd0a0e35d828300e61a041ac86990fea1ee489d81f103c22a3a1c0cb2307022c5246fc07d05b245cc970476d823604643b648db9e2a420408d811909221db246cc985101a077c505486b8d761ae4557481194d617cc8a046fb9022110c65446658222045449f460985ea4baa245c55709151346355860888ff036437d44218cca134206bc0d710d50fc62be83f086670d348a1423b8aea08ea080c33302010f6e27a847e8083010421042bb85760f6a06ac0d518250f8e1f18c468157187405548d185764cea435c4cb23e10b9e34182e68e6b1aec35c8b3f059a2e6a1b5c6b906d51a5e7748eef087a3be231dd0290979106e7e680590835142e3398fcd0a1649ca0a7c14f1631117e354867301f61cd2039c6b900e50ebe1d081a686e71a3c31d407380e6031c468407380e61aec063886b0a72236434a8373075e2cba039c0c70d761a5c22f8aaf164601cc59743af86b20eba46cc131204213dc8f448d5974a172c5d448d18d762aba31dc63b0b7d22ee2978535172121d60638ac30b962b1a425c48f20d9205620084c68d9f19c433586dd0d9d01fe332807e8d8b212c14c45ef81ba0a722adc5711185005600a855b196a114c65f45e99bae32942278eea8b3b3bb42278ca68493123c12480951a3914562f785e905c1103633b83198c3e3cd2170c6bb139d031e063881510d60b8431086c485c321d434a8815018e21ac17084070d2240bc206867106f20c647f283aa85c3101c95a85990b3a19b4354837905c214523fbc3a3019d0a9635d8ad484770ff49aa40d18d721fda063c0c70d76117a063c0c707721ae435d8697165e2b548d18b22818f031c34888150cee1a54001823b0bae0a9435b88950c4210742a0886101a122568178f9d03d613e47ab45eb8d2245ea152c5d7003e016c026917508721574240423b818e1a4440a86770d2a000c2b883cf047617ac152841d06f20cfc2a0886a854b40bc7ce84f90f0908ee34886b70c6a18c440a8571018e1a5400e801b03d2016c02682690b2a4d5409586a90d5608ec4838859054a148c2418428854b1ae435d82a4907b040c19f45eb8d2218848178f9d03d61b04103917a88bf266c2f58a6a818f031c43a40d186f20cf2063c81523e61a4433b8695000615c46ea92b51d0e1aa4355861f08be074c1fc87850d8203441de83b905d220f4137863301f6041c95f916106f223ac35c86bb173617cc06340d1902a19dc2b8800308be074c95a83f90f0a1a5427c810306f2034222fc815256a375430f85711d0e47cc95292b1112a0ef422f48a18ae2466c1ea9282912b20546ea861f256a4ac495285711d0e47cc93e845f84d2117a435c6bb117617a4435445f902a15c474391f31baa1aac93b88950c3e4ad434a853f0852453422f8d77191e395c1198115114217a44ea48cda05e13e2463c6910bfe1adc164834490eb1aec43a85eb0bb22d0a109c1190236084a41dc3ff107510362b892b50b2a3a2420648c388164d5245dc86b0bde273a450c9ef0bde2d8244ac8950bd217ac4c389db049226ca44ac8950bde2dfc5728249145d22567e58994911f0454666920490eb21d44e743e98c420fa2170c6670cde19b433b82e090eb17444e5486d857603b417545d78bae1a548f089dd0bb22dea2ebc5ef0bd2175c5014005800a1662206c67700061654354840c90d726fc2f58b08907715c4208883a90c71a5447548498036104442492230cee000c2ca866d0cce103242fc44f088e30c2429d12110c21842428c0030c661db42ca484f88da16c48cd484da17e3e647a6484ba46e0a72424c0030b3a165c208876c839719bc0e5484583de45342ce41cb8396165a420c56f01e920f610383f11e72076241dc67905961e1241ad1d90ce50016002848090670ef406143b7876e030a2d3c2fb0b4d208e17d92070b4f169c645440d881a145240bc86f1c09205634a88058fd204f62ee86bb02790dae35d8a6a86cb0dac1b28a6a8fef1aec4ad47c38f863f7a3f7c2fb07720d144378133073a00bc8c947e98d721aec59f47e585f60e8493c83b90fc721bc1a247db840e47323ecc63b01851f5636086728f9f13c497d8fde8f671ecc4af44338866420a3e6d1f90689105e7998171267a105a3d0c691077249e43d086fc8f8f14ec3d347c382ca4be22ffc63d0d6d144e1658512853f1a442ff40698d0e0d34034400d801a0a7c0a287bf8f7e)) (q (ReplayFast.packedGroup 6 0xe24964452f86d60344152852f14fd142e35d86b916460fec4ed450389c6153c2008539118209ac2b392291f4a12fa1abc5850d7602ac34a837103da1ae4141854123ee21ac4e783571685105e3ce80b0870319b44f040ab83b202ac3f442cd817a0a3e4c988330df902ae43180aa83e30fbc28141778a6a276a055c1f1070202ac285869107721bf433c82fb082e05dc1478673267a38120bbc3b90d220bec27b8f33059a05da20bc50b0d2215341dc86fd05f6076420b9261059b322c16287ee81571ae435d850b018e02ac5cd8a6b059a1fd42d3c91319910e0628586b90d76031c8bc83fb070116660878fde8a5f043c297867f0c1507c635d81f10a16031c15286b914d607847ee87450f7a162c32989130dd1142e1b486bb0a1515063bf89108a1714142f28695151e07841b88e6a8a0b1aec0f844d3818e24621bec11506f90d062c28340862b102c18a43cb8afa0f2a1f1c66d07c512e634887e4871b0e343c84465857a472a1d9c2fd0a8102ae055801b003e01bc3378171218101be24c806e874f0784507434187d60192163c6b902d909ce17d928f21cd07660ec85711d0e076413989df0a121a4c2b8869523e60de416386950d721aec5cd934f0b6e0a944e7859914d50b1e17d83b90b4e4d0a139c69511d607646ea86ab23e6142434980730d2a0ba41bc8e6b1d9249bc3b18eb704e612e403981d9256a0f9c66487f50f2e1ae435d85831ede2cba132c3a124ed076643181d8842719dc30c8ef483b3099428486950aa21a440ec8213080e14e41d588c106860de433882c706820834015894484270fec8f9850900e619dc66487f30a0a1ae417686bb22f20a940a78a6b040b1a045a141d984ca14248f983b3074e148c90b82130aa21a443fb86770a0a1d8c20883ff0e421b04017857703b2142c4e58f91040a06ec3bb84d2874f142413291f3076615443fb86770a0a1a440398cc90fea1d4c232877b0bfe0e9c35c82ed0d760a945cd922114d51dee05f821288cb01cc66487f90ef61fd48f986770a1214141f386b905da1aec8bc82a5269e2ce42328b4305ee13cc86d43b380e61a5421483b2872f0bec3f1839688cb29842328a5a84cb218c48982650a1201cc33b85050d721aec8bc82a514d617cc30545058d220bec1dc86fd118e205c1e742658a121a444f18677221204142b9841107fe1b0433982cb12a20974132446594d629742328a6682af14145fb815693c701cc43183fb0d72034435d8b2313b629aa4f0d09f0c1d1ede29c89848edb19b43b691528237155400d811b0f6d049607d81248b330bdc1b143cb85fa0f2a109c5990cda084c8a9433b946e0cea4efc4072569276e08b865523ca1a624ecc6211ba91b1e363869893af045c97d8bc28907159471a422f873e097c117438b8d5a0a82132c6190ae6442433b90d7074a47d413282cb09050426132838b021200d23e6c7cd2321274e89092b88a1347cc141444381de15742214335877217fa118c33504610ece66487f50f2e1aec35c83b284db38a4284426784ce09b24e5c691079e030c1de88c6805300a401684f8931f1b2c4b085210809142635686ab2026142214ed013201e0a7242ac8550d7a21da241c4830ce510ce2bc8432866b0cd45a58335131d184e4c9861293432c5c5a4848f1675265e1fe91be932718e4061499193ca17845c641d583aa0b0a0ebc48f03ad263e16a8a2685e309042449040833f14e40cf41d7a2ce075c178498792e62b324c2c4e90acd25ce35e8ab08e4f1864393497194121af44e8496d880e11f2488c635269a4b2412c83be8d931b2417c44b19dfa244425849618d963d424afcad70d7a2be24add25f0a051bee7778ee90df61a5a442c8851719185630a860f0c7244324acc691067f04cc19f4951a3ea0f5c820400199fe34240004949a35646ba4a2c4e909a52506797874c8ec73ce40fa86b684cf099c7bb8762927f126430a49378d7a289a499d21b1ac2316c09c8dae8a6304dc62145279f9a3192241c6b10932183a221c4830885094612885270a622d9a48fc06b09790a9635c82a492332b0c2e88ac092271ae435d852f165d240e30d8f348dcb186c3724901a66e30d245dc05900a2243a43bc8bb10ed15fe6598f0308aa3c1222bc457120630d222dc45b08c23c0210dc57f04362402487c4e302bb186c7a5415982b2057471a4901892e4162442c3ef17391c5e14b82a10c3a31720a0cde9087a37ba070c0e1120205022d4d2230d523952275c4eb0acd110e221806488b3391c2248e3e88af16a40a59334888732ec22c84570e2d06360c684431e1604dc44244438272243c221491188aa11247664885a37630c243fc87f110a362a221cd650886359a487c14b027e351c2218d48921b00c420c46c39c721b0c65e4903a54e313247bc8f71df523e64868c7a831b063447c890e8ebf01cc48141419e161d7c0a0890f9e12311218ac31509220b2a2d2c4370029168e8148014828f154c2624145828a3a540a38dc2828b05740a28dc48b4316842d185a51de1168674785a11d31243674784491d25242602c8418920f16e421b49059ede28fa481d1e1170512c664a843d192d005600a84b09203051447c818c8ebf1d7c0c648f988aa110c6f5471788b21c5a47bcd0d1951238630f86e48bd317a46548ef908923bba408c2bf0c79) (ReplayFast.packedGroup 6 0x55e5ea86ae816b07b41748e628077103401d89c106ca46fc1f38e870cce19b43108dd523e6211420e86771fea02d410b812702ae1a742f4853f08521d7c77d415784aa251c0b6862906f21a6c29181570baa079446888611cf6333c1158ede83cb07fc408802082af09544a3816d038219940ab879b0f8a1af417389c4838324a4087899e816b3a1c33380b5250e0de205ace870cce18846ea85690d3a277201dc03b073e103201dc6770c423a1c6ea91bf046a27041b2812107ce199c33691f3108a085c1898127060e1a6c291803b063207dc0e085db13de26ec49780b5134907065cc8af7152a02d44be403b8c4237548f9841d0b0a35c461a82191ae230d401d82711b321b146ba81c103ca1c247de87df200a36941148d78843308ac10c8d81057635d218cc3190bda17541978b5f15c602d453a43198632249c4cd89eb0ba62752493c9270ba624b24cdc0b512e31af44cd43199366174c4dc4307824e27041b28121237e3a1c2b486211baa19dc1bc8d890a7e10a41838318842f4c3c1b78283042e1a744b849dd93820d9409091bf0a7e10a418382c71b450c1e1f3827100e61ddc31b85b70ba63d545ce8a9b175a0c1c05a49d38d7a2eb238fc6170e3e1ada4e5d0f3153527062ab87f685e349d439f8f830ea242741788386936f13c408b92468eef1ddc5a246598b1a1e7432c46478c8e1cfa4d5d203241919064a6811715710a9e2868aca80830a9c13c808100c6132c7ec84d70081050632089ab028237e24d5c441088e379a320cdef1bd6114c6f143cd8a7a138c1e64459803a417a227c4590c82113c2238c628c8338ec2308c60882b0064016841489b7190426d49a9894a34b24d1c823142112de99f89a3152612dc50849a394022a4c524499d932e07621b0c12706c229444ce4361824e0d841a689aa92cb1af452d49118d7a07da414c40f020a4aba0fbc1f70b6d16be205847c845f18842b9822f02090c862b8868b250620a41648431233907de53b92cd03ee2b9434489dd16120f8c5b783211aae2d82190c4f30a52495c1be879503ba3e0c51789110a8907de4ee85af156629dc344834d05ee0dec032867512ca1cfc3a5832116f60c141f181f723350c860fd8685064204b41f14965869a4bb45b08e691fbe28bc087876f12c916be2d788bb16c116be53b8115024e2dbc2d7852907c522ee3468d5687c70f8c57f423d8baa0b540fd823d24a91d9616880928e9f0bec4e983968e270b5404945f18d2615c411d855b26aa103c94187650be1024e0ee80928c570ee435b43e38d7a2d9a146c1e125c5065631880c28167006438940378a72153433c84010e9e138c202819f0166407c4878671117642540ca83a501ba0a5414682cb07c600dc315499583d2079c01a445988b2319a4c6c1271351211e251884707a242da03fc2c92676324c192807e901b069c0d180f9262d15de372880d14ca0774510428b88ae019414585df0aee24ba4bfc3791cd52566044808f098525161b4813c9257187c88b491f83be26ba182c3050861246629c80b2902b138c40a41a1817a0efa054c4bf212a406c0d080a885a710f416948e3871e43aa40bc3511ead15fe2bf82db05aa28722bfca3b05a22c8a148c29105d1116e2bf845b1962114c655457788ae177c2bb428b851627a22bbc9f9139e205c4f742d78aee26344e282d713e515de2bb88e3165d10ce31a84328563270c4e489c1139a0ac44e3490d80362432113d0550931088e11385ed0446179c5dc42278446089c50148e9857a3e2a2bbc2db11d114061a98fb91f1510d66b48c63027236e2213c42708690bfe00d82ff208d0d9620591be858f0b1c2d6428b939224ac4db850113ed096e2bb85ef1181092e12d83ca82f70d9414540018002092c21e817b1c0e05ec6818d5a8d8b3dec4308f8a8aef18842bb81e70b3517be3368917059514962f786c4860f108c1f38ff50a4a0c1c73a48538fd22a2241ec675013918ee41e8672896318ec2584127868e049c47547b78a9a1eda106c68d2401071e0e3885280eb08341a8807487fb0ff420786c08e7b1cf4261491182c623661cf9278906724c42e7897e904728f408b893c902f14044dd4367902e0d841b38a62902f271c1ae89a2874f205c1d38994902f077c0f189a4867f41f47cf833e8ec30d1c3b04427a4e2109a17ec02f05fa25623fcc10f12791f961e78f7d02651f8e93883da8f23415424e477b8a7202cc45d81488eef1af45e245258a4a453a19ac2fb0ec60e7c94a833480d7014c03545c58d2217123b1c2fb07724292390c553123e051a373c6910772208a372c58511b11a0616c86e70cff039c263411b814a046a329c3ed07d62c322e3c4310b8d18be2908f508b8b0ee4903452f811a17120a4c74f0c5e02ca09ec13d0d0204f429186530506186c1ab852f029219fa340c4e30f4519fe3d1813c8ca70fec09e452f827a148c2024149880202cc0c98148827b14bc34a8377027a3bea297c55f0d2a0ddc09e852f04da04d471a8ca9027e377209ec6950b0a04f2297c69506ee0a0c30d83570aae14ba307c1371bb9182e30d8f510c1e4164050871e892f125c01a45e588ea3bea297cbf50d5d142e019921c86af0da4039886b06d60bd41ab82830c3617e429780d10d721aec2a7850b0cf21b948598b9b03c60acc5a191812696))) (q (q (ReplayFast.packedGroup 6 0x3d946fd9093053600b490f8021064643ac3ec80090aba116c0d89165051506c615883c7126506b6344923b00ca355c7c4869b0cea0cb403f83250aba06b400d82ff00f600520d6c52709f207e400a40298d1248ec6ab8f890cea15c426080290be206b495a88a11eda0c9429341ada05e3e7427c843100fe4a0a027c5711baa060c44a4029898218d42b886310d1248ec6ab8f890d3619d4743862122da424c450807f00520f64914804f12c105161dc82fb049e231c37e863d10de02f4162814483271a1c4db418f8d1214fa0c4c6690ce213dc19f4137826e31120c1d1050b2d060617d87cc80c30dc4030417d8c8229520b4c211224249820aecf9d1fd247d20a9c16505e105161db926080c301840034143929626044bd894d268e24c2097c91f158904ae0c487030e61047e8ac92048203230c20584910ed903fe07f923d024e0da46a689ae81ff48f41a6835906aa269a07ec453185903ae16c880c81bb180c0ec40db89ce3e6206bc05101f2063c08e40d592ea108c4b340bf8066007c0f940b9a32e269204dd16d1baa0f4c02d90368133026435c80990fd20de4475809b074e07b4735409b900a0266174823103da12dc475919e812f06c460840918f0a1b72036c02103a201b40488ccf045639ea048c239045a31d2036cedf193e08cc732400f800602240469123001e21ea030c2530ef901761d18a4e809f156414a404b9656173c5944045a152060a01cc4bf20361c3a003c0071d26013c2b08e208027048408e80fd0a21001e0038013009e06f471040138026013c71081931ae600e463d81530abe3a5201cd0130027001c0098e8d025e013c710855f012231ea009c007002610ec22a807d18f5004e68a804f1c42004c01c8045017e472a022c04f1c4201b463d84a9008a09c483d86df0f261fc2022c04f1c421194745806d18f601740668081000e01140bc88d30daa0bac15182b90f6a06cc0d88dc31c1603fc09590de808b013c8338e208073004c63d8e851a2a00e425486d90f021e3c3eb890b013609c413a8e4d1d3239fc0e483f5058a09a474885f90925004e68a84a90086018400c804d009639346b98e970b0e011404b8e85043a242c38686d900264b0204bc4a90086013c710806d012e0264747876b08e60fdc27e8e94813312a4066918a812f013c710841f0af61d6c2d0406d899a1d6c74c404f800e0efc63d804f1b8604dc7ae8d7280c3001c7a6404f877e31ec003905702650116003807c807f12a44b788d2800f035c02780b91c42001c06d8d15007e05f40c08e0b1ae605a40258786807f00fc74680eb1d26036c0228d14809f00fc746800701723884080830701d63a4c062817901ae039406d8e851a2a12a446986db0dbe1c1c3c9809b1d321ad474583c5037100fe00380b91c42040418380eb1d2603140368c7b01ca036c0278e851a2a020406e8e95212611e474780630996047c0a181451ae6067401f8099012e1b5406a87b51d160aac030414588f245ca0a1c0b91c4201b463d804f01b6345406e8e95023e11e484980e5000e19bc335830702863a5c2e1823512c5050e7428e211ff63a2a08fc17902fa06047058d730a1a421a080c1ad03563a2c0808dc281bb02e471080070cde19ac5f38143079e370a036c06d01af02e4003866f0cd62f9c1e782de8173001c337866b17ce038c63d83cf0abe051204cc0070cde19ac33880bd17ce09c413a83931cfd018635a8e98800f001c63d806101233a540a281530431001e06d80e31a2a38840038179030205f41148d72800f036c68a80eb1d26001c7468045895203947428307018a234c36f8793065e1382003c0071d1e0f542368430800f036c68a80611d2a03ac74980451d1a05740758e930996038c71080db1a2a018474a830701ae1e3c3c687710dae21e46b98091000e109428c82e68123036c68a80e301ba3882022c0e31c42036c68a830701d63a4c06284a90086035c3c7878d0ee21dac36b918f0502011404c8dc309f635cc0bc811e80c303ac74980c500c23a3c03184cb0122345405c80e51d0a085c74684a9043e3a2c74b864f05a61e3c3b881c3046b1ad42d0421f81c638840728e8501020c1c0758e93018a0aa40d6832f1fe1085e71480b9817202f404882171c4218947428c7b1a2a0c1c01c80b9017a085c71086251d0a1e3c0758e9300c23a3c26583070631085e1df8c7a82bb128425291871d2103760628879046a0262048c0db01ba024206ac3c5117a0352048ce21057631ea030c30701d63a4c8498e8d1d2e024468a80db01be31ec40d8e85210a193c36980610f923a44989859f00e617da048cbe71d2e424c746830701d63a4c06284a9059e3a1407480e518f6085c0ae8e9901221ac4721415d899a136a048ce8d01d63a4c2548091060e03145f385b502ba31f474842179c421e3436b821f042d057684f815d24510b3e0758e9301223a5c18382cf0c9e07dc239855f01dd00e63688038877f01b40da82ba865f193c74b421f80da0d0c16f4039843e00e218cca0d1d2d0c1e0758e93060e3a5422e8e96860f03ac74983071d2e114c8498e8c860f10ec0758e9311f23a3c21e914d1d190b9e1a18dc281d7039c63d80eb1c420aee16f814b043108d66b9817902fa08a699e8e0a84330d0c6b9421790f235ca0adc72302b507fe34483bf0d6d) (ReplayFast.packedGroup 6 0x3740d381d90aea127c1f0427f8b3e07ec0e38375000d09f612486b90d7a2cea131c677227e013a124c733100d08ae0a282198ae60bc20fec68905fa1b1419d41d58d7a2cca0dcc6bd164d05d635e89c682631af459a40f18bda08aa060c3a114a500fe6fd807d01c6039c77c82d91a5a3bbc2659173229a362477486970e2a00fa017c68f0d121ddc348867b0cce19ac05c8999159a2eb40fd82f506e20d2c1a993211f72083c1d480c1005e00cc0788af9178e05d40988439063a3844759856f1ba63b843a6851b0fcd05f6921817d0431069e49581d8832331cc73c84491ced061e35e8b1a8257173c91840f983ba4ab2066d0d314fa252c5468a590492284202cc6910cc20a0c3448377013a153c8c18667080a256435881350c16184407c84c7029a143402c818f092a475406640f9833602840c884b501864894131808e80df1aac25d90cd034e03e41534045808a1aec03740a78ce20bcc185810b07b607f432f408785f60994799839c810b15c410483728107078405c4081824219e499c406f808a1ae446b4045808a021c037810f110501be02280870106020446b812b008a20dc037885d0102021416a827c808b011403786bd10e5011604381b7010e020c04081870e021d0c05380451062021c199882c814f020404282d10372029c13e41b9836e021a053c0870e621c0c0418081030d011635e80451126077405c40459126049c0438083010206dc0878044810f029c1fa881280df0c0c33a80a70106021c13f81b90a9a3d24859834703aa1ec42a38821111a22c4087806e83ab09fc0dc83030cea153485980a701060204382875907b207543c483d510150756041808107aa203a0dcc083010e0fdc38086ff0e863e0c3a8854706061a2433a80a71042232c44688f10f12045c4589113073e226c22683c124f249dc1dc876305f6061479981d5037216d403f43f7814e020c040841d07ee208444690ab11e1107605380830102204c44190ab11890fde053808301020f544058819022a42f4294881c87eb1af441243d991061e2445343d5836e061a1aec67711c9029e053830391ba1af449041b98d1a1d3a08dd0c10606085a053c11b0746029a08dc73323fa046c05383a101fe0f540dc835d115e14b445543d58106021c43388570f121d5c3d790ad10d10d760dc902b074222ac45780830102233c21b84231a6e064470b41b98106020404287890ff61d540ee872f037242bc41b411b8a4614ec05383a106ba046c444435da3fa03fc08a90bd00de22c208dc083010a231443288ad06ba1fec0ee883e814f09fc529406fa1861e2201ac66d09ee13d412e806f023600d2047c5570c36225c26380a7011d0f4e5e98bcf0c922f5a1e6cd7b1b9604e464843c5803216ea1dfc94908690976019861d0b0209721dbc08d127d097612e893e866f0cdc232814c83ab18ac0ea408f811e125a1d5c61d26910e9e4fd89f1137a1f3c4d34393928622940ef811086d31fe4508411f8a9e047c30f823285334c848fd829886b704848098a8310190d6609090f5013a40ba1aad14d22e6145a186c1e107de0c343a287470f7a19621a6d01310060a821a5c1fb0696001a1a2c2d501750abe2d982ae867f18dc1388bc7171a0b3c5db828b1ea90cd643a85dd09a504b609685dd066a21d2096c33f09a604b45d1433f8b9617442698335825a2352197c30b21a50afe15f88e8865b193405c4325856207dc16a92c48647252423084530a6230b2190cdb518be04e46b243198ec21d9a183d0d300e644ea17fc02b003207aa009c40b002e18b402b80130a2d0bc634683a107721dcc93281c31e6605a2175c07118e601ec03e914d003e039c7388e79087a10c473b41c183c24a4a088c1c10222045449242e592860fac1f68969021e29e2162c0bd077a0a3c46342b58216143a08fc899056a404417240b9939e0b1408f89ad134a02e417a836f13e63d2489689ee85cf480c24d423d869608f2172c91507990b861ad8764844710ec111425b880e096a08dc3a302350b7e152895e85a715f43ed42cf86d62a6a084c65f02110aee355845e857310ec37d41ad8c3e21320c2c6910fdd047e08f89ef0f8e0ae208fc9a50d2206e449789f9024e273c08b829f13760bec1dc86fd13e61aec50481b70a52061432a811f02c604a493088d9068a448430081ac853f045c27887c2837306e47c482b883730dbc4d282bb13de0d1c1708a090cea15440dc89f3234626ec1d084d10d5d06e6503855113e648148d1912d0f3626ec32d87d3053e06e2162c6bb14110aee45d837885730b8450442b1922226fa12cc2fb046d026e190823b1f3a1884911809a83ff18d49a5877f04b207fa154c68906690a8e1fc916c8517123c0b28fdf0e7e3e0c2a342818ae6186400f8411122e041424c861484eb49545044253a26a33e48a842359b4211546c8423385b201f48a6867e84570b540ee86e1251108a61b281d8843f1ba415240cd8b2e026201fc0cd007d08761ab87e884330c4417281271539085e4c984d4825f04bc5094211974e019c4fa41f9a10207620f9c3790b890746470855309be18220e1d26507720bec60481030bd506e61d090348367153c1d841b1880e15341d5853900ae004a0d6c2e90d1219d41e78f89005207b46ab923b00ca18c434d85230c6a06b43f791cd2506)) (q (ReplayFast.packedGroup 6 0x1d041528fdd03b6166c1f380cd138202dc3cb81070d72241451d410783ba1412079c36b00921fd43a08127020e07640ed8fdd01e5041e1b5812700921fd43a081d903b63f7405b80050f2e1ae45768af11ee207da066c0b706d601243fa8741024e041c0ec81db0199041e05b8005062e01243fa836b016e041c3a981250276061c17b86b913de077451d840d0c6204e40ca418795da1af4568413b8d7223ca092c61f0ae2041c0ed859b081e0f9c4ce836b00921fd43cb80c7024e276c09241398d96028c0e7860c824b15c433b84ff1ede13b440f8784820f02dc1b5812700921fd43a080cd9fba0c4435c84e4816f01243fa874106d615c40fc8127015f076c7ee82a4812f3e744664005800a1a541bc409183de45342cd407f8c6a18642b882fb13c2439a031d2bb072d01360f490c503b1012606381270b4d011630f916e80870ee417d8c8b25760cac1d08bb5118e3ccc2dc807e807b19dc0924023808a1372007c0450dd500162b885850d26167c09383130876480c00280c7001e008c992859508fa455401e9147009a001c8cd922d04620a4475f8ea91d861f841e887110e321da43e585f5103611c402487bf1a42010c1f9404d8ae2008c2ca8005001e4c9423e803d228e455406392030876161409382070b6208c414881eb1d7e3aa464880531532348402682e71d8501362538e030a962e2c5c6871315d500f62b880230b2a4c9423e86ab24dd008e349869d0d26003c2c98263000a003c001802307f2102436090e70b260b4c428810304e6101c1fc80050006102436086930cee15c401182d3018e003c093884f23c6473410490e70b262144081863b01f6480c04b863508ea482409d8337029a239c1e685250b5a193c19f40238d26003c42783f9000a000c20486c121ce15c433b846b012e02dc9a0400f800a000c2b886770d264ad46ea81d31d0e47cc1fc86ab0d821e14007846b08da025c319820707960cf493781f4801f001400192b51baa0fe433b857103a61e1436086ab23e63a1c4ef9155018e480c349812705a647343198f75020e03ec15d879124da02bc066800f146a292c49e89a3148a0a2c50b400f87ce049c2d68d6f03ba0e9a002d2030ae219dc3498127000a008c16991cd007a01348aa92b51baa074c4ef8e8707f21aac7ba800f0c661b043c2810701f60aec9368d89015e1e4406691ad104501360118127000a0134031840708ea1794350809111fa14a447a4091824e008c026800500c610241fc8571239a16c465482d30cee1a4c31981390f09018e2b891cd024e4c944368f8904623b22026c571004647342d8803d024e3bbc2428063090100f6011818723e5008e01e85710cee1a4c21785b9087e008c30c910923e625b44ca804e8047049c002803d240648b477b80231df216e42b8804d08d611cc9928ee9094645544f282e9103501360938005007a480c9168ef700463be434985710cee16e421f86a1009a0fa404489a911dd0136026846d007a16e40028407024e3bec35082e9103627d429489f0809b1a840938005007a480c9168ef700463be42dc842f0ae219dc34992b51dd2121c251804d11de1b049a040238b72480c21d85710b0a11bc23884690d4232a495a93251dd23c746968e03094e206c4778022807b001409392030ae21a4c2df91e307e20824048922d007a11bc23486a1256a4c944368f1d1eea456c8f58a4a8123480c0dc403d9df210bc2b885bf240648b4048846b08da00f2048cef7240615c49928ee91eea128c8f59155171500f62b885bf0cee1a842438409007a02443198097820603ec008403d811a47ac48d4005807a15c40d39203024e473477789131df6061c03193251dd200144368f1d1eea456c6968f9d093a3bdc35c84a71465018e09385b1195211d42c98ef900c626ac77b406381a6132c031843b0b3e049c998877103aa0bec1d984210662022c75b8ee3012e384a0eac4070ae219dc34990e70a4e04e60938138830f049c2b891cd0b6232a410482d30cee1a4c30c910908fa060c15180910c6604e608180fb1bba04e46c4403d824e480c21781871df2244c21d8585024e3bec235847308fa3ba4654849d007a034c77b86b9108d06e67b38728830f11bc4898efa804b30f4012418587de078407f830d0cb619742c6921103e105d68fb8298826307741a2408398ba0d44137407d80fa020c0ea818680fb4b3401481870262061c0ba827d030e083421d8437259a06e413e8071030e174c1b386890876108c6618e2305b231e403e917303de453403d87ff023e02f4082801d00360b542ff82c31f820612161c68904fa0b0c7c88297000206744bb89390e26253a16ac27d14c60b6c16a8ed4841b061c96683670d1219d40fe820d077a01d4003827d087610dc1b38175026210ec03882f1084606e2178cca303de1ffc73382151d81061e0c38abd15164b4429d8b9f25aa2e520c3c9f915161a2459c8187148607745cf837d1aae2e520c3c27d01062ebc4fc807101fe2a2c5cf852d030e2bd401482a8830f0bdc8d18b950ede25e40db810f0dea0c2a041c18705e22a2c179827d0f8e2e542998083154d0bce093834915790bc635e818685ab135c53d41879672271c3e38a6304fa061c0f0898d2499070603885e708ce07043bc427d84fa0b445db873303ed0b4635d8b3881bb) (ReplayFast.packedGroup 6 0x33e2b9825d09be144a031c1f712ca1aac35480650c320d8406781f7122228645838063159e1c4c15840638b6e1a2403286190d561aa40678b370d121aac93782fb0772018a026c04d0cee005c34881f903ce0b2c91187d481a3240442f8d9481631a543b18098814b0c041cd40978112027c052811b02de085a00bc0170092244c3fa81430b061e5c7c7811506d5005e4f18017012e1544141805d0d2a20aa04bc551050601742a087f70d2a0cd443e834f06ee04d40968bd880e7154434f40178d720b4400b82830022034435c858300e602c433b8573012e1a540bd917901ba041412883e70d8d02c62c1801701621fa2068c0170b06034435c80b18d2a0dac0bd896b027a1aec5cd886b162a493c89580b081a3278c00b82830123084c3f4401793c601243fa87a9002e0e8493c81630d72050c2a28f7f09e22e4200bc36b0d72005c04880af80921fd43a08127015e0762048c69505be005c002917900921fd43a087f3024e278c0088fdf1fba042c0ed882901221aec176814f040902468848677051e15cc10d81bb01421b0441a819c802f01243fa80c7024e005a02cc6310c46065436580a3211e2582017c34b16850046008802f0d12216a017c36b002300bc09286910d1e1a2433d86610022034409b809105ba14d402c813903b601cc08283e702761fd43cb8bf702871ae4168413b86da1a6209cc5d710d60d3c10f40598cc2240c30d8667080624ac271890f035a065c02c413781a20044348894525ce0044092869101a2251435d8989155103561b189c881a30344008802f024a1a443478661026e221c05581db01a904de0688011024a1a4434786bb0aee035635d80d5026e2a84552875d155504de35d834f05ea48e415987471622105c04940d59552262459440d1802200bc344867b0cc218640ec81db01223bd406886b9054a05ec03986e881a30fec008409180220494344869101a21ae435d83fb10d6045c0bd912f167100463448011005e04dc30c8b970d1e1ddc09286910cce19ac3938091086e11f48f9818307ce25440ed8fe911ce08dc07f817d0e8e1e744ad84ff022e19043d980d5067224c2048c02f026e47cc21d827d002200bc09b86190cce19ac23e818312a23fa409c823701fe198401781370c3222040ed8689024a1a440be87470f3a02449028af28123198430c88810d121a3c3bb86910cce054c4a6827f1261004609b86670e6e04dc01786890d22199c330818f026a18648f9809106ea0d64008413985123fa209bc6890d22261c09292d50d122e5c34787770d22084455d4107a5d241aa017c691050600bc3448b970d1e049433d8661026e23ec42982830eee041c2e4813b05ea49147d98fd70e7e0fbc0f18937028604e45c54143850602740a1413b850625ca09bc6890d220a0c3478777005e041c5cb81250cf619840ae854f059e04dc31190b31e6a18dc08b8193030e09f409d8067248e27420c9cac5174e2ec40c98b40830f0a0c1f685cd12b64b5c3ca9245155904de344869105062e5c017868f0eee041c09b82ce82bb1a24167869105061a243478777005e041c5cb867b178e2b345db8b8d05ea212a0a1c8eb178625ec4198142826f2f045668bad16962244526402f8d121a3c3bb8137178e15bc34482cf0d1e1ddc5cb8691159a491439f802f04ea2932017c689059e239c017413b956223ac1e48a9c827315bc17a8138826f1a2447d86890d2204dc4b941398fd61af43e989a122cd04de34483e525aa04962c186891001041e2b5856f177d03e61b8834a81e70a040ae4097a05e205c04b8b68819b3fa449f403f807e17a2042c69510c6021205bc0530561024e59586bd1751021e5b1804380e22c7c48a8b2313862bf42f68043019a021a021c043163a287459189c3258e17840ef80b480872d8c5918a1d00e22c7c05b92c7138615c433b81270e763e2452f8b2101262b4402181c2819b270c05b8a5f0c421a3491d877515fa211409082c1236901c62cf80b716461ae4592873300e2270c57e85d5019901c64e1873300e103c63458b36816f160c9668b2480e3297c56882f715fa01c407f80f304c202dc50e80f1164502de57e8a5f107a1dd45868b23163a135c05b40f396362b4457e807101fe297c4aa8121058205cc9358165036a307c16c914d18f237ec00040cd96460aa450e857f14be077407f8071047e1c6c395874101f20c441208265058102de29581c0810f1a5404389c300e210ec52f8b1d03c2178405b82eb03da142c0f79253107a194c65e40b7963a297c09082c10e662bf42ef89c300e2078461a81ef1ae1021e592873315f902161ba8efa80a70efc22b844f08c2111c09b8c2e802f1cd41b54005800a1a4c05b80cd04e219dc2b882fb0ce60ee40428087251a041c1344005816e19dc079861f1e76014c10380490fea1d041b581270ae207e40ed8311021603cc30f80050d2610cc00b40538ae203cc30f8553019a07e413880b70cee1a4c17d867309ea0bfc165883b00a64a5c083c6930772473a079c0b70ae207e4066827100fd033605b86770ae21a4c17d8673019a2e6c12680f30bdd03360668b9a80ff19dc2b8869305f619cc03f83b9010a428c04340cd816e0e7c20680cc81e7079c12540cd8d2615c405b867705f60014310910a816f244c079861f0ae20dac09380490fea)))) (q (q (q (ReplayFast.packedGroup 6 0x2cbc35c8b3080cf2714025cb2903c203fc049804b16620acc17a8aa500921fd43dc812a8097008c5948067010e0ad4594804b03c203fc171809280cf024c0f080ff09e2019c552868d249a48ec0124117822e13ec00b8b3100460a7c56989c5031e0c443a3879d24923e3a0c7c1db004607840ee8b29143e2764117801905522cbc0498b2d161e075c5524003800649fa0c3c0030f41060e00188868107000c041417d8006089a02ec00300b901b6001806c809f000c027416f8006205a0b5c00306090576001879082af000c3f24075800601d20aac003149d053e00189028293000c20d414580061c5a0a1c003203d04fe00186ce8277000c1e7413980063cd209bc00305b904b600183b0824b000c1ee411d80060a6a08dc00319250426001934481f7000c99740f780063a7a073c0030331038e0018ef481bb000c83840d9800603ea06bc003110103560018f3a819f000c25940ad80060a52047c0031f9901460018672806f00dc311861b0a0500de48c8553102a014429c8149011e10042a9842d0c3648cc01b40a580061aba047c0ad07421004216891909c6243c08c808f01ae0292056c77b033d027600190b2810b005c038c09b03de003c04e807d050618642b9818300e101f693885a880e3000c03e854d001e0a0c30c809d1152003c04d80ad050615cc30c8071127e442430c81c9059604d4084839080e31a541bb800f0506218c23e80250a1a10c4038407d8d2a0ddc3d1800f05064424056809d0136218c01281e903ce1454067803126a601f423e850d010901f62a69109004a144c6c4807d205200fc2b281350c1e38d203ec0030c320094476843100f9033e0f48995023a16a2056c00f0b5e0a0a04ec0ad001e0a0c04e809b019e0ffc20881eb001e026c30c8573039224fa067c00f08fa0a0a056c0030506155402e409d8202003a04dc509001f1aec007407d8ac600fa007c025001e000c94c83570bc60a0c34a888711d614dc4a286990fea1ee43a0809b07d601f204dcaa114ba493c50d407d8dca163a007c6bb1552299417a8025001e288406a8b28801f000c35d8aa9001e221c141407780060272038c8f70b3a112c2318ca280c7174c012405f8006122a021c3710dc500ae2a7853b0816345c316851709ee1164056402380fa050c4384019800606ca007c3130439000e351802b0d4a1a9c33c835b0006006400786770cea0c9c071805e8007010c011800f000600ac35286770d4e19d4351847124a228145fd8bdb02aa055a021c02b003219dc35386750d46010c073805f869a0262021c6790006006400786770cea010c5028c0317da2ff4324887680871a94353802b0cf20d6c809806300060064351800f0cee198c33086750b7e21bc43b81350b6206941e9832b17c20a841c94023805631e4012800f0cee19d401180430e162fe42288bfc8047000c012800f0cee19d4928800b17f611145fe400f801e000c00c805f00e230045f58bff0c86008c007805f00e22ffc001802b0cee198c33086750b6205aa038c02b0cee198c35386a308f201dc993807103d901de015847908f6000c04d80771805026e001802b08e6033a03bc02b00322fb45fe86491f6e2f945fc8bfd00322fb435286a70d46131c1508bcd095209e4519405f8cea19e429f86770cea1c2c5ff400f801e19d45ff8677140a000c600801917d62ffc321802b0cc619842df85b100472f8c11680b8801f000c33b8675013649442ae80230876157c50280030032300c5ed8bed17fa2fec5ef805f03560aac23f80d909961e4c00740238006494400c802b0cee19d433c80250016300c5ed8bed17fa2fec15584cd00be192406c843d17f2104c03b84a117be06ac011409b805619d433c84730a7d01c60e4829c800701c40318002808700ac33b8679171d000e01586770cf2026c5f98003004a2fd4229844717de2e3c5f8400397ea00645f4809b17e600ac33b86750c9e000c239847917e22fbc10080070b622f842c380431781000e00c8be901362fcc327800300561a942b380e301860b2400382210171026e01586770cc6198433a80dd08e22fd404d80dd17ea000c16484e881bb19d433b870b17e9033e33b86630cc219d42de8a04805700ac038c67506f1019628584308057018c5e48bf500322fa411c832c803301940448019011a00ac7bc912280cb01c406180e901ca19d4475867506f22f7441c814b00ca0d0c421409b8b862812032c06517b101c633082bd20c901965e4813f17b9018e33a88ea808719e400b4025804a01c402180630b6e019404d8dd480870094021807192222c12021c065005216da012c2b10b6e07dc35e83610b3e009408d8a9e804b16dc03281f70d7a010c57d82490d12296c45f83610b3e018c1f184f301ba2b3c8d18071072214ec2a6835501ee1bbc583828f0502033c19282e9074a06ec01240dd8d120ee40a281fd04321d3a021c5b700ca07dc35e859f081a049454f804304562b3a021c06503ee1af452d8125153e010c50c81dd01ba103445f836106f61c4c1d28b07059a082a021c5b700ca07dc35e8249117e0f8c27986830a9e128452d83610cea1dd41d8804312a62b3c2b4810f25461cfc7ef41258b6e0d842cf8313023707ec280836f000d03762db853b07c6021c07f888e808716dc3468afb159e074417b912d0085) (ReplayFast.packedGroup 6 0x4ac400e818f082a048c2ac855f2516002434480c305d203bc02a80dd00521a242ff88e3257e1aac0e5401d8f4e00642af928b001200748b08e2905d203ba00ec7a70abe156499480190f4e14f429d8f6d0266424c2af928b008d00663d385590abe4a2c29e853b0012013c05e8019003a424c8d4932900723d4430f890d0266011e02980248073007400c804f00121a240d480cf0ee60e9200ec019009e1e9c29d928b0a7a15642af8025001200747a584bd0e1e168a00ec0bd004a1a24355861b089a05cc00e9029093e007c03c8014803b048401280390152006c00f81330862063200cc04f017a1e9c29d928b0a7a23fc2ac855f0032007435580eb011d007600c87a7251614f401288971e9640a416c801480331a243d3804f017a1c7c29d928b0a7a23fc2ac855f0012424c03793290272030400c805503364624309801d121a106409980bf01f606541c186270592079405b401d809e02f43d3853b251614f447f8689001215642af932921261c7c15f8025008e0ff40ca8383058a189c00e81330206034422781cd00da02e40a58051022a25c2028c98b258e27b406589b4808f04d41b7814c80331e9c2af855900de030402780bd0a764a2c29e88ff0d1245248be83d70c720a3c03a8019008d013e3d3853b251614f447f85590abe1a24061804f0142016c03780c1229245f41eb8075033a011c87591d90ae6014203ac909054e15cc06c405b814212fc0bf80db243e186c24f404f809e1e9c29d81210ab24a2c29e8025001207b402d8065212603444a181110726179c0c8406583da0484040894302220e4c2f38e7918e61154738405b9c5201ec1368039003e053c24f40538242014a027c61f00b6103c3d390930a760484945853d004a0024344811f009e01d4068811100ca05bc0f5406585d2008202dc61f0f4e4a2c29e80250012147c8b6870f0b49012e0f18310808339b413c8d2e80771c947c883af02e100263d380090a7a07bc2ae853d007610dc81c92c3001214f4032803b8abe14ec004803b0aa20e8c05691b88077002401d8559015900ee00486890a7605bc29e8025007600540208029805203c201dc0090d1214ec0b7853d004a00ec00a80418826016c486854f0c461cf201dc53b0242002429e8025002a1644068816d04aa174c22b801d8d1204ea004c0090082039407480ed01be1e9c29e804b0a9e01dc3118f4b003a0294306934b007614ec090853d004a088c486813308ad012e3d3853b0a7a002402080ed01d203940258437207210c482489d9243e020c2a888b6810714f4012853b010205b44a182e50bbe1b0a025c7a70a7a009400480410a76037c07680e901ca005420992b11eda0a9c4ec88e70b8204cc05b80d102da09548f981e50c52251a020c009057e0bba00ec287050a0292004c68900120a5c38f87a70abe0074004855d01dd007629e80250a76031405e800900960a5c3449173229a31e403d8dfb1c4622dc00e801b003e04cc0b880950932028c04e80830c0e04142e0822302821c741128041087a0b946cc40419c2a024c7868d331d3606bc10a8040814714f403d801f0012012c7119173116e006c0b8853b09f202f434486ab028a49e459b40958c4608ca049ced3088e3b32040c081019203f46184081846a30d2004c7a70a7a009416c853b0a5e1a2404981210012028c0de803b166e0654147822302ae115a004c52f0f4e024c29e82d90a761574004808100aa104c31090b8810300943448015209210dc040863100ce05aa040c025002a10dc344811d0102133c09f40818242009404089d910b2008422b827702220c8c6b240938a7a0b6429d88e7013e20f4209855d011f14f40128689010206543ec80c30abe04d47c583bb06de05ac07040818b4a0092033c39f0899012e354838a808f06747c891d907862432015c08f24d100667c586890c321ca4805861703420e241c6921302f9004e07f8b2f00262ca402380250bbe29840158b0f138a0784025801905ae02d200cc1e10256188c00c8ad3037e0bdc7ee8b2d0e7e1d440e781fe808f2714530801302562454025402b94c204ac009802b122a019a015c0131652009426b85df07d6008c0158b2d0cae45a4255402b965200941f585df09ae04ac0158a1f03c6471c15b84af0f822b4c04a874912ae493c06084d1154900ae0958b29264618744ab8117010e153404e8ad30d7e2712009c047010e27140098b0f14c204ac597802b165a126c08b87330046255c012848f0eea17b417482d71db1011e0098b0f14c200ac596812b165e14ec81580930c52008c3c188410fa213b432e874324320f0a009ca61025600ac4e2804712ae045c04385530a76004a023c61f165a04ac59789c10182287c3898ad2805729840408957008e15cc01590c50256065c29d9351062900ae04080470256255c46481170056021a040c0470c3203545308ad3008e270450f857302560bdc04080230f4e230c2918329010d02060ee89c4808f02044ab812b2646011c0958689010247cc4ab85730c3203040b782671f3a24fa023c08123e6255c30c9349008e03ca0c7c6890c324c8c060826712a102068f9817914c204ac2b98689031e079c0f480810326065e08b8086832704ac46482cb0785063e095873b02f22c3c50f878b012a024c59789c505d20b5c2ea8d228257)) (q (ReplayFast.packedGroup 6 0x4b2447584ef0f6e024c796843700c100b607880a9000e189c06580230ada00b405586bd113a019a016c04900aa17f400940198d6e189c8bf80aa80070e841ca866b0732008c0b180f10152001c2b680cb01c6188c35b862722fe016c02a8003051a00b2003c0f104e20e840bc80170c3a1dfc00c876304be025c502817501fe1bb41b880071d6e34b415681c51f9e403c65440f187420d72077c0110d6d015e02b80dd804613cc17a91410d0e1cfc3a58b930fba0c7c049856d01dd022e06e864b0c9a00dc27181211af9022607f81210a7e10a46c3407581fe022c0448075078a22d2077c31b002d03b6286814c804303fc0108477195203b477d856102b103b607f8477195203b4241402181fe40e401040ed8a1a052c6c440eb88761362012c447004903a6230802481cb14b401240e18846009206ec5df0049006e3b1801a81b703fc0df40d981fe1c4a022c5530089035e07f928881ab03fc73440d189620092067c0ff207903361cf839081970b3c064c6bd0099031e07f8037004a102c39c83790571030634289b6817f078c7ee87450e7e1f4c3a882f704a502de34386c8816b18fc04a405f80be23ac059d1a305bd02c604386bd002902be01184f1059e05ec04a80510f9e275c16f83b9006102ae02986bd00a9000e00189908153000c21540a380060da2050c00313a50276001812e8137000c32040958006272a049c0030eed024600188a2811f000c879408d80062212042c0030461020e00186368103000c0a8407b800622ca03cc003262901d6001882680e3000c47a406f8006248a036c0031239019e0018bac80cb000c56b405d80062d2a02dc0031569015e0018b8680ab000c58b405380062e32028c0031305013e001893c809b000c536404980062ac2023c003157101060018a4c807f000c513403b8006285a01cc003153900d60018aee8067000c45c403180062b32017c00312b900b600189e48053000c50840278006274200ec003004e4a04215401b87721bf417d86912322019c0c08f33023617fa00bc003113d003e93d819c800b0e8400d4003800a000c34a8017003a003c04c86190ae607e40148f9d0199003e00e86950132005c0078005000600a4140401d800a005c1d58002801f0014001801d01210026990820f06a63e32002c009000600b42b99109000a187400b804d00e10026001802d2212001412d8016800b0dac282802f03da002400281dd01fe007434a812112860c446b7874906ea1ff40244005801200bc002850501fe0074523893b147217640bb4009805e07b405580ff003a00dc00487f50e8200c449d800f0b322852007c1ed015600dc00780b1000500c601781ed015600dc34a80050016141407f81dd12fd00be0018573005e47cc00b88c3015e06c4038402f805e000c30c8573000a47cc0e3869503e500be28280030d72001434a83710e4e1aec017886a800b00b400280850006186489f80168007000c016c01d0fd1000e00b8003005a076c1b5828301fe01243fa874106221aec35c85f2805b0d9405540038506005c11480170aaa1a4434a800511ce0de40c49267000500a60808016803b00740148127005900a600e8029002e00c4019866d09ea00e406380490fea1ee401a80ab03b6163c1f383eb004a00ec30e825d127e0234165805704d500ee01c80c700921fd43dc8029006a02ac0ed858b0cb61d041848306806b00cc3388017003a19a4014803502ba00e4063802300621a5401d848f06f23bda01dc033002e007401482ed006b13d433680348073005c01984f50cda00a400e828306ae00d630e83b7006900ce00e802d00921fd43a087b9018e005c014803f01560104023810b00723fe41f386570066162201cc0410d2a0de43738017005200fc055804702320a9c0858041007601243fa87410f7200c402790d306be00e2027c1e11fbe1aec4d84047808200ec00b8029007e02ac02487f50f72031c8a983e70cae434c0f086bb1399010600b8029007e02ac2aa805d003900fe02487f50f72031c01f8030807700c406380490fea1ee401d403f83b600ee2c783e7002e0fac01cc8c1004900ce32d832e80631ae435d8029162900b6141818306ad00a600e8623002e154c04e836b027a01243fa8741054a3f740f08504804300fc012401f8c4604e200ec5850d2a026200dc0d724ee0ee425c8f750c0a1bf200cc0970405005600b8b9c8013012404d40018f4e14f4012928b003a000400a801b0002007400c87a70abe4a2c29e853b001210dc21890490066007c1ef921f1f121a240f592b50042241c07b8f8a8043009422b802104ee0c8c190401b8002007494587a70a7a009400a801b005a10c200dc2bf0186037c000801d0f4e157c945853d004a14ec0048015086e10c40198031003e487c01d819d00ca07ac95a40018f4e14f40598001057e305a000c7a70a7a0b6400e80190abe4a2c012853b001207bc01c802900f645cc00d801f007612640ce8001114a21fc49a40398f4e14f46fd4029805200e4229843d1a7239dc13c8ed68073024c02084471a6609e47384029805200e42208ed11cde09e469840399db639e413c8d3a805334d476a82791ce500763d3853d003a0b640048019003a447405e8028803b007400c87a70a7a048c29d8f6d0abe00ec0ce40298f4e006429e853b0826) (ReplayFast.packedGroup 6 0x4606380068013000c05281430c3e0022007c02b01c5001e06580070059002603980a8800f000c0078121058e001c008802300f20024034801b002a007405886ab0006138c011854f01fe4814404912d0f361e7c244865b0f7a1d241f086cd212a130c18880a901be0f9c048808b0b110076001840d030e0124023809d06f9006e001854f09c6008c03c80ff025a007c04187c3006a01940db801b1ad100460038003002214fc20284e70e3e0074163808906ee00541dc824f000a0bec930828f10de231a00ec003001f01dc007801581fe02cc058400f826e0072003c0070012003c00180770a7e03fc008856111fe0abc1bc80851d8d003e29f82c7024215846cf800f1c4630ca007c0e91b45001e003855f001d001e00184e3000e02a402f80b0801f000c27181b50046002416381211b3e006c0078014803703fc25091a3240a20243ca879f091213247c186f70e0a1d241f08f7f02be058405480d3009603ac3c686f90dae43c43eb818a801f0024163800309c604846cf801100e20abc3288d7e801314a405840078c3e039c24a40038086001c033805700820b3c001801b021601740bd810d0226016c00b800f0482002401882f90e9a1d0492792410152076c4a881048013000c003805700820914121805d004613cc02982cf00da01bc14780c500c21cfc7c1875100120e140b3848d0a8500261d6837f0011003e003805d00ae0104167800300de01ec018828f037601843a2873f0e5e1d441c3903f02c60f1c0074061800e015c02082cf00c2000a03dc94105f1016e02e82e10171006e00380670046000c167805302f63f7c39f8f830036222c00b401b80b6001c033805700060dec00d405b800e019c04c8057800e008c00182cf00a605ec0218183002e015c3238fde80af001c0218183002e239c054856d0aa2017401184f300060b3c17b805300de042c02d8115016e00540188195012628143418fb307ce09ac1a04043800e05ec02e802300060b3c028803d81020f22003c007007a000c00b805701521af402680278086009a02dc1bb116d015e05588e70046000c00b88eb01961af4017810f0515010e2f080da800f00f400380170006032406c8056807b23ac01e861d00861a3c31a867d0af2181c1c08f670211010e065803d0086020c00182f70126060c011829f00ae033c05480b100060dec03e91f3093223b202bc6bd004d010e30e827102aa0e44046403d80060dec04c801b8c3215cc8f9847d230e1852004c48d0a91001634787d901860eec35b400380060b7c055808501fe006c02082cf01720774002805101761cb43a1808106210016011809905d2006c16780410172077404280ff00ae005c24780050936016a002c005012602e41678371006200241a5401b8d7a013435e803f0d7a021400d81dd004d006e35e80270036024c01e802301fe0ba404c80430c6a005c24d848f00b73984761807f06e1010e07f92c91d960ee41b8403d8d1e03fc313864525920ee41dd82e90132091c1b880430ae2396c2748f9d1f46171a00dc0230d7a08f400d8627176a012200dc23d0b3e1af400d87450f5a035c32e80490d220ee435b86ef0a8a005c0b1863902d207ca00dc7bd0e5e1f4c89281310f0602a400b8213005d000e03d82df0006005c01e805b0036032c1cf80ab005a008c1c884f3091e1884054856d010e1af40838048810f00c402e8687248d016e001805b0d7a020202dc0cb0006043c017403d8046000c00b803d0c4202a4055848f0ada021c03c87ab01ea1eec3cc80b1152202d40f8403d8006006c065839f002e029402d848f016200f442a8808807b025401e809a810f01e42a1405b80a600f402d407b84e2187416f80cb073e01ec04680a480f71874066403d8a9e00f2039c0bf002d018606a80b880af084c02b403d8196008c18980110aa21aa417a807301520184047801700aa01ec043848f09e2025c0498571007a126c47583711b05025e2b790e122cd01ce0558023016213c42a883ef0d7a01cc03d8017241615b43ce87ed0025023e35e85510d5a014c028801502f60b3c04a8023079213c416f808f0062275c1f3809707de02a204bc6a900c2005c8b680930ade0302047c01b030d023603980610152154435e8051002a05ec020808d00460a7c16f80af095901ce03080a90aa201542a6807b010e061401340618a9a018406580730d5215cc2a88011007a00bc03d805500ca023c3c586f1007d023e2b98259214e1dfc0ad8049012603e40134073819601842b986a900e60b7c35e8259214e1dfc018815b012603e405c407381961aa42b985510a9a004401e878b0d7a014c028808f0de20102030c0cb11d6008c2a6855100c201cc35e802e80e7008c2a681530161018602881530029015e0018098805b0284009402b8006186c00e40198d7a0102006cf9d132d001e35e803e8007049400183a124f2008c0b18691077203c405480070ada0062001c07700061acc1dd80f1000e17e41d08551093600b401580730186027c45b81a320420e3c0a480570aba0ddc406800d0155015e061809f0aa21acc4c2856709d604749808442805b091c277402b800603c41dd8377026a032c47585510d6602a41d085070f6e030c04f88b703460e3c01588df029a0c64085834100ae016a001c1250006095c417802d01de))) (q (q (ReplayFast.packedGroup 4 0xc30f855301960b7c35e80ff00ce02941d288db03b63f74149873e8013001c00180370012024c00580e10059002e001809900ee005c00180cb002a00240038037001623ac21b801b0d7a014401e8022803700bc011816502e6386200bc01505bd00260168009013201dc00140098d1e00540038003006e02a4475830f0012032c00b80030046007c041810f0792037401980590071005e065801700ba009c032400991d60e9400d80cb074a23ac011801d000e000c2a9800905bd007647580290076013c05183c88037001c0018553009a00fc0048064802b001c0018037002a0c3c001800f000e00dc2a980a90126002c213856b005a23ac0038003006e038434180e51dde0ddc01183b90dfa13cc31385ab0f4a147200ac8eb0006003c00380370aa60054049800b084e00b40708eef06ee1a4417d83b902ae231a00ac02d000e000c01b80e5000a007c04c4005800e0de43738135073e1aac001800f0fc6154c00a81b500ea001424f80bd09ce263c4b084bd0e1e03b200ac6ab06f2000c007801b07760e2400a86ab002e000c00387e3093e00742b2862e803b23ac7128e2f0bf61ad471b401b8d56000c00387e311d600dc2a9927d086200542af855d093e38b471884bd004a008200ac003000e1f8c47585531c661584290849f0985) (ReplayFast.packedGroup 3 0x3e25080028017002c011400d801216bc003400b80060064005800f0012001c205861f0aa60054397800d003621242d7823b093e1c82006c0070012102c30f80370aa60ed4042800d0d020ba40ed80d104f601ac12084c52696127a00dc007001200dc008c4370021005e0038037002e002200ac6bd0029005e031855b012500563a286f3001e002400384910c3e00dc2a980ff00ce0b3c02880a7014a00540408333036e03940af8031000a04a41dc88c6802b0b3c07f8009000e102c08280812509002e00480070006187c205800b09123dcc0a38009000e000c205861f0aa602941d2819b0aba3562005c009000e)) (q (ReplayFast.packedGroup 1 0x4d448df85ef015a345c2ae8044800b002c0048007001e0154080800b001e015400680070016004c007805500ba005c004803711c20e9407280050021) (ReplayFast.packedGroup 0 0x41238009000e153400280030816))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27271 : (runProg 6 (evenMask 217) (s27271,get4 s27271 0) p27271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h90 h96 h111 h112 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2433 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2435 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2437 111) 112) 127)
  have u48 := (R u112 Z2454 112)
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
  have good : Claims4 f s27271 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z942,(R Z5181 u84 84),Z942,Z942⟩,⟨Z1749,Z6698,Z1749,Z1749⟩,⟨(R (R Z2743 u54 54) u61 61),Z7297,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4262 u90 90) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5377 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1867 u116 116),Z6813,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z3022 57),Z7571,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4639 u109 109) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R (R Z5590 u96 96) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6925,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3454,Z7771,Z3454,Z3454⟩⟩,⟨⟨Z663,Z5052,Z663,Z663⟩,⟨Z1464,Z5703,Z1464,Z1464⟩,⟨(R u121 Z2551 121),(R Z7126 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4091 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z977,(R Z5241 u96 96),Z977,Z977⟩,⟨Z1771,Z6733,Z1771,Z1771⟩,⟨(R u126 Z2816 126),Z7413,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z288,(R Z4359 u120 120),Z288,Z288⟩,⟨Z1128,(R Z5432 u96 96),Z1128,Z1128⟩,⟨Z1924,Z6840,Z1924,Z1924⟩,⟨(R Z3121 u116 116),(R Z7616 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4723 u120 120),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1365,(R Z5613 u96 96),Z1365,Z1365⟩,⟨Z2213,Z6982,Z2213,Z2213⟩,⟨Z3519,(R Z7825 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z701,(R (R (R Z5079 u84 84) u90 90) u107 107),Z701,Z701⟩,⟨(R u126 Z1536 126),(R (R Z5794 u107 107) u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2619,(R Z7165 u116 116),Z2619,Z2619⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4167 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R Z5283 u107 107),Z1023,Z1023⟩,⟨Z1821,Z6755,Z1821,Z1821⟩,⟨Z2884,Z7474,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z328 71),(R Z4427 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),Z5494,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1973,Z6865,Z1973,Z1973⟩,⟨Z3319,Z7690,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z552 12),(R (R Z4944 u90 90) u109 109),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1391,(R Z5641 u96 96),Z1391,Z1391⟩,⟨Z2313,Z7042,Z2313,Z2313⟩,Z3564⟩,⟨⟨(R u1 Z814 1),(R (R Z5116 u84 84) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1611,(R Z5860 u120 120),Z1611,Z1611⟩,⟨(R Z2662 u116 116),(R Z7213 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4206,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1060,(R (R (R Z5343 u90 90) u96 96) u107 107),Z1060,Z1060⟩,⟨Z1837,Z6786,Z1837,Z1837⟩,⟨(R u121 Z2949 121),Z7516,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4480 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1205,Z5526,Z1205,Z1205⟩,⟨(R Z2056 u48 48),Z6892,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3382,Z7734,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z572 12),(R Z4993 u107 107),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R u12 Z1408 12),(R Z5669 u120 120),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u112 (R u111 Z2489 111) 112),Z7071,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,Z3611⟩,⟨⟨Z879,(R Z5138 u84 84),Z879,Z879⟩,⟨(R u65 Z1701 65),Z6362,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2679,(R Z7263 u116 116),Z2679,Z2679⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4052 u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z961,(R (R Z5190 u84 84) u120 120),Z961,Z961⟩,⟨Z1754,Z6716,Z1754,Z1754⟩,⟨Z2758,Z7309,Z2758,Z2758⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4275 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1107,(R (R Z5388 u90 90) u107 107),Z1107,Z1107⟩,⟨Z1871,Z6818,Z1871,Z1871⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7586 u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z436,Z4680,Z436,Z436⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5595 u96 96) u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2166,Z6936,Z2166,Z2166⟩,⟨Z3488,Z7798,Z3488,Z3488⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5062 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1475,(R Z5730 u109 109),Z1475,Z1475⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7135 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4123 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z981,Z5247,Z981,Z981⟩,⟨Z1789,Z6738,Z1789,Z1789⟩,⟨Z2826,(R Z7442 u116 116),Z2826,Z2826⟩⟩,⟨⟨Z294,(R Z4372 u96 96),Z294,Z294⟩,⟨(R u7 Z1137 7),(R Z5437 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1937,(R Z6846 u116 116),Z1937,Z1937⟩,⟨(R u126 Z3207 126),Z7633,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z493,(R Z4911 u84 84),Z493,Z493⟩,⟨Z1373,(R (R Z5619 u96 96) u107 107),Z1373,Z1373⟩,⟨(R u12 Z2246 12),Z6996,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3527,(R Z7851 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5089 u84 84) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1554,(R (R Z5808 u107 107) u120 120),Z1554,Z1554⟩,⟨Z2632,Z7177,Z2632,Z2632⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4176 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,Z5301,Z1032,Z1032⟩,⟨Z1825,Z6759,Z1825,Z1825⟩,⟨Z2888,(R Z7484 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4436 u96 96) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z5503 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1981 7),Z6874,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3339,(R Z7695 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z556 12),(R (R Z4949 u90 90) u120 120),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1395,(R Z5648 u96 96),Z1395,Z1395⟩,⟨(R (R Z2320 u46 46) u61 61),Z7046,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3570⟩,⟨⟨(R u65 Z843 65),(R (R Z5121 u84 84) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 Z1616 64),Z5990,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2667,(R Z7236 u116 116),Z2667,Z2667⟩,Z3799⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4223 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1072,(R (R Z5348 u90 90) u96 96),Z1072,Z1072⟩,⟨Z1845,Z6793,Z1845,Z1845⟩,⟨(R u121 Z2956 121),Z7527,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4531,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5539 u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u112 Z2074 112),Z6896,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3388,(R Z7746 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z620,Z5002,Z620,Z620⟩,⟨Z1412,(R Z5678 u107 107),Z1412,Z1412⟩,⟨Z2507,Z7077,Z2507,Z2507⟩,Z3633⟩,⟨⟨Z909,(R Z5151 u84 84),Z909,Z909⟩,⟨Z1723,Z6494,Z1723,Z1723⟩,⟨Z2683,(R Z7270 u116 116),Z2683,Z2683⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4068,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z968 u84 84),(R Z5206 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1758,Z6720,Z1758,Z1758⟩,⟨(R Z2767 u125 125),Z7353,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z247,(R (R Z4302 u90 90) u120 120),Z247,Z247⟩,⟨Z1115,(R (R Z5405 u90 90) u120 120),Z1115,Z1115⟩,⟨Z1893,Z6829,Z1893,Z1893⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7591,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4700 u120 120),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5603 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2183,Z6948,Z2183,Z2183⟩,⟨Z3500,(R Z7806 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z686,(R Z5067 u84 84),Z686,Z686⟩,⟨Z1487,(R (R Z5758 u107 107) u120 120),Z1487,Z1487⟩,⟨Z2596,(R Z7150 u116 116),Z2596,Z2596⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4131 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,Z5263,Z985,Z985⟩,⟨(R (R Z1813 u103 103) u107 107),Z6743,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R Z2850 u63 63),Z7448,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4391 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R Z5441 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1951,Z6851,Z1951,Z1951⟩,⟨(R u127 (R u111 Z3254 111) 127),(R Z7641 u116 116),(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4919 u84 84),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1378,(R (R Z5623 u96 96) u107 107),Z1378,Z1378⟩,⟨Z2256,Z7011,Z2256,Z2256⟩,Z3533⟩,⟨⟨(R u7 Z719 7),(R (R Z5102 u84 84) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1577 u63 63),(R Z5826 u109 109),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2652,Z7192,Z2652,Z2652⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4182 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,(R Z5315 u90 90),Z1046,Z1046⟩,⟨Z1829,Z6764,Z1829,Z1829⟩,⟨(R u64 Z2898 64),Z7500,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4454 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1193,(R Z5511 u96 96),Z1193,Z1193⟩,⟨(R u7 Z1993 7),Z6884,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3353,Z7707,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z560 12),(R Z4976 u120 120),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u12 Z1400 12),Z5657,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7054,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3589⟩,⟨⟨(R u65 Z851 65),(R (R Z5125 u84 84) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1666 1),Z6130,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2671,(R Z7246 u116 116),Z2671,Z2671⟩,Z3805⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4242 u120 120),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1076,(R Z5353 u90 90),Z1076,Z1076⟩,⟨Z1851,Z6799,Z1851,Z1851⟩,⟨(R u121 Z2963 121),(R Z7544 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z387,(R Z4559 u109 109),Z387,Z387⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z5556 u107 107) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u57 Z2089 57),Z6902,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3428,Z7753,Z3428,Z3428⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z5018 u120 120),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5685 u109 109),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u121 Z2535 121),(R Z7093 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3645⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5155 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1734,Z6542,Z1734,Z1734⟩,⟨Z2687,Z7278,Z2687,Z2687⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4083,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,(R Z5235 u96 96),Z973,Z973⟩,⟨Z1762,Z6725,Z1762,Z1762⟩,⟨(R u126 Z2803 126),(R Z7381 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z269,(R Z4318 u96 96),Z269,Z269⟩,⟨Z1124,(R Z5413 u90 90),Z1124,Z1124⟩,⟨(R (R Z1919 u103 103) u109 109),Z6834,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R Z3095 u58 58),Z7596,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z473,(R Z4712 u120 120),Z473,Z473⟩,⟨Z1358,(R (R Z5608 u96 96) u107 107),Z1358,Z1358⟩,⟨Z2198,Z6971,Z2198,Z2198⟩,⟨Z3506,(R Z7813 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z693,(R (R Z5073 u84 84) u90 90),Z693,Z693⟩,⟨(R Z1497 u125 125),(R Z5780 u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2610 u116 116),(R Z7156 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4140 u84 84) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,Z5271,Z989,Z989⟩,⟨(R (R Z1817 u103 103) u107 107),Z6751,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u127 Z2866 127),(R Z7466 u116 116),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4416,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),Z5471,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1962,Z6858,Z1962,Z1962⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7665 u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4929 u109 109),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1387,(R (R (R Z5629 u96 96) u109 109) u120 120),Z1387,Z1387⟩,⟨(R u112 Z2279 112),(R Z7020 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3547⟩,⟨⟨(R Z782 u48 48),(R Z5110 u84 84),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u127 Z1592 127),(R Z5854 u120 120),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2658,Z7197,Z2658,Z2658⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4200,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1053,(R Z5338 u90 90),Z1053,Z1053⟩,⟨Z1833,Z6780,Z1833,Z1833⟩,⟨(R u57 Z2945 57),(R Z7510 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4460 u96 96) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1198,Z5521,Z1198,Z1198⟩,⟨(R Z2052 u48 48),Z6888,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3375,(R Z7721 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z564 12),(R Z4987 u96 96),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u12 Z1404 12),(R Z5663 u107 107),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u112 (R u111 Z2481 111) 112),Z7061,(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,Z3596⟩,⟨⟨Z859,(R Z5133 u84 84),Z859,Z859⟩,⟨(R u65 Z1694 65),Z6194,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2675,Z7252,Z2675,Z2675⟩,Z3818⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4247,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1088,(R Z5363 u90 90),Z1088,Z1088⟩,⟨Z1859,Z6807,Z1859,Z1859⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7559 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4604 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R Z5584 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6912,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3443,(R Z7761 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z652,(R (R Z5033 u109 109) u120 120),Z652,Z652⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),Z5696,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u121 Z2544 121),(R Z7116 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3653⟩,⟨⟨Z919,(R (R (R Z5169 u84 84) u109 109) u120 120),Z919,Z919⟩,⟨Z1741,(R Z6622 u116 116),Z1741,Z1741⟩,⟨Z2719,(R Z7285 u116 116),Z2719,Z2719⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z943,(R (R Z5184 u84 84) u120 120),Z943,Z943⟩,⟨Z1750,(R Z6710 u116 116),Z1750,Z1750⟩,⟨(R (R Z2744 u54 54) u61 61),Z7299,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4263 u90 90) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R Z5378 u90 90),Z1103,Z1103⟩,⟨(R Z1868 u116 116),Z6814,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z3032 57),Z7577,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4644 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R Z5592 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6927,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3456,(R Z7774 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R Z673 u30 30),(R Z5054 u120 120),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5705 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2556,Z7131,Z2556,Z2556⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z978,(R Z5243 u96 96),Z978,Z978⟩,⟨Z1773,Z6735,Z1773,Z1773⟩,⟨(R u126 Z2818 126),(R Z7421 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z289,Z4362,Z289,Z289⟩,⟨Z1129,(R Z5433 u96 96),Z1129,Z1129⟩,⟨Z1925,Z6841,Z1925,Z1925⟩,⟨(R u126 Z3204 126),Z7617,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4724 u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1368,(R (R Z5614 u96 96) u120 120),Z1368,Z1368⟩,⟨Z2242,(R Z6990 u116 116),Z2242,Z2242⟩,⟨Z3521,(R Z7828 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z702,(R (R (R Z5080 u84 84) u90 90) u109 109),Z702,Z702⟩,⟨(R u126 Z1546 126),(R Z5802 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2620,(R Z7168 u116 116),Z2620,Z2620⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4168 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,(R (R Z5289 u109 109) u120 120),Z1025,Z1025⟩,⟨Z1822,Z6756,Z1822,Z1822⟩,⟨Z2885,Z7475,Z2885,Z2885⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R Z4430 u96 96),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R u71 Z1169 71),(R Z5496 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1974,(R Z6867 u116 116),Z1974,Z1974⟩,⟨Z3326,Z7691,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z553 12),(R Z4946 u90 90),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1392,(R (R Z5644 u96 96) u120 120),Z1392,Z1392⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z7043,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3566⟩,⟨⟨(R u1 Z817 1),(R (R Z5117 u84 84) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1612,Z5864,Z1612,Z1612⟩,⟨(R Z2663 u116 116),Z7217,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4211,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1062,(R (R (R Z5344 u90 90) u96 96) u109 109),Z1062,Z1062⟩,⟨Z1838,Z6788,Z1838,Z1838⟩,⟨(R u121 Z2951 121),(R Z7520 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4496,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1206,Z5527,Z1206,Z1206⟩,⟨(R u112 Z2067 112),Z6893,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3384,(R Z7739 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z599,Z4997,Z599,Z599⟩,⟨Z1409,Z5670,Z1409,Z1409⟩,⟨(R u112 Z2491 112),Z7072,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3613⟩,⟨⟨Z882,(R Z5142 u84 84),Z882,Z882⟩,⟨(R u65 Z1703 65),Z6386,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2680,Z7265,Z2680,Z2680⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4059 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),(R (R Z5195 u90 90) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1755,Z6717,Z1755,Z1755⟩,⟨Z2761,Z7322,Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4276 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R (R (R Z5394 u90 90) u109 109) u120 120),Z1108,Z1108⟩,⟨Z1873,Z6820,Z1873,Z1873⟩,⟨(R u121 Z3046 121),Z7588,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,(R Z4683 u120 120),Z440,Z440⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5596 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2171,Z6938,Z2171,Z2171⟩,⟨Z3489,Z7799,Z3489,Z3489⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5063 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1481,Z5748,Z1481,Z1481⟩,⟨(R (R Z2582 u54 54) u58 58),Z7146,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4124 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z982,Z5248,Z982,Z982⟩,⟨Z1790,Z6739,Z1790,Z1790⟩,⟨(R Z2847 u63 63),Z7445,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z295,Z4375,Z295,Z295⟩,⟨(R u7 Z1139 7),(R Z5438 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6848,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z3208 126),Z7634,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4915 u84 84),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1375,(R (R Z5620 u96 96) u107 107),Z1375,Z1375⟩,⟨Z2250,Z6997,Z2250,Z2250⟩,Z3528⟩,⟨⟨(R u7 Z710 7),(R Z5090 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1555,(R Z5812 u107 107),Z1555,Z1555⟩,⟨Z2634,(R Z7186 u116 116),Z2634,Z2634⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4177 u84 84) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1038,Z5308,Z1038,Z1038⟩,⟨Z1826,Z6760,Z1826,Z1826⟩,⟨(R u64 Z2895 64),Z7490,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4439 u96 96) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),Z5504,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1984 7),(R Z6876 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3341,Z7696,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z557 12),(R Z4950 u90 90),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1396,(R (R Z5650 u96 96) u120 120),Z1396,Z1396⟩,⟨(R (R Z2321 u47 47) u61 61),Z7048,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3572⟩,⟨⟨(R u65 Z845 65),(R (R Z5122 u84 84) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1623,Z6030,Z1623,Z1623⟩,⟨Z2668,Z7238,Z2668,Z2668⟩,Z3800⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4231,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1073,(R (R (R Z5349 u90 90) u96 96) u120 120),Z1073,Z1073⟩,⟨Z1846,Z6794,Z1846,Z1846⟩,⟨(R u121 Z2957 121),(R Z7529 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4539,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5540,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6897,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3390,Z7749,Z3390,Z3390⟩⟩,⟨⟨Z621,Z5015,Z621,Z621⟩,⟨(R u12 Z1413 12),(R Z5681 u109 109),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u57 Z2509 57),(R Z7080 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3635⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5152 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1724,Z6518,Z1724,Z1724⟩,⟨Z2684,Z7273,Z2684,Z2684⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4071 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z969,Z5220,Z969,Z969⟩,⟨Z1759,Z6722,Z1759,Z1759⟩,⟨(R Z2769 u125 125),(R Z7360 u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z265,(R (R Z4303 u90 90) u120 120),Z265,Z265⟩,⟨Z1119,(R Z5406 u90 90),Z1119,Z1119⟩,⟨Z1894,Z6830,Z1894,Z1894⟩,⟨(R u121 Z3059 121),Z7592,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z454 12),Z4704,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1341,(R Z5604 u96 96),Z1341,Z1341⟩,⟨Z2185,(R Z6957 u116 116),Z2185,Z2185⟩,⟨Z3501,Z7807,Z3501,Z3501⟩⟩,⟨⟨Z689,(R Z5068 u84 84),Z689,Z689⟩,⟨Z1490,(R Z5759 u107 107),Z1490,Z1490⟩,⟨Z2605,Z7151,Z2605,Z2605⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4136 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z986,(R Z5265 u120 120),Z986,Z986⟩,⟨(R Z1814 u103 103),Z6744,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2851 u63 63),Z7449,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z306 7),Z4400,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R Z5451 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1956,(R Z6854 u116 116),Z1956,Z1956⟩,⟨(R u127 (R u111 Z3256 111) 127),Z7643,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z4921 u90 90),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1379,(R (R Z5626 u96 96) u109 109),Z1379,Z1379⟩,⟨(R u12 Z2257 12),(R Z7014 u116 116),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3534⟩,⟨⟨(R u7 Z722 7),(R Z5103 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1578 u63 63),(R (R Z5832 u109 109) u120 120),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2655,Z7193,Z2655,Z2655⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4184 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1047,(R (R Z5318 u90 90) u107 107),Z1047,Z1047⟩,⟨Z1830,Z6766,Z1830,Z1830⟩,⟨(R u57 Z2939 57),Z7501,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4455 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1194,(R (R Z5512 u96 96) u107 107),Z1194,Z1194⟩,⟨(R u7 Z1996 7),Z6885,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3357,(R Z7710 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u12 Z561 12),(R Z4979 u96 96),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1401,Z5658,Z1401,Z1401⟩,⟨(R u126 Z2391 126),Z7055,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3591⟩,⟨⟨(R u65 Z853 65),(R Z5127 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1672 1),Z6150,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2672,Z7248,Z2672,Z2672⟩,Z3806⟩⟩,⟨⟨⟨Z164,(R Z4243 u120 120),Z164,Z164⟩,⟨Z1077,(R Z5357 u90 90),Z1077,Z1077⟩,⟨Z1853,(R Z6804 u116 116),Z1853,Z1853⟩,⟨(R (R u121 Z2964 121) u125 125),Z7547,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4580 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R Z5557 u107 107),Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z6906,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3436,Z7754,Z3436,Z3436⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z5019,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5693,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u121 Z2538 121),Z7097,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3647⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5162 u84 84) u107 107) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1735,Z6550,Z1735,Z1735⟩,⟨Z2689,Z7279,Z2689,Z2689⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4084,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z974,(R Z5236 u96 96),Z974,Z974⟩,⟨Z1763,Z6726,Z1763,Z1763⟩,⟨(R u126 Z2806 126),Z7401,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z270,(R Z4339 u109 109),Z270,Z270⟩,⟨Z1125,(R (R Z5415 u90 90) u120 120),Z1125,Z1125⟩,⟨(R (R Z1921 u103 103) u109 109),Z6835,(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7610 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z484,Z4716,Z484,Z484⟩,⟨Z1359,(R (R Z5609 u96 96) u109 109),Z1359,Z1359⟩,⟨Z2204,Z6972,Z2204,Z2204⟩,⟨Z3509,(R Z7817 u116 116),Z3509,Z3509⟩⟩,⟨⟨Z695,(R (R (R Z5075 u84 84) u90 90) u96 96),Z695,Z695⟩,⟨(R Z1498 u125 125),Z5784,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2611,Z7158,Z2611,Z2611⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4142 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z990,(R Z5274 u120 120),Z990,Z990⟩,⟨Z1818,Z6752,Z1818,Z1818⟩,⟨(R u127 Z2869 127),Z7469,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4422 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R Z5479 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1969,Z6859,Z1969,Z1969⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7672,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u12 Z549 12),Z4931,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1388,(R (R Z5630 u96 96) u109 109),Z1388,Z1388⟩,⟨(R u112 Z2280 112),(R Z7029 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3550⟩,⟨⟨(R u112 Z799 112),(R (R Z5112 u84 84) u120 120),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u127 Z1594 127),Z5855,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2659,(R Z7200 u116 116),Z2659,Z2659⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4202 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,(R (R Z5340 u90 90) u96 96),Z1054,Z1054⟩,⟨Z1834,Z6782,Z1834,Z1834⟩,⟨(R u57 Z2946 57),Z7512,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4462 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1200,Z5522,Z1200,Z1200⟩,⟨Z2053,Z6889,Z2053,Z2053⟩,⟨Z3376,(R Z7725 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u12 Z565 12),(R (R Z4988 u96 96) u120 120),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1405,(R Z5664 u109 109),Z1405,Z1405⟩,⟨(R u112 (R u111 Z2482 111) 112),Z7063,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,Z3608⟩,⟨⟨Z864,(R Z5134 u84 84),Z864,Z864⟩,⟨(R u65 Z1695 65),(R Z6226 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2676,Z7253,Z2676,Z2676⟩,Z3821⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4248,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5365 u90 90) u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1862,Z6808,Z1862,Z1862⟩,⟨Z3018,(R Z7566 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4610 u107 107) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),(R Z5587 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,(R Z6915 u116 116),Z2136,Z2136⟩,⟨Z3446,(R Z7764 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z653,Z5045,Z653,Z653⟩,⟨Z1447,(R Z5699 u120 120),Z1447,Z1447⟩,⟨(R u121 Z2547 121),Z7118,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3656⟩,⟨⟨Z926,(R (R Z5170 u84 84) u109 109),Z926,Z926⟩,⟨Z1743,(R Z6646 u116 116),Z1743,Z1743⟩,⟨Z2735,(R Z7288 u116 116),Z2735,Z2735⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z954,(R Z5185 u84 84),Z954,Z954⟩,⟨Z1751,Z6713,Z1751,Z1751⟩,⟨Z2749,Z7300,Z2749,Z2749⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4264 u90 90) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1104,(R (R Z5379 u90 90) u120 120),Z1104,Z1104⟩,⟨(R Z1869 u116 116),(R Z6816 u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u57 Z3033 57),Z7578,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4676,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1282 u90 90),(R Z5593 u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6932,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3458,(R Z7789 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5060 u84 84) u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5714 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2560,Z7132,Z2560,Z2560⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4111 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z979,(R (R Z5244 u96 96) u120 120),Z979,Z979⟩,⟨Z1787,Z6736,Z1787,Z1787⟩,⟨(R Z2821 u120 120),Z7424,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z290,Z4364,Z290,Z290⟩,⟨(R u7 Z1132 7),(R (R Z5434 u96 96) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1928,Z6843,Z1928,Z1928⟩,⟨(R u126 Z3205 126),Z7622,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4905 u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1369,(R Z5615 u96 96),Z1369,Z1369⟩,⟨Z2244,Z6993,Z2244,Z2244⟩,⟨Z3524,(R Z7838 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z703,(R (R (R Z5085 u84 84) u90 90) u120 120),Z703,Z703⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5804 u107 107) u120 120),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2623,(R Z7172 u116 116),Z2623,Z2623⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4170 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1028,(R Z5290 u109 109),Z1028,Z1028⟩,⟨Z1823,Z6757,Z1823,Z1823⟩,⟨(R u64 Z2886 64),Z7479,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z334,(R Z4431 u96 96),Z334,Z334⟩,⟨(R u71 Z1171 71),Z5497,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1975,Z6868,Z1975,Z1975⟩,⟨Z3328,Z7692,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z554 12),(R Z4947 u90 90),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1393,(R Z5645 u96 96),Z1393,Z1393⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z7044,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3568⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5118 u84 84) u96 96) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1614,(R Z5866 u120 120),Z1614,Z1614⟩,⟨(R Z2664 u116 116),Z7223,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4215,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1067,(R (R Z5346 u90 90) u96 96),Z1067,Z1067⟩,⟨Z1839,Z6789,Z1839,Z1839⟩,⟨(R u121 Z2953 121),Z7521,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4502 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1207,(R Z5529 u120 120),Z1207,Z1207⟩,⟨Z2069,Z6894,Z2069,Z2069⟩,⟨Z3385,Z7742,Z3385,Z3385⟩⟩,⟨⟨Z609,(R Z4999 u120 120),Z609,Z609⟩,⟨(R u12 Z1410 12),(R (R Z5672 u107 107) u109 109),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u112 Z2498 112),Z7074,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3620⟩,⟨⟨Z887,(R Z5146 u84 84),Z887,Z887⟩,⟨(R u65 Z1704 65),(R Z6394 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2681,Z7266,Z2681,Z2681⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4060 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z966 u84 84),(R Z5198 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1756,Z6718,Z1756,Z1756⟩,⟨Z2764,Z7325,Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4283 u90 90) u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1110,(R (R Z5395 u90 90) u109 109),Z1110,Z1110⟩,⟨Z1876,Z6822,Z1876,Z1876⟩,⟨(R u121 Z3048 121),Z7589,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z443 12),Z4688,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R Z1312 u58 58),(R Z5598 u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2177,Z6939,Z2177,Z2177⟩,⟨Z3491,(R Z7801 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z679,(R (R Z5064 u84 84) u107 107),Z679,Z679⟩,⟨Z1484,(R Z5750 u120 120),Z1484,Z1484⟩,⟨(R (R Z2585 u54 54) u58 58),Z7147,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4127 u84 84) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z983,Z5253,Z983,Z983⟩,⟨Z1791,Z6740,Z1791,Z1791⟩,⟨Z2848,Z7446,Z2848,Z2848⟩⟩,⟨⟨Z296,Z4383,Z296,Z296⟩,⟨(R u7 Z1141 7),(R Z5439 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6849,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z3209 126),Z7636,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4916 u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1376,(R (R Z5621 u96 96) u107 107),Z1376,Z1376⟩,⟨(R u12 Z2251 12),(R Z6999 u116 116),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3530⟩,⟨⟨(R u7 Z713 7),(R (R Z5099 u84 84) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1556,(R (R Z5814 u107 107) u120 120),Z1556,Z1556⟩,⟨Z2635,Z7190,Z2635,Z2635⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4179 u84 84) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1041,(R Z5310 u120 120),Z1041,Z1041⟩,⟨Z1827,(R Z6762 u116 116),Z1827,Z1827⟩,⟨(R u64 Z2896 64),Z7491,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4447 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1177,(R Z5506 u120 120),Z1177,Z1177⟩,⟨(R u7 Z1987 7),(R Z6879 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3351,Z7705,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z558 12),Z4964,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u12 Z1397 12),Z5653,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7049,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3574⟩,⟨⟨(R u65 Z847 65),(R (R Z5123 u84 84) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1659,(R Z6094 u116 116),Z1659,Z1659⟩,⟨Z2669,Z7241,Z2669,Z2669⟩,Z3801⟩⟩,⟨⟨⟨Z141,Z4232,Z141,Z141⟩,⟨Z1074,(R (R Z5350 u90 90) u96 96),Z1074,Z1074⟩,⟨Z1848,Z6795,Z1848,Z1848⟩,⟨(R u121 Z2961 121),Z7539,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4543 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5548 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2083,(R Z6899 u116 116),Z2083,Z2083⟩,⟨Z3425,Z7750,Z3425,Z3425⟩⟩,⟨⟨Z625,Z5016,Z625,Z625⟩,⟨(R u12 Z1414 12),(R Z5682 u109 109),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u57 Z2512 57),Z7084,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3642⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5153 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1726,(R Z6526 u116 116),Z1726,Z1726⟩,⟨Z2685,Z7274,Z2685,Z2685⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4072 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,Z5229,Z971,Z971⟩,⟨Z1760,Z6723,Z1760,Z1760⟩,⟨(R Z2770 u125 125),(R Z7375 u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z267,(R Z4306 u90 90),Z267,Z267⟩,⟨Z1121,(R (R Z5409 u90 90) u120 120),Z1121,Z1121⟩,⟨Z1895,Z6831,Z1895,Z1895⟩,⟨Z3071,Z7593,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z456 12),(R Z4710 u120 120),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1346,(R (R Z5605 u96 96) u120 120),Z1346,Z1346⟩,⟨Z2187,Z6961,Z2187,Z2187⟩,⟨Z3503,Z7808,Z3503,Z3503⟩⟩,⟨⟨Z690,(R (R Z5070 u84 84) u120 120),Z690,Z690⟩,⟨(R Z1495 u125 125),(R (R Z5765 u109 109) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2607 u116 116),Z7153,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4138 u84 84) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z987,Z5266,Z987,Z987⟩,⟨(R Z1815 u107 107),(R Z6746 u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u127 Z2862 127),(R Z7451 u116 116),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4408,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z5462,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1957,Z6856,Z1957,Z1957⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7648,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z4926,(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1381,(R (R Z5627 u96 96) u109 109),Z1381,Z1381⟩,⟨(R u12 Z2258 12),Z7017,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3545⟩,⟨⟨Z758,(R Z5105 u84 84),Z758,Z758⟩,⟨(R Z1579 u63 63),(R Z5833 u109 109),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2656,Z7194,Z2656,Z2656⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4192 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1049,(R Z5325 u90 90),Z1049,Z1049⟩,⟨Z1831,Z6770,Z1831,Z1831⟩,⟨(R u57 Z2940 57),Z7502,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4458 u96 96) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1195,(R (R Z5518 u96 96) u120 120),Z1195,Z1195⟩,⟨Z2030,Z6886,Z2030,Z2030⟩,⟨Z3372,Z7713,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z562 12),(R Z4981 u96 96),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u12 Z1402 12),(R Z5660 u120 120),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u126 Z2393 126),Z7058,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3594⟩,⟨⟨(R u65 Z854 65),(R Z5128 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),(R Z6162 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2673,Z7249,Z2673,Z2673⟩,Z3808⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4244 u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1079,(R Z5358 u90 90),Z1079,Z1079⟩,⟨Z1855,Z6805,Z1855,Z1855⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7548,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4584,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R (R Z5563 u109 109) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),Z6909,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3437,Z7755,Z3437,Z3437⟩⟩,⟨⟨(R Z650 u109 109),(R Z5027 u107 107),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5694,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2541 121),(R Z7105 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3649⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5163 u84 84) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1736,(R Z6562 u116 116),Z1736,Z1736⟩,⟨Z2690,(R Z7281 u116 116),Z2690,Z2690⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4087 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z975,(R Z5237 u96 96),Z975,Z975⟩,⟨Z1764,Z6731,Z1764,Z1764⟩,⟨(R u126 Z2807 126),(R Z7409 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z271,Z4352,Z271,Z271⟩,⟨Z1126,Z5429,Z1126,Z1126⟩,⟨(R Z1922 u109 109),(R Z6837 u116 116),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7612,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4721 u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1363,(R Z5611 u96 96),Z1363,Z1363⟩,⟨(R Z2210 u47 47),Z6976,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3512,Z7822,Z3512,Z3512⟩⟩,⟨⟨Z699,(R (R Z5076 u84 84) u90 90),Z699,Z699⟩,⟨(R Z1499 u125 125),(R Z5786 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2612 u116 116),Z7159,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4147 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z992,Z5275,Z992,Z992⟩,⟨Z1819,Z6753,Z1819,Z1819⟩,⟨(R (R Z2874 u103 103) u120 120),Z7470,(R (R Z2874 u103 103) u120 120),(R (R Z2874 u103 103) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4423 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R (R Z5485 u109 109) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1971,(R Z6861 u116 116),Z1971,Z1971⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7683 u116 116),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u12 Z550 12),Z4935,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1389,(R Z5639 u96 96),Z1389,Z1389⟩,⟨(R u112 Z2285 112),(R Z7032 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3551⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R Z5113 u84 84),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨(R u127 Z1597 127),(R Z5857 u120 120),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2660 u116 116),Z7204,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4203 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1056,(R (R Z5341 u90 90) u96 96),Z1056,Z1056⟩,⟨Z1835,Z6783,Z1835,Z1835⟩,⟨(R u57 Z2947 57),Z7513,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4463 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1201,(R Z5523 u107 107),Z1201,Z1201⟩,⟨(R Z2054 u48 48),Z6890,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3378,(R Z7728 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z566 12),(R Z4989 u96 96),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u12 Z1406 12),Z5666,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u112 (R u111 Z2485 111) 112),Z7068,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,Z3609⟩,⟨⟨Z875,(R (R Z5135 u84 84) u120 120),Z875,Z875⟩,⟨(R u65 Z1698 65),Z6310,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2677,(R Z7255 u116 116),Z2677,Z2677⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4254 u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5371 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1865 u116 116),Z6809,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z3020 57),Z7567,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4616 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R Z5588 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,Z6922,Z2151,Z2151⟩,⟨Z3447,Z7765,Z3447,Z3447⟩⟩,⟨⟨Z654,(R Z5048 u120 120),Z654,Z654⟩,⟨Z1459,Z5700,Z1459,Z1459⟩,⟨(R u121 Z2548 121),Z7123,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3661⟩,⟨⟨Z938,(R Z5178 u84 84),Z938,Z938⟩,⟨Z1744,(R Z6682 u116 116),Z1744,Z1744⟩,⟨(R (R Z2740 u54 54) u61 61),Z7293,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3966,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z958,(R (R Z5187 u84 84) u120 120),Z958,Z958⟩,⟨Z1752,Z6715,Z1752,Z1752⟩,⟨Z2757,Z7302,Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4266 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1106,(R Z5380 u90 90),Z1106,Z1106⟩,⟨(R Z1870 u116 116),Z6817,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z3034 57),Z7581,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4679,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1290,(R Z5594 u96 96),Z1290,Z1290⟩,⟨Z2164,Z6935,Z2164,Z2164⟩,⟨Z3472,(R Z7792 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5061 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5723 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2576,Z7133,Z2576,Z2576⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4116,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,(R Z5245 u96 96),Z980,Z980⟩,⟨Z1788,Z6737,Z1788,Z1788⟩,⟨Z2825,Z7440,Z2825,Z2825⟩⟩,⟨⟨Z291,(R Z4371 u96 96),Z291,Z291⟩,⟨(R u7 Z1135 7),(R (R Z5435 u96 96) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1931,Z6844,Z1931,Z1931⟩,⟨(R u126 Z3206 126),(R Z7632 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4909 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1372,(R (R (R Z5617 u96 96) u107 107) u109 109),Z1372,Z1372⟩,⟨Z2245,Z6995,Z2245,Z2245⟩,⟨Z3525,(R Z7844 u116 116),Z3525,Z3525⟩⟩,⟨⟨Z704,(R (R Z5086 u84 84) u90 90),Z704,Z704⟩,⟨Z1553,(R Z5805 u107 107),Z1553,Z1553⟩,⟨Z2630,Z7173,Z2630,Z2630⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4172 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1030,Z5298,Z1030,Z1030⟩,⟨Z1824,Z6758,Z1824,Z1824⟩,⟨(R u64 Z2887 64),(R Z7481 u116 116),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4434 u96 96) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z5500 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1976,Z6869,Z1976,Z1976⟩,⟨Z3337,Z7693,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z555 12),(R Z4948 u90 90),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1394,(R (R Z5647 u96 96) u120 120),Z1394,Z1394⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z7045,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3569⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5119 u84 84) u96 96) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 Z1615 64),(R Z5869 u120 120),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2665,Z7227,Z2665,Z2665⟩,Z3795⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4219 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,(R (R Z5347 u90 90) u96 96),Z1070,Z1070⟩,⟨Z1844,(R Z6791 u116 116),Z1844,Z1844⟩,⟨(R u121 Z2955 121),Z7524,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4506,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5530,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u112 Z2071 112),Z6895,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3386,Z7743,Z3386,Z3386⟩⟩,⟨⟨Z615,Z5000,Z615,Z615⟩,⟨(R u12 Z1411 12),(R (R Z5677 u107 107) u120 120),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R (R u112 Z2506 112) u128 128),Z7075,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,Z3632⟩,⟨⟨Z897,(R (R Z5148 u84 84) u107 107),Z897,Z897⟩,⟨Z1712,Z6410,Z1712,Z1712⟩,⟨Z2682,Z7267,Z2682,Z2682⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4067,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z967 u84 84),(R (R Z5205 u90 90) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1757,Z6719,Z1757,Z1757⟩,⟨(R Z2766 u125 125),Z7345,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4292 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1113,(R Z5403 u90 90),Z1113,Z1113⟩,⟨Z1879,Z6825,Z1879,Z1879⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7590,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4699 u120 120),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5599 u96 96) u107 107),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2180,Z6941,Z2180,Z2180⟩,⟨Z3498,Z7803,Z3498,Z3498⟩⟩,⟨⟨Z683,(R (R Z5065 u84 84) u109 109),Z683,Z683⟩,⟨Z1485,(R Z5755 u107 107),Z1485,Z1485⟩,⟨(R (R Z2586 u54 54) u58 58),Z7148,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4128 u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z984,(R Z5255 u120 120),Z984,Z984⟩,⟨Z1794,Z6741,Z1794,Z1794⟩,⟨(R Z2849 u63 63),Z7447,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z298,(R Z4387 u107 107),Z298,Z298⟩,⟨(R u7 Z1143 7),(R (R Z5440 u96 96) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6850,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7637,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z519,(R (R Z4918 u84 84) u120 120),Z519,Z519⟩,⟨Z1377,(R (R (R Z5622 u96 96) u107 107) u120 120),Z1377,Z1377⟩,⟨(R u12 Z2252 12),Z7009,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3531⟩,⟨⟨(R u7 Z716 7),(R Z5100 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1574,(R (R Z5825 u109 109) u120 120),Z1574,Z1574⟩,⟨Z2651,Z7191,Z2651,Z2651⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4180 u84 84) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,(R (R Z5314 u90 90) u96 96),Z1044,Z1044⟩,⟨Z1828,Z6763,Z1828,Z1828⟩,⟨Z2897,(R Z7499 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z339 7),(R Z4451 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,(R Z5509 u96 96),Z1182,Z1182⟩,⟨(R u7 Z1990 7),(R Z6883 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3352,Z7706,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z559 12),(R Z4971 u109 109),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1398,(R Z5655 u109 109),Z1398,Z1398⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z7051 u116 116),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3579⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5124 u84 84) u96 96) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),Z6126,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2670,Z7244,Z2670,Z2670⟩,Z3803⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4239,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1075,(R Z5352 u90 90),Z1075,Z1075⟩,⟨Z1849,Z6796,Z1849,Z1849⟩,⟨(R u121 Z2962 121),Z7541,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z386,Z4548,Z386,Z386⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5549,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u57 Z2086 57),Z6900,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3427,(R Z7752 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z631,Z5017,Z631,Z631⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R Z5684 u109 109) u120 120),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2518 57),Z7085,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3644⟩,⟨⟨(R Z913 u84 84),(R (R Z5154 u84 84) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1729,Z6538,Z1729,Z1729⟩,⟨Z2686,(R Z7276 u116 116),Z2686,Z2686⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4076,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z972,Z5233,Z972,Z972⟩,⟨Z1761,Z6724,Z1761,Z1761⟩,⟨(R Z2771 u125 125),Z7379,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z268,(R Z4308 u90 90),Z268,Z268⟩,⟨Z1123,(R (R Z5412 u90 90) u120 120),Z1123,Z1123⟩,⟨Z1903,Z6832,Z1903,Z1903⟩,⟨(R u64 Z3089 64),(R Z7595 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z459,(R Z4711 u120 120),Z459,Z459⟩,⟨Z1352,(R Z5606 u96 96),Z1352,Z1352⟩,⟨Z2188,Z6964,Z2188,Z2188⟩,⟨Z3505,(R Z7810 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z692,(R Z5071 u84 84),Z692,Z692⟩,⟨(R Z1496 u125 125),(R Z5766 u109 109),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2608 u116 116),Z7154,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3708⟩⟩,⟨⟨⟨Z35,(R (R Z4139 u84 84) u96 96),Z35,Z35⟩,⟨Z988,(R Z5268 u107 107),Z988,Z988⟩,⟨(R (R Z1816 u103 103) u107 107),Z6749,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨Z2864,Z7452,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z317 7),(R Z4412 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R Z5470 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1960,Z6857,Z1960,Z1960⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7650 u116 116),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u12 Z547 12),Z4927,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1384,(R (R Z5628 u96 96) u109 109),Z1384,Z1384⟩,⟨(R u12 Z2262 12),Z7018,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3546⟩,⟨⟨(R u12 Z770 12),(R Z5109 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1590,(R (R Z5835 u109 109) u120 120),Z1590,Z1590⟩,⟨Z2657,Z7195,Z2657,Z2657⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4199,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,(R (R Z5337 u90 90) u120 120),Z1051,Z1051⟩,⟨Z1832,Z6772,Z1832,Z1832⟩,⟨(R u57 Z2941 57),Z7508,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4459 u96 96) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1197,(R Z5519 u96 96),Z1197,Z1197⟩,⟨Z2042,Z6887,Z2042,Z2042⟩,⟨Z3373,(R Z7716 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z563 12),(R (R Z4982 u96 96) u107 107),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1403,Z5661,Z1403,Z1403⟩,⟨(R u126 Z2394 126),Z7060,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3595⟩,⟨⟨(R u65 Z856 65),(R Z5132 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),Z6166,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2674,Z7251,Z2674,Z2674⟩,Z3809⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4246,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1082,(R (R Z5360 u90 90) u120 120),Z1082,Z1082⟩,⟨Z1857,Z6806,Z1857,Z1857⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7550 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4600 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R Z5578 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2119 121),Z6911,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3439,(R Z7757 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5032 u109 109),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5695 u120 120),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u121 Z2542 121),Z7114,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3651⟩,⟨⟨Z917,(R (R Z5166 u84 84) u109 109),Z917,Z917⟩,⟨Z1738,Z6614,Z1738,Z1738⟩,⟨Z2691,Z7283,Z2691,Z2691⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4088 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z976,(R (R Z5238 u96 96) u107 107),Z976,Z976⟩,⟨Z1765,Z6732,Z1765,Z1765⟩,⟨(R u126 Z2815 126),Z7412,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z287,(R Z4358 u120 120),Z287,Z287⟩,⟨Z1127,(R Z5431 u96 96),Z1127,Z1127⟩,⟨(R (R Z1923 u103 103) u109 109),Z6838,(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨(R Z3120 u128 128),Z7613,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4722 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1364,(R Z5612 u96 96),Z1364,Z1364⟩,⟨(R Z2212 u47 47),(R Z6980 u116 116),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3517,Z7823,Z3517,Z3517⟩⟩,⟨⟨Z700,(R (R Z5078 u84 84) u90 90),Z700,Z700⟩,⟨(R u126 Z1535 126),(R (R (R Z5793 u107 107) u109 109) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2613,Z7163,Z2613,Z2613⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4151 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z996,(R (R Z5282 u107 107) u120 120),Z996,Z996⟩,⟨Z1820,Z6754,Z1820,Z1820⟩,⟨(R u64 Z2883 64),(R Z7472 u116 116),(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4424 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R Z5486 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1972,Z6864,Z1972,Z1972⟩,⟨Z3318,Z7689,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z551 12),(R Z4940 u90 90),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1390,(R (R Z5640 u96 96) u120 120),Z1390,Z1390⟩,⟨(R (R Z2292 u76 76) u107 107),Z7038,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3563⟩,⟨⟨Z811,(R (R Z5115 u84 84) u96 96),Z811,Z811⟩,⟨(R (R Z1600 u79 79) u96 96),Z5858,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R Z2661 u116 116),Z7205,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4204 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1058,(R (R Z5342 u90 90) u96 96),Z1058,Z1058⟩,⟨Z1836,Z6785,Z1836,Z1836⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7515,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4464 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1203,(R Z5524 u109 109),Z1203,Z1203⟩,⟨(R Z2055 u48 48),Z6891,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3380,(R Z7732 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u12 Z569 12),Z4992,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1407,Z5667,Z1407,Z1407⟩,⟨(R u112 (R u111 Z2487 111) 112),Z7069,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,Z3610⟩,⟨⟨Z877,(R Z5136 u84 84),Z877,Z877⟩,⟨(R u65 Z1700 65),(R Z6342 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2678,Z7261,Z2678,Z2678⟩,Z3824⟩⟩,⟨⟨⟨Z194,(R Z4260 u90 90),Z194,Z194⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5376 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1866,Z6812,Z1866,Z1866⟩,⟨(R u57 Z3021 57),Z7568,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4627 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R (R Z5589 u96 96) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6924,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3451,(R Z7768 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z657,Z5049,Z657,Z657⟩,⟨Z1461,(R Z5702 u120 120),Z1461,Z1461⟩,⟨(R u121 Z2550 121),Z7124,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3663⟩,⟨⟨Z940,(R (R Z5180 u84 84) u120 120),Z940,Z940⟩,⟨Z1746,(R Z6694 u116 116),Z1746,Z1746⟩,⟨(R (R Z2741 u54 54) u61 61),Z7296,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27271 ok27271)
