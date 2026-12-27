import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s29694 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026937272333533268) (lf 57349) (lf 57349)) (node (lf 88858040197222780681601030) (lf 9150548933142830039098) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495237412451287052) (lf 1103503965637296166) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712130775) (lf 6789194543922755797030) (lf 16712130775) (lf 16712130775))) (node (node (lf 1155211) (lf 8633913981795782049820) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 1117010363788755030) (lf 7449468967) (lf 7449468967)) (node (lf 1549291054346977364) (lf 1130534361910591562) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3178773) (lf 8781623067663315697738) (lf 3178773) (lf 3178773))) (node (node (lf 7822230220957683957892) (lf 1026938369496236072) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524279136297) (lf 1130494775330652172) (lf 66524279136297) (lf 66524279136297)) (node (lf 15772442787) (lf 7969669056758351577100) (lf 15772442787) (lf 15772442787)) (lf 3227975)) (node (node (lf 103914386137229) (lf 837768495193604148) (lf 103914386137229) (lf 103914386137229)) (node (lf 8338874188302428700867) (lf 1103490770692259866) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1126030764565946570) (lf 7969786155846221561878) (lf 1126030764565946570) (lf 1126030764565946570)) (lf 774704907143184412))) (node (node (node (lf 1597573) (lf 126450683084811) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 116554675683404) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916739) (lf 1103489672657010736) (lf 14295916739) (lf 14295916739)) (node (lf 1121530463204868280) (lf 7969903258232626429990) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 253969) (lf 1116978477548699676) (lf 253969) (lf 253969)) (node (lf 12148170899) (lf 1117021358502264928) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224209946) (lf 6493920521460625080328) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178785)) (node (node (lf 118209782210711) (lf 810742497369554988) (lf 118209782210711) (lf 118209782210711)) (node (lf 9224227824150620029082) (lf 1130494775867523092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003074085041038983332) (lf 8560027917512914272268) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3539285)) (node (node (lf 4228112407) (lf 1116991671688233012) (lf 4228112407) (lf 4228112407)) (node (lf 12027664488512300269574) (lf 134702925594656) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943847) (lf 6789149501329412243482) (lf 16040943847) (lf 16040943847)) (lf 100064618266664))) (node (node (node (lf 1409392645) (lf 136348502573176) (lf 1409392645) (lf 1409392645)) (node (lf 32438747504683) (lf 136347898544204) (lf 32438747504683) (lf 32438747504683)) (node (lf 117112149942421) (lf 1130522266074546232) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523604031) (lf 1044957166320730154) (lf 8523604031) (lf 8523604031))) (node (node (lf 1204243) (lf 1053936877918584872) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 1103464381204840456) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510666338460) (lf 8781397851398063046664) (lf 121510666338460) (lf 121510666338460)) (lf 3440941)) (node (node (lf 118759605059720) (lf 94564443062316) (lf 118759605059720) (lf 118759605059720)) (node (lf 34638576148511) (lf 1130488178931875862) (lf 34638576148511) (lf 34638576148511)) (node (lf 135805189808295) (lf 7969903243938975268876) (lf 135805189808295) (lf 135805189808295)) (lf 3539301)) (node (node (lf 2885984291) (lf 100064014467126) (lf 2885984291) (lf 2885984291)) (node (lf 1630345) (lf 137999715483684) (lf 1630345) (lf 1630345)) (node (lf 1666396739890462770) (lf 828753594659684384) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 94567328907308))) (node (node (node (lf 1122439) (lf 8043555121041219354652) (lf 1122439) (lf 1122439)) (node (lf 1351104630041640972) (lf 9150639019429028773972) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 122610110881943) (lf 1103500669115629636) (lf 122610110881943) (lf 122610110881943)) (node (lf 3547567) (lf 8560199078488010473528) (lf 3547567) (lf 3547567))) (node (node (lf 10537312403) (lf 963872580610506792) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 1103490769484300296) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610177982622) (lf 5682263784414951669772) (lf 122610177982622) (lf 122610177982622)) (lf 3440955)) (node (node (lf 120407194820755) (lf 9150611975841031946284) (lf 120407194820755) (lf 120407194820755)) (node (lf 12752224432) (lf 1130514567211335702) (lf 12752224432) (lf 12752224432)) (node (lf 16712016103) (lf 8560036929110215540756) (lf 16712016103) (lf 16712016103)) (lf 3424627)) (node (node (lf 125905692565667) (lf 1116992771199860790) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829040083011) (lf 1130531060825522212) (lf 58829040083011) (lf 58829040083011)) (node (lf 9224480056518695862450) (lf 1044925280483098660) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1116992772475125814)))) (node (node (node (node (lf 548869) (lf 116557561708628) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 981886981804605498) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 1130534359494672422) (lf 7449731147) (lf 7449731147)) (node (lf 16577650871) (lf 7010591501604692099110) (lf 16577650871) (lf 16577650871))) (node (node (lf 24740152582149) (lf 85770363306012) (lf 24740152582149) (lf 24740152582149)) (node (lf 11215841098488869093392) (lf 1026940570264436826) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564384981) (lf 1103512765085892696) (lf 14564384981) (lf 14564384981)) (lf 3211543)) (node (node (lf 10256777031044682629126) (lf 119855223881768) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1515703) (lf 1130507969470382092) (lf 1515703) (lf 1515703)) (node (lf 57731139018789) (lf 693631311247785996) (lf 57731139018789) (lf 57731139018789)) (lf 3162443)) (node (node (lf 990895282651873428) (lf 98964502839348) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11953868503918561476612) (lf 1130522264061280282) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906726117) (lf 8191210135125922136086) (lf 15906726117) (lf 15906726117)) (lf 954848892238331932))) (node (node (node (lf 1204363) (lf 9060728928) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 1117010363385823308) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430134419) (lf 1130514568956166192) (lf 14430134419) (lf 14430134419)) (node (lf 2056429) (lf 8560262118987189125158) (lf 2056429) (lf 2056429))) (node (node (lf 647199) (lf 8634112140179386712092) (lf 647199) (lf 647199)) (node (lf 12550824099) (lf 9150621013826612281444) (lf 12550824099) (lf 12550824099)) (node (lf 121510733373595) (lf 792708304429383688) (lf 121510733373595) (lf 121510733373595)) (lf 3162407)) (node (node (lf 14563860629) (lf 6863008545114027376684) (lf 14563860629) (lf 14563860629)) (node (lf 1548475) (lf 1130507970007253012) (lf 1548475) (lf 1548475)) (node (lf 61029942616103) (lf 8560036924712169029644) (lf 61029942616103) (lf 61029942616103)) (lf 3359067)) (node (node (lf 12819095707) (lf 8634112153373526245428) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768159698950) (lf 138001997414432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958121) (lf 7010591495007622332442) (lf 1958121) (lf 1958121)) (lf 116557561364520))) (node (node (node (lf 10000343173) (lf 810733698323644444) (lf 10000343173) (lf 10000343173)) (node (lf 58827831894059) (lf 963886876946251860) (lf 58827831894059) (lf 58827831894059)) (node (lf 9003002018649834406036) (lf 1130534360702631992) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1040481) (lf 7969885249331675054128) (lf 1040481) (lf 1040481))) (node (node (lf 10134659219) (lf 954862082686615592) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930791) (lf 137997836353544) (lf 34638441930791) (lf 34638441930791)) (node (lf 69825498701911) (lf 7969786148149640167432) (lf 69825498701911) (lf 69825498701911)) (lf 3244337)) (node (node (lf 50029725442067) (lf 9150539918246993887276) (lf 50029725442067) (lf 50029725442067)) (node (lf 11732696719070564040734) (lf 1130493676490096662) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 9076843046387410583718) (lf 6125012668180596998164) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309929)) (node (node (lf 12013838499) (lf 954863185017077814) (lf 12013838499) (lf 12013838499)) (node (lf 1908933) (lf 1130504672546062372) (lf 1908933) (lf 1908933)) (node (lf 2007251) (lf 1044931877552914464) (lf 2007251) (lf 2007251)) (lf 837768496066019380))) (node (node (node (lf 1122313) (lf 9150359765465805717532) (lf 1122313) (lf 1122313)) (node (lf 1062946280693858444) (lf 8412697199984778100822) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609976533143) (lf 1130534361507938372) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260681) (lf 8781650079365475319864) (lf 3260681) (lf 3260681))) (node (node (lf 117108525670547) (lf 6443073576) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642742935) (lf 1130522262853320712) (lf 105015642742935) (lf 105015642742935)) (node (lf 1859683) (lf 666609713483513868) (lf 1859683) (lf 1859683)) (lf 3162431)) (node (node (lf 8043492070650799079562) (lf 9150638997438796218412) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294659) (lf 1103509462121775126) (lf 4765294659) (lf 4765294659)) (node (lf 1908965) (lf 7969903248337021779988) (lf 1908965) (lf 1908965)) (lf 3375481)) (node (node (lf 125905692565637) (lf 8634112154473037873206) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 1103478676869480486) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007221) (lf 7305739405685070168100) (lf 2007221) (lf 2007221)) (lf 981886982677020730)))) (node (node (node (node (lf 286739) (lf 119856096346202) (lf 286739) (lf 286739)) (node (lf 1035927981061849222) (lf 9150611983537613340730) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 138001997414442) (lf 1728595) (lf 1728595)) (node (lf 8121032793) (lf 7969822193439333613606) (lf 8121032793) (lf 8121032793))) (node (node (lf 80999653353768227677749252) (lf 954848891365916700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 1053962168028708954) (lf 1466419) (lf 1466419)) (node (lf 16711885013) (lf 1130534363252768862) (lf 16711885013) (lf 16711885013)) (lf 3326231)) (node (node (lf 12282159251) (lf 136347495694376) (lf 12282159251) (lf 12282159251)) (node (lf 2039993) (lf 1130531059214909452) (lf 2039993) (lf 2039993)) (node (lf 1603338648727093284) (lf 738667307118886924) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3457357)) (node (node (lf 1302559) (lf 954862085505450036) (lf 1302559) (lf 1302559)) (node (lf 15369543875) (lf 1130534358689366042) (lf 15369543875) (lf 15369543875)) (node (lf 15906676909) (lf 8781623039076013375510) (lf 15906676909) (lf 15906676909)) (lf 1053928084040663068))) (node (node (node (lf 1597587) (lf 1117018061242564708) (lf 1597587) (lf 1597587)) (node (lf 31338833158153) (lf 128649974775884) (lf 31338833158153) (lf 31338833158153)) (node (lf 1744981) (lf 1130525564072607792) (lf 1744981) (lf 1744981)) (node (lf 2007261) (lf 1044931877552914474) (lf 2007261) (lf 2007261))) (node (node (lf 1302663) (lf 810742494416699432) (lf 1302663) (lf 1302663)) (node (lf 1387139475112869924) (lf 1117018060370149476) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 9224371956933029675210) (lf 6789140484234552836104) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326247)) (node (node (lf 12416360585) (lf 8412535047308448284716) (lf 12416360585) (lf 12416360585)) (node (lf 1548469) (lf 1130514567077117972) (lf 1548469) (lf 1548469)) (node (lf 108203214755541699262988326) (lf 8560081960708442816524) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3277151)) (node (node (lf 14966841503) (lf 8043618185729653817398) (lf 14966841503) (lf 14966841503)) (node (lf 127008023044291) (lf 134705073340448) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941681) (lf 8560117997202043240474) (lf 1941681) (lf 1941681)) (lf 136348502523944))) (node (node (node (lf 13221601413) (lf 85768349745180) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267570048622602) (lf 1117009263874277460) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 52232775721031) (lf 1130514569895690302) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 8560289146082511536176) (lf 3195139) (lf 3195139))) (node (node (lf 10403111059) (lf 1116991671687872552) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407855654) (lf 137997836435464) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825364451359) (lf 7453313342881852227592) (lf 69825364451359) (lf 69825364451359)) (lf 3424565)) (node (node (lf 85231410240267290920763402) (lf 9150548925446248644652) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819292319) (lf 1103478675795738646) (lf 12819292319) (lf 12819292319)) (node (lf 66527500755045) (lf 7969687075554907602964) (lf 66527500755045) (lf 66527500755045)) (lf 3457387)) (node (node (lf 1017911383462019235) (lf 9150548930943806783542) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1908953) (lf 1103490771363348516) (lf 1908953) (lf 1908953)) (node (lf 2023635) (lf 6789149506826970382372) (lf 2023635) (lf 2023635)) (lf 837769590141796359))) (node (node (node (lf 1188972292462395396) (lf 8412526031313100505116) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3288719403) (lf 1026938369496318038) (lf 3288719403) (lf 3288719403)) (node (lf 9076770979996205891734) (lf 1130525565549002822) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195149) (lf 8191327250706466537534) (lf 3195149) (lf 3195149))) (node (node (lf 14295474325) (lf 963886874261880872) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651925158) (lf 1130531058946473992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504023779) (lf 7231790286609372577804) (lf 15504023779) (lf 15504023779)) (lf 3350935)) (node (node (lf 1286173) (lf 8043600170231632674868) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 1130493676758532122) (lf 13624713411) (lf 13624713411)) (node (lf 61030076801067) (lf 7305649325995941199894) (lf 61030076801067) (lf 61030076801067)) (lf 3506553)) (node (node (lf 1026915284114751620) (lf 1116992771602710582) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119860392116362) (lf 1103486373450989606) (lf 119860392116362) (lf 119860392116362)) (node (lf 8121147479) (lf 7969885242734605287460) (lf 8121147479) (lf 8121147479)) (lf 1053944576715079738)))) (node (node (node (node (lf 1106053) (lf 1117012563684425818) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 9150639005135377612858) (lf 31338833174565) (lf 31338833174565)) (node (lf 6107586627) (lf 138004279394346) (lf 6107586627) (lf 6107586627)) (node (lf 1121531563521933528) (lf 7969849215037097885734) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 774704907278172292) (lf 8634058096983858167836) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3691405347) (lf 1117018059967332448) (lf 3691405347) (lf 3691405347)) (node (lf 1794139) (lf 6493884492663606050824) (lf 1794139) (lf 1794139)) (lf 3277083)) (node (node (lf 14429905047) (lf 126452293746728) (lf 14429905047) (lf 14429905047)) (node (lf 1414164371814629402) (lf 134700106776596) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9003074085041039229124) (lf 6125057699778824273932) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3391829)) (node (node (lf 6375612447) (lf 8634058110177997701172) (lf 6375612447) (lf 6375612447)) (node (lf 15369543813) (lf 16844668960) (lf 15369543813) (lf 15369543813)) (node (lf 69826438324303) (lf 828746997589868570) (lf 69826438324303) (lf 69826438324303)) (lf 94567060045864))) (node (node (node (lf 872488965) (lf 128651317035015) (lf 872488965) (lf 872488965)) (node (lf 57728186064937) (lf 125352782102604) (lf 57728186064937) (lf 57728186064937)) (node (lf 1531272257522516036) (lf 1130534360165761072) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1810621) (lf 999900278654697514) (lf 1810621) (lf 1810621))) (node (node (lf 3288473613) (lf 963864884028997672) (lf 3288473613) (lf 3288473613)) (node (lf 1387139475112755220) (lf 1117021358905032810) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9224371956382669815962) (lf 6789149491433807593480) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244331)) (node (node (lf 101165137297544) (lf 819749698637578284) (lf 101165137297544) (lf 101165137297544)) (node (lf 12685058205) (lf 1103509461987557396) (lf 12685058205) (lf 12685058205)) (node (lf 131407143526567) (lf 8191183108030599725068) (lf 131407143526567) (lf 131407143526567)) (lf 3391845)) (node (node (lf 10625756950164884652048) (lf 9150422830154240180278) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15637995717) (lf 138004682096672) (lf 15637995717) (lf 15637995717)) (node (lf 974899) (lf 747687700647411744) (lf 974899) (lf 974899)) (lf 819749699509993516))) (node (node (node (lf 73735) (lf 1116978477548240924) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 9150611997831264501844) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641372183) (lf 1103509464806129726) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260675) (lf 8560181064089500958776) (lf 3260675) (lf 3260675))) (node (node (lf 7748434236364146507923) (lf 100062001020968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 1103486371437723656) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967062742) (lf 7969903241739952013320) (lf 14967062742) (lf 14967062742)) (lf 3359031)) (node (node (lf 87421711769747) (lf 1026915279752134700) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819308721) (lf 1103489670912180246) (lf 12819308721) (lf 12819308721)) (node (lf 1621361843598311464) (lf 972858889278324756) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3309935)) (node (node (lf 55528357437477) (lf 9150566945342316298294) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 1103500666968145956) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 8781397866791225835556) (lf 2056371) (lf 2056371)) (lf 981884783653765174))) (node (node (node (lf 106507) (lf 8486322014807327686684) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 9150611998930776129622) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348821) (lf 1130534361642156102) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244303) (lf 8560262136579375169606) (lf 3244303) (lf 3244303))) (node (node (lf 99516339626117) (lf 1053958868151468072) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 1130485979237498892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772475619) (lf 8191020978444014092300) (lf 15772475619) (lf 15772475619)) (lf 3227973)) (node (node (lf 18143888187405) (lf 9150404814656219037748) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 1130500273828397082) (lf 14161600707) (lf 14161600707)) (node (lf 1630361895557480490) (lf 891795194289405974) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3416479)) (node (node (lf 1368103) (lf 1116994970222952506) (lf 1368103) (lf 1368103)) (node (lf 1053962173196812426) (lf 1130512369261789222) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8523800631) (lf 8781623046772594769956) (lf 8523800631) (lf 8523800631)) (lf 136348770959436))))) (node (node (node (node (node (lf 90117) (lf 1026937272601968724) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 8486484160886587736122) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 182524098150412) (lf 1130525563401519142) (lf 182524098150412) (lf 182524098150412)) (node (lf 16712130743) (lf 7305703377987562766374) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269899) (lf 837755301054070812) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 1026940568519573594) (lf 7449600047) (lf 7449600047)) (node (lf 1549304248956297302) (lf 1103503968992739416) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3195157) (lf 8560289160376162697290) (lf 3195157) (lf 3195157))) (node (node (lf 1237015) (lf 1117010363385823272) (lf 1237015) (lf 1237015)) (node (lf 66524279119913) (lf 137998104870924) (lf 66524279119913) (lf 66524279119913)) (node (lf 8634112179769926238370) (lf 8191029985643268849676) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3260743)) (node (node (lf 121506572181645) (lf 98962489573428) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 1130512368456482842) (lf 1613893) (lf 1613893)) (node (lf 1126029664987136202) (lf 8191147084731138834454) (lf 1126029664987136202) (lf 1126029664987136202)) (lf 810733704162213916))) (node (node (node (lf 1204359) (lf 136348502524000) (lf 1204359) (lf 1204359)) (node (lf 57727649128487) (lf 1117009263874179148) (lf 57727649128487) (lf 57727649128487)) (node (lf 14295916691) (lf 1103490772168654896) (lf 14295916691) (lf 14295916691)) (node (lf 2056427) (lf 8191264187117543702566) (lf 2056427) (lf 2056427))) (node (node (lf 385041) (lf 85770363469852) (lf 385041) (lf 385041)) (node (lf 12550856883) (lf 128651317035104) (lf 12550856883) (lf 12550856883)) (node (lf 1558295504352788506) (lf 8559955857719852957704) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211553)) (node (node (lf 7896026205551422750854) (lf 8633886968994110799916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1126004373065261210) (lf 137998641741844) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1892455) (lf 6494001588452941152268) (lf 1892455) (lf 1892455)) (lf 3408215)) (node (node (lf 6375596055) (lf 98964503003188) (lf 6375596055) (lf 6375596055)) (node (lf 12027736546106338197510) (lf 138001460477984) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040935654) (lf 8191102050933888303130) (lf 16040935654) (lf 16040935654)) (lf 100064886702120))) (node (node (node (lf 4630618117) (lf 136347898544139) (lf 4630618117) (lf 4630618117)) (node (lf 58827026571307) (lf 963886874932985940) (lf 58827026571307) (lf 58827026571307)) (node (lf 119311307415701) (lf 1130525564609478712) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826438225983) (lf 7305739412282139934768) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1543675923) (lf 1116987273641295912) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 1130485978969063432) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826911) (lf 828737101985300488) (lf 1826911) (lf 1826911)) (lf 3457325)) (node (node (lf 118759605043336) (lf 1116987273641558060) (lf 118759605043336) (lf 118759605043336)) (node (lf 69823216705591) (lf 134700240994326) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266394310) (lf 8781623033578455236620) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359079)) (node (node (lf 2886000675) (lf 954863183003811894) (lf 2886000675) (lf 2886000675)) (node (lf 14564253833) (lf 1103478676735262756) (lf 14564253833) (lf 14564253833)) (node (lf 2023669) (lf 1044926379994693664) (lf 2023669) (lf 2023669)) (lf 1116987274916986924))) (node (node (node (lf 1237127) (lf 774704904257503260) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 1053958869493825620) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804250415303) (lf 1103503967650562116) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178761) (lf 8781560007372927746104) (lf 3178761) (lf 3178761))) (node (node (lf 12147925139) (lf 102261024309288) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669463) (lf 1130512367248523272) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332690018337) (lf 666609712812425228) (lf 53332690018337) (lf 53332690018337)) (lf 3473723)) (node (node (lf 120409073901723) (lf 1026915281496997932) (lf 120409073901723) (lf 120409073901723)) (node (lf 12752191664) (lf 1103500666028621846) (lf 12752191664) (lf 12752191664)) (node (lf 1908967) (lf 828743699055067156) (lf 1908967) (lf 1908967)) (lf 3506547)) (node (node (lf 125906229436579) (lf 100064014630966) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979623499) (lf 1103512761596231716) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040053) (lf 7010555471708161441828) (lf 2040053) (lf 2040053)) (lf 100064887291958)))) (node (node (node (node (lf 155659) (lf 981902375571374166) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 1053944574500405306) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 138000520839210) (lf 6375989319) (lf 6375989319)) (node (lf 1117028512710705334) (lf 7231952430489609371686) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 42333143965709) (lf 7896161312436369653788) (lf 42333143965709) (lf 42333143965709)) (node (lf 1369121227842879504) (lf 8634112174264247173210) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16711885015) (lf 1130534362850115672) (lf 16711885015) (lf 16711885015)) (lf 3227927)) (node (node (lf 10256777044239291965446) (lf 125351037239336) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16711622839) (lf 1130512367516958732) (lf 16711622839) (lf 16711622839)) (node (lf 1603338648727339076) (lf 6789095450437302304780) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3195211)) (node (node (lf 990895282651873420) (lf 7896161325630509187124) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11953940561512599404548) (lf 1103503964831989786) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906726061) (lf 8781505945485701529622) (lf 15906726061) (lf 15906726061)) (lf 981870490002604060))) (node (node (node (lf 1335435) (lf 8456503307) (lf 1335435) (lf 1335435)) (node (lf 31339370061861) (lf 117656200593484) (lf 31339370061861) (lf 31339370061861)) (node (lf 14698569923) (lf 1103500667773452336) (lf 14698569923) (lf 14698569923)) (node (lf 2056413) (lf 8781623047872106397734) (lf 2056413) (lf 2056413))) (node (node (lf 647215) (lf 9150638988642703196188) (lf 647215) (lf 647215)) (node (lf 12550824083) (lf 1035953267077333092) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066955) (lf 1044909887320227848) (lf 122610245066955) (lf 122610245066955)) (lf 3227943)) (node (node (lf 12416376969) (lf 7896026213243641315372) (lf 12416376969) (lf 12416376969)) (node (lf 12685107381) (lf 1103489670777962516) (lf 12685107381) (lf 12685107381)) (node (lf 57731273252903) (lf 909804095509184524) (lf 57731273252903) (lf 57731273252903)) (lf 3440987)) (node (node (lf 14966579355) (lf 9150639001836842729524) (lf 14966579355) (lf 14966579355)) (node (lf 14430036163) (lf 134703730999328) (lf 14430036163) (lf 14430036163)) (node (lf 16040927409) (lf 7453313352777456877594) (lf 16040927409) (lf 16040927409)) (lf 9328918568))) (node (node (node (lf 11074084997) (lf 819740897712603164) (lf 11074084997) (lf 11074084997)) (node (lf 58827831861283) (lf 9150566961834990714964) (lf 58827831861283) (lf 58827831861283)) (node (lf 9002984002601856041108) (lf 1103489673596534846) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 991329) (lf 8560181059691454447664) (lf 991329) (lf 991329))) (node (node (lf 10403094675) (lf 98962489376808) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930775) (lf 1130493675550572552) (lf 34638441930775) (lf 34638441930775)) (node (lf 69825498701903) (lf 8191147077034557440008) (lf 69825498701903) (lf 69825498701903)) (lf 3309873)) (node (node (lf 50031738724379) (lf 954857687458938924) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251522628260181950494) (lf 1130494776001740822) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9076870068535266164902) (lf 693635709294297108) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342697)) (node (node (lf 15235063971) (lf 8043744286519220420662) (lf 15235063971) (lf 15235063971)) (node (lf 1613961) (lf 1103486373316771876) (lf 1613961) (lf 1613961)) (node (lf 2007219) (lf 972888576092618784) (lf 2007219) (lf 2007219)) (lf 981883684142137396))) (node (node (node (lf 9740061023700435124228) (lf 774704906270769180) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062952877965025420) (lf 8634058128869695373398) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 9076798002144061571270) (lf 1130514570432561222) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293449) (lf 8781695115361749106744) (lf 3293449) (lf 3293449))) (node (node (lf 117110136283283) (lf 128649974612008) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322663) (lf 1103503963624030216) (lf 135802505322663) (lf 135802505322663)) (node (lf 6913040483) (lf 6493920523659648335884) (lf 6913040483) (lf 6913040483)) (lf 3244351)) (node (node (lf 8043618172539944263818) (lf 1053936879261270060) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5033730115) (lf 1130531059885998102) (lf 5033730115) (lf 5033730115)) (node (lf 16712016101) (lf 8781623037976501747732) (lf 16712016101) (lf 16712016101)) (lf 3408249)) (node (node (lf 125906229436549) (lf 1035927978309894198) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291179273090748661770) (lf 1130500274633703462) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023543) (lf 8560118002699601379364) (lf 2023543) (lf 2023543)) (lf 1026922978950807610)))) (node (node (node (node (lf 548883) (lf 1035947770123173978) (lf 548883) (lf 548883)) (node (lf 126456052375686) (lf 8634112156672061128762) (lf 126456052375686) (lf 126456052375686)) (node (lf 5839167571) (lf 138002265882666) (lf 5839167571) (lf 5839167571)) (node (lf 8121032761) (lf 8191183122324250886182) (lf 8121032761) (lf 8121032761))) (node (node (lf 81000833945388945089052676) (lf 963856088607408156) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 1117012562812010586) (lf 3691421747) (lf 3691421747)) (node (lf 1777877) (lf 1130534363923857512) (lf 1777877) (lf 1777877)) (lf 3162395)) (node (node (lf 14429642899) (lf 8456503336) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 1130534357749841932) (lf 1531963) (lf 1531963)) (node (lf 125909316706469) (lf 747674506507845644) (lf 125909316706469) (lf 125909316706469)) (lf 3490125)) (node (node (lf 2214846491) (lf 963869282746941492) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182403) (lf 134701180551200) (lf 125908377182403) (lf 125908377182403)) (node (lf 1957999) (lf 738675003700281370) (lf 1957999) (lf 1957999)) (lf 1116978478823964700))) (node (node (node (lf 1597603) (lf 126452293746699) (lf 1597603) (lf 1597603)) (node (lf 57728185999397) (lf 136347495694412) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933972369477) (lf 1103509463866605616) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007229) (lf 891813885987192874) (lf 2007229) (lf 2007229))) (node (node (lf 10604331142) (lf 819749693805658152) (lf 10604331142) (lf 10604331142)) (node (lf 1387139475112869908) (lf 9150639029324633423974) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9224371956933029675162) (lf 8560027915313891016712) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3457321)) (node (node (lf 14563844233) (lf 8486322023603420708908) (lf 14563844233) (lf 14563844233)) (node (lf 1548461) (lf 1103500665894404116) (lf 1548461) (lf 1548461)) (node (lf 131407277777095) (lf 7231952416195958210572) (lf 131407277777095) (lf 131407277777095)) (lf 3318163)) (node (node (lf 999903581552459926) (lf 837769592691966006) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1035945575395639430) (lf 138003608223776) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908913) (lf 8781478926086960513050) (lf 1908913) (lf 1908913)) (lf 136348770959400))) (node (node (node (lf 11074183301) (lf 1026906483658653724) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 116556689047636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 52232775720983) (lf 1103500668712976446) (lf 52232775720983) (lf 52232775720983)) (node (lf 3219847) (lf 7969849224932702535736) (lf 3219847) (lf 3219847))) (node (node (lf 14161207443) (lf 98964502642728) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 1103478674856214536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 105785658228184424664121374) (lf 8560117987306438590472) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3473717)) (node (node (lf 85232590831888008332066826) (lf 8634058105779951190060) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015844192414) (lf 1130500273559961622) (lf 105015844192414) (lf 105015844192414)) (node (lf 57731273498665) (lf 738671705165398036) (lf 57731273498665) (lf 57731273498665)) (lf 3506539)) (node (node (lf 1351717) (lf 981884780768084022) (lf 1351717) (lf 1351717)) (node (lf 1777801) (lf 1130512369127571492) (lf 1777801) (lf 1777801)) (node (lf 2023603) (lf 7010510435711887654948) (lf 2023603) (lf 2023603)) (lf 837769595577647158))) (node (node (node (lf 1188972292932182022) (lf 8486313007608072929308) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 3288719399) (lf 1053959967663194198) (lf 3288719399) (lf 3288719399)) (node (lf 9076798002144061472918) (lf 1103509465343000646) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244301) (lf 8560262132181328658494) (lf 3244301) (lf 3244301))) (node (node (lf 12147925125) (lf 116554675683368) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925142) (lf 1130534357481406472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15772459235) (lf 7305577262904345001996) (lf 15772459235) (lf 15772459235)) (lf 3547567)) (node (node (lf 18143888236565) (lf 819754094670823476) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 1130494776270176282) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 7969732112650693017622) (lf 61030076604459) (lf 61030076604459)) (lf 3539321)) (node (node (lf 1026919682161262724) (lf 981886979388571706) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128656485138570) (lf 1130507971215212582) (lf 128656485138570) (lf 128656485138570)) (node (lf 8121147447) (lf 8191264186018032074788) (lf 8121147447) (lf 8121147447)) (lf 1116994971498381370)))) (node (node (node (node (lf 1138821) (lf 119855828156506) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 1053944575842664506) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107586579) (lf 138004682096682) (lf 6107586579) (lf 6107586579)) (node (lf 1121531563521933496) (lf 8191210143922015158310) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85771370446980) (lf 9150566931048665137180) (lf 85771370446980) (lf 85771370446980)) (node (lf 12282405043) (lf 125352782102624) (lf 12282405043) (lf 12282405043)) (node (lf 52232909840411) (lf 8559919828922833928200) (lf 52232909840411) (lf 52232909840411)) (lf 3440925)) (node (node (lf 100615985488019) (lf 128651317035048) (lf 100615985488019) (lf 100615985488019)) (node (lf 1414162721943142426) (lf 137998641659924) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9003074085041039229092) (lf 6789140486433576091660) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424597)) (node (node (lf 2080595991) (lf 9150566944242804670516) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 134701985955872) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324271) (lf 855768595756744730) (lf 69826438324271) (lf 69826438324271)) (lf 94560953106443))) (node (node (node (lf 1409359877) (lf 128651921178730) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128457) (lf 1117019159478976588) (lf 57727649128457) (lf 57727649128457)) (node (lf 1531272257522515988) (lf 1130507972423172152) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1126034063100707004) (lf 1044936275599491114) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 2214731785) (lf 981879282806915112) (lf 2214731785) (lf 2214731785)) (node (lf 101716973625493) (lf 1130480481410842632) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853205) (lf 7305658325498614562824) (lf 14832853205) (lf 14832853205)) (lf 3260715)) (node (node (lf 118757323341960) (lf 8633913990591875072044) (lf 118757323341960) (lf 118757323341960)) (node (lf 12684992669) (lf 1130531059751780372) (lf 12684992669) (lf 12684992669)) (node (lf 127008828350631) (lf 8560117989505461846028) (lf 127008828350631) (lf 127008828350631)) (lf 3424613)) (node (node (lf 1297089471455674384) (lf 837769594705231926) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 13356277897) (lf 1103473179177041956) (lf 13356277897) (lf 13356277897)) (node (lf 811091) (lf 828752495148040224) (lf 811091) (lf 811091)) (lf 837764098019508268))) (node (node (node (lf 188423) (lf 85770363011100) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 1026937271729553492) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151126) (lf 1130531062570352702) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3285391) (lf 8781541992974418231352) (lf 3285391) (lf 3285391))) (node (node (lf 1220629) (lf 1026920777309929512) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 1130507969201946632) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610177982622) (lf 8560289124092278980616) (lf 122610177982622) (lf 122610177982622)) (lf 3424567)) (node (node (lf 120407194837147) (lf 1053936877919010860) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685090993) (lf 1103490770423824406) (lf 12685090993) (lf 12685090993)) (node (lf 1621361843598295080) (lf 6789140490831622602772) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3482023)) (node (node (lf 55528894308389) (lf 981884782781349942) (lf 55528894308389) (lf 55528894308389)) (node (lf 50033081294923) (lf 1103503965503078436) (lf 50033081294923) (lf 50033081294923)) (node (lf 1859795) (lf 792723697592254500) (lf 1859795) (lf 1859795)) (lf 100064887046198))) (node (node (node (lf 221195) (lf 8633895967397272535068) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 1026938371241181270) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882133) (lf 1103500669518282826) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 8781623065464292442182) (lf 3260687) (lf 3260687))) (node (node (lf 117108525670533) (lf 1117009263874179112) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515577) (lf 1130488178260787212) (lf 1515577) (lf 1515577)) (node (lf 15504007363) (lf 8559955859918876213260) (lf 15504007363) (lf 15504007363)) (lf 3342661)) (node (node (lf 1279039888305635348) (lf 819754096684089396) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235342531) (lf 1130504671874973722) (lf 15235342531) (lf 15235342531)) (node (lf 131407411962059) (lf 972859988790034454) (lf 131407411962059) (lf 131407411962059)) (lf 3383707)) (node (node (lf 30239321546787) (lf 8634031091878768312378) (lf 30239321546787) (lf 30239321546787)) (node (lf 42336231399437) (lf 1130514568285077542) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798647) (lf 8781695104366632828964) (lf 7986798647) (lf 7986798647)) (lf 963886877818667092))))) (node (node (node (node (node (lf 155653) (lf 1117009264881107028) (lf 155653) (lf 155653)) (node (lf 88859811120682653817520134) (lf 8634058113476532584506) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214727) (lf 1103509463195516966) (lf 5302214727) (lf 5302214727)) (node (lf 16577781975) (lf 8191147093527231856678) (lf 16577781975) (lf 16577781975))) (node (node (lf 1663115) (lf 85768350040092) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 1117012562409160794) (lf 1450033) (lf 1450033)) (node (lf 14564384981) (lf 1130525566756962392) (lf 14564384981) (lf 14564384981)) (node (lf 3227925) (lf 8781695125257353756746) (lf 3227925) (lf 3227925))) (node (node (lf 47832446984211) (lf 119853210615848) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416639157) (lf 1130500272888872972) (lf 12416639157) (lf 12416639157)) (node (lf 1876069) (lf 6051225687487578062860) (lf 1876069) (lf 1876069)) (lf 3293511)) (node (node (lf 846763051944411276) (lf 1035926877187440692) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55531042086981) (lf 1130514567479771162) (lf 55531042086981) (lf 55531042086981)) (node (lf 1126030764498763978) (lf 8560117995003019984918) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 819740903416971292))) (node (node (node (lf 1335431) (lf 136347495694347) (lf 1335431) (lf 1335431)) (node (lf 31338833174537) (lf 116556688949324) (lf 31338833174537) (lf 31338833174537)) (node (lf 14698602707) (lf 1130512369932877872) (lf 14698602707) (lf 14698602707)) (node (lf 2056411) (lf 8560199068592405823526) (lf 2056411) (lf 2056411))) (node (node (lf 647185) (lf 9150611967044938924060) (lf 647185) (lf 647185)) (node (lf 12282388643) (lf 136347898544224) (lf 12282388643) (lf 12282388643)) (node (lf 122610379350219) (lf 6789095448238279049224) (lf 122610379350219) (lf 122610379350219)) (lf 3244321)) (node (node (lf 10134659209) (lf 9150395803058917769260) (lf 10134659209) (lf 10134659209)) (node (lf 1126003273486450842) (lf 1103478675661520916) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 57731273482311) (lf 6789149493632830849036) (lf 57731273482311) (lf 57731273482311)) (lf 3178841)) (node (node (lf 6375858207) (lf 9150611980239078457396) (lf 6375858207) (lf 6375858207)) (node (lf 12027736550504384708614) (lf 134703328296992) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960233) (lf 8560036932408750424090) (lf 16040960233) (lf 16040960233)) (lf 102263909990440))) (node (node (node (lf 4630683653) (lf 136348771008632) (lf 4630683653) (lf 4630683653)) (node (lf 32438613270563) (lf 8412679184486756958292) (lf 32438613270563) (lf 32438613270563)) (node (lf 121510330671253) (lf 1103509464403476536) (lf 121510330671253) (lf 121510330671253)) (node (lf 14093884494345342271550) (lf 8560118009296671146032) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1812111379) (lf 94566456066088) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424645268) (lf 1130488177992351752) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332690034775) (lf 6789194527430081380360) (lf 53332690034775) (lf 53332690034775)) (lf 3522861)) (node (node (lf 1269787) (lf 94566456328236) (lf 1269787) (lf 1269787)) (node (lf 11732412989545260630046) (lf 137998775877654) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9076870068535266394278) (lf 693635708623208468) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408231)) (node (node (lf 6644097059) (lf 8634031089679745056822) (lf 6644097059) (lf 6644097059)) (node (lf 15637995657) (lf 1130500274499485732) (lf 15637995657) (lf 15637995657)) (node (lf 2056437) (lf 118753161723936) (lf 2056437) (lf 2056437)) (lf 94567329153068))) (node (node (node (lf 1368199) (lf 8412490002516081475612) (lf 1368199) (lf 1368199)) (node (lf 846773498580074636) (lf 1117009264277127252) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609976631495) (lf 1130525565414785092) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211529) (lf 8560262128882793775160) (lf 3211529) (lf 3211529))) (node (node (lf 14295408787) (lf 1053944574500093992) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841255) (lf 1130514566271811592) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510338081) (lf 6051198665889813790732) (lf 6510338081) (lf 6510338081)) (lf 3506491)) (node (node (lf 120409073868947) (lf 9150620983040286703660) (lf 120409073868947) (lf 120409073868947)) (node (lf 12617973936) (lf 1103503964563554326) (lf 12617973936) (lf 12617973936)) (node (lf 16712016103) (lf 972858889278406676) (lf 16712016103) (lf 16712016103)) (lf 3539315)) (node (node (lf 99517413499013) (lf 9150611981338590085174) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979639883) (lf 1130534359360454692) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007269) (lf 8560081973902582349860) (lf 2007269) (lf 2007269)) (lf 963872584167505978)))) (node (node (node (node (lf 286731) (lf 117657073090646) (lf 286731) (lf 286731)) (node (lf 100066766635142) (lf 1116994970223116346) (lf 100066766635142) (lf 100066766635142)) (node (lf 7449731143) (lf 138001057775658) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 7305739406784581795878) (lf 2039929) (lf 2039929))) (node (node (lf 42333143932933) (lf 954848889352650780) (lf 42333143932933) (lf 42333143932933)) (node (lf 1369121227842846736) (lf 1035947769519194202) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1777879) (lf 1103509466953613406) (lf 1777879) (lf 1777879)) (lf 3277079)) (node (node (lf 84023517546408279781031942) (lf 126450683084840) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1515701) (lf 1130514566540247052) (lf 1515701) (lf 1515701)) (node (lf 1603338648727339044) (lf 7010456379322219577356) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3375437)) (node (node (lf 8117414155484147122316) (lf 954862083492184116) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940565910645915652) (lf 1130525562596212762) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941733) (lf 8781541974282720559126) (lf 1941733) (lf 1941733)) (lf 85771235885084))) (node (node (node (lf 1597579) (lf 9329164384) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 125351037239372) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698569875) (lf 1130522265537675312) (lf 14698569875) (lf 14698569875)) (node (lf 2056381) (lf 8560289140584953397286) (lf 2056381) (lf 2056381))) (node (node (lf 81605370723245044590002182) (lf 1053928083168247836) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1482805) (lf 9150639028225121796196) (lf 1482805) (lf 1482805)) (node (lf 122610245001371) (lf 6125057697579801018376) (lf 122610245001371) (lf 122610245001371)) (lf 3260711)) (node (node (lf 14563860617) (lf 8043600165833586163756) (lf 14563860617) (lf 14563860617)) (node (lf 12685107373) (lf 1103490770289606676) (lf 12685107373) (lf 12685107373)) (node (lf 61029808136231) (lf 972854491231895564) (lf 61029808136231) (lf 61029808136231)) (lf 3473755)) (node (node (lf 12819095703) (lf 1053941277307781172) (lf 12819095703) (lf 12819095703)) (node (lf 15503777987) (lf 138002265882656) (lf 15503777987) (lf 15503777987)) (node (lf 1958065) (lf 7969822186842263846938) (lf 1958065) (lf 1958065)) (lf 126452897726504))) (node (node (node (lf 10000375941) (lf 954848888546983964) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 1026937269984690260) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9003002017000365523092) (lf 1103490773108179006) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162371) (lf 7969903263730184568880) (lf 3162371) (lf 3162371))) (node (node (lf 12013707411) (lf 1026919677798285352) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 1103473177297993736) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232909938767) (lf 8560081958509419560968) (lf 52232909938767) (lf 52232909938767)) (lf 3375413)) (node (node (lf 50031738740763) (lf 8043744281021662281772) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325111) (lf 134700241076246) (lf 12819325111) (lf 12819325111)) (node (lf 9076870067985174806694) (lf 6789095454835348815892) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359083)) (node (node (lf 12013854883) (lf 963870382258569270) (lf 12013854883) (lf 12013854883)) (node (lf 14564237449) (lf 1130507971080994852) (lf 14564237449) (lf 14564237449)) (node (lf 2056439) (lf 1071975465952673824) (lf 2056439) (lf 2056439)) (lf 98965375418420))) (node (node (node (lf 1188959098322862084) (lf 6715425576528734748700) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1062952877763625100) (lf 9150566962934502342742) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8191327264458147414166) (lf 1103500669249847366) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326217) (lf 7969885257028256448574) (lf 3326217) (lf 3326217))) (node (node (lf 10537312389) (lf 136347495530536) (lf 10537312389) (lf 10537312389)) (node (lf 135801968320663) (lf 1130525561388253192) (lf 135801968320663) (lf 135801968320663)) (node (lf 7181475939) (lf 6789068428839538032652) (lf 7181475939) (lf 7181475939)) (lf 3277119)) (node (node (lf 8043618171440365453450) (lf 1116987274044571692) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5033746499) (lf 1130534358420930582) (lf 5033746499) (lf 5033746499)) (node (lf 2040041) (lf 8191048005539336503318) (lf 2040041) (lf 2040041)) (lf 3449251)) (node (node (lf 810742502000967812) (lf 9150639002936354357302) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99740291233317385788735498) (lf 1103483074916057126) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523817079) (lf 8781478931584518651940) (lf 8523817079) (lf 8523817079)) (lf 1035930178205564986)))) (node (node (node (node (lf 548899) (lf 1035947770391609434) (lf 548899) (lf 548899)) (node (lf 1035927981061849222) (lf 9150620990736868098106) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107603027) (lf 138003205521450) (lf 6107603027) (lf 6107603027)) (node (lf 66527500640313) (lf 8560118003799113007142) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 81000834017446539126980612) (lf 9150548916650155622428) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 1035953265466703968) (lf 3959857203) (lf 3959857203)) (node (lf 16711885013) (lf 5460866824533992112136) (lf 16711885013) (lf 16711885013)) (lf 3195163)) (node (node (lf 12282224791) (lf 1117018059967332392) (lf 12282224791) (lf 12282224791)) (node (lf 34638576050203) (lf 1130485979774369812) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108474179749) (lf 855760899175350284) (lf 128108474179749) (lf 128108474179749)) (lf 3539277)) (node (node (lf 2214846487) (lf 8634040095779488186420) (lf 2214846487) (lf 2214846487)) (node (lf 15369674949) (lf 137999715434528) (lf 15369674949) (lf 15369674949)) (node (lf 69826438324327) (lf 747682203089240090) (lf 69826438324327) (lf 69826438324327)) (lf 85771236130844))) (node (node (node (lf 7158066364012550996100) (lf 126453166358630) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 8456503372) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933972369429) (lf 1130531061630828592) (lf 48933972369429) (lf 48933972369429)) (node (lf 1941725) (lf 909828284765110314) (lf 1941725) (lf 1941725))) (node (node (lf 1140957193) (lf 837764092583575592) (lf 1140957193) (lf 1140957193)) (node (lf 11363446580124630417428) (lf 1053968765098475622) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9224371956933029609626) (lf 8781388844198808289288) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162411)) (node (node (lf 14564139157) (lf 8633895976193365557292) (lf 14564139157) (lf 14564139157)) (node (lf 1548445) (lf 1103503964429336596) (lf 1548445) (lf 1548445)) (node (lf 131407277777063) (lf 7305739392490930634764) (lf 131407277777063) (lf 131407277777063)) (lf 3514795)) (node (node (lf 1297054836638056464) (lf 8486340043499488362550) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1630405) (lf 134705744511008) (lf 1630405) (lf 1630405)) (node (lf 130857723297968) (lf 7969903251635556663322) (lf 130857723297968) (lf 130857723297968)) (lf 9329164328))) (node (node (node (lf 13221666949) (lf 1035913683047612444) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 8486529211176512684116) (lf 1417261) (lf 1417261)) (node (lf 48934106488855) (lf 1103503967247908926) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 8191210153817619808312) (lf 3227907) (lf 3227907))) (node (node (lf 12013756563) (lf 954863182198259752) (lf 12013756563) (lf 12013756563)) (node (lf 93696104703966975552176150) (lf 1130500272620437512) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 105785658228184424395685918) (lf 7969849198544423469064) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3506485)) (node (node (lf 85232590957989897477251082) (lf 9150566939844758159404) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819341497) (lf 1130504671606538262) (lf 12819341497) (lf 12819341497)) (node (lf 66527500754985) (lf 747678904554356756) (lf 66527500754985) (lf 66527500754985)) (lf 3539307)) (node (node (lf 29139809902627) (lf 8412697182392592056374) (lf 29139809902627) (lf 29139809902627)) (node (lf 1908873) (lf 1103492970386636836) (lf 1908873) (lf 1908873)) (node (lf 2056419) (lf 7969741127546529169444) (lf 2056419) (lf 2056419)) (lf 100064886882358))) (node (node (node (lf 1122437) (lf 9150395794262824747036) (lf 1122437) (lf 1122437)) (node (lf 4228259887) (lf 1117010363385905238) (lf 4228259887) (lf 4228259887)) (node (lf 9076798001593970114710) (lf 1130531063107223622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162383) (lf 8560199086184591867974) (lf 3162383) (lf 3162383))) (node (node (lf 14295408773) (lf 1026937269984591912) (lf 14295408773) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 1103463281961631756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369789635) (lf 7453151215494289850380) (lf 15369789635) (lf 15369789635)) (lf 3178821)) (node (node (lf 18143888236557) (lf 8412535051706494795828) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 137999044395034) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545429098570) (lf 6789149499130388987926) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3187075)) (node (node (lf 8412526040113556504708) (lf 1035930175722324026) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128657491845258) (lf 1103489671985922086) (lf 128657491845258) (lf 128657491845258)) (node (lf 8523800679) (lf 8560199067492894195748) (lf 8523800679) (lf 8523800679)) (lf 102263910547514)))) (node (node (node (node (lf 1204357) (lf 119856096591962) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 1116994970625966138) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430150867) (lf 1103486374122078256) (lf 14430150867) (lf 14430150867)) (node (lf 1121531563521802424) (lf 7453376409769309945894) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 94567463469188) (lf 1026906483659112476) (lf 94567463469188) (lf 94567463469188)) (node (lf 12550840499) (lf 1117019159478976608) (lf 12550840499) (lf 12550840499)) (node (lf 1558297154224275530) (lf 5682263782215928414216) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3490077)) (node (node (lf 118208171532435) (lf 136347898544168) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015911276699) (lf 1103472078591655956) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003056068993060733092) (lf 7969732107153134878732) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3473749)) (node (node (lf 4228112411) (lf 1026919677798645812) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276495052932) (lf 138000520839200) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826438291535) (lf 972862187813208090) (lf 69826438291535) (lf 69826438291535)) (lf 94567328481320))) (node (node (node (lf 2483101701) (lf 128651317035019) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999369) (lf 1117021358502264908) (lf 57728185999369) (lf 57728185999369)) (node (lf 1531270608053633044) (lf 1130512370469748792) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523735135) (lf 972886377069330474) (lf 8523735135) (lf 8523735135))) (node (node (lf 3288473609) (lf 94564442800168) (lf 3288473609) (lf 3288473609)) (node (lf 9002857885867424759972) (lf 1103463281693196296) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853149) (lf 8191102041038283653128) (lf 14832853149) (lf 14832853149)) (lf 3309867)) (node (node (lf 118759605059732) (lf 9150422824656682041388) (lf 118759605059732) (lf 118759605059732)) (node (lf 1564735) (lf 1130534358286712852) (lf 1564735) (lf 1564735)) (node (lf 135805726941351) (lf 8191237151226128269324) (lf 135805726941351) (lf 135805726941351)) (lf 3457381)) (node (node (lf 1335331) (lf 100062001201206) (lf 1335331) (lf 1335331)) (node (lf 1777863) (lf 1130494776941264932) (lf 1777863) (lf 1777863)) (node (lf 811059) (lf 999889283538255904) (lf 811059) (lf 811059)) (lf 954857688331354156))) (node (node (node (lf 319495) (lf 6641602571436743295004) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 9150621005030519259220) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441748167) (lf 1130534361105285182) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293443) (lf 7969903268128231079992) (lf 3293443) (lf 3293443))) (node (node (lf 46732801187861) (lf 1116992771199516712) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091735) (lf 1103489669972656136) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967062686) (lf 8781695088973470040072) (lf 14967062686) (lf 14967062686)) (lf 3522871)) (node (node (lf 120407060603027) (lf 1116987273641721900) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466222612656) (lf 1130512368188047382) (lf 104466222612656) (lf 104466222612656)) (node (lf 15638257893) (lf 6494001592850987663380) (lf 15638257893) (lf 15638257893)) (lf 3359091)) (node (node (lf 55528894341157) (lf 1026920777310273590) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829174317131) (lf 1130525563267301412) (lf 58829174317131) (lf 58829174317131)) (node (lf 1859763) (lf 855774093314965540) (lf 1859763) (lf 1859763)) (lf 1053942377423388726))) (node (node (node (lf 352267) (lf 9150404801462079504412) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 9150639020528540401750) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769431) (lf 1130525565817438282) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293455) (lf 8191327257303536304202) (lf 3293455) (lf 3293455))) (node (node (lf 117110136348821) (lf 116556688949288) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772813353) (lf 137998104789004) (lf 31339772813353) (lf 31339772813353)) (node (lf 15504007331) (lf 8781316788803793485836) (lf 15504007331) (lf 15504007331)) (lf 3162439)) (node (node (lf 1279038238836817932) (lf 8633913994989921583156) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161633475) (lf 1130507970409906202) (lf 14161633475) (lf 14161633475)) (node (lf 9224444023324234498250) (lf 999881586956910614) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3539327)) (node (node (lf 30239724216359) (lf 9150539925943575281722) (lf 30239724216359) (lf 30239724216359)) (node (lf 182524098199620) (lf 1103500667102363686) (lf 182524098199620) (lf 182524098199620)) (node (lf 7986667575) (lf 828753594659717158) (lf 7986667575) (lf 7986667575)) (lf 981901276328181844))))) (node (node (node (node (node (lf 286725) (lf 1117009265149542484) (lf 286725) (lf 286725)) (node (lf 88859811120685952419553286) (lf 9150566947541339553850) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989323) (lf 1130531060959739942) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 8560081975002093977638) (lf 16577781943) (lf 16577781943))) (node (node (lf 1155085) (lf 1116978477548535836) (lf 1155085) (lf 1155085)) (node (lf 11215841098488869093392) (lf 119855223930970) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136903762043093) (lf 1103509466550960216) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162391) (lf 8781695132953935151192) (lf 3162391) (lf 3162391))) (node (node (lf 10256632915856606773254) (lf 1053962166686400552) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416639157) (lf 1130504670935449612) (lf 12416639157) (lf 12416639157)) (node (lf 57731139264581) (lf 6125012663782550487052) (lf 57731139264581) (lf 57731139264581)) (lf 3342663)) (node (node (lf 990878240020267148) (lf 1116991671688069172) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 46734412128261) (lf 1103500666297057306) (lf 46734412128261) (lf 46734412128261)) (node (lf 1941739) (lf 8781478923887937257494) (lf 1941739) (lf 1941739)) (lf 837755301926486044))) (node (node (node (lf 1597575) (lf 136348770959456) (lf 1597575) (lf 1597575)) (node (lf 57728185999399) (lf 117654187327564) (lf 57728185999399) (lf 57728185999399)) (node (lf 14430134467) (lf 1103492971191943216) (lf 14430134467) (lf 14430134467)) (node (lf 2056379) (lf 8781559997477323096102) (lf 2056379) (lf 2056379))) (node (node (lf 253963) (lf 1026906485403975708) (lf 253963) (lf 253963)) (node (lf 12282388627) (lf 8634112179761805312100) (lf 12282388627) (lf 12282388627)) (node (lf 121510733439179) (lf 747672307484590088) (lf 121510733439179) (lf 121510733439179)) (lf 3277089)) (node (node (lf 12416376981) (lf 810742499382820908) (lf 12416376981) (lf 12416376981)) (node (lf 1126004372998078618) (lf 1130500273425743892) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 61029942616135) (lf 8191102043237306908684) (lf 61029942616135) (lf 61029942616135)) (lf 3277145)) (node (node (lf 10671579287) (lf 1026919679543509044) (lf 10671579287) (lf 10671579287)) (node (lf 12027736550504854511622) (lf 134703462531104) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16040960177) (lf 828746997589950490) (lf 16040960177) (lf 16040960177)) (lf 116557292929064))) (node (node (node (lf 9463472261) (lf 774704900767809564) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 9150548947436481200212) (lf 58827831877675) (lf 58827831877675)) (node (lf 9003002018649834406084) (lf 1130531062167699512) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1040505) (lf 7969849220534656024624) (lf 1040505) (lf 1040505))) (node (node (lf 1812127763) (lf 819754091852234792) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 134699301470216) (lf 1499191) (lf 1499191)) (node (lf 69825498701915) (lf 7305703361494888349704) (lf 69825498701915) (lf 69825498701915)) (lf 3178801)) (node (node (lf 32437539397651) (lf 954857685445673004) (lf 32437539397651) (lf 32437539397651)) (node (lf 11732696719070832476190) (lf 1103472078725873686) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 8781695141208057757862) (lf 6051225691885624573972) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424615)) (node (node (lf 11208532131) (lf 9150539923744552026166) (lf 11208532131) (lf 11208532131)) (node (lf 1777861) (lf 1103483074781839396) (lf 1777861) (lf 1777861)) (node (lf 2007267) (lf 972874282441244704) (lf 2007267) (lf 2007267)) (lf 819754097556504628))) (node (node (node (lf 1630343) (lf 8486276978811053899804) (lf 1630343) (lf 1630343)) (node (lf 1062952877965025444) (lf 981902372954128470) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 135804653068487) (lf 1103509465208782916) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227913) (lf 8781623057767711047736) (lf 3227913) (lf 3227913))) (node (node (lf 99516339626131) (lf 1116994970222805032) (lf 99516339626131) (lf 99516339626131)) (node (lf 100617327796375) (lf 1103500665089097736) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288929) (lf 6124985642184786214924) (lf 6510288929) (lf 6510288929)) (lf 3522875)) (node (node (lf 6862900449933387776138) (lf 1035922480751755308) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1597507) (lf 1130525562327777302) (lf 1597507) (lf 1597507)) (node (lf 16712016101) (lf 8560081965106489327636) (lf 16712016101) (lf 16712016101)) (lf 3252619)) (node (node (lf 125906229502117) (lf 1026920779055136822) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979607107) (lf 137999849701414) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007253) (lf 7231952429390097743908) (lf 2007253) (lf 2007253)) (lf 981886982408585274)))) (node (node (node (node (lf 548875) (lf 117657073336406) (lf 548875) (lf 548875)) (node (lf 126455045701766) (lf 102263037886522) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449862223) (lf 138001460477994) (lf 7449862223) (lf 7449862223)) (node (lf 8121147481) (lf 7453313359374526644262) (lf 8121147481) (lf 8121147481))) (node (node (lf 42334217805837) (lf 9150539909450900865052) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450157) (lf 9150639022727563657306) (lf 1450157) (lf 1450157)) (node (lf 16711885015) (lf 1130531064717836382) (lf 16711885015) (lf 16711885015)) (lf 3293463)) (node (node (lf 10671546515) (lf 128649974775848) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 1130525561656688652) (lf 16711622837) (lf 16711622837)) (node (lf 1603336999258325028) (lf 7969687071156861091852) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3440973)) (node (node (lf 990895282651824268) (lf 9150539922645040398388) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 14295802051) (lf 1130531060154433562) (lf 14295802051) (lf 14295802051)) (node (lf 1941677) (lf 8191264178321450680342) (lf 1941677) (lf 1941677)) (lf 1035913685531148316))) (node (node (node (lf 1335443) (lf 1035953267949748324) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 126450683084876) (lf 57727649128485) (lf 57727649128485)) (node (lf 8043744303020015894674) (lf 1103503966308384816) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007277) (lf 8781695105466144456742) (lf 2007277) (lf 2007277))) (node (node (lf 1302667) (lf 1116978477951549468) (lf 1302667) (lf 1302667)) (node (lf 31339638464533) (lf 1053967665586847844) (lf 31339638464533) (lf 31339638464533)) (node (lf 120410684874907) (lf 6493992579054663139336) (lf 120410684874907) (lf 120410684874907)) (lf 3309863)) (node (node (lf 14564139159) (lf 819749696624312364) (lf 14564139159) (lf 14564139159)) (node (lf 12685107357) (lf 1130512368053829652) (lf 12685107357) (lf 12685107357)) (node (lf 108203214782563847118798886) (lf 1044912086343565324) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490139)) (node (node (lf 14966579351) (lf 1116991672091082804) (lf 14966579351) (lf 14966579351)) (node (lf 15503909063) (lf 134704670638112) (lf 15503909063) (lf 15503909063)) (node (lf 15906709681) (lf 8191183115727181119514) (lf 15906709681) (lf 15906709681)) (lf 128652189450280))) (node (node (node (lf 11074117765) (lf 981870486713860124) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 1053958868151566420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1761367) (lf 1130512370872401982) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 8781623053369664536624) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 1035926877187244072) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 1130494775062216712) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451415) (lf 7305739390291907379208) (lf 69825364451415) (lf 69825364451415)) (lf 3391797)) (node (node (lf 50031738707987) (lf 8486466138791496826924) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819325087) (lf 137998775959574) (lf 12819325087) (lf 12819325087)) (node (lf 1908841) (lf 7010456383720266088468) (lf 1908841) (lf 1908841)) (lf 3441003)) (node (node (lf 15235080355) (lf 8634040096878999814198) (lf 15235080355) (lf 15235080355)) (node (lf 15637979273) (lf 1103489671851704356) (lf 15637979273) (lf 15637979273)) (node (lf 2023651) (lf 6494001601647080685604) (lf 2023651) (lf 2023651)) (lf 1116991672963498036))) (node (node (node (lf 9740061023700435124228) (lf 810733701276532764) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8707709976289488437388) (lf 981902374967394390) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9076798002144061571222) (lf 1103503967784779846) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178765) (lf 7969903271426765963326) (lf 3178765) (lf 3178765))) (node (node (lf 12147990677) (lf 8456339496) (lf 12147990677) (lf 12147990677)) (node (lf 7010591510958326464662) (lf 1103509461182251016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181492323) (lf 7010429357724455305228) (lf 7181492323) (lf 7181492323)) (lf 3309887)) (node (node (lf 8043618172539877081226) (lf 819754093328646196) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13356277955) (lf 137999044313114) (lf 13356277955) (lf 13356277955)) (node (lf 1925227) (lf 1044917583901622294) (lf 1925227) (lf 1925227)) (lf 3473785)) (node (node (lf 1026919682631049378) (lf 1053942376819408950) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 129207314768067) (lf 1130504672680280102) (lf 129207314768067) (lf 129207314768067)) (node (lf 8121147495) (lf 8191237164420267802660) (lf 8121147495) (lf 8121147495)) (lf 1053944576446644282)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053962168901124186) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 1035930177333149754) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107619411) (lf 138003608223786) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543862660726840) (lf 8781478932684030279718) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 95118293049477) (lf 963856090620674076) (lf 95118293049477) (lf 95118293049477)) (node (lf 3959873587) (lf 1053967664244621408) (lf 3959873587) (lf 3959873587)) (node (lf 2040025) (lf 6124949611188743929864) (lf 2040025) (lf 2040025)) (lf 3244315)) (node (node (lf 14429708439) (lf 125352782102568) (lf 14429708439) (lf 14429708439)) (node (lf 1414164371814629418) (lf 1130488178797658132) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 130307497435301) (lf 972854491231813644) (lf 130307497435301) (lf 130307497435301)) (lf 3375445)) (node (node (lf 4228128799) (lf 9150548929844295155764) (lf 4228128799) (lf 4228128799)) (node (lf 14295801989) (lf 137999849668640) (lf 14295801989) (lf 14295801989)) (node (lf 61030076833871) (lf 84665214173210) (lf 61030076833871) (lf 61030076833871)) (lf 94560953106439))) (node (node (node (lf 1089541) (lf 1117021359777448042) (lf 1089541) (lf 1089541)) (node (lf 31339370061833) (lf 1117018059967332428) (lf 31339370061833) (lf 31339370061833)) (node (lf 48933972254741) (lf 1103512762401538096) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941693) (lf 972878680487821354) (lf 1941693) (lf 1941693))) (node (node (lf 2214731789) (lf 954857684640038952) (lf 2214731789) (lf 2214731789)) (node (lf 1387137825643986964) (lf 1117019159881777254) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9224362949183415074970) (lf 6494001586253917896712) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195179)) (node (node (lf 14564139145) (lf 9150404810258172526636) (lf 14564139145) (lf 14564139145)) (node (lf 12685058221) (lf 1130525562193559572) (lf 12685058221) (lf 12685058221)) (node (lf 128108608413863) (lf 7453313345080875483148) (lf 128108608413863) (lf 128108608413863)) (lf 3375461)) (node (node (lf 10625756950164884652048) (lf 8633913996089433210934) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14564253893) (lf 138004279394336) (lf 14564253893) (lf 14564253893)) (node (lf 974931) (lf 8781623041275036631066) (lf 974931) (lf 974931)) (lf 819749693805658123))) (node (node (node (lf 13221798021) (lf 1053928081825529884) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 8634103163766457532500) (lf 26941055131685) (lf 26941055131685)) (node (lf 47834326425623) (lf 1130525565012131902) (lf 47834326425623) (lf 47834326425623)) (node (lf 3252619) (lf 8560145035292481929272) (lf 3252619) (lf 3252619))) (node (node (lf 14161240211) (lf 981884780365135912) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 1130504670667014152) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245099679) (lf 8560181037701221892104) (lf 122610245099679) (lf 122610245099679)) (lf 3522869)) (node (node (lf 85232590957989897410068490) (lf 981879285223211052) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819341489) (lf 1130507970141470742) (lf 12819341489) (lf 12819341489)) (node (lf 66527500738601) (lf 855765297221861396) (lf 66527500738601) (lf 66527500738601)) (lf 3285391)) (node (node (lf 29140078370853) (lf 8634058111277509328950) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044953874094915720) (lf 1130514568150859812) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 2056403) (lf 8560036937906308562980) (lf 2056403) (lf 2056403)) (lf 954863185889493046))) (node (node (node (lf 1138699) (lf 810733703289798684) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 117656200675414) (lf 7449485359) (lf 7449485359)) (node (lf 1777753) (lf 1103512763877933126) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 8781560015069509140550) (lf 3211535) (lf 3211535))) (node (node (lf 14295670933) (lf 1035944469373550632) (lf 14295670933) (lf 14295670933)) (node (lf 9076653869361651826838) (lf 1130484879725854732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789603) (lf 7969660049559096819724) (lf 15369789603) (lf 15369789603)) (lf 3195205)) (node (node (lf 15944730714125) (lf 8633895980591412068404) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 1103478676064174106) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545429098538) (lf 8781397859094644441110) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3219847)) (node (node (lf 1026919682631049348) (lf 1053944574500241466) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1053962173196812426) (lf 1103490771497566246) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8523800663) (lf 8191327236412815376420) (lf 8523800663) (lf 8523800663)) (lf 9328918604)))) (node (node (node (node (lf 1335429) (lf 125351037239303) (lf 1335429) (lf 1335429)) (node (lf 31339370061863) (lf 963886874261880908) (lf 31339370061863) (lf 31339370061863)) (node (lf 14698586323) (lf 1130507971886301232) (lf 14698586323) (lf 14698586323)) (node (lf 9187586568371679461560) (lf 8560181054193896308774) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 94568470126730) (lf 1053928081825988636) (lf 94568470126730) (lf 94568470126730)) (node (lf 12148170915) (lf 126452293746784) (lf 12148170915) (lf 12148170915)) (node (lf 1558297154224275482) (lf 6124985639985762959368) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522845)) (node (node (lf 118209782145171) (lf 6715425585324827770924) (lf 118209782145171) (lf 118209782145171)) (node (lf 1126004373065261234) (lf 1130493676355878932) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9003074083391570215076) (lf 8191093036038052151308) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490133)) (node (node (lf 6375596059) (lf 1053941275965521972) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 138001057775648) (lf 1630279) (lf 1630279)) (node (lf 13503584176538181550126) (lf 6789140494130157486106) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 98965375057960))) (node (node (node (lf 4630585349) (lf 128652189614186) (lf 4630585349) (lf 4630585349)) (node (lf 89464347826477860678582308) (lf 128651317035084) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1531272257522401300) (lf 1130514569493037112) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523735103) (lf 972888576092618794) (lf 8523735103) (lf 8523735103))) (node (node (lf 3288604689) (lf 1035922479140667432) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424759956) (lf 1130484879457419272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832803997) (lf 8560036922513145774088) (lf 14832803997) (lf 14832803997)) (lf 3375405)) (node (node (lf 972878684649324680) (lf 837764097147093036) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 34638576148527) (lf 1103466581167652886) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407143297191) (lf 7969885229540465754124) (lf 131407143297191) (lf 131407143297191)) (lf 3506533)) (node (node (lf 2617548835) (lf 1116992771199696950) (lf 2617548835) (lf 2617548835)) (node (lf 1908935) (lf 134701180600356) (lf 1908935) (lf 1908935)) (node (lf 679987) (lf 792724797103849504) (lf 679987) (lf 679987)) (lf 981879286095626284))) (node (node (node (lf 581639) (lf 6715389547731715719196) (lf 581639) (lf 581639)) (node (lf 1351106279510458404) (lf 1035944470984310868) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 122610110881991) (lf 1103490773510832196) (lf 122610110881991) (lf 122610110881991)) (node (lf 3318163) (lf 8191264197013148352568) (lf 3318163) (lf 3318163))) (node (node (lf 10182981046450943836164) (lf 100064014286888) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 1130511267736879112) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967029918) (lf 5534689831825006821388) (lf 14967029918) (lf 14967029918)) (lf 3359035)) (node (node (lf 120409073885339) (lf 94566456492076) (lf 120409073885339) (lf 120409073885339)) (node (lf 12752224440) (lf 1103492969447112726) (lf 12752224440) (lf 12752224440)) (node (lf 15638257893) (lf 6789149498030877360148) (lf 15638257893) (lf 15638257893)) (lf 3391859)) (node (node (lf 99517413499043) (lf 1053942375477149750) (lf 99517413499043) (lf 99517413499043)) (node (lf 50032947060803) (lf 1103509463061299236) (lf 50032947060803) (lf 50032947060803)) (node (lf 1728691) (lf 909817289648717860) (lf 1728691) (lf 1728691)) (lf 1053942377691824182))) (node (node (node (lf 614411) (lf 819740902544556060) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 1053959969005453398) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769429) (lf 1130531063375659082) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326223) (lf 8560262138778398425162) (lf 3326223) (lf 3326223))) (node (node (lf 117110136283269) (lf 117654187327528) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524279136309) (lf 1130493675819008012) (lf 66524279136309) (lf 66524279136309)) (node (lf 15772442819) (lf 7305586270103599759372) (lf 15772442819) (lf 15772442819)) (lf 3211591)) (node (node (lf 86322065875085) (lf 9150422829054728552500) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 1103489671180615706) (lf 15235375299) (lf 15235375299)) (node (lf 1126030764565946594) (lf 7305703369191469744150) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 85771235426332)) (node (node (lf 56628540153895) (lf 954865384040333370) (lf 56628540153895) (lf 56628540153895)) (node (lf 182524098199564) (lf 1130522264866586662) (lf 182524098199564) (lf 182524098199564)) (node (lf 16712130791) (lf 1044926379994726438) (lf 16712130791) (lf 16712130791)) (lf 116557561462868))))))
set_option maxRecDepth 524288 in
private def p29694 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31c05881c71e3f083416381069e3b04c45dc817316793c6e0cd81069e3300ec0354f178eea1aa2773c0010456098c4a6c62d0c4e0d4c351c30906c9000635180af00011a8e5898bb9016e01e4316862b1836253400080b1036206b40d48c9116da2e440c58175018e016c7698ee70c463bdc05682791812083416381070d0e1a2432786530d421a540db815302a2131c12488ac800308ac5dc8b1304aa189c1a982c7000205c40ba8f011721000605b8ee700f206d435086a30c9e194c34386710122000400280410072041c59e8af3024a2db24a6c02501662c4c1158bb9005e3b7c5c88175183618b4314826d038e302413c805d006602dc77380790c4a188c0d881ad07f232445b68c811da6031c24d894c9e2b1ddc34a4f138ca61a8c0da4f058c5a18a41354f038eea1bf24a6c153015a1a54120c7770ced08ae1158c1b17723b9c4a680af036206b40d48c9116da2e447698edd048202dc05d8b131e0a2bca120c0c700b601f431386250c463bdc05682410486286c0a88a050d26131c32786a1036d3bde063805b1ded25365dc8f0312993bbe777867c929b306c1158f0f129a3c4677d80b29e1f18b431586270c460204041818b0f22091c3c34f0d836a3c2e0568ee10d413c2609281889e0f0204782c04701393c0e0b88f011dba2e42780c6270c4a3bfe041816a9dbb3b740ba808116253bf631383529df717642e6806300ca0bd4496494d929a0d6461c494d983608ac12b8be504b22c4c0278081061a2ee477a8af3129a05c404c494d80b202fc773827100fa25340d881ad035232445b68b911da63be606380ad1def19d433b86790c9e194c32b86a10d2a1a2c0db8153098a04224a6c62706a60b6c4a68c089deb013c040862d0c5607b404c802f0262062476fc1a91da9253611080bf1dce01740da86a50cae199c03948bb820e080434687570d591e66083806b0d071a1c3ba8662861f1ddc341422b8c4e22ec115830f060a0d4a187c22b06b230e445d8799061e189c0f78be5042e302416d835284571e641878c49129a07bc5f282330456324c2d98c38929b312445d8799061e18b431385d90b9a171415e82bf00a607c40e38c0906a60bd4112812515e522ee45d86250f7e188c2eb85cd036206b40d48c9116da3b7c6408ea718f211d422c894c9de71dec3ae4ef1810a0fe2777c2011ddb197c35748bb8c4a188c05781b1035232445c888b989360fd464047998c4a188c2eb85cd118a22ec7768799036206a46488b91099e126c45c8c811d4e11d23ccc79d0f3202ca776c79d0f3206b40594eeb8d5e02b432f867c9dcb189c3128ee483df07bc00f81f69dd32ee4773c1910c4e18940c9819517222db40418ee4929f070c100430f929e24b41874ee581a205ba771c287015a1b1c770c7750ce93b7e5c88bb91dba18b43158625093621840c58189009a027276ec17102e605d459e8b131db7013404c4ed38c4a188c2058407191731e47538c80925b189c05883529253230c1fbc64711890c3e187894f0c4e0d4c0d881a919220fdc57988b51db631241ac8c39044208b4604891f9d8a2f9245ac625118a22ec26388bc87ef247c1fb88b4923f2ee45c88c910c5a18ac09b813119162cf40c484e302e6218a1fbc6290baa171448f83f70ad2146248fcc490c5a189c31285d90b8a0c0c18087b9125224b448f82bf01c603bc769885e916b312431686270c4a17642e288c3116622ec3ce88b505fe22c415f80e301de211c769c16d1da53b6e118822517ca302476cc0651d8b071c106430f8ad618a42ea85cd0b8a146c28c8c930c36015c187835903da30e40e38c090a8a088c45f852b076a31e24b4c065038e083a4a7c569129e18a42ea85c5078e14621fbc7c30c4a2554311896907220fda4a7c94f0b9a1714762494f929e3b5e4b6864912b90fde4a183f707c632024a7cc8b129e0b7462486150ad2324a76ac6270c4a3b46041816e929f3b4464586290bae17542e685c516da15a428c8c930a8a253c1da8470929f18944a78453192206c4270494f929e155445c4ed382962e42768c2db05d23124645861519262db40328c8b0c52175c2ea85cd0b8a157c10781c70a3e2f941dc83cf08e231e45798455046222e236ec6090612046415282f28cc3198436e4ebf9d7e1b7a767c1cd039e1782766c11905e905ee0a5817a9d971dac367c7790d9d3b262f4829b057d3b1e30185e31d8b0c2c30e4ec39d3a00d236cc77b0db13b062f3841d091212fc07884489d7f1dec3664ebd8bce0a7407b82be9d770a4c0ff82d08ec31d842e0471b8eda1c6a75cc2bf00a607c2397c3190dcb1cbc39a86e48e2f1c5c394c77b0e513ade2f185610c313ad62f1856d0c313ace2e0872b0eda1d82191c62706451a6e34d86d18eda1b42758c3350c753abe2f285190c6a111a756c41308713aae0e483249d530ddc1f84ea7810a0ddc1fc4ea585123a8e35487750d8d0c9631383248dd31dd43744ea18e063a7e3ab868c9d3b07240e585e09d37021431183f89d33180426c461f8bfe187a310c5e30c4111ce31186271435077e07181df00690fc604283f088db11cc2e8846c9d2f2b9424d8aec9d2b02141b883f09d2707ac0f180348e731de439c4e918bbe17440d381a905e53a3e1f184a29d1b176c2e8820d0a913a2e210842300693a2626284170939) (q (ReplayFast.packedGroup 6 0x1894311862712a6230449d8217029a15c43dbc12b0f3515c6313862312760bec19e862d0b8a176476a802f003a032c2b882c312461e5e14a8f848ae30c340f640a78516029c0c8827300ba189431186270ae2254c460893b0442088c7cd814d15a22bc456281c31daa093c017801d0062030406586b903e23a6c55f87670a2a2b9432a8adf06d6011400b457185160644115827303f2017431285d50b9a188c313865b0ae61e5c3cd8ed5005e00741a9830503da3e6c2b8479b9eee2d040c98b448f2f0a2c0c886271f2d196e0c88b99032606545ba8ee5169d15c663485230a9a3a9c7b2428b8f36088c110822b1ed20a2c5688fa31f410a2e3cd821704463da43cb857104563e64139805d02620a2c5e08b49163e01f40e180c30cb61672145c797051601f403c87b716060c1c77a428b8f36088c7b4879704563e64139805d05162d3c45d81070d1a1d5c33d80ad081210347cf428b8f36088c7b48571051608aa2cec05d0cf61ab4056859d04110a2e0e1828a9ed33de405f83d5176d1e6e2b8822b04e607e402e86250baa17343118c6911821e6c2a685991d4e3b8c7b480bf1f511e5e2b8822b04e607e431285d50b9a188c1868fa518d223043cd87970a9a3da405f8ea71f5315cc5d64fa5842e088411181fb1f4a0a2c5688fa787aa3062145c07d04e60174774828b0b321b1c12786b58eea1ad27d2c0b91ef202fc57e8ef5172915c611581f905f60cf42ea85cd0c46189c462893f12d6085c1118309127207fc14b830d12ce249c2a282b10dae1b34379877b0e821b7c18b85710a1a15744b14fa3881210347c54fa180ba08ac13b807d1dd13e7e312862318263a9c6084f9d80ba09dc327c0ad0cea193c363828c9f37085c1108aca9f33189c0d68f9785ba0d4a7cac6a51f231d9c3334f8b8c4a188c5728ea715c53c6602e82211e31195e11582770ca63e2c7c88f930cae06b47728b73172e064c0958127159e2c8402c81731e19195e3298f931f222d2c32b8195172d3e4e03e8be69f2302fc5cb46578ca62d2c02d822b1f1609dc05686750cf2193c32b86a10d162f9c5cb8f8f9efe016c31286230212113c0dd84d91806116426284c917f22a44753857317f53e360b881b49f1718943118409081a3e265fd8ea717f13e1e02d80ad1e7e04327bfc0c1018e3dfa7c2c2b11d7e0c627c1c77b0dbd3e06294852d18e93dfe76f8b729efb18943118f7b810a0fd27bcc0bf017a2b227bbc19503362dba7bacbfb0a5a31aa338c7770ce13dce312862316e62e142968ea717053dc63238a189edf1434779c5c11de61cda7b6c63d15213dae02780989ed302fc5cc4f6780ba3d4a7b2cbfb15ca3d4c05e8ea49ec702b404986750eea19ba7b0c081008e02627afc409081a31aa32fc6a90d5e193c32f86630e0a3cc27aec67901593d6e05686750cf2193c32b86630e023cc6798806e9eb302b41d186791eaf1d9c3804f558d5e1ccc3824f538386080a7a8c0811e9f189431183f49e9b0db422c83a89e97189423484e09e9318943118409081a30a47538c249e8f15cc1b6849b07d93b960418ee49e8b3a9c6384f3d80b63cf245dc0c1018e3b7c5ba4653845622ec3298ee69e6f2e0c7538b849e3b016c05e8237015a19d433c864f0cae198c3458f0580d600140834ee99e6e02b23cbc623118223143cb85991dc52f160638f3c95ff016c0834861810a02ca329cf0500ca18b431586270c4a188c16d8353041a02bc0c881b1035200cc0de81c703160fe47748653173a2de45828bc5181630c461481750936096c430465380b63cb478e8f450ca6095c12c8afe9e8b09dc5d68b0d170a31f405f8175081e3be278ec62d0c56062c3128b0317822dd45cc8c13182e09740ba849b10c13ba60d680af1dd22d3a45dc0651176071c78e8ee69e873cfc0564f3d9e7a02b27a0c7670d153cfe34587670cf13cf632d867a9e773cec56b823915e13cee11b823b188d3ce622c8a6a9e6f19f41458f358cbe1b2a799cf33171a068c5a04f338336067c5b34f3180120e8a797c57316c13cb603d807d16e93cae3ba86869df3016c77c4f2980b600f405d8f2780d63b860568ee10cc522ee45d862d06ca3c960328f1d85b6083234cc7570d31194e13e807d0c4a188c204857312a6093c35b86530cee02b405f8b6f09362eca774c02f1dbe00cc3128623036206b41fc8b5316922d045b08b6704ae15cc24d89529dcf18b41b24c698c4623044628595117d22ee00f862d0c520204133809c845718b4314822b1dce099c147822a837f3c0c35040019dce2f9460480010436087457983d5192500067748c090002020478e8c39037e22ec624c3591e2122ee60d827900fa01740d881ad19222db476980ad0cf2195c355894f059a0d6462441bf9812000478e8c39183609e477385d517722f940df80810c52171405d8af31e4206b40d48b6d1722031c45d835907963124634851f07aa0b3446d8509192522ee02e82c711753c8e356865b8cb61a340834f2180c202ca78ecee7045618b4314828504cd3b9e000822b04aa098c60d8c3900fa09c47738191036206b40d48c9116da2e445dc8ed300b602fc0568f2118123b8c05f8221043e2bcc6248f1d1ded3c867738191000208ac60d807d04c630e413881b119223b4c0d68b6d00b62ee405f80ad0cf2195c34581a91722) (ReplayFast.packedGroup 6 0x18b419e8361009e20e6131809c8d67255c58a80830c4600740ac823f115a05e457c8263013105ae4ab81b9068618b419e836106be1f743118ed5005e08345a581ff156a08fc186816a847f18b42e285d90c460b0c5a489ad03b60874557855f16d506e61a1862d067a0d841af87dd059e06e476a802f041a188c18689ad02d6273c5de41b9859e0d0c04187dd0c5a18ac31286230c4e06e40c788ad02da00bc1068b2102f22c020dcc1ab12ae020c3128627037205b400e809a83730b3c3118343107220f4316833d06be065c0b8823f1642220460180c3026e2b3c05d81b503721a947a08108847f0b3c1a182970c5a0cf41b0828506be0bec3ee85c50bb2175431486231d8a0b0c4d6828f126a075c5ee82b10da60c44547875b0d6608fc2a785570a362aba505c4cd014e11cc3ee833d1dca18b42e285d90c4620ec1a1836116de255c5a282cf172e3b141618b9513f726b44e7c1d7051e25aa4e2cadf1571267e00e804712fb063c0b6483b8c5a029c19e835f0c46267a266c0a708e61894313883b0106255c065816d1daa06ac4be433f8c46273c1a18a7e83731894311833f06862a4426284cd1e1606e24bec62d067a0d7c31285cd0c46175c0788311026a11bc4be83431522298c55c8a7f154611ec2628c8492fb189431189ef13ae27144f689cf099e11ec64248818b9a175c237862316962e5c6018bff08a6138c539483b814e0cf43168361014e0cf44408ac508e61f74772883b044a08c44fd483b814e0cf44408ac50fde2d0423987dd16f60c444be47dd8c4620ec1a187dc92fb188c4be8acb13dd27ee5538b7092fb029c77282cf16e63b145b88235125b16cc5c748818c5a04c41af47ef8c5a1df6093835e8dcf16b45b64645875e11d2239c6230c4e11cc053833d125a18b41af40a78c46189c3228473136e1df437380a713f630ea053c6230c8a189c3be897d136e11cc37387ef1dca029c58f888093f7188c3138473125b0c447b848818c4a188c3138a0508e618b431585c50bae2c5c0c4888101ba27ec2248489157e282a053c62d0c5203b45bd835916f224b45b881d704ce029a496c0ed06b22de47628b73044204c4562477d8c46189c32289b70c5a17142ec830d057a0afc3be892d16f91df631386230fe218943be46458c8a188c4f7864913bd267e4f78647062227b2322c6450c5a267c1af892d925a3bf40d481ad16f62d041668aa79d8a2dca4cfc627154e0d4c5538f77035206c44cf8b8c954f0c343228f7716fa2a9c60f816b0356315c4cfc3110c8e2a3a0b5c0830c4a189c0b7816b0c5a18ac017801d0196267c0f64aa78c5a0a141b049a989c6114c261846f14e5267e131818e8c8b18b42e285d90c8a0c3415e477d81c603bc0b646459eee1914373cee50c460bf436fc649133d19167bb85f9052e3b942e285d50c52188c323864506321b7c370877b0eda1b3436d82b105a2076c10e821703fe1b9c5568f8915651b9e2e285cd0c461b9c30d8c5b06b230d2373c5610ace2a9a322cf770c8e188c4d585f9052e3b942ea85cd0c460c6437086e70eda1bcc36d877d05a207e40ff8f85135219142b085930a893e1631286231332131c4cf4f77852e3b942e285d50c52188c7bb8ab90be60c047c289ad06321b7c370877b0eda1b3436d82b105a2074c0ed81ff155e2ad47c4c55d0a353e16186862d0b8a17647c24f778c4620fc3128a911dca18b42e285d90b9a189c7bb82fb05fa18744d6848f057e29fc26c8aa301c603bc262816d17193e1661d8b7b01da0afa7bbc627062230ec58f8b7a951f188c55c8625151e131c5504f698cfa02b27b2cb7d12ae2d5a55fc4d9157d3bd65aa895716f51c663bc87189dcb188c48d8649121d3b6e14a82b29d4b0a5418c493b87f2314249ac6230c4e24ec4b5834312693a5e14a82b098d331442048c5c963f06a41a94adf8c962a8a565c64713d92afe2638b8c92af069c772492381061894313892292a7020c3128627007200ec5848b291247032c0bf816c91832dd42b98b84916b3a5c56244d1829a13445c648b1814e0a14773486984e209cc5f3479780b601cc568428b8816101c7c440ed81963b7a053c285014e195c316862b0c460c4414581a90362168c3cb818901e204d40768869116e230c45a88bd08fe3212434c131050a195c31185a310d222c41168af10a6a2b3a458c6230b460c344588bbd180e15740fb48b18c460a2c2d180b105b614d410681c717c121a6117823b159e2b2c0e385708f2f21a4057879702621edc45888c102ea2e5c5648bb30a6a22d411d8bb691832dcc5628b8d0a6a22d411d8b8e91632c0455d8b0f0a6a22d411d8b108f6f02bc76d4797813e196e32d879715ee05cc57d479782f205d458b465b96362dbc0bb8afc814f0bec316862b0b8a175c05387b7026e04c4224830d06220a2c0d481891ec221a432d80b9017e2bf2145c6270515196e19e86250c4e196c10b88c112aa24f43cb89248cb722dc32d88b101ba2c8a460c6250c4e085c323893f12ae249c3cbc14b0f2d21a6435864710d11ede053862705163de43db8221044616a457847b78362196c45a8c168cb709cc02e86230b46148c7528f528ae30aec0f6428b86120d4a053c28b014e1edc0c88ed50062020c3128ee50ae208ac311865b0ae60fe45d6819516c115c6053828b0322))) (q (q (ReplayFast.packedGroup 6 0x8ec5f0459787c2051432e81ab0352255c0c8805916962d145ab8b67017632145a7807d04f602b433a86790eea1d9c3318701157e0b1c5ff8b610ae62db42cb8eca97ff02c405780590c4a188c75383f916ba00cc1b382150a460e8a55fc95703562d9c64281a916ae0f845a58b4f04f62d1405d819100b201f4056867b0eae1bb433c87670e0219d43ba866317fe3b2c55f4ee58a46083a765c0590c46168c29f85231e622d725ffc95703562d9c64281a916ae0f845a58b4f04f62d1405d819100b201f4056867b0eae1bb47658b5304762ffa765c95703562d9c64281a916ae2d3c13d8b450176064402c807d015a19ec3ab86ed0dce0d260c8834897ff2dac3378abf86922db2337c6230a6a168a2cbc95707c22d2c5a781450cba02c405786250c463b141068213169200cc11a83f916d62d8429a857316d90f860a2865d035606a44ab8191015e016431285d90b9a188c31381f905f22ffc2cb8b4516ae2d9c05d827f190a3b947658abf015a2be433a86770cf200e43ba87770ece19bc32886ab169e070c1f0820902da148c0b885a301222db4123864313753b960d488d78c5a0d822cbc06911ae165c4edc0bb1ef22e722cbc8d717fe051432e81ab032201644ed8221173a302c2cb87570d1a1a9c56f49db97fe06444ed827f0f312a464a78b988f33016478287330d5e080400880070f31235e5ff81ab0322016477289db04fe2a4446b8f050e661abc4a78c169e0b0164335868f1e092a4677289db04fe2ffc0c88059017602d457e892316362e640618f23129d235e77289db04fe2ffc0c880590c46235c3ab867b0d5a0804103800d15213c962078ed291af3b944ed8bff12ae06a42ec85cd03f20be446b8f2511be190c77ec5ad1771235e7728bff12ae06a42ec85cd03f20be431288d693b72ffc4ab81a90bb217340fc82f90356064405780590c4a189c4a98ba318ae02ec03586630cce19a43ba87670eae1a1c3528f25020e042c4ed80c109923bf27a0cbad1d4e2ea2792c6a70d1a064405780590c4a189c083810b0182131477ec16d02e206da772c2291e163b9477e8f248693190c1a44f258b663062785c0bb0b662eda77ec27f17fe051432e81ab032201642cb87570d1a1a9c376834915be2ecc5db86430b562ee256fc191015e0164312862715bd3b965ff81450cba06ac0d48191015e01643128627174602ec60785970eae1a343538adf820e06d40608ade97ff06a477282cf17fe08841148c1f0b66316a772c1a90c5a0d844ab8abf15f200e40d58b67190a06a45ab827f168a02ec0c880591d9602b433b87770ca219d43ba86a10cc619bc0a2865d015e1894313806b03f60f847c6816c87c3255c5a280af0c4a188c01880c101960fe400b8b1516c20f840bc8092957f255c0d58b67190a06a45ab827f168a02ec0c880591d9602b433a87750d42198c4918b15007601ac10d8b49157e0cfa765c07d169d32163128623080e102c5b08ea716b92ffe0d48059059e254c5d180bb00d6198c3ba86750d0e2b2c13c8c0e95bf05c40b64acb83522e8c05d81ab18ae064402c86250c462b2c59480c3021211646278ea718a201fc20380ac959706a45d180bb0356315c0c880af00b2248c5848079015a101c7a78c50957f05c44ab8191036a2d1255ac191036a2e522cbc279038601f4311867b0d5a02b410485230b2e168c7698c909567189c58f4aa79e821a5a120c017015a09043284a91815a148c20785a31da52a3e5c88315183529fe1fc8c288df31d9c37c4a738cfe0e9c383c6f10e0d29867658e96941702ec5cb49fb82e205d419f8b06939f3e540da49a9838e3c924ccc31502a124d602c80b51269265605d80b5173a2e5419f8afc926b024403688999f2219ca41ec0c7020d20ee20b84c5093d1f762628a9a8d7b3b54065818e8d67020c316862b0c4a189c00e8053009e25f232ec0a702d601a418480ed92ae17642e6813901da0bca11fc059017606540da81071e821a920b5c23f02d62c5c31686b30cba2b12359cee5014e08fc5bc823706122dea32ec13106c908fe0b58b170b9a175c11f8133024a2e245b78b41099a2e3415783c108e113362e686230bae26a211fc0a7058e3b9431285cd0c46175c5628059047e0d441ac8b7b1df62dbc1188225047a02ec5b88b73171e071c174820f16821e6c29b8b8308e62e3423a8459021629ac34387750d4229fc26381ba88e7189426e42af8c4a136211fc0a70bb2173411f830905e508fe0b587ef162d05ae05383090c5a0d94316862b01b63b940b58b7b060608fc0c482af16e218943118473091e13645c6833f0cb622b444c84c7113d0cfe040833e88e718b431581890c4620dc455865b067f098c7b5423f81b618b431585c50b9a188c2eb84490c3a298406e8189115505ae06d85d90c5a171415f862302d626ac32389ac82d718943118999135a17142e6861d091e265426c84cf1719029e316862b099a05ac0c4862308e6029c41d8343115a18945488b17067a0d7c2e285d7061a26b406e8a630892122455184d9067e13145c6416b9dca029c23984cd141605ac41d41b98d7a005c399865c82d7255c316833d06c21f742e285d90c460d0c0dc816b16963b1416189fb169105ae4ab81b902d60d0c041862d067a0d8431586250c46189c0ff8ab50d6605b40c7823f0106) (ReplayFast.packedGroup 6 0x31c0ba810912122c3c5ee804f013527ee5c684e312122e2408480c3026a2c5a496c3e1017604140c88059043624b433186670eea1d9c34386a50d9206ec0da89fb16f209cc143825716e927ee0b881b10322031c0b98175021224246188b0f166e09cc14382550f6d242631284c5099224221f0c205059a06c405d8105032201641ac8b7b1886031c1f08bc9125a198c3ba8687021211642298c3d077a31021f0c10516f601ec05d8191015e01644fd8c0d1dee09e405684071e9e30fa102c0bb020a0644359820516f22dd413c8799044a0d645bd420583221acc05d805900f6031c41e823f0d0e1a340b881750eea1d5c331867b0d5a24b41f08359040924b602c821b007a01aa102c0bb032208145838225160609e43cc4205867e08141128bc8907302ec082819100b220e450586b3125a2df460f80c7107a08fc343817102ea1dd4584866300da0cfc01e8bcc925b064441c8a0b0d6602ec02c862d04fe1e6410d8229125a031c41e823f0d1605c40ba87670dd60d841a2831516060cfc5e0492d820a24b45bc4b01851e0d82505c839020a064402c8b7317e620f434587670dd62f9c13d89db862a0d1241cc103020a06cc05d805910722dcc5f9807b14162c044ed817102e62c843db825517ce09ec18a88d7067e2ef456fc03d0382093435c87670cce01b255acf910d91276e0828b73032201644ed4a0b820a2dcc0c8805902ea276e491831517cd248e063807b12a6054241cc1050176064402c862d0c560b3c49181710312062c0da804d06c21a943b3866700da02bc01e88391799248e167810516fa031c08181b30176064402c862513b601b433187750d0e248a4edc0af006e00e404d8b0892a7189434b87670d16248e08486fd889e1362359c0bb044209cc3cc464d8a46168a1f0c1910c46302c0e18279015a08247a485230487168c61c42058176064402c86230f3201ac13c8281000e081429185a31835085602c806c820b06ac1f081051416300a082c0af0c4a188c10a8243020a165e203840f08163b4c2d1853f07ea31aa121c07d00f201fc5818f51182504160d4819100b2090c6078b990176165c08280ac8b2f0a0c13a8c1b0b5a302a082c597173202ec082864c84871acc08285970352064402c8243000a254c083827b1e85090e3598215020a165c0d48191016202bc02c86250c46189c121816d005e00c406083f9020e1a343ab867b0e0602b413d827d041e314462e85230a7e3d3462746b380d202ec7bc80b50d662e72121c0690486276c0d48243123e05c410a81050b2e051432e819100b202b433a86790cf61bf43ba87670eae24d4350868b0dda0964123810b173a307c0db84c90695247e13d8271183d090e0d4819100b2090c35986fd015a09ec13e85ad18b91bf608285970322016433a86790eea1d9c350868b020e030c56f8afd12462c6a359c1450cba02ec57e8f511dfa2eb2121c171028a19740d4819100b218b43158087016a063c49a82550486096c05686750eea1a8455a835f038e1acc2b84215820a165c0d581a90322016462b8bb3182e02ec03e827b042a02b4326c6750cf21dd43b386a10d162b7a10ac1ab182e01f405786250c46189c7c28c7d1d4e0fe4638803106e210340b68c65192205c401f8f51161e16b449a8259186104162cb83e1035606a40c880b1015e01643128623058e247c6018c57176602ec60b807d04f62ffc5ee803d03823c8c794806b0cc61dd437e864d1f0a31f475383f918e200cc1b38215002e148c08283a49f0b188c202840918e232447b8c53f0b453c8e48f81ab058e0f846018bff17ba305c0a2865d016202bc3128623046a083464780330cde0fe46488c5b8ae631f248fc3e1123e282e5f383e11e460a2c2cb81a917e6282c0a2865d03220164311807d04f602b433a86790eea1d9c331870118b62fec2b98c090b46148c7a68bf90a66301c035823b1e6316b45f54f23807200ec580892316413c3602c803f00d9316e1f0828b0b2e02bc02c86250c463a9c1fc8f3117f10a2e31286230515247e311891f080e103c2058ed30b4614fc565cf7d18d5247e2cb81a900b2247c37e87010e061dd43b387570cc619e43468f23007a3c345d18c0f159602ec13e806b18ba08d43378c5a9e1b3c8c01e891f0e021d9c33c86fd0eea198c0c880591ee22e6405d806b046a3c3460c807f0cde02b47bbc28318353dc648f87010ece19e40a2865d03220164034807d04f602b405d8f79173a3c3477ec5731df93c8e48f87010ece19e416381a9032201645ff8f23179a2e5403e827b017602b27b5c0af00b218943118bd71d4e0fe45e98f3186ce11641d04f2397fe2f0248fc91f1e1b0b1c0d48191016202bc02c86250c46189c106802f006605b41fc8171175a314460980bb00fa09ec7864ecb8d4206d248fc2c70b2e051432e81a9032202c402c807f123e15cc6078b9905062ffc5e08f29046a084c60c85230a6e3d346084bff81623b1248fc2c70b2e02c402c8bff1d963c8c2918f4d123e14fc7628bd2923f0b1c058891e9e4702c431182150b46071c5f24ecb80fe165c0d481910c463c8c2d1807f00b2148c7a6853f189e2ea47658c109e4731745dc8c1b1d9709ec7944bff816201641068213038e148c7a68be118f22f9429b823519252f8629f866f17a608d463a4abf845a)) (q (ReplayFast.packedGroup 6 0x31f42028ee28a6718b4458836083fb07ec05786250c46165c261810503f63cb40c880b100b218a40fe86530b6a06cc14580ad0cf61d5c376864f045a08dc2998ee904aa195c5f28b7115222f0232bc62d0b8a17640e3820f041a157416f8eb903dd14ce2998bcc83fb130c08281fb1e5a064402c866f040a07f4145864e8a6730ec16f8bfe8517247c13a8c0e83fb130c0fd866f040a0414796819100b207f4138864e83fb06b40c8805900d22d3c45d81fd0f2d08160fd810500d22afc79d8bff05be0b6c0d941fb820a064402c82050cae07ec2998b73172e300c145807b017602b433a87750d8e22e45f5828d047616a460348b98b5a195a299c657040a01642998bb3017622e42d68c311212070c60b453383f6188c32b85a30a4604140c88059117214cc5b780bb0d522e7e7968b7503861932354c6250c46101c2058f368a6722e40fd86230cae168c291819100b2189403d85330d522c6c326840708163d0258dc0bd0b5a2e72354c1c3173114ce03d88b903f6188c32b85a30a46064402c86250baa173405d85330a9e15241cf8ea70d52001c0e18f9f080e3c9a354c64d0406101c35487750b5a1b1c1468c288a6702ec03d88b903f6195c0c880590b5a14cc3278b1a8a67188c2d18407081614cc48481c31f3d14ce61a8533184922e632b8221045222e2590cb790b562e3a58dc657117316b42d48c3483f7195c0fd81ad117209fc13985ad183d22e632b81fb035a2fcc13a8f308caf07ec0d686570dcf1b9c140828317e51b9e604827f18b9195e37381fb035a081432b8c09177231746488c1b020a2e4403d819100b23b4c05686770eee1adc34a80af0c4a188c18a81c3049a095476e88b902a9195e37381fb035a081408286250c46195c6018c57171a305c18a8b1b081210347a28c7c9637305c0e18105171a01ec0c880af00b2189431180ad0cee19e43bb87670d6e1c04129857318fa3a9c1fc8c7106ce2c6a32bc40f0dce04140c880af00b2189431186570cba3cb45ba88c1015a15cc75383f90cf23dcc5c183670ece1c041d146578cae2e6420786e70322016403d80ad0cf21d9c3808657164219ec3ab873103f606b45cf8c0f0c8630b424d8c12985b064426984e318222ef61de8c14973f103c373819100b201ec05686790ece1c0432b8b210cf61d5c39881fb035a17542e6839f0a9a2e7c5f98bfb0c86126c27284d2973f14b45c4c625181e304c321849b15192c8605780590c4a188c1ec83f906ce2f9c58d8f9e8caf103c373819100b201ec056867b0eae1bb40fd81ad015e189431183f50cad2c6e29683a28caf064431286231522195c6284a918c860c541a3459d8c4a188c313859d1745276e2b98a048dcf07ec0d68205020a18943118627017602d45b78ba317662ee457e8f51173216765d683150ae6126c50241fb83f616745a7464d9dd6080a2cec1fb040a2d9c6428b4b0b3a04145a0807b0322016431182790c9a2db42d185230dce080c35787330cfa02b405e85ad16a51b9e110822916a616ac5b5464d83f62d2c13c820516ce32140828b410c4a188c3268b610caf126c2b98f6c8c9b04145a0807b032202bc02c86250c463a9c1fc8b5d06ce14b41d187010ece19e405680bb168908160d781fb169608141108b53045216cc5b5420583f606bc5a5859d020a2d0403d81b116ae09fc5a280bb032201643128623040a080c29185a316da14b45ae8ea716c2102405686770eee1adc5a783150ae6094a2cec1c3169d08160d8862d06c206bc0fd8b45017604145a0807b169606c45ab827f0322016435787330cfa02b435587670dd61ae45a781c3062a0d1c12985990dcd07ee0c880590bb2173408181fb040a195c19e827f059e0be42ce864d15221aac3b38b990dd6276a58bc6250c4610242068f40907320e4103464d820a2dba2cec10516de08a411082cf04fe064402c86230c4e01ec5ce8f0b1732070c18a89bb068a1bac37687670eae1aac2ce82090c9a2ee232bc1fb0cae2e8a496c573181d242613986230b46148c10188399d460a3232bc1fb0ef22ecc10288390cae09e45cc4657820a2dbc03d819100b2188c32b82cd173e0d645ce80bd12122ee42d18523051a1b243b386ab1ea62e62484cb9d081e3e7241cc22504422e7c1ac8b9c8ef306c45d1475f8ef21d7c2e0465780b2064454886af0e661a3c41e465584aa09321f0c46f077a11d2102cb9703f7064402c80bb107206c40fd8c03051608142d68c0917ce3e4c13e80ad0cea19e43ba87670d421a2c7c74205907206c40fd8c031efe02ec0c8805917d63b9c32b85a9180e08ec03981fd8cc6199c3ba87670d0e1a940848909037507ee0d880bb020a064405780590c4a188c10283e1125a1a9435387670eae1954333867b162e01ac11081fd03f62de4618807b018e02b400b840706ce29fa58bc0bb032201640018a0b044207f461880ad080e3df46144a0b817627ee02c8072925b0f8410280bb032201640da8171125a1a1c34687750eae198c363867b13f601ac01b803914162c1e139828c941702bc04d8b0493f702ec082819100b2088411481fd16f230d403d80ad1e9216a461c492d832202ec0da81bb0c5a0f841b281b1020a24b41108b79186205cc2718b27026a30b2496c191017606d40b881bb125a18b41f0836503620414057805913f6) (ReplayFast.packedGroup 6 0x6cc329822b04fa02b433b87770d6e1894311817102962b2c59b8c709597052c0b8810503f63cb40fe814717fe064402c866714fe06cc329822b04fa02b433c87670e0219dc3bb86b70c4a188c24d8acb1d4e2eb45b0817302ea2cc4586833f0f6e09545f24acb89362b2a53fc1fb03fa051c5ff8667020a3cb40c880590c4a188c0d68909062a09ec0568bdd0cee1ddc34a86b70ca60544008825314fe31c46488ea718b529fe0828f2d03220164056867b0eae1bb40a38a7e97ff189431185ad1e4a31c47c286c697bb05c40a38667035a242413d8315020a3cb40c880590c4a188c05686770cf61ddc3ab86b70dda194c5ee8c7119222cde5d98ea702e605d463e8b37161e15cc3db825504a12f76484827b062a29fe24d8a730c860d1a539c6250c46322a484c6250c46313c62b8ea709363142333cf9f0936305a0a3c1051e5a064402c86531212051c5c88b75188209f4056414794fe194c31286230c4e051c3338a0514e606c46078c5d1d4215cc6284a738c4a051c31186270cce28145048ea30ca60e7c0fe81050baa17340d9822b0b2a2ffc5014667828e3a8c53f819100b2199c53981b112462d5a539cea31212194c0828f2d032201640d9822b14e602b413e8ed3018e2d3a539c66718ca031c53946679d46242432981490cce06c47698bdc828f051c7518a7f1212194c0828f2d032201647738ee9015a3b941cf86250b9a188c2eb8475036632141154ee9820a3cb40c880590cea19dc3ba87770cc61a540a9800500d93b9e0a38ea314fe242432981051e5a064402c814f18ca02b47698ee583623b8e607827d18b93b4e0828191015e01643128623036608ac13e8b4f182e116424d8bb718261a341fc875706ce1c0c1d04eb98b2e1bf637e8bb698cb19e43b3868b0cea1dd43508ea314fe06440da8c6494e73a8c48481fb016202bc312862316ce126c5398b609d4729fc4848653020a3cb40c88059020606b42cb8c0f18ba09f405686770eee1c2c7508f4718a13a8608281fb1e5a24240c8805914fe194c62e8c0f04fa02b405880af0c4a188c53941478296051c33381b10ca6199c11581ad073e18942e686230bae11d45ee8c8584fa2d3c60b845914d6166c5374bdd8cce06b40fe835902e229fc48481051e5a064402c80ad0cea19e43ba87670cc61a2c632817516922edc22c8c43161e0cfc5ee8b5584623ca25a4c05916aa2be419f8b49007a08c40354c65832201641218b45179b1164084466782e229fc484865303fa0414796819100b2303c62e8ba304fa05cc0ba80ad16522c2433b833f0f6e1ddc5e682550ca21adc3334be5820a3cb4126825103822f945ee85731ed53106484865303f602c405786250c462e5c539ca7307f130e65cc8173164530d65a78af916921edc32ac1c10ca92ede02c810894ff04147968909032201643298abf015a19d43ba86a114fe2e5c5db8b9916222c9c057817102e62c8c616c04d01352ede3298a7f172e0c5408281fb1e5a24240c88059157e02b433d87570dda0e7c0fe80b10baa17345db8bff8b66150a5dbc213058e0d125cbc10516e319745a9c8c117210fb62b983ec964f06440da4b11973204145ba8191160605d40da4abf84f63dda53fc9090ca604140fd8f2d032202c405780590c4a188c1fc8abf18360a0c53f4abf921204140fd8f2d032202c402c827b14ff02b4539c6790ece1c041b3803300b23b941d149098ca60e7c082819100b2103420586571722306c1158c911ea231740d78b13062a2ee45b681751245194e2d681fc87eb031c08442438ef22eca0fec1fb020a064402c862303fa2de41218c1f035a06c43298b531862168c33780c70a463094205845902123a841d3424383f607f405786250c46090c7a48c390cde309420283f51851090e0fd81fd181604145bc83150c4a188c3138243184a3a9c614866f187222c62b9863f143519be3118f70869709ec18a8013002a055c1f382528487041479681fd181609ec0c88059015a19e43b38701015e1894311834b186a090c1d1836706da29fa121c6230a46149c121434b8cf61d5c37686790ece1a2c08281fd16f207ec6058315032202c405780590c5a18a43378c39173a0d2c61881af16a6031c0838923058e05c40b98175164e2c145ff82670f6d0d2e605827b062a189431186270c8628241a5849b058e30a41fc803304191e5e11d88b883fb22c413a86230f2e07ec33785a30a7e148c0fe81051e5a06440578625176e2ea411d88b9080a0fd45d648b980b23d6a458c79703f6188c2d1853f0a4607f40828f2d032201643bc8b9917462ea45d98271035a102c5a280ad08b229ca3cbc1fb0ca6235a363cea718f9199e60781051e5a02bc02c86250c4600f40e08017049e0d9c2b9893a83fb07ec31681fd0ca60d8232bcf5f18f21014640459798ae06bc5ab42058cea02b20fec20503fa096412a81fb0cde01a42cb823b157e3cec58881c717fe013c18381ec8b2f27ec0fe82710a67199c3b386c9051907f60fd866f03fa01a460b8c19036206bc11d828b169e0a3455a8796840b18a40fd866f0c46168c29f81fd020a3cb40c880590c5a14cc1358f51040a305c60c8c11182606c411d840505163b8a102c6290c5a14cc1358f5103fa09c410281b111ad08160fd86230b4614fc33781051e5a064402c820518e2)))) (q (q (q (ReplayFast.packedGroup 6 0x31c43378c0303863d4c32686ab07ca1d9c35c82528cab02f420287968ca70ba441e86668ae302f405a8b0487d702f4205852b0f2d053e24d819f00f6016431185a30b5a16a42918f7d182630a463f80bd04e208ec14686c90d961d9c39986ab0cfa3d4c0568bfb081619bc63541498296053c1f5814916ce0414313857118ae0d4c163823f1765052631286231ef605222cec027016505260a4849b07d6053c0a581050c4e199c6288353058e08fc5d643eb820a0164311862707d615c462b8f9906a6310c16382e9180608942d185ad0a4616746184571862a305a1f5c10500b218943118627093605242b8890906a60b1c17483eb0b52168c7538c7f0b5a148c5fd82291852167605e8273107115c60a4849b020a1894311839f07d63dec62843eb8baa173431186270b520d4c2d182e90a910f7e0e182251dde02b20a4c315093618943118f7b1825051e2d185a90a9104160828147017a02d40a48b7915f63d442d68b9687bb113c08442438cde16b461241fb992211645b64149828e02f405d8069173a07ec5d4814906b206b40dcc3bd028105260a380bb016a2bf47a88bad173205245dc85730c4a188c3138ba303720c5450283df13ed07ee0a380bb016a2bf47a88bad173205245dc85730c4a173431185d7073e0db40dc833d035a06c41218b4508ea126c79c41b9828e02ec05a8afd1ea22eb40fd8b9902922ee42b980bd173a028c0828f2d016218b431585d90b9a2e8c2ce8315176606bc5a280c7037226545ca8189038e098c0278ec50ae20bca0dcc059007a07040dc82528293051c05d8b1a828f07ec08286250c46051c0a48b831d4e19bc5cb41fd862a055a0a4c149028e04140fd8f2d0322016431286230fde06c40d789990ca607f437e8ea707ba0fac34a87770cee248c05643eb82a60554063831516ad0f760fd8147036226640828f2d032201641f58779015907f632987ef036205240a386250c46189c0b888bb03fa19547538c69062a2824502859914e60f744f946559efa195a0fec1711176194c0fd81470fde06c44cc81af029207f40828f2d032201643128623015a19d433b87750eee198c34a86b70e1622c432a8ea714fe031c0ab831518a22be41f64a7f96ae2d841a583ec8cab313c18a86549177194c0fd81470fde06c44cc81af07d62b2a3f7c149028e04140fd8f2d0322194c3f78999035a08ac13e8b99169e22ec53f81531e261a5253fc1fb0fde194c0a38999045609f45cc80af02e230e40ba8c2d16051fbe32981fb03fa051c5ff8149020a3cb40c880590c4a188c05686770eee1a5438587ef06b206b41158a7f02a6004c0638b5d169e3a9c1f68b6094ff188c3128adf1d4e07f453f81051e5a064402c80ad0cee1ddc38586750eea198c0a48b0b175a2c241f64b0b8c4618947538171020a3cb40c88059015a19dc3bb870b0cea1dd4331814903fa05d45a48b0907da30fc586833f16aa2f5a584c05915f300240364adf82e2051c0fe81051e5a06445d48b5d187a05d4585833f16aa2f4a53fc171020a3cb40c88b99169e30340ba8b03067e2d545e047ef8cee1ddc38586b70d2a3cb40c886250c4606cc3f7815502a6004c53f8315189e317475383ed18a129fe33d87570e62303c6088b99182e306c32184d309c62ef23f7c191015e05c43f788b114fe2e8c0b98175165230b45844a7f8c4a188c31383150caa28245028ea712a7190c62d48b19772317476e831504aa055c008824c8fdf1fbc61c467f8cfe02b23dbc3150c46189c458466796ce126c5b04149828e07ec0c886250c46199c0d881af029226643db8a7f0dfa3a9c337892398d20c544918b6d08122d82491c05912451bf60d781b1028e0414796819100b22d7437e80c712a529fe608866f07d526664cc827b04fa313c3378c5c9333303c608866f157d1ede0a48667035e06c40a3810503f63cb40c880590c4a188c05686770eee1a5435b86fd1d4e19bc3bc87b702a2004406382531e5e2db23dbc66702921de433c87670d1606c426181910c4a053c18a8eb88ef319d43ba86a1164e2e6237ecb5d1822313c06389988293052432986fd162e2ee237ec14707d602ac0a5817103fa0414796805902e605d437e84091efa2cc4586833f0f6e2f5c12a8ade8dfb052c311862714e60f941ed89f687d73e7c2048c1a8293199c0d781b114fe0524128cabf1dc5052633381b1035e29fc0a58171028e07f40828f2d032202bc02c86250c4602b433b86790eee1d9c34a86b70e161a2c56586551d4e05245dc8779175a0d2c2b983eb04a2023c12a809f15f905260a4814b02e206bc0fe81051e5a0644312817302ea1bf458a8af9067e30d232ac171175205cc0ba8b2f16160cfc3db865517a52b2e08281fb1e5a064402c80ad0cf21d9c34586750eea1a840a381fd016230445cc8b4f16220cfc41e8bc1058e3ca411a82130a6e306253fc171028e07f408281fb1e5a064431185a30cde2ea45ae8c11189e05d413d8b0b067e2f847948bd28ccf051c0fe810503f63cb40c880590cce2ffc53f81b30ca608ac13e80ad0cea1dd43508acb166e06d45d94b37959607ec0a38667020a29fc0d98653045609f40fe8bff1e5a0644312862309362cdc7538bad1df22d8259bc147020a3cb40c88ba91df22d72565c10503f63cb40fe814717fe064402c866714fe) (ReplayFast.packedGroup 6 0x190c16789ea8ae309fc5f343f5810605bc01180b287db3c0c331414f834206945b38957171905260a780bb017a2e740a4814f016a02ec0828a908293053c0a480bb17450526082814907da0fd43128627062a1fa445843ed829e02ec1f68ba289a72fcc32986250baa1734311854d189e14b454543ed87ea05240a780bb0c4a188c3138315140a134c7538fa9029e02ec1f68bb889a7189c312814907ea0c541f685d50b9a153450183ed0c4a05243118627140a28242ca814f01762ee21fac14f01762e621f6c14f017a052408286250c4e16b46058571183e020418a87e70165053e0a7894d029e235a128c315059e26c2121c6430a5a2a320aac86904f22faa0a7c149020a1894311828502aa01940a7825104860fb432980b3103a166440b43ed9e4a05243cc869484a30e7c1fc85ad0cad053e0aa8105029e06744ca414f82aa01941428149028a0414316862b0c4a188c313814f04a20d4c16382e9048608ac1f683f90166020440b818b0ae61e2c5d6817516190fb60828b99169e031c059823f010205d45814251829e05540328285029201ec08280590486266405686790ece1a2c26983f507da0942269c65307f21b1a1f6c6250c4e1bf2128c62518361adc60741fd8c4a189c18a86431411053e0aa8149020a189c0fe8353058e0ba42d6822b07da0944239814e84a30e7c2e685d7098611d412843ed83fa0554082862706a60ba40a4807b00b22d3c1fc827d16c202b41f68af90ced094603d86250c46031c22c8a6b14de166c7c341fd829201ec08280590b5a094405686770eee1c2c33d81fd00f601640aa85ad04a202b40328149020a189431386fd09a519ee607865307f20fb462844d38cf61d5c39881491836190c26984e517310fd60328149020a1894313869509c20fd437ec3150fd202ca1fac44f00b2304423483f5169d1a5631286230c4e31c460b8c911d4e0c544ed8c7c83fb19e43b387010cee1ddc3858695029201ec08280590c4a2054270844f07f20e8437e801303f920560a4807b1922305c7be8c7d07db0db41f6414f829e305a37ec6790ece1c0437e434b833a067c62b407380b2198c0394155820a17642e6862702aa0d4c1ac82f506961b262d6822b1e4a10241fc86571e9631f21a5c155020a0d6477d81490c4a188c1a583f90b5a02cc5fd822b102e15cc5f3434b82aa189c08283591df617342ec835305ea052431285d50b5a08ac40a81930d921384234834b175120560aa81490b5a08ac08283591df601ec31286231036205461e8ea7187e02cc40b85731819206e0aa810506b23bec0a486250baa17341cf87ef04560d2e2a6852d06952056082862706a60b1c02c8281015a1aae33a86790eea1d9c33186ab00b20894035800704011b260cf86c8902709e44a7415582aa052408286250c4616b43298641189e019c75386c798a202cc3128623125a205a320c65317e618942ea85cd073e14b42a6881306972054059415582920414312815509ba189431185ad1e4a324420684090d8e2b7a0aac7990292041431285ad02aa300c604864310360d2a0aac5ad0dce052431286230c4e19041cf8ea702aa29cc18a8a0512a62822539cc1700ce052408286250d6f190c1a5c81d016505560ce807b00b202b433b87770e161adc34a81490c4a189c60d8a73062a070c1a583e90fd20554126808f02e2095404f8b128c83052431285d50b9a189c2a68adf0c8214b45018a8d062a190c60b4641829218943138c9118360c543208a0895fb1bfc57cc7770e1501be05686750eea198c03780070c992b7e312862718e231e43218a09062a3042565cacb0a56300c22c8b4a9597323c22c8b6a95232bf40408c4894ff1a840dd494d820a253250bc0ad1e7e04224f9c0ad0cea19e43ba87670cc61c0403680090741051e1cf85d50b9a188c0a34995828a189c0c9879b1746248e17483529237189474d490980ce02ca472c2cf117715cc4db48b180ca02ca3f7c5d50b9a188c3f748399f2a06ea1efc19d00f60f7a3f7c5a30b5615220a4c1490f33189408284dc8f2f0b3c3cc477984ea09fc5f546fd8c4a0414270844f00b2304c1b683a087bf031c1678f8682933df40a4414f992209f4206807b020a016431380ad0cf21d9c345814f18060d4c16382e9107a2d9a0a7c27d081a01ec02c81c307be14b43268221186105260a7814901762eca376c52714251b2e6018c910baa1734311862718e21534268c52d142505260a4814f192231f4204807b028a041402c86270d96315c60b827d0ae613446018353058e0ba47998bc50ccd13460a4814f1922305c13e807b028a188c31383df1862088448d8f9d09a223921efc07b020a0164313835317660b1c1ac819307be310a365c149029e32443db8c1687f30214312862307f116763118625010a04141fcc59d07f1194e1158c5c812b00e404a414f8c4618947bd814909363204609827d1e4a067c03d8059029e02b405d8bac829f052424d8c81182609f40cf810500b2189c33c87670d161aac329814f18a1194e33d87570dda194c640467d990217542e686270a9a3dd450b465384fa067c548414f86a60b1c0a7865317f5053e02c894f044a088461f8359185105267be814f18fa052403d85ad0b5230c46478c170cfa1b260c98bb28cfb09c411d80bd0c46168c29180590caa)) (q (ReplayFast.packedGroup 6 0x4145ab85d90b9a0be45f987ef0ca6313c296806d15b617542a6862d0c56188c31384d3142627a40a582cd115230ec0988188820b1fbc32981030b2e126c49684d2815b173401b87ef0baa15342ec8627015a2fec6408f7503f61fbc64081af18fa190c0a6867c815b1fbc2e685d9015a0be410485cd0baa1534311862701da04141ea814717f22f9c60383150ae61bb2104c5cd0baa1534036862715e630245b68c7907aa0b3c649852b151e26d2056c0370fde18b40d780ad02560d7a0fdc2f916c20b3c4da814d862a304a0a3c2cf05160c545a741058c46189c11f8315117503b60368ad1062a07ea056c5cd0baa15340368625159e2bcc57188b504862bb201bc5d50b9a188c3138037015a05240ce819b069631445f98c0f0ca62d5c7a585730a9a313c269852d029a284a056c0ed16fa06840a780ad168103b60ce819b06962d5c056cf4b0fdd00de796806d020a16b40a480ed028e00dc1e08ada806f17642e682f9015a18943118627062a00dc5fd8b61190201740e180c7059e26ec4db86430b2a31f410484e10d5e113c399868f021900de2ec85cd05f202b401b4089859e302201bc03704a20b3c3db8b6c806f0c5431286230c4e1f443e989b1136e0f9424d86770ae60f9c0638c091922070c270844f07be0434346868b0eae1d9c32c86bb0d2e005c1268151006e022412a817101322c4a0a3c0ed0b5a05242ec85cd020a0be403685d50c46175c2a6814715b631445f98c4f0ca62d5c296857309a627a424d82cd18ae30ec09b8471055d051e2e685ad0baa153407681490bb2041417c8627062a051c5fd8b6119023dd416789b4828f03b42d68149020a11cc0a3428b8c46189c1678b5d16da19dc26842518f6e30220fdc06d0c46189c5678ac311ca2bca0a3c14703f508fe60d85d50b9a30442a6859b0c7e27aa0fdc5d90b9a0be403686250c4e2b3c5618adb116a0942082c0ed0b5a05240fd83c1020907ee2e685d50a9a0414316862b0c46189c0fd8c5117e6313c32986410a5a15cc509814b1e1222a20fdc5cd0baa15340318627062a07ec5fd8c6b190214b43f680b283f7189426e8147862a188c31381470ae6286c32186ca828f17342ea854d18f2324424d83d5028d05265a9816a828f1894313831503fa280c604852b1925041603686250baa17343118627159e2b6c5728af3062a15cc50288b51e9615342688ae281db16b460d8be700da2b445ba86250baa17341ea83c10a8a3e045c484dd182d02b6056827b04f22fca056c571181d01b6327806d01da0414313835305d21e6c05640ed80da2534056806d029204142ec85cd0c4e16741a9835905ea255c5b78199171a3d2c3f78694815b167403680ad020a189c1a982db028e189c0fd810500da0d4c03480ec83f7052434a8b7504e216b45bc41478c9e01b405681050c4e0d4c17482db058e05245c286951e5a2dec5a085ad16f23c74202866f170502b603685d90b9a02b40a389570caa05be559815586b20bd20a3c0bb02922dba056c06d020a18942ec85cd0c4e02b41a982c7028e020c4ab8f0102de0bd40b880c106b2055411f414782922dcc139828116f216b45c840ad815a253403640ad80da052408280590bb21734313835306b20b1c17a810312ae3bd45c28b7300fe1aac36480ac80db052408286250c46189c0368b7d010605bc018893b029201b47b28b7d0c4a189c041810502de0304011802f07f2195432e807f028e2fcc607828b0ae6194c1fa81fb07bb01641ee80ac87eb10143378c4e87bb016433c87670d163c7a0a3c14900da3d940a381fb832a2e8a0a3c3f900da307c0a48f6516fa18943138083020a05bc0658b290caa3c6433187750d0e19d4139807f018201640568109080e113c2708c5680db3df40a4865d028e1a544ab867b028e1a543128627010604140b780cb07f219544ab8abf03f60164034806d18d62cc4609803b00fa0fd40568f2507ba31f21fac05907e901b60a386950c4a189c041810502de032c1fc865512ae2afc02c806900fe01b40568657080e102464883dd89c2117c09d406d8292197402c86750eea198c1ee857300da2c8a1eec6750eea198c02c8b3d00db00ec03641fb828e0fe40a4865d0d2a255c32a867b0d2a18943138083020a05bc0658abf073e195c02c81fb07ba304c598807d007602b41fac6750eea198c03643dd8c4a189c041810502de03044ab8abf0292197402c807f0cee02b433c87670d160f7427041fb8d2a18943138083020a05bc0608957073e195c0a4865d00b20fd403f80ad0cf21d9c34586770d8e15cc0fd81088d8f01645e68c168cef19dc5b643f580b2304c5b08c7d00fa116450b4147829204140a383f500ca19bc5c186b7810602ca1fac3f9028e0fd4327c083020a1894313816f0046041405943f58ef20524082862516f22e145c18b73017a08841fa84e108d22d040d0879687eb052403f8b79044202f402c814f171a1aa43274147820a189431383f5028d195605d80bd1739051e1fc81490c462de45c2827500fe051c2d185230a6a2e3c32a819716dd0a2e48f828b18150fe62d6810507f2189431383f4847f2d3c11f8b9887f3052432e810517220fe446045998b9a17541cf854d182e166c2cc469582922dc233dc1a116da2d8433bc573169d166e60d852d17cd166660d8be7169e) (ReplayFast.packedGroup 6 0xfaa266c4770999197e02f865e8d5b065479441df81e6077a146c27505191aae03c8934814f065405346a9832a2eda353c1950d65025603c80948d3f01b445a406b80b201aa038c05900e1054603d815084030174100424f80fa093a0a9c07b02a5055e03d8156874b017c1d243a380be0e8a048c07901210e8602f83a08753017c1d443a780be0e9a101c05d0405081e02e8206821b016c086410980b60422085c05b02150fa603f83e8812701e4049425380fa094a0a4c5e302911a763b687608d2f1db43a346958eda1b6a349c76d0e751a163b38684840b1dd4102468d8eea1c22345c6f30dad1a1e37986c48cfb1bcc34f467b8e6a1c7a33cc7350e2519de39a869c8ceb1d6c3a8466f8eb61c42333c75b0e79186e3bd861a8cbb1dec3a6465b8ef61d0a32cc6f10e95195e37886fa8cab1ccc3ac46538e661d22328c7570e61193e3ab87268c831d5c35346198eee186230fc7770ded17063b285c08c3b1d8c2e0461b8eba170200bc659002d18663288016841302ec02c8208868b0c540ce827b0689167602e88128b37031c2ccc05b1e35165e1958ebc8b0b178c30f409d8102027228dc5e50a350b062f482c0858717a4161420d80ca08321f9c08507e515fe311857e84230194108420f80ca083a109c06504250c8631383208b07178c30c44498bce1122259c625096516063118582896b189425a44b78c4a12da258c6250961048e03181228137020404d40998102026204fc081013d14662f285188a431794290451d8bca147228fc5e50a3d112e2f3844a888f179c223444d8bce11322bec6230b0115c6311858489a7188c2be42bf8bd20afa162c5e905890af62f482bc89a3178c30d44b98bc61872193c627064d0c7e313831e82d3020c0b441678106059a0b6c08302d911ce31284b880030f64000445f80da3e2a1fcc5ff1d6d0fd60368aec87cf01b457443e580da2b921efc06d15c50ece0368ad6869701b456a42af80da2b42145c06d159d0a1e0368ac884a301b4561424d80da2b1211fc06d15e108264e7806a83f713fc01a41f784c2061e36981858eb61b0a0b7c33304cd05ae0c386390309052624586010c31041e13a80bf050d04160ce805d059e20f2076c067076502b639986ee800300dc2ec85cd0002255c0b7400183ee0004056803706b2189c1a981ad0c4a188c4eb80ed0362241c2d68105151607fc1e98880820b17542e68545078a1532076c06d15862b5c1668ace815b00040b580370c4e07dc1a981ad047e06c40c8835900da18b431585c50b9a188c45a86670936300c6218c1704f20b3441e89b70d1a052c3ab887b0d5a0624077894f026625dc30e830313d9000601b862703ee0d4c0d8800103f602b2000c03703ee0d643138353035a041c00081b10c5a18ac31285cd0bae04140c4813308de16b4115867701da15cc5f38c0d182a0b3422989ca820b041c1478f60800300dc31381f706a606b411f81b103220d64142862300022dcc5b78b8d16ea052457d8b7b04f21aa459085a3016e089c082400183ee18b43158037031608241ac8107000209445cc4209806e189c1a981b103f7126c2d680ec83ef08242e685d903ee0bd412681fb0c5a18ac0c58623024a196c4568647115604b4763424d806e17342ec82f51df600dc0d6824c83f700dc2e685d903ee0bd40d68efb0c5a18ac2ea818b03f63d2c3f7854d045605242b98be717322c0c60881750a5a1e3c05941fb815a18b4315818b041217342ec81f705ea189414581fb055e2eca0fdc62d0c56062c31281fb055f126c3c581250cb507ee60b81fb161d0a2e01b85cd0bb207dc17a81ad1e2109463128be7181a2c0c0ba884f044e3e9a104c0370b9a17640fb82f5035a3bec0838209049b0204059420980da2b24562862d0c56188c0c58abb02ea1e4405941fb82ea0a3c787878083ef0d6401b414d8eea1a4a000c5730b5a0002083c06d029900de316803706c1029e0618106806f18b401b835e81130f4c09e40378112019401b81450baa173418480a7042607ec1e085ad07aa150a076c0ed182d053e018839c811300dc0448c51028a255c2ec85cd05f2029c60785730b5a194a044c03712ae17642e682f90b5a1b9c316835f041217142ec85d50c5204c409b81f703a2053c1e583d50a320a3c044414f810618b431586250c4e267a044c061028a029c4ab80830c4a17542e685d707960f041c0847109b200d40a780c104a202245fd8b61059e0932044c2510cee15cc044824c84a3166460841f7841204c42e285d50c52012c1ea83cb0a320c34041862d0c56189431381f303ee00bc131897c849b17542e685490bae11d411f81070d161d9c3758345048e24cc49588b312622b2c2a98c74848726fc32389c0847f016c02e8b4a8413051405381fb80da2b940a6c5ad15e615cc568403791ae02b4316803706c1051e0e381f0806f00dc03685ad029a051c56d414d8b5a00dc036814d0b5a00dc0a381fa83fb0ebc23841fb80da2bcc3db8ad0829b2b940a3c62d06be01942ea85cd06120f541e08543042504162918b9e81db15cc648403791ae00dc056c5ad029100de01b806d15b60f040564037815a01b401b83c115c900de2ec85cd006e0be42d680ad078203b201bc5ad015a00dc0d783c100da2bcc45a8aed03fa2b42056c0370fde02b46288653125a))) (q (q (ReplayFast.packedGroup 6 0x52c34a478d80560834041883106861f143da878d106a16843c182470f151e8e0ec89528f3f18e41b0478d8aaa07fc6d2478b8102020c6848d9702f2352a3bec77d05a51e0e3ef8343107d1a563c287830d2a109423084728f0b20741a187d88f0712ec3eb8343105a11fc4044765880a1d923bfcabb0f091ae61c386b915651df631c863501020a3c13546b985a602bc1a986b88eeb052c40b46b986821aae31c877c85a70e1c5598787015e0b4c094812f0d560d4c0a5878d06be0cc43cf87a30f8d1aae01480af02462a343c142d3815e00a40918a8d070e1e1c3ba82d30f160d4c057802902462a343ec87b906811a5604083151a5a05dc6b2434181020d0450d8d5702ee34521a0c081010629ac6cd42d3815e00a40918775109e0e1c3c382d30f0a1f5c0a5869485a702bc0148123109e040c040808305a604ac1868ab30296192c3ff87cd01ba338464e86b91a8a00e405a8215068220e234ac08101061f246a842d385a60cf41af83310d2a1eac3c4877f0d551eae0a5879f0f1b02040418d991a1605e46a6469581061e343ff87cd0296037417f8d4c85a717cc14b864b0f1a052c18c86e10d2a0b4c18087aa8eff0c043bf47cb8bd220f23e4cd9d02f2343a3bac0af06a600a405780db02462a343c381030efa1dd43ec83310f961ae43dcc34310391e0e32588108eeb1df409383870f0e1dd43c2814b06660cc43e387830f470c0c3d147838f7202040418d0b011e1f523bac1030f0e0e1c3be87830296049c3c3877d024a0214040808306620d8c3cf87c91b3236ac6858da7194a36a40cb80b704f60164308864b1b6206ec35087750b5636ca3cfc2ff06021e7a3c1c0db06621e0c35c8abb86861e52559c64b0f192a46263849e951b02140418899884a12da355c47f0f91025601c8215113202521c3c6ab151a0e1c3c381030102020c19e816b01b603bc41886b90c961f3235cc5f3052e0bfc15986b905a52a3619a835e8faf1f5c23f87da9063191c3f147c9810636b471b83151ca50e1e19a83868d570204041812702d50e1e3c38029015e2a340918ec102e20204041816b0316036c0778127024a12f454787f910321f8440387cf070e0bf43d94387882a02140408edb0daa19ec21e8385070e20c4342883707c634dc6688e35048e1aaa3c3c029015e048c3e48787151a2a440938a6f151e1fca548c7c90f0e0204041816a951f180425c4a8d8102020c094816a8f9302bc1a987c894e718e41b247c994e61f24545c33106bd1f2653980af0052048c50987f30fa61e941808a8b0f921e9400d802b06be0ccc3dd81ed03ae36ea545c7a50102006c015808306be0cc419987c90f7607b40eb8d1b02ea367a539ca6f06221fca537c6470fe929ae6a781791a19286e0b9817519dd285e0bb8d169427180424784b894133c34341c68315fd2816028809c9407027419d809a93db01fc2038204843f087c66682251c0d087e11c821f046e32fa4f4c4ed0a1d1d663ac83a093b70fc42b849d78a7e084236dc0450db5273e74a8cf4939710dc24049bb8186031c67049b78b1e02720a8c19b02a22a9c08449b580ae00d24d8c4fb049f181c2f041c184e2070412b824e933f103429383a29333069c0688122932b06547a1810a92fb0a6c19c82be92ef0d34151831e92a713ac286494f882611e421d465b8cb61cda4a6c4eb1edd24ee07782be926b03dc499c30d057d20ce0658166904320cc32488209263107c223492d8b0e18ea495c68b0561247e2ee851e920f19bc1ff48e58cde100246bc4bb083e1122460c29d064922ee38c87390a1616ec21c48b5883e1132459c5690a3122a618682c491030e5443dc41d0895213e20e8448907b0cc431d481b86620afa40acebf1db5204e304811905e51fa625e87e88fdf182408c848908dd1fa60af84b28fcf0e5475747d189ee13d401a47b7883e12c23cdc32d0c751e6607e82c28f1f03c422446e3830a1b8a3bdc0dd02f91de614a831a8eef13441ac85b48e0b13b42bc44a3882a128a006c05d0e0a3d5c7768f5d001a080a3bac07f081208123b6c01d03d91d9e028809a8ecb0db43b1c3a307da01aa3b0c5e90bca07ca3aec03f017a08ec03544d389f2134a3adc03f07461d661f682148eaf011c04d4751834e03440b3474d832e08223a5c1a1059e2bfa359c0bd044209e40e186b28e9307bc0f8829f057d1a162c4868483f714040fd45038a0617821bdc4bf0c750de61bd83790bc11d1e34e872b09391d0e20a849c8e7b13140db473b8d0e170239ac3fd0cf21b52399c0390d551cc614d82bc8e4f0d6c31d471f842a2264049471380720852388c4f30a311c2e2d8863a869f0d3c059470986d20e82380c1b101651bf606481228df706b437bc06301651bce33783fc8d0b13cc2c046738d0a19ca378c5870b011bbe740840f1cf91bb614a83168dd700cc0f9401782123a7c00b4181830218ea0c1c18301351b9e2f1863a8db710dc06f46d7858e3e1a359c25900721aca365c61b0d9909a62c5826684cb09a431b82648d9306d4363c6a51f220852362c19302e600ec10446618cc21702361c58b04d50dd674f866904290dce1ba83730bc11aee03586830b351ae636c86cc8d67093c35c8f9100d50bde776866b13f50bbe17785d305ed1abe1038f5507450f7603283dc8c9b017432643eb84e6) (ReplayFast.packedGroup 6 0x10fa5aeca510c8e294a5abc64711452d564d08b378c8e268a41ec47f08f2265a32fc62f0cbd205e41e8816964f02ec0db44cd82061332567c0811e411f962f387e482a3031c0a8428d817e0a3249dc4bb166d24d60e68b26909306ac4244923867224ea36bc1ad12451a7e1988934814f016c05344e18c4a189c0b680310c463bfc77881a9006d0f7e3138623004602c476a8f2d00c60184128824d018e019c1ef80270c4a3bc41f28405159e019414582730d3e0fd4270844f033600dc7bc86d706a52ca614e8b288acf0cdc2b347d381de1f4a0c1c04d03052d4e2c785871ef60fcc5a4802101312d3e7bd83f3083e0dc42264b4b8a5a001a272c6690c8213940db4b498c6e18d45a2c15f0966177c1924b4180f601f43bc426183ba098259ec493088d2cde0af8b10966312142234b2f891a11b2594c32b063d1e8e2a987a293e700bc00e81f28eb327cc001800f0eb12c9e16b8210964717742a44b2189e6162428d4b1b8bbe0bd23a6c03b0e991bf61b483a484071bf40a1410784ae041a003c00704052c5e0d884dc962b014c0804af3870a27a250bcaf3142e3672589c60709e2150a588c41f09652c3e2f08373161b13f401a487186a60ca41924865817601aa42ec5350425212625684dc90630cdc4184847908e212442e81db10c921260eb81d910e1211e423885303ba2122176c5470a860bb430281229617071c1084b098b9e171c2ea85db154f3b3c1074157954e055a582c22104e63c9a581c41508712bfe24c84da95f716842a34af983da147a579c17902e6343a578c5d10bbe0be2576c063027d2ba60d18ae588b2042206fc43101bd024e1fd80928ce7010405b86729017176c226469f898602c4033806300c2009c01185d70b9a1894128891b1daa11d422c869f10152b8e16786a695bf1c8434582b895b7077456bc2b915ab1f1c2884ad184f23d9a567c061069601940308027123600041f24acb8c8e20a2564c7031eae3a7c7ae800b02112b162ed85cf08e1085e10b8cbe8a9709fc3cb45478a96173c2a34ac39c660964721467382f219ca55fc44f09bd2aee1b683e88ce7024c33980de8ec7161c1f94007802a001c3b14ab58da20ac23d0c2cd0f412ace2c68518951f0ccc546c28f06c90c2e301830b09a11d6e1b4875a94df1b2c1584a6b8ebe254a144cab50511286e14981db09d6254c2fd8ef294270c4424b892b8ada188210bc217199920fe6538223195120f6114823b1b7d20e625e863a906b359c65082291ab920c62c881e7123e0af23b0c4f10a91197e31987608407197c101457189f215c240ec53712d1205e6e482211b852046767820c821b066c063810c901f12b475448098cea1cb23fec65d0d991fd619489768a0f1b34345861b0ee6141c30b47ed80ca083c01580b28fd7189c194863a8fcb10743f0c6090bc11f6e07683d68efb13b428545b78b6e16e43be47d3860e25f23e0c18b03121efe026809c8f0b13c43c247bb87fa1eae33c873e8f4b0a8407582c28f2b0e441cc8034829f00740a7405180a202623c4c4ed0a1a1d7e49587408e47125c31045658bfe15942684567810216440f3826c89731f1422dc45b097229bc3f944b9815e0d4c22d87d30f561e0425c872309a215943f687bb003600ac2b387eb03e21e940ec81ff1ba20b2c6e947238fa60b4c05786010bfe1f843c48e990fca1fb41a987f50e461fc42d185950ebe0b2c73444b98f561e0422d87d305a602bc24b84b90bfe1e243f683530fea1fc42d185951b16361c1648d768f1302142e786f08f0b157c28c477586620af222dc7830d2a1eac509845b101a1924407445b88b60cd43d580af0e5f0d4c1af445b889e1f6c3d582d3015e00ac041880909b6116c2ff821106a61c8c397875f06861e140a587948ebf39546c482cd1c35116e3d584b9092a1eac3c0844f015e202426d87db05a6020c22d87890ffe1ff4262814b0e5f36bc6b682cd1b45116e16987ab0fb6202439784d10f0212e423b844f015e136c22d87238e462044267882c8e471314264881c88b717f414b82d3015e02043de845b0f7e384c16583531c35116e20980850106116c6b68d7d0e46091c12c875f0eea360c27485ab0ae11efe05782cd059e0d4c72a47bd9a72340c1668d268f0300ac106472f889e02bc26d829701061f043c087bd0f7e052c20a84c51b5e127c6b682cb0e5d20263d5844f0fc21f8e24b84b88fc302bc04280830ba2137c23947db8fb619243f147df870a34ca30ec61d0faf19ec21c47d58b1a18ea3e6c5e70c751f2628687c78cce1b4a3e2c33301020a3c35c47b985260aca32ac60503f9167e2cf86551ed11ed66a9817519c91eae18887918f061a523c6c0af010a020c54684df09691e2e0ec878789da14323bac7750f211e0e325864710590e1e042808309760e1a3bfc1d7048e0f8c6ef477d88761aae159848f8d161c821c3c41f096d0d0619a80810106062a169c0af070e0b4c2478353005202bc091834114261a56413864910890d061888793024e0d02247c2d30f0e00a405781230d2a123c35546958f0e02bc014812305a61a523b0c76104d91ae62c7826a8d2b1a54355c7e10686211234ac311151d0b4e3be8787070e0b4c35c877f067a18d404286ab0f3e1a5441883430f8a1e2c12387830afa16ac3c64695815e00a409180850106)) (q (ReplayFast.packedGroup 6 0x27a238dc4ed11de1d04285c68b0fea2702168c1f90b1e2d24168877a87f32f4c39f42d18a161c6c1c281f916921ddc16883d907f2191c3fa856101ba163c60443f98e3607e428583850eee03742c78b4905a216343fa893916de25b41fc8477181621dc56f471b90e607e2285c86d03f10b462c6858f07b221b443982d110ce211c43542d1870a163c1ec80dd118e191c16887bb070a13b42c78af30a16076c2a7871b0e9e2fe445f471b8da21c6c21f843d08ee16fc31082fb05650b465de82d0918f03742c787f51272231c3a0868b18161ee2463caf310ef076c46248738b1e2502436c58d0b1e258c32489588eef07e45a4877707b207e45a9858d17322d24490886d10e621dc463838509da0b1c04784010e1e1c34349865d15e6142c2ba81d90a9e164c2a388d30c7a34f41b8839d003e0832463c3d910e626243238561130d21de4d38647134a15862b089be90e716342c7899d1306231c43b8873108f2fe43a78693108d231e1c2808f08021c3c38686930cba2bcc0ec88d317f2233a436c92103f22d242c683d90fea25bc4ba886d070a023c200870f0d262bcc0ec88c6924324840fc49bf8bfe134618884d09243163c49049ad9312191c4c3499d8b1a26724b2c2930561256e2ee832491cb181c17a47ab93de2eda38ac609023211ba373c42508d51b7e20087ab0a1d0cb61c2808f0e2907e636f81f9065a0ffe448864911190cb60fc832d14c61924527432d865a2ffc0fc832d0c4e0f6445688e50c921fd41948a4d09da251c0ee8a21011e2d7437384a913860c9414985d312b61c3c1ff495b8da21a4c158850d05f6153c2684945809e0262472c1f910de189c53283290dce12a419285d3092e3ad2456c9910c922632437c60d16b907e636f81f910de227e4568649113d21be1968bff065a1b7c0fc877707b21dec4428a3f10c707741c287bb15e51dee435864910c51d7e3af8af28eef21dc324886e8dbf12f41978b4483f30cb45ff832d03f2122c06e83d914621cd404786df0c921fd454b81dd070a100438789df0da22fca36fc0dd0dbd1cd64b5864912b51b7e55787f5070a2392245c6df135907e61968bff03f10b464b68bf912c907e63bb80dd17320cb41ec8bb90e6a1dec32489450c72129c2548323064a0cf414885d30bba0a8c245808f179a2a644ee85f9137e0acc36986cd0cea1b645fc82d1152a07e42b08548937f0bf4485448b8c9228cc5f289bd17f613b42fc86cd0c36104c2458a26928b0cb43bb877b0e6a0f645dc80dd0c4e25140478bcd06521b9c5f349459732189c1ec894509da07743fa83290fd61b9c2e185c7137e0a4c15b86d30cce19d42868bf90aea153c5ab8a3a928b189c4a28a368ef71cd41ec832d0eee2ee406e8b990ef618e425384a9064a0a441518c07011e2f344f38c0d0566303e48386d2981b0bf448b4c07948228e451a89c10daa19ec4a7848b14551dee39a83d9065a1ddc5dc8c07011e2f343bd8ab0980f1dec520473587b20cb43bb80dd1282301c31c84a9064a0a4415187350c9225644978c0d05661b4c3338af303b622f2606c2fd11791cd64b18939070a1cd4605c2fd1189301e196877707b22ee44a080dd0c4e301c1c287f506521b9c604c9370526302439ac7350565302617e88c2980f189c4b0894586521b9a3bdc5e30fd51c5606e84010e1e1c5438d867d087a1dec2088145096525064a2864912812ee606e864b0c8e2dbc5dc808f15362f360ee838517992ee651c87f509da07744e086d30cce23be286855711dd2dbe32380dd12c625143fa84ed070a24e45b786d30daa199c33d8bb8980711ec23f8a708eef0cb43bb8bff87e62be6019802115f12fe627785950ae91dde19683d9166e2fe431c84a906460c942e98bb3133a260c27683851242023c200870f0e1a1a4c32e850b0aea153c2c9877697f32cdc196862707b20ca437389a5130e24941c2808f08021c3c3498af303b223425abc5930a852cde3258b36928f252c3248946908f211c5794885911219244424a3f914e192444e49ef8c962d5a472c96b13de023c47286d2946328c43248a3e93df25ac5fc89ee97f7270432489bd17f225024e0c94513822fe60ee8bf385260ada5f5ca330c9229025f3cab10c922a625f2ca2d0c9228e2490c9270c9224824c1c9890c92260a4cec9a70c92267257cc37f06e22be25b8c5690a350cb61968b7117c92f5e39f87410d1619ec5eb82b697cb0a3c5f0c26704d62f76027809a97af16fc21e4bd38cf610fa5e6caf30f5610025aecb5d178b19243258a64978319245504bbd8ea619e41fe4bb98a16184421f4bb7915e19244504bb3935e19244d04bad89e2157428d4ba98a120ac25d1ca9908f229e25cfc3851d592e76302854297330ddc1f94b71897a057c5b84b9788f6224a580c33316011e6e313879a972b1a4c4f44a69899229a25c8c371092a111a5b9c4ef16e52e3e01081f2971b104c34e4b8982322cba5c2c67b0e7d2e0e214803481a3069c06881688c031dac3678719056616fc21d448b8c02122c2354b7d8852178238bc41509461c5c21c4b7b8b8618ea101c20302812de6324864b14392dd63bc8ebf1d2d2dce34e874f0af12dc625985c90c4a1e6a5b7c2ff0f712db634e874e96d72a6c3238a9896cf283c3238a0c932b016c4ca4b61827a0f3409c4adf95be) (ReplayFast.packedGroup 6 0x2714307895f082a077451c897713c5187627684a3133a24cc509832f14c6191c5ae89c5082a25dc4f185f30c392abe23d8a76933b26743238933152f22ec4d14a918aae244a4cec933142622ec4d049338c96128c76087f50c9226745098933065e0c944d78145150220ec3958ab9082e13b451789f0933b284c5318754926724cc4ce4a6f890a213a499c32f01fa24ca2a3c5630a8d267632584a2918b155c46244a3942613a45f38a13065e293c4e684a3154a2a844ae89a109da077454885df0bba0aa415189e114de28cc4ce8af302be12f425b873707b22e6432e88630aea164c2a64a919426128c4ae89cd1342077455084ed154a0cbc531899d14de25dc4f04a6f852617e42e0c5c10d160ac417e89108947284c2518ed68803021c2004a69852617e434e44a3949e273450984a305220a8c1ff82d10c9207744f88beb15e61d0434582b105fa2472251c9cd14260ffc32481dd094627044f844a39426298c3aa8649139a0ffc527829314d2051448e82fd05621b3439484a294d30cbc1924a63865e057c19243f9870a0fe45794a4f94262d7251fc2fb1245187614982ff0c36187428387690562142430b4a3b8aa2155c4864a3985260bfc537487783ba21da51bcb8515e528c63e389e88a8f0ebc2a34a2f852617f434e487790ee249a456c4ed0aed1fa60af832f0fd222b426f49eb83ba1e22404c8090ae927760ee896486f30de407649bf970a144239fc3850e7d13a64df84e9139b0a7445d49c5950e191c3aa49c389ba11ba268c5d309a126fe2b5872c920f146402b81ec91df104c30e48db884e3a4a45dc30d124522ce21385e090530c3c37f472d892e236a2b0c29303ae158238bc7950a3114761cc851c8e1b071c2a444e989d212f447744e989d20ffa379c58d116513a627487550cdf191c3258a8689d313a4483832f16ba0b445f5841507c619bc3248841108a15a43fa89f105261c341c1839907222564192814509461bcc396470d8b1a221445d85fb156d19be1688beb07c6241c5ae8415065e209c4118aa50b1a15a43fa89e1052617e438b88bb175a0e641c881d312b20c940a28911137e0bf455a872a89d3192c3238907065e2d741688829105a257c51a84150b1a15a47bd83e30fea278c14985f305fe22ec1c18399072219bc386895908f6184427484ef063e29dc730851b153e26a438ec6050e3922ee45d8519028a13a47598e8e92b713c428e4941875e2e723b8c58d17591c862c685208e3b0ebc2a4470d8c361a74366870d0e9e0ac4200825b0af11c5e54e894110c519be1978b030e2e1c74390867b028a19bc345877112b6100415982b10c2e021c06d81d30a9e063431a851a93830c244e049bf946626745428e8f1541128e4df84a314820f8c55c49c1869a0cbc1af424f8bca13c412749bf882a2a424ceca85082a29424c4c959063d261e0418324930717b42f985ef13d525be4aa883b12a1256615482ab0069251e0418081031925062778b6c927717c42f989cc925717943ea492186e20fca483c4bf11df0cbc2f286270fa9236e188862087fb0f8c1fe48c781e2063a45fc1d7056122ee4ad8518915b06c4191489f9d3a07b2436c37f0a311ff6313803505522c3a24ac60d05a107e60fc87fd092a219e188892a8ffb142c168479b8b1e1e6a285c50b1ef5131e2638a688a1707e420f84bb0a162e441f9450b8a163dea3aaca850c922a4a3a9c60709fa1782267c4cf098e29d22a6c3250ba6153239ac2ff0606236a33ec4bf01e2113233cc4cf14e1142e1ff81f912761eac28581f90976179c3f5858f1dae07e428584bb0bce1fac2c78b530b1a107c25987350cfa13b45cc814507b207745f5808f0cf22fe42ba86490b2618f454e8d1f0ac61f5c0fa81c70a8d1a4e3688693056e219c287467d8976179c3fe87ea8cf31d543a9867d0cf221b239ac4bb083e0f644b68a411562077404784ed0dbe0e0c59e450b87fe07e4285893b13dd142e0fc86470976179c3f5858d0b1e0f6439a87f50c9628d44af89e3011e077428548858b1a1e12439c6050bc121b6047840102fa219e1c180db0899218e5528bf91539112624984488d2f1d3c34b852e8faf12ec20f805700a611323bec58d15f11cfe3be87d70e7d211e0b483248eef104c536454d841a153239ac71b1561158617e82b087ff2cdc5d9432d870a22ea168c9c50c8e2f020fccf7b03f22d2416883ff065a07e416883d90ac21cd40ee877716ba1fd44318649011e15b448389c30da60a4c4234863811e27242b68293120e1b4c423c2b105f61c8a3ddc45919f11dde512864914411cd62c789468ac3163452d86491499142e14982ff181e0ac2196c8ad05a307e41ec8b4905a2227c31a848b0a1615841968a308ac316345578649152d142e2c7873485a30f643bb82d10a16218c0fc8b490b1a158451f46ab8d5610fa2b0c77703f20f643dd86470c921ff43fa85610b1a277454a82930bf213bc5fc856d02921d3c5c68a708ffb16345f347bb83f21ddc168850b07b2023c06e858d0f762ac42b68149153629ec4a789070e391eee0fc858d0e37192c54d450b83f22d24442877705a207e42c683d901ba142c5f2871b0ac2191c5f5471b8b1e1fd43248a2f17f61ff45fc450b81ba16342c78a3903ba1c6c520856d029228d4515894f0a161c823bdc0dd17ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10345a54ccd816a01aa665cccb1c4a39d42968e849997332c70e85271c4d332e29585291ced32f665e8ce6998b33dc6a881751ab132f66a481751aa932a648a88d103ba230a653c1d703b226923c0c781016532961108d2885770cc415d8364994308ec4fd4c9d807a0852649c213041e0b847674c9180720242647c0c702112046408854899170cd40c54c85832a1b22640c36d080a0e8a18cc297063131fe79a828c98f301f403d8d0898eb012c0f981ed0b221462638c1af09b931ae54a8a5508fe2aa2634c37701d919360f7814705360c141988053057d005600683a3001f003c00a864c96231624588416f8b1e05ba3dcc0dd0f71319608c814098bb02f4144806a977b285401a80e3057d1b96183829b177a1b9262dc0f718af124c225497d81fa25f24d8c5e91361314627c854486c70d441b1473186621cc2627c3ef096131262148470988714fc1eb4731860a1cc260dc4ed0cce306c28647e180ae1f82372c307161d127e372849e9883126c6d0479d80b23c9a132c08104ca1e725f2c03b018a05cc05d815317ca085249ac93501da0de401982e1042130fe0d18453169130f62058708987701843804c39880a0db41d0471f87f61c7a593c4e303322c9a61ac09b00420fc2588c4f30afd253e25d8b10891f123c4a740a78176029c01d837498631924411478f897e1e3a41dc14b1075112625f80f108911b2605d86c8985b124c7084c29897e3ac2612c3950de50f7e1ef80b100461fac31d833502cd2b2e03280630cb717742e782f48a63196c29848239596284c4114c1f8e72254c60dc1d304cd30662c7828f0b69202e405851e982f16341ca8784982b14fc1074c1183e607c419b8c0f8536303618382be971b161c5c642c586720b12567c1b1159d057625e815c950b16445424b6f86562dba498c4bb126108ae312862318f208ac753803686930a0c1a44ac980b62b22605c1951691302639c8510980f037476d469b866e18ea0bdc17b0d363b6a5ffc11f05e928e64cd8a388223044417a40d98ba2174c06c4bfb89ea0e4c28c4bf38bba173c1794be59e2a19925ebc6070a91108e20f84231da12a1627b81e10a3525be267896f15092f4e2ea863a979b3dec01b4bc189ee2d5a1c0c427070122ce30488b2977b071c3af49b1853626c25dcc24704bd2ece6f58d3b04b638ea5c8c05303d92dc634587730c2d10861c9842108992d5e2c68b708fc302145ab432183620c82307c62513361f820aec15d0c1d1f8621287e08d7b18ec35e818a971b16842bf4b7d848e0c5a483c0570a3107262ee81c9120d2dbe14e82be96db06a4768476d805e1db25b5ce2119b208847264b5786e200d25a9cef109ea0dc428f4b4f801608125a4c0c302112d16147826e938b2d7420a89c492ff25fc4924b3d806600bc76f891b923600da525c37d07e1236e2f28a4b0bca28e446d4b0f841e1d7a586c0e101b1298e531896c94970a6c3f0477785561ddc5254af982b612ca56ac6071336178255aca0d09922802536c03b042926ae0eb8e9692ff25fc12389aa94c72ae41238a1c947318245be4a318a36177415e40e781ce00d250ac29f054200d24cdc2a5133526760d7814093370a9c01a49919322381411d8cbc9323088c1148cca92df132453649558f4a0b0c14f8034927728d41f18a86926728642ca8a1490c7334c72282211c29209e0ac816a8fd3182421482a70bc11d7e3048ecc8eb327fc74b89908d27046417742c581de0b122f6c05f0eb1087e10f823d0472089c65b40cf819a033c2f044e98bda13a2013c0271c0208a4662463d922207fc54e460f885a12ca013c223047632e200cc019004e0184033839d07ad17e656a82b08b8307740ed88c28b5f1dac30b454d891e2c0a274c5f70bf22742251c1dd05510aae20a8417148d06360c684e90556284c5b544018b7e22fa155c64b05550ec623e8a448557063450984e917cd063650982d1031a128c25f84ed0556183c15182910bbe284c1d8864712be278c0ee82ff05520e0c22384850fd224ea154ca310561063625184bf09da0aac30782a3053a0a442ef8a13065e25744138823134227840ee86930e1e1cac3a78aa50bf21704519854d150a105c1f18a750aea218c2c9863d055212842268145070610040c6454d8556284c307829d1342177c25184bf12ba0a4427681dd0d261d3c411882702be1fa425b83d9133a15d443185930551128e1d884a30556183c15182911426191c5ae895f13c6077417f875f14690ec6307829d14260ffa155c9330c962552154c4bf0b961fac15182ab055217742e9832f01f600d41d8854d0a860c742d7836092ab128c76084a3097e13b430782a30522177c509832f0fd2266c49b895112aa17f420b869d0e5628e44b7499b865e284c3078291053a0a8c27684a30bbe1fa44cd84bf03ba1a4c39586490eaa2a0474483e317d5266e25f8979132e17f44cd84170d3a1cac41d8a39828a03c40c4499d897e2d3a307c60f1267284c168460f8c1e3b0455a864712661fd44af899d03ba2ad4276893314c6284c49dc93b0c8e29dc4e289e3082e28e255ac60f1d8226744998a1312ba07745318a8509da29d420b87f513c217f42e0c2930b812ac630285e112ef13ec586460f9426183c168461d86120d7a307c4a3133a24cc509832f09da1874531864716ba) (ReplayFast.packedGroup 6 0x81a6a3c11500c60f046798d45880a218467a49b58462086c67682df19cd0dce1b989b48f771c043dd460f8e12183a69ec7070e1134d62cd8ce09a5701f46744d23817e338a662c223044233ec40ac3d5192914ce299806a8f2f1e5c66f460f879633c22bdc8151d49119e29f821288c70ffc06e87aa88bb118c22e85e088cb11942338ece824325b44af847f1295007e662853f18d2168c2bd8377015e019460a8213003e0ef475481210c1d344e76b86471a13192c4af4af9897a2be2662c53f198a161c2d14253862a094a666cccd1bb609d46ee4ccd84e209ec6f14cc58a7e30540e785810b4532b65ec8b4717a232b458e4cbf86d2267a65bc53f006603b265ac19508aa042a658c5b3188932be325890a995b115400c4cab80ae0e7204ac0b50129329602a8100993314ac5dd473d81022024136469983363a7c34c864102121cf40a948018bc6179c2f48ca5100211e423e898e900332942f185e919322002652c5e50bc63294400847b1532076c4884ca58bca178c2f3847908fa1baa651c45508a22d9264fc4530031326e5ad8c6d165a34e400c4c9988f6268264bc40f0d5931462d08c509587004c1d0421d843a37ac70a821b19a508765618229043a32c2561cdd1046a32e2431cb8d042520fe41f8dd7047a32b241fc231046632fa10fc21f107e32641118c96907f08a411d8d22843f34c46528c9a804f087c0138862902f205c41f8caa94bb07240f74835843a08a465a478d89ba1e340594659906a196465182211ac1251e06a81668cb319641118c9e842f085c52e8ac3128e085c52e8ac3195d297610b822f046a087465b4947844632b22b8c01b00560cac52e8570901b0ed428c47ff81fa0ce425f89468ff71fec23d847f10191fee3fd847d0ffd0c8e3c183228877104c23d843a8fe302140408083011e34ac68483e302961fc250bca1719892c8e1ca8b308de31f142b8818d0bba1bc2404c01b005607ca24ec3e31012127232cc229047635722b8c329130d156e0428570807300e42ad8ccd0cb219b2438c0810d710c8e19186948f6b1ed46a344d19a22364c0bb8d528647153c18584b9015e153c1858083064613444384ac3845208ec11a8dce955326ac0c3c187177129c60bb8d1294bb07b42ee851a94ab2b0c69a4a458b1a16d2521c5d3164528be672850919e1230643888c08de3021437849e582ea06da460c4b90647020c19483228657020c19588c08e9f105c1f18a2f0e9e15d24cbc0e50226122409f48cf810a1a1242ac09b04d9214e2e586330c5e02044c3826b08b520be3258972900f071c60a47a78b9618cc015801b0102261c32f845a8def16cc5e146eb94b2076c47d44358dd60e7200cc0db0032201c21a8477027633640d386f6886b201c00c843508ee036c09d81170def149437b4435886a1e9c23f8d3c900f036c23b80190612050a402c64913e1200e4f0864713c510d623b80db003204ec2f184350bce2f1221ac0630bce1ffc21a8a428f0302ec10a40198f0210dc00c83d50796319a392cf030e4920062f285e70bd2293447981db13190fb61f68c388243170c2e484d7024211ba3d8c3ed00e11ea61da83bf18cd1e9e2f185e9132e178c2f38a4701ba22523c0c5e30bce2d72330c8a101ba2942292c5cb0c660b564c382d2803311dc2f185e7003210dc3d382d48033178c00c85250cc2240c38ac47f11fd19862f186611502192453a46618bca11fc2ab8a708a4b178c2f382d5948a291a00cc4770f4e0064330847f05aa1e9c2a785e50bd21c5406e88cd0a4a154446747158a9e179442985510a4a215216ac5c30b921c54238806301b618c431989470bca0b5451d890a8e2b179448583af1475198600c847701b61c542f187b10f6602ca16ac5c30b92352200cc47700320b52292c5c30b8e0ebc2e4846b08e206bc29240198a9e154c2ab8018886b045c05940198bca178c2f38019086a198454e47158b86172408b880308e119862f18649156d10d62e385c30b920ebc23885490232045c3c042d588ee1e9c21a854f01b6171c2e185c910021c54238846b020606bc08c82d50a4b1ea42a442d58bc617942f489a513ca0a4c17e8aa9042607fc2fd8bf705aa149433047158bc6179423b85c9075e2aa44028715042627940ff83b517e920162348803878204ea400c55510020ebc40148018b92170c23b846b08e206bc2a78800900717942f185e718d5200603185e50b8e170c3d480b30a9220ba3d4c06302321e023d3c5e50b86178c2f385c90f4e1ea44018a591002155452a8d448f53170c2f185e70b92154c2ab8a5d100a201c6a447a78bca170c2f185e70b921e9c47a87a911f6154447b8d49875e3516238846b035e02ca52ac5e50bce0ebc52a4a458bca179c522855711e134f62f385e91126264c06e8a429a7311542298c6e9a6f181c17c431b852a091c18d4d3389f215fa1bdc5e706760dea696c1db05fa0a4c3c44d2986fa12ac7784d27809a026268fc29f057928e651c8034864306ac19042179a3e085c6594d1f9a3e088410d8de49a3f375c1168e069a2b1074687c609023211c2686c5e70c4a12ec31d4d0b8c6a18e413547ef883a1fba683c343052e0c5a5c6c4f91719340e25f844c9663107459844d38b42134a164c2c9040d33663198631031133460bc81731a0d081e13f82069697)) (q (ReplayFast.packedGroup 6 0x1ad4052800319ce06440448cef004a33e40d7854b19bd02260d681a90362338c66f89bb19f21aa4203844f18d233d2012c0a50156000c6738191080e33d41bb8797034e33841f9856f19d2070c129400b832206b40d481b119be26ec5728cf88007000c0058c95022a0222005c00b0006338c05d8059035e33e40d68cef004a0644035866b1f223cd4056820d038e33a4672810705c633ac20785ad19f902b608a80028017000c05880af15ee2bd401e803f19ca33c40e3820f041a181c173811b06e5002674f866913f5000e00183d30159000e6718cdf0276325401280bb000633f400481c719ca33a401e806b0cc619ac7958f35001633bc076810707b9002e0c881a90f7626ec0844003992a02ec012819105c209f40058003000a352479e400b804a09f405d8191025a01ac0058682825b01640128191017609f435d8f2719c20a0c0d48cee815b0f0409e8cf719be02241638ce319e6115465a868f0d2202b4383812d19f2102c307412d81120b6c16381ab19c233bc1a28ce88113338c012820d039a0f046748cf3025a022409b8cf7028a06c40d58cef19c20c9c18a84e711c50516012820d039a0f04679812d19be022409b8cf708aa338c67c8b2f09c623fa096cce9035a069c0d78117025a33bc670832719f233dc18a845111c100960c8802519be06b40d78cef19f2338c0a2823104263b64672812b025a33b467b83a30466138c67e8cfb081e190c1e7853719e20d246794231804a045466f4025804a08c40a24025828a0f0410681c719ca084c012853519f608bc0e7c5ad19d50096679820d028a071c67281cf0426148c0c88cfd004a103467783d519f62e741198ced026e33dc22a83a70e063a7c1e58109145e256c4dd82cb14f508c60818d46828b32540a28969042633944da823119bd051611e8cfb192a01640c885230a6a14dc67e8cf3081a051466f81ad034e06bc6778ce119f2338c141864300f602ec2cf4145847a33ec29a8cfd0a6e33cc20683a505ae33e40d88144874b08340e38ce5046332541188ced045a33ac1ac8145828a338a16bccf308b2148c0c882c702161a4438382d6847b325411a823d19ca33b476c82df05b6337c0768ce28013083c29a8c1519e633ec106811519be002422c8cf90362338c6a380ec8013083408a8cdf058e083c291819102161a4474f87070cd2119464a807100120e92232c20d022a351a1eeccfb0b5633aa1d1c33d19ee069c670811502563b64109820d19da339429a81cd19d20c9c67d8585062a08cc30a88e68693114461e84d50ca21c0a170c40d077a33ca16bc459074d0b2e321834884fb164c163820d0426071c6748ce500fa09f41658ac9004a3252165c2c719d209f403e820d038e33940e782130b2633bc1658ced05ae0f0409b8cf319ee11541e583d519e2256c67d8b9d0a12240216bcc9501da1ab467d840d0a6e33ca0a2c0ed19f6325405d8cef032201640a282c71db2084c6728ce90a6e14d46798cfd081a0b8c7c88c9c828b03b467d8c95017633bc57b8af5028a3394116823119d633b42d58cfd05060b5c6798537041e24d4674844f08ca01f467c840f13290b5e0c88283081a0b5c22c8cf9035633844dd807b1e790b5e6958994828b03b467d8c950176071c76c881d12d233cc291853519fa10343ad8cf100ae145460840ed992a02ec6778191016202bc57b8af501da33f41ee8235047a339467681c71db225a440382e105ae0b1c291853919e617840a28cf9035633844dd859b14121a4474f8cf10e0e19a41b98215085a00241d18405139d0f760768cfd192a02ec677819100b22bdc57a83dd058e3b64672803d0426083403585230a7a14fc0de8ce90cc63e447678cf304f60b8c35a8765081633d467c8d29035615bc1298ce087bb325405d819107ba339401e86bb00d6338433181ab1e5633e4085853b88b2114c67983bd19ed0f760768cfd192a02ec677880719e605144fd8cf90cc606ac7958d34869306ac67c40ed992a02ec0768ce1035633e42078d4919de064405880af00b22bdc57a8349046a08f46728ced038e3b640a28969058e0b8416b8cf30a76178406b837319e23c345048b4f0cc50d2667c840f06920b1c76c8ce51a561ab21a4ccef19f202ec0c88f05015a0d220a2c0bb0322116420585ed04f633a2076cd490322325403d80ed19e6149c20688b907ba08d40e38ce481db040c0a281b300f635242c98c9515ee2bd464b8033039e071c2328ce501da08d42a086ad1d9e10244ed8cf4992f031c64a8c970322325476c82c714120ed467843dd818e01ec0c883dc9a9309f46744c9799ca00f411a86bb058e0832564c1b119c6325c67c4025804a0bb61e08cf2804b33a467e827d041613f40178523073e103401283a71592337c0d683d505d92b266718103032a2b2405f8ceb07a60d6409e4025805e113c6a48cdf004a11640d88cf893b712ac4ed8d28804b00ac01280b28f7700ac0128d4d0a7e1eec6794d4d889e00cc0768cf308b233e46a5c1b109bd35260d681229a8f0c2404444cf8c8e133a6a2c19704ea0812171c07d04f63d72103cd47040e046408a83bd19e6102c26f8cf885b309e4674420782860b746778119022a018c16380a515ee2bd46a38c9502860b7c17182d919ce351467983790a460ed41df8cf119f63c3411486631e2e) (ReplayFast.packedGroup 6 0x25bc552421d843a089c41f4225843a20fc112821919650976017801d03e1086e12e8e2f1bf6086c66e425d906a330411a8dd884a7188c496423d866222a211bc4f10abe1472119c3310e62014c607423186760622103c29b060e1d7a100c1db0f1107961d78760801f003c6988d2104ae34ba0e7c32906bd070e0d584da838317442ef82f283432fe4277869682af0a3c1ae400780ca001a0aac29503ba0c6c123826102ee0ada0a2c393073611144aa412d8bd21a6a091c3950896176c379411b8b22147a085c3390f3103b62b18c18815b091c68340738c8e17342e180ed097a01cc19a87d480e703b425e85d10c0a29dc039860713c617fc2f585c30b9a2a6c0568a530826042c4d1829305fe046c3b586170246141c5d4411b8c0e278c08589a305fe0a4c54d80ed097a170c2e686cf0259042e2e98a3f153617443028a7700e617ac0858a9b015a17443028a7700e61dac3028a7714a6104c08d8a9b070a28d208dc7190872294a056c0ed0c0a29dc30389e30bfe17ac2e185d30b9a174408d89a3015a1dac39c8144815b0ce407e82bf05f601cc0568616828b17ac2e885cd0ba6170c2ff86050c0e278c076811b13460ce407e82c303a6340c1c18a910a21046e25e811b1a060e0c091412d85620cd40ee863b0b1e257a091c2ff05260cd431d85870b1e0b44251895e82370bfc1498a7700e6036c159868b0ee6042e5488616820f0c8426f40ed8ba2181453b80730c0e278c2f585c3150e105c076876b0ed21b3c38c81070216268c14982ff0c36048c442811b1535048e543860514ee105c2f580ed0ed2181c4f1810b13460a4c30d82ff0ba201cc3b58719020e1b3c1c18b0314a6048c1ca8a9a8247170c08dc4ed1546161c08d81db1225046e74b87eb141d042e2e988ba820f18d425f8a3514a63ab41c183850f0a2a6a076c5d301da2a5a056c335015903b62e8860514ee01cc30389e30bd60bfc30b85ff0c0e278c17f82930ba2181453b80731226155c54d8771110a11240e9838316ba153415840ad81fa340c25f82c30c76145c03dca91153501ce23b847b0f1e294a037c58b0b0100f60f280ff058500962ee85cf05e1005619a8360801f003c718825b1bc9003e12e82591bc100361988c0e80170b3c1004007838e0dca001c003015a33ca001c0150006001c054803d001a113c1038122800f0094673800f001609cc08d8c950442348c003400f8a5a01ca006c03d00c60034202806f19e90036005802519ce09cc08d8c950442348c006800f00e714ac0768cfc80df000c430403d801600946738273023632541108d2319be00f4291806f19fa001c205807b19f101be08d8c950016009467382730442348c5a5403d801600946738273023632541108d2300b200f467e852d081a2084037403d80160094673811b192a088469180ed0a5604b4674402580ca002c691811b192a0164001886119ea01fc01e8cf3004a10141b6823b045a08dc0768ce519da33f44b489a91db20b7c13b852319de337c0d08f58807b019400180b3064601ca012c0650016046c64a8003016633a419180ed19fa15cc01e8ce512d2156c3d7400b99d6002c2d98cfa80170c8c085800b0646000c295890919e5002e08d8c950016019467382290f5a002c033806500c6153c5218025020e181c0aa41078016019408d8c9519ce08a40318cdf020e1e84676410780160d64012c11b192a0194673822900c60094677827f020d04b617b8ad08217042c673400b8646002a08dc3d519f60c8c030800a8217000c458410799be06843cb410589e6147a01ec03d1a4601ac33186b5038233a2076c5a919f502c60308aec815b0efc67d832300ce002a03dcce3192a02b403d81ce815b002c042832319ea33ec20280b080f7000c032806719ce33cc3538ae3080a0b1c6778cf510920d4c4dd8ce1062601ea044c6a51f221e0203dc0a909be2c5c227849902ae1aa2007c52d198a0036006800f075101ce1df8cfa804712647784015804600a4005c0b30007000c6738015192a338c03d8cfb0112089c6768137025633dc1e0807319be33cc3818e9f0015022600a8c9519c6041c67b80ed0d2202b466f82ed0017000c6738cb500160222056c015192a04ac082807b19f6005464a800319ce33b40858cdf035a33bc05682c88217041c081813c820f00541e98c94820b1ac4076c70700e701ec67d8015192a000c67383d307820f2c67b8cf319e214ac37e845108aa01cc67c40ad8a560bb203dc015102901ce0d78cde802b005467d807319de06b40d481b119c6337c4dd8cf901760f241df8cf119e600fc1ba8ae880e7005467d800319ce064413f807319be069c0d78ce119f2338c03d80bb01da1a8405640ed8006339c02e8191040a102c058c3bf19e502b60dd84e307a233da039c00319ce0b3c0c88073020a042c67081ab0a7633e2039c00319ce005467d868f1dda01cc11085b319d501ce0018ce7059e16746744015802a009605d8ce2802b00940018ce7045206440398cf30a56005413f8cef0012002a039c00319ce08a401283b519e200fc16c800319ce01740c88f2700f633840d381a9015900960018ce7045202940588cf9081633cc01280728163000c6738191035e06c466f854b19dd02b63cb8cee81130b3c67740259e2e000c67380250a462b4467440259e56))) (q (q (ReplayFast.packedGroup 6 0x73e1a681ce90230e3c2d54111854e0442406c20b17ad1b8e5dc86e30dd91ff61a880b28f5f0d3c3d747eb809e07ca3f3c29302d90dee2f38c2880c70dec2f384bf065e018a3f0c41d0f8d1c1612387048fab0a544f54725972a1b82030c0610e4910b6030842c85cb0184172430780c20c1a213c061084d14f6030853c8b5701842d541e980c207a2353c0610d4d19460308650875301841d4423f80c208fa1a2c06106890ace03082b285b7018416d47d180c225da3e3c06115610516030814484fb018413e47bb80c221823dbc0610fc11ed60308ad48f6301843e8478d80c21e323d7c06113111eb60308bbc86e701841b9434f80c20d3a3d0c06114291e6603089548f2f01844cd479580c225623c4c0610ff91da603087948e03018438041df80c2077a2d7c0611d2502ce03080b2806b018401a432d80c23a2a082c0611d19026619685ae80a30264028804f02091a1e030842d189e00d2188c5e103f701840fd40f98912235a073c06101f2039a161c6870585042e07e810b0bbe340a031c2530319018603087690c96208a030c31100c6018424b81408ee7154c50d4769986221023a9c4bb11691cde40b8179043d1c6e24c83f08d0f177c22640a181420852096c58f0259055639b87411f061a1c34581548d3f192c48245978bba174c2ec85df102102c6249833101ee0c347648597016212e434f85df061a0cc438d875286eb26641ba47658c8e283a3a9c481177a0e3c3a9471b853e1a7a2c1c0d7031112462b584910b051c5e2e785d109221f9a091c49302451c5627b81c70a351c46323871a89a31ed4268817902e63412372c63306c91ae6323886a8bff023c00144fb82d6063476844ab8c8e257a179c4ab14950bae2ff8a7485cb22cc51c422b8796071c02583d50456049409589690e2e1c4414d820c84570f4c1ea83cb038e012c03083c104562b1463a8ab3028e0cdc17286e516150b962138b9d0b5a21c2115c3cb07aa0f040e3804b00c225a438b8885028e0cdc2c782f313523b6417582e51a963b2449180f705b21ae42d6822b09f6150c09687150106176c3afc47309810bce0e383cb07aa25a438b820d0c0e0bca3adc43705ed0c1e2d5844a85e70a6c18382f2871b10dc022838c8e2b021438a83a88e4b189439247539d16316a392c5e1085b10b4392442783fa109c5c14725885600d238bc04b03e613c463a471586fa26c2388c711057e18dc3c2471388f61c5227dc607038e2c4c2a1814703e613ec19b83a88e23071c0a381f3066e0afa004c00902110c760d4831d128d0a2605e823b05121d7233cc67915351336530861683f307e426646fd8332068c6b746d78a9a234c35dc1d903b6249a35bc45518711ad60b5818f097a2db2138c03b10c901f603e82711eb91ac646c88dd08fe23522cec709007e1ec2290c59d15fa30e20f4c5910ad207a45428794885311dc09e40cd891a046409e8521005e10a406681fd161d1abe246813a8d5b228c23f88908d530ed42b941e983d21462080c0310042040234dc69b0571148608c813d18ca0124080436f86de15ca0f4c7d103d21482353ca850e2d127e1df880c8633052c20a849f06311a6e4c0888301ba27fa34bc4091f0d1a0e08c81fc84030a5410046518bba0a9c38b427f82262b1213dc27f04f637f230ec91d0c3719244884615878e0ed4562460f82ce12da2ffc64714ed17e63248a808bdb13a42fe89f08bd725bc54945ab81ca03d401a453b832614ea0fec60503f916960c98be4811300fc044400b84fe002a2cfc0bd194116762028aba8903124c240403d866e00f22c2c0b50e2505be147816e8ae7122468a455b88a230f21b1c30906c51516242888089a7163c2a544cd89761eda22fc5890e210f9e2c384d2855f01e463c422b8baa158c2e685430782151431386230c4a3dec01b86d7075e13641fa8287073e117c11582af0ae60ef41f384cd04a1153615688768a970ccc5a24541854a1d4a285c56f0a1514fe68581ee838712b40e1453d80a63b0a29dc0b713c914e60cd8c8e87730964648428185020ee228ec5d1163514560d286430b3d144647c855714ad0dee2c7837a8a0f0a1400a44d5841e25a427b851a89470cd430e448181ea0e5c22544658416074221fc3af0c0a107423541578666055a1efc0dd087d0f7628687c707450ee6206852d0d5d0ea61838bbd01e63b221d3c76d16290e96278887287470a5415b43a1954e0bd21bacf0702710dce14d88da85470d341518812820b16240824343868624f21a4c6e50e61089623c8b9e843b08741124065869206c464580650d6d019e1c2832680cb06c41a48c8b00ce137426f815f06a601942d283de80cb01941aec5cb06121d7a033c1b109ba019c0328335036212b40af835306120d945658bd70b46169c2c04349897a2c5a1a2c5dd054e0a943ca8ab2864f0a542fc416d8aa229aa0b3c16702da06ac258432181ba2b7a18dc56916410c56186877485ef102c271845107421c94240408981122c9a176c05916090b9e19b830d151908fe1d58609083a179c1cb83bb0772266c11f89970ebe3b3c01a42e18666163c68642db8fa2079c08d4169819605a216cc04d01350b5e2aa89128597192c51a42c98fea283a0a2c6350c72051448f82c2856710b42158e9284fb17a450a891b0bc107f624681fc844f) (ReplayFast.packedGroup 6 0x28344fe847914010a8619c88bb01de0c3411e82a106ca0d7c35a87c1809e1f0236fc3e30dbd14c62fd81ff0aa614c43d148f79292254423c895c8e7f104c23c873e91eb08445858d1e911f223c51948b19162271a475cba314b122c645889d083cf0c340f348cb81c623260f1842e916311e44f048958e262444481847911f50266325890b11d223cc51d8098885f1ec4217488f88f228a212ec8a1111e11e444a41fb84ba07ea454c1ff048e37fa44bca51070a28ca3f0c0ff0fc112de25b8aac911b2524511808f111d222e12383e316e514be275852e89f3168427c894090ff0c940b4885b863e06a41924203933a080a25bca11048e2582215c15f097a10ac1f784b690af24cc50e47f38f86091c3f9485187e611ca264caa1099229f23eec7dd15110e3e242838f10730eac1eb483197d617ae32382ca844f25bc11385eb098a2a02322c5d30bbe1912162c30d05890946470861c849b064c0ca824d12ae094239bc7370cb1117622e85488c37191c30d42c3915221620a2c1450585209e4f8864913c12046195845a8afb126c53345278a4e14a42958e5a8a4f38342938e1683f715fc2be808503f5096e6e88d2504b637f2405c0bb037504162ed85d1020911f6312847c8f4b1ec43cb87e48f3316ec21e473d810209b22cbc55f0b2d19e62c7873c8c6f12ec591447d8b22179441c44218c4a20e219bc6390c6e202a161c42105860e6c3cc42db944211f450f42bd8cf2262c23e898c83cf079c2b3833710620af41c883990f4100f60f383950079046e0ed896481f71e8415e40e981f603a43d8403d866e1e9416d811b0bba00f238fc0b50e3d17b62f885ec877302d41dc47ff8e222f9a07ec7ff01f911262b4844883cb157c0f24717870e20422b5c56b0e2d0bb605e82ec834316540d04699818e1a6238fc0430e3d207605f8d44868b15a41a242db8ace0b6a307c88d08fe11f4445458387e6183a118c6350c5217840678582821703c425f823081fb03f40858d0303d623d23e6c1b106a51f06131809c887f121421f4761919611fc464467988fe11ec4c94597841a0792031c62700c5131e242887a88930e5439040d9867612fc06c85d7089103662c787cc80f7131c33c40738b2e01cc2c781b90646153c03d81e9150a30640708b01069e168c1a986fb035213c410680d90ec11ebe458847f155d1eb6199858f17c1165e03d8073064607a400e858f06660a3c04d826a8aab172c2cb4551997a33445388d948763300c1d8429f8bba0a7c150842f8ed21bca1fbca5f08fe2a7a16bc5510c1a15541fb407380e60b5a18ec31d035220cc15f43f794761f02039c073182e01ea0e4c58d0bca3ac20d6c11703f9056e4f1847f1391039e0d881ad08d901ce03d854f0b1a1dc419183f7031a150c4428391140a039c0e4876d02b60e640f6871503ca10bc1f984f10bca1834323864b05a201cc507895f127617841238c1281cf078c2d780e7104d0fde1fb807b0ee222141cc8391061a078c19883230f59145620785148e1b03cc3d041058e1a041235cc5bb0a1d184619487ae87f3124c49843f78a9e0fe460b88850ee20e0c1cc81d303da071c0f281b90c220fdc40e83010d72191c49346b98d72191c4a546b98d720a4c47b481d8c8e24e2308c60d103a214418086470c220ffc2b086d50cf6215c4488ead112d215e1908b5c90a306e432386130c22272443f832112f5079630281e4903b191c309861110b6234c19088fc87f30fe4323881c8a23023c68d43f99202191c32586130c220fe42ab871087f307bc469891703ba0fe4249809f11d223fc42843f993ba077436a867b07f223ac42b88f90a210fe647988e910a203741fc49018372191c46f855713cd23fe0478d1c91f30e141ef48f78c221aae06e86aa91eb078c19643758c1e235a0c7c4bf066a3b04078818f06ea06223f0c5e70fc123c632388e78c96278a470c64711b7192c48948d58c8e237a26dc1af09b5231e0278053031d208614d80f718191d8624f87608d4f164435347138e2620821aac3550c750ea6598848509760ea423748c588fe11ec51348b99b8a345c12c8dc6916b0c8c2a787690f6214620dcc1b905af191c32582d7153d22a6325885091070e542498882875306c44e142ef86120d4408a82ee837306e42c6878507221dc419183a9115206e2459c3bb04561d82458ca5308fa292209fc0cf027d22365cb888c915316343c283990ee2153c191834506122a3c2a181ed06a2045438a8d369107153c5fd83230a32176c27b830690e7177443948818bba2202439c5cf10e522060e4851a90ef038c2d743a98662078c1d4487389aa0bd2438c4f70b5513be277849c9023124c46b8811126121964a787510281155623f855518d515462a88557147611fc47b4841806600840f845558aaa23d241ac835108106e60dc883e8f831f04485483f907e191c4204861866a231a33cc6791505210648b8555155520fe32388358aa2155c48c47c18aaa2a520adc335097a056c3e041b9837216b41b18542837306e419187fc8373153c1848607064602cc08a81b890470a6c18287310c9a0bc2307c41f0976183c06584b68a870c8c059407b8c8e192c03d41b997e6150c1e081b887630ec4526482191e211f4479481d918a258a40ac4df035612da3f5c2670fd609aa409c30512f9)) (q (ReplayFast.packedGroup 6 0xd7a2f5ca3708790bfe0ee82fe8b9b13ac1ee4583934220f44c7456b94820e1453244c989922ae221dc4f90a9a1414398864d040e00340dc81d301b602c421d42db918a0b6a21dc6470c1a192c5ae8a77146a10ec1c289be884f04640fe8427041614722b0c1ef07351506040826a8217179c2dc80f10216025c1318c11167a0d8c3fa84230a81070608c83af03fa2e242128b170381153617d8a8e87530a3c1b180b286af18941d442cb84da0a84164415d897a05741ab42c98596184c165850505920262165c919059514c61ef853c8a2b17345bd43df80662e3a165c26d0a0a0b2c2f384bf013213ec4f9828f05c21e6c00a8b6d02150b2e282826d066a144433c828f002a191c1a782cb07bd144628284fb83de026224ac3150e1a08f2136c5050bd609b432388e684db09b4173849481db1684076449584da191c058826d073621044a28d09195618343d58b5d011e0c343ef42ff82aa1e1a136c26d07360b2616481ee84db191c17f864707362cdc0e9864b0c1a23c448982931a5a05b41688b8d153d08de11b826c887b0e1421e43a98bce107c2a087168737026447083030736026424a82e7123108fe08c86090fde13ec1d48b17070e08fa27dc6930dba083a24ac099092a1cc427ccb3706062382269c735119a0c044ba44958132240448c42ff923e234c17f88de85432734150449189d614c208dc2fd023511ee2b184f888cb113c2f644398ad6124201bc6250c463a9c58b8036875310741d4423f847e15ca200c2830a290fde14787ac879f0f3c459437986560d3a1abc3570d0d0d361528650834317d40d043278be2185a164c64705910b2e16588db064e0d3204cc16f01310d363258a0e864f18340ed8327070a2d721a0cae7185608b45ec415786120d340ab42c98a9e20d403985a118310266323834107ee026439883790bce06e4684864b05920cd425f806304a6283c3ea8aa285930fdc1a080990372191c2a6864b08021d043458e970591100632588a30a9a254c54f8563013e24d21fbc09907371cc459b437985960de41ef854d037221bc3258385064e2704507437987be06e41bc8a251112100423d839b14550de62a681b90c1a0fdc1bc8b5c87ef252c435838501ba2b5a1efc64b13450d060078710813302641a08b8d00e50d061a088e1001e026438886470c96268c4f18d2d171a2a8a1d0c5f313c50de61c2864b1346228c06e8ada8133026400780b10c8e1c44306864b11e20ffc54f854d0fcd056e6ad8d271a3502661a0800f107e003c0ad8983001e0264323860d0c9623c41ff856112bd056e0ad871106f21d8432383f70a9a254a1bcc64707ee1aec4a943578106021425a43419022183411e80ef0a21056e30687410d16191c0ad812107fe27743ff43079e0e05aa140c11f074108de02688548463107424483068223138c449402589e6162474a8580801f0f7c0078335004a13c44968237175a181c31a846506820e442f2879704621da2074c3350d4500962248024819b176c0748d02804b003c1ef8309066a0c6c16388ff0bca16342b48b57087223ec5e080250842083c24a8b530baa17742e78a0506a2044408c84fb0ed20de409481250ff6168c73c821d1d0e38a473f836d0501003e3b8844907be160c00781e706b203341ab831b069a0d442c6856916ae125426985db09ea1d4426084df10a1003e1ef858306a215a447d8bc1041e02cc1e5800e8c03191c3d745838ee20f7c184802596ae2f04107802487370c24066439387360e4c3d2437586ea235c49883710b0516e625f886088cb0a9423245b7883a122430481191385134e2f28bd30a351256439851a88ff0cd421043df863610e418d847f0bca0f7c19a858d08422d4c0f3818d0c9625cc4ef89bd11b2274c497877f136511fe23f831b08731dc421c447f8892134c149849507be0c6c0c6847f0be61dc4325869f11e6243c47488bd11c6243420a888a89a711fc491449587be12f431281c888fb0cec23e447f8ee211fc18d843888ff17941ef831b0b1a0cd42108f7b127a23fc2b484950c9612ac32381d7127637d221cc5690b4630621efc43911aa10e41ef81e7123510e61ef830103ce0bfc48243df88920f7c21c8647139110e621c83df089224f43b88bc10422191c04f88fd144a22444a5893314bd0f7e1ef843989a61d9c47d43df87be11fc417844911fe191c2b4809f126a1ab21efc16f07bd100606e840087bf20bc49c877111fe0f7c1c188fa880316dc300861687bf0f7c3b586170b7217bc355887887bf1b3c38c83df0872212c200885e905f079c4178939927224f60f38b36927317cc47f89390c2e1dac36787b913dd24e623f88ff0ad223ec3b384d313de24d6323895f146a244c04781d71a4124ce0ff81d7011e3462496c55f12b515862f98b710ac1248e0f389049233246448fc30112370c0c4174919920a0bfc46a49058c8e234a162c1ab0165079e0f382c50e622402481c359063d2406408860d0a23191c28888e791b60c0447345119202191c3258a350c8e23843ff864b047a0c3469387ab12be07642884901861a0a7c3ba48ff8a9e2c8403943118c460c4247dc5690e4107463d881d100c1003e1918081001d14d629a8c4284cb27e41f18a06801f003c10b826491872164476808f118523e607180f30069140e74e85028673) (ReplayFast.packedGroup 6 0x383c1e58cb9078e38440b881bf0863384c0d780b2837f114459381bf1871058e0b18e0b0882383c1b584310926384407882d91a4a010c1fd83890dea195c781866d0b0a32e41e081251c1a1adc6ba4441985a058c218847712620fc45258ea906ce111c7068441089e11542308d748883060c6928e0d1c1611041ea85a91972385c2c2840d0cc63c0c38444418c72383423b808507ae370417b8e1318760d7a0b1c44308820f2c1e48e1509b63a542a1899d15f2253c0b1886489b70f2470a83cb19720ed470684431c22111422080550862383c26d8e130a62113c29ec81509b114c65f68bef18720fb43838d250cda280c2cf870b1c01136e1b682f71b81134e29c8da087db0fb42c244619b820bdc26d8e12885b202429844278b4a36821f5c3b51c190d161a28d5e86c7138c709434582f206d21a1c199032e06547098e091aea11846a5430784b237f2179c71504190b2659d8b390c75061e0c38e968587051c16484d2849b093414340258ad2009422f42b38afe0fca157c569084d09f6287867b0f31097e55b8649153909762fd85f513e1087e65b89d680cb1c04040806483c3126426c41c9824a0c1a0d9c1ef17be05860b08ca882d7231c0f6416182c2329c2e0892482c32454653896082bb075c55441158ad2033a088c60f04b9043e1a1893681ab223c51140cf8b1a0bcc22f8e95019e0354303858d05e6021412f40d588be2c8402b85e5010a13cc1a286230bc201840e38af1022a02ca067c58d05e6117c1e383b51d2a033c08786e7010a163417984f31642117c74a837100ae043c0d980d5078e3ad461283cb076a033c31185e50222032429e8ca5094e0722088c99908be2c840ae856f171a2c4405985ad03222c2c0b58b0103c2058444a83630aa21cdc228811082c305ac1578161142e0b0c32c821f06c6154405b804100be102c0da86c90d42207466441e1902e225445c892883670acc13e40d58b1a0bcc22f810f1642033c74a815d09e6015c1b88623010a17940d9842d00c209f406a84b30b1a2c8431c8b110b5a09ac52e41b39642188c04285e51d3a12bc0d980b282bb015c5028bdd03c205720b0ce1919aa39b47388e7307d6391a087c58d05e613cc612845f078e0f2c5908e95019e02142e8810f005e078c58880b30b5a2be46528161034e04ea0b0c5d10f3e12ca087ce95010a1edc0b080b3021e06ca0b0c161016515464c8821f1c82336c71686b31ca10d8e1b1855119ae088c65d45518476088470f43639c96331c1148e0281ab178474e80d50f6d0bce1f9892110d9033e3dd845f1d2a2c84279862305e617940d784d707960f1c2a88a450b420d8c509860b1d3a1edc067813a8aa313cc2c685ad0afd153637984f509e60fca28fc05f00fe10147ae43ad875a1552288c1b90595042e16587d30a2214140a3810b0131144616581470a21112e11382cb00f7112c03d8a7a8a33104c4a644d595e6074c0b740fd872a03f2268c1d911b9128e7958f0308b2102c5618ae8892f2dbc75581f2889701ec3ee443b90b6211a1b9c32d08950b9602c805f199d051e24b8791028d0b063f98836857f02bc1c385b68503158c2a4420b8416014c0f1828106e5082e14d85e905820afc0f181eb0c5a0a0417241478876082c251814703d6232a251c731041510ee10582fb0536206a213c395019a1462105c54d04150a062f285db0baa13d43048797050200d21eec59109ee078428f43a98ae60eac2d543a38c12184a18dc76d0f61073e7b081ce8417051c18d8771110a1db43b480b304160bba18dc58d0ad2135411f425f84be0c6a1a4c58d0ad230940918bfb10e1051e24b81470ffd0c5e20f86250bce1f5c44f421989a208642a84155914e269c06e8a5a828f055428281470056006c39887c503e10bfe07587e0828f055411987310536141417d82ff0c0e2a3c41181470df6239217fc1550e62097e4b4823f85de02ca11cc233084e0d220aac60302aa10ec34a41cf9a4e050a0aac60302aa0ffa0e0c3e31be505563fa843b0c0608fc17d81c102aa10ec301823f05f603a42518a8f05fe0a1419e85c11dae0ea45ae82d109da073c50e8a630dc5073e3248a0d14ea0a545dc85f708261cea0aac15505f6073a0aac2fb0876180c11f8155038308e432489110aa6070454e423983820d5a0aac2fb151e0f7421d8603047e17043d58ed705a205544888aa5141a08e414a824717721afc7c1865d062e18fc456415585a23b5c2e08649123a28745408a630472055412f89e90d821afc1c186d10e520e8c41d80dd15260fe45ae43dd8c0608fc21d83a9971a0d5c32489110aa62a721abc91d0aa62ada11fc60307fe0bec11f85ed01650bfe3fa8a8f066a12fc07885b90312108c502867c847f180c21d82fb07520d5c3fa895d1142170450682ff05a208fc5ae80dd07ba13ac2f9423f92ba228450682ff05a208fc4ae88a1141a0bfc1688aa50b8229d42fb84930b9a17ce5c68a9c8b9b0a54275894d07ba105c06d88d70ea90d5e2e087ab0c920d5c5e280dd0fea17cc5c685cc86af1fd432485c10a0a07bc2f98357047f2e3411f43578c92124c328835711ae036c2e64651844e13646fb84e71b79108e7488422892f125c763460385f6180c3f145cd943a173455b4613854e2ffa2f9c96d157222bc4d782ff143917b619a835186a2)))) (q (q (q (ReplayFast.packedGroup 6 0x1e0202fc05f00f1031600b8e0f06d600146af838d0a121f046e8409180b202ec7708054802702240028143000a357c0448e110026382c21b8e13002e383c56787011a4a020c1fd8673018a3682009c039017600146af803b1c2637f43c086650ce2032c692817901220ee412d8e01002616cc70a40cb81021c02044ce13078e00146af8e0b07a60f4465c8e15064602cc0d581af1b4235d40b98110802f370400b83bd01c5010669e8690802f010400b80890776382a044c0cb02e2005c1bb80891b42033c709819f000a357c0628e110db61a040a6871b02a5032e07781011a49005e0778d250082011c04d80cf1c2638447068041000a357c0448da1018a05c40658016811303bc692808902e204063ab80408113040425780ef1a4a21247098e110f762be43ab87671b8232e40448e0a820321247098e11000a357c74a8ea907e2382c70683670eb63702077cdc101de384c067ce11019e06bc3dd40ef808200146af8e11016e06640bc84e3036e0f2c3528e0b1eae156c03c40df800a357c0d384271b8101060028142802700e40028d5f0082161439986630cca3c0c18783071c0200146af85ad1c2e03bc1da8e0d133e0d9c00980df195503be70b8b111242383c1f5836d133d038e07183d31971038e0718e0d000a357c07786630cd23c0c320810102e205e46928c35095a384c2518d75034e1eea080c3c71c160f4470a8cbf1c2e16b41a180bf1c0103be05d800514da357a071c0051abe0f4c65c803b01761b1c1e98cb9017600146af8da1032605cc0da40e189323a52067c005085102fe05f81b48197156c41486da80f30f047064055807e1e02024c7671a49010e05d86c7036d00e61e58cb8804f0f1c70840178796382a002c02702e200e4692800507aa16cc65c8e01060e1cca002cdc11c2a001401c8d25004e05c402a8e0b019e38341b480171c2204cc65c85850e66198c781899f1c2e16b41838e00802f01547058005004e00e40678e0d06d2017c69280b7008601e40b8847707ae18840928d7508aa0654024846d10923684063853902a2005c3448671012209146fe404982c604946ba81951c1a115402480551c160da402f80391a4a02dc0218079004e0014042889501de038402680e3002e031c6d081c30195038e0de81d5085e07cc6e840cf9a4a05c41de83c11c2232e42c280890cd2384c320880f1b42139c29d404d857a160a01cc04d004f0b6402a8e0b004e32e409983d51c2238546e080391ba2142447d86210736139c54c4039804e32e41e08e0d026638440b181251aea115402a8e0b06d20f5470a8005010a188401c889508da21246d085390d1e1a4479a8707133e385c38085ad1c1238041468dc08073009c65c81251aea370469280b7078204cc7088039019706547068e13012b128c2718a7e8073009c65c8dc102660f5431083c11c22058c70a80491a4a001402a8bef0072117c57d854305ae097c0d585531b4205d44524039810a3dec1f984a5006600c4080812d085e2102013cd2500f2015470580590b0a02d43318f911e06009c1e883bf1c2238342ad8e130b6616a47008e1704ee10347ae870903222afa013cd2500aa382c01c8027019e0154002854d01c627ca013c0cb1b4216143318f2b019235d429c844f006238547818069000a015470580270b5a16c41f98e171a6632fc6348e0c8073385469285850cc63c0c03481630072009c10e8b1500a6001404280551c1615342d685b11c2e32fc70683771732077c0fd40399a4a001402a8e0b02c6033c02980390a0a042404a8255108207c46fe81cb04b238043b185ad056504261c2884d011e2a3c45b40399c2a15346578038819f38546928dd10a120e6c01c4005800a033c0948e10819f04240678d24809b01344db818317da2fbc0c04109821238541918005024a015423b83d71972382c707871f1b8205d46d081a7121104260028125197201547058e0f06d60efc7068405019e34942c283fb07da198c22784510d1a384c1f481af15fd033e02a8e0b000a049465c808105b205c46e080890861001670780551c1635d400283d1077e0f547088e0d1972115401f8c390e0e19b43c08dc0800b35d470780cf000a3842067c0551c1604cc1de8cb91c1a101408483ed187216746928703004e087474f80cf067d04261de8e0d026632e402d80551c16113c22c8e13021205c46e08111807e3212084c3bd1c1a101402a8e0b026632e401f8e1500fe04443318f031902149c6a58e091b8220742d68e00800b35d423b800508aa3834049c3c1028100166ba8e0f00aa382c0df83c11c1a30e437f87030ce23a7c29c8da1000a05c40bf8dc11a4a010c05b8092800b0f047068c390e063a7c29c8da100aa382c6e08195196a0424163800502d20fec3ab8d2482d330e4381864f0dfe187c02a8e0b06d614841c5849904da05a424181ab06c506fe23b8140822332e40388585004e087419f8d2480ab0f1c1e580550281033e0bf84d280ab0f2470a832300aa058c0888371073a1bec06741119b820ed470683cb19720f1c7088e0f0222069c101817102fe06fc6928e13157e0fb2101c1a70ece34941f6844f08a2137c70941119c1e058c1e48dc1076a38341e58cb9078e38446d084410ece34941f68175089e11440888e130616080a220c3c91c2a0c8c6e083b51c1a) (ReplayFast.packedGroup 6 0xccc2c5804b0e7a00d41b784c6809703942ee819d033e233c025419f898e039415282a7033a188c1c981f2823f0ac408640e581ca188c3f284f30a02162c3048333083a179c263811f072e304439e831081cb18240ce86230fca039427f84f30a02162c3118333083a179c216873d0b5506761998820823f047c304848d076a31220cdc09b161d065e27a8380832713a42328a808303076c1c282b50da61b54333827c81e332ac3ed40eb83fe03aa077c70106c1022e300808b05960614388408b8c1a0b443fa864b02fa04340a380ef01b603c41cd81d305721b4c33380730f0e06043668f8308ee0dd407f8b41011606163c183488117207c44e808b1505060651687f7069103be3fa80ef02fe05f41cd812303dd05fe1848a8e81df11dc3c784bf06120cd4077417d816218020a6c1ff029905ee16589e082ef122c039878682eb14dc585416b8056006c0f64169820206320b1c64901fd054e275811b03b6154c3e4414d91ea0012024c33b0091052e42e82f2804f0c34013414989fa20320a1c309054505062b38810827b171427086290c5a18ac59e816b04c61af40d486250c462f32099c5dd10fd04b60f588c8823b18f44f041118c8e2a7a086ca1316a904262c682ae811b0e443c2408b87c6052c0bd857b1db6065c36986cd0daa19d43948f830cee3a3c250877902fa16ec20c841b0492092c046808b0aea103c12040b98d0a1df41f8404583ba13b414a82471d2e2dd415486d30d9a01140c286751f0609845dc85770af21bb405c817707f60a0c204819d1ec504062c385e508fe009207fc0ff0e5a2d9a07fc56d16cd03be211818881d70bf4109800481c703ac07f88c90891037e2798c24819f1fd416540cb9db2099a062c8ab11360f8c44340bf920e146a05ac48b0b2a26ba051c5f1099902861328a18813717941d240978dae245c4b181d7134d024643a88ab114a21f46968858811305845e3407f82c237aa03cc147104d01de01c81e3002e1da441c85ae80df0cf4283405f8bb6144c226404b8056006c042806f03e90086019802103e9012604b826a808f084c6eb40438232010c0a380170766079401c804704160e8c304865b05ea1a9c15281ed00a604e2023c043028e00141638017089e020c03b8081010a0c8c69d8cd31c7639846d880b504f204640238d851cd6066c0638696808f233c02181e50b45010e01c8017089e071c0218523075e165c163814705ca011c0418081010a0c8c69d8cd31c76398472c8db1016a320420287031eae3a7c0868d8505d2395c0ce82e2808f179402184f10072071c2cb8017028e0ecc3f487691109010e4b48039802e2d5c3b8803900862c2410e4043808e00e45ab88fb002e010c10b82df0c29010e02180390292003c3b8825f16ae17542ed8b21002e17946498049106e168c2ca821a80932d5c47d83990f621dc45ab85db0baa179464985dd008e173c08f835905f1011e00b803916ae13dc3b88211042e08741ad85dd051e240c22d88fb0732173c2f2804701661854638811d03a1011e5ab85dd008e020c05788c0808f2d5c47d839900921ec2021cb2111f61dc41cc8391001e05245ab84f7108a29043d8804307e6011c024c5cf0bb6044c1f0404784222ae412f85a3076a211466583e31526135c059404391f62d5c1cc800f029221143d8811f0c2900e600781490c39005e00b88fb16ae0eec1cc83cd158a00e408987b08073005c47d83cd16ae0eec562858d0ee2003c0a4808301020c8c3d9854b161204943e181c902562ecc10c8792805f268448882fd13c1005e00b804b005e1ec41e58ab2805f08ac025802f06660f0424683cb0de6176c2ee8ac51a1e0b52017c02b03da0cac10384b8805317bc12e40178796044c017848d002e012c0138c7507822b12013c031005200bc3d088f91035005e24683c1005e044c562830d18e900160028dc08027011438487030e0e3a7c33680a1169100160098199002e383c0028d5f004e382c022803900860f4c1de8cb91c1a02ec10a8f910a3d010e70880171c1e01fc0138e0b0026101c0cc8039012232e40028d5f086e0dac1e082f71c1900e60098043007232e41e083d31c1a114470840398086028c0028d5f004e382c02280130072085433180491c1a11442518e111aea0f4402385431c2901260028d5f077a0efc7088e15187e0c8c6ba80b3008f005c70781a71882037a021c0a3008632e40028d5f004e382c02280171c1e004c20382150cc619a4781864f0e1238341de8e1109c6272a021c0171c1e009c705836b002600146af83c107a638343ad8e1080733a7c33480a3000a357c0138e0b008a0852013c027008e004c0cc80051abe138c01c803b0085011e0028d5f02e205e40244013802e383c00984051c1a011c1da8e0a808f384c04480171c1e004c70880051abe011c65c803b0f02199430f843706d60e241fd83db1a4a169404082c51b41011e00b8e0f0026101403c4013802638240cb80171c1e01fc0028d5f008e32e401d80bb04f6032a023c0131c12026c02f827b008d026e7098089000a02dc6928081016606bc09e4047802638240cb80891c22005c707807f040a1a840678d25008e02fc0b8809a817f065c00b8e0f00fe081435080cf1a4a3d7437c80bf1c020f541e58e15018a382a067c197000a0d12065c0591dc2)) (q (ReplayFast.packedGroup 6 0x3a7c1cc839109e2052462385e50ed202343da40a989e22aca030c0610143157c27883b515650276069813e811b051c16380c101a6035c6c285991b6101862af84f1029217943038589119e02fc046834d00c2067203cc1730d3101d61c281db000206042de85bf0a1e2e1421e406986522ca452e831e808f123438e83af04fe1f42000ca13008e051c05b804700020bec5454001813a051c25c86fb008e02a403c83010542027417d8331028e12e4547831d000202c403480a100ea1d2406d80ab0f9a074c31a85ad098207ec428841117ce2fac5ae85eb05a102ae17d8a73000101d6079807502710286198823d01e603ea034c2fb008e0cc405482a1028e0274547831d000202c40348841062a177c3e6875e80d3011c17d80a900f20c041508001016213041bb837f07b202c425283ef165e2a3c42083150ba62f9c140825f05a207fc2a98beb03422a94532873f150100060a3809d097202a4023807906020a8419885e905f6094c055828f016e0d7c3e6831d0df6000403487631ef60df42594069808e02a403c8301054202ac14782fb066217a41298147016e02741af87cd09721bec000809f0b4e0c7419e872f016212d45f38069044e12340738547073e097c2488ed680d301a403c830105f61ef4446811901420c6406241199b1e0b347114001866217a431d85150bae1764312800107c21dd411388411de231f205bced9041a073418a40ab808e0bec1988364813b011c1bc8b28808f0274023856d07fd011e17d80470aca02741ff404780f202740548301028e0bec39189a504be2a3c2a981ff03de058402340a9813a284c1ff80a585f615a4547858d028e0cc40138811025a28c203cca1300f2051c478409d8606284c0a382fd055a20140174027803a009a034c069060201b6509875480d3051c3ec8a1313b20c0c16589710232275201dc17d007616b4034840b077a04bc72182551c66295412b809d1bd101a60348407081605ec0368e5d1c9a02dc0af8d41010205d437d8d691cde372c20380a5015202ac36282710e9a36d4331866902e21ba4320875103760c4c265834682eb09540af87bf1a81057e12c8e3e816f057c5b5406d881605ec5cc8b8d081605ec63481170f7500ee0be840b081e0954036819b1cce39ec7278175081e399c05481271b9a35ac05b803b1a8605e41044175844208ec1168e2b1d0e37e416f817480db103c205817d033e069c207817d0986101c0cb83bd1cce103c2058183077a01b47548499035612a46db81271b9a16946b541ab8b0e1c9a0d3c40f02fa130c2038197173205f4207840b033f396c0978e7a832f067c377418399120ef463b417d8816103c0cb840b030605f42d68d7e83070ef42d68d811af609540c1419b8816103c1de819a833f04bc731419b825e396a0cbcd91077a36320c1c25904ae340404e8d7282fb35e412a825904ae33fc6b8809d809e02720bdce4902f634fc12c8e3c82f7095404e804f1be2095c71e417982e2027a0b6c5230b4201cc2ac415f85be119a05bc0b702f206642728270828b037424782b8807b00f407e8145070e0cac3e18793119e20643fc82c10fe1051607b8395028a078c0f5849306e5051619b814481cb1634197815f031a10ac2b484f3017e039208cc1e70217078c0f58027085d034606886470c9620aa07cc1d703ed03d60d8878c81a3284c42186491049019e03380a3828e0b2a033c067059603d4409860d01a2028c1ff40f5806a27ba072c7950649034632380670c96042c54f40a38c1a07740b6864b05260a540bd87f501fd019e32382cb0fea019c3d780d1059606e40a3860d0c960ffc3b28a7703ba028a068c2cb006a1f4c4f7406784aa1414165806700971cc411981f10056012a033c2cb0372051c30687f50c8e2cdc0ee864b16ba1d940338a34806b192c323817104da06e40a38913105a00d4551878b0cce1dbc068804b02fa0c9c53b40d182e20954282856080970c1411c40358c96191c48981d9105a05c413681b9028e033c07f8b8d153e17bc3d187410cce1a2c3b78e970c2e0434182823901621eba019c333083a00d459884c707f2316c31a80331ef60a3c2a080d104620f7402581830a7d034631a83330756065c1ef804b830609ba019c03507f200cc06f841d18b60ccc5988635051e1faa019c0330b1614040ce40378b1607cc0e5819c806b2c041da8035006e03dc1ca83330cf2121407380b2806f10742408ec10666066c5374035890a0ed40738395083a12047608035066600dc02580f901ca2cbc068849706a5039607c848501ce1372025c485076a039c1ca80f7101202ca01bc037072a3b04537876701620d6429f4037872a107424283b501ce120401a8127006e1c04236403780560d4c19581f2806b1fbc2b9811901ea039401a804b0c1210742f381fd075600dc28140f58ae60ed42448ec10666107443d844701ea066e31a885481cb066c01a80e50fca13dc20e86090a8a121431b8127138602bc1d4419b806a03943f284f7083a066a072c62b164500d601a82a50a8a0afc1d440359d8200d4153829b0bb21824199841d0bce12242638447085a18d411b4035872e0a9415382bf06de00d2025c0e5054a0a9c025819f010a00d41bb8572833f162c07285dd0b01012e07a804b072e131a0cec3f10b01012e07282a5054e) (ReplayFast.packedGroup 6 0x172416e8999096605ba026c5e70bca178c03d40218b92170c004846b0056049c00d8021007601346398c8d1866015405e8b69176a1bf404a404d8036178c2f383c9112a01146108221179e26a45fa403b98c20f2464340218012049c00d83230df602cc0d4803b16c6320c6158baf18da08ec0108a0a807700242a783d70c6217242598e950bca179c0a785c308d600ac17d81270c66178c2f4804d01aa04ec06d8ca502e2062c04384030e1e1b4476d803b16ca2d7c5a18b3f16b6138c24d8ca314cd00ee00d8d3902a22ddc5c58b810b3e008625186628013049c00d83b5007600840558b590f52318c6108c6103460c8c22980bd047602cc00481a9018e2dfa055c5c30b9211bc1df85e50bc6179c0558c87191a2da402d80d508a60e143008a468157006c2e185c908de18c419180b3032206a42598ea9015630bc5a88c2b17362ddc613845309c615f2055c6310b9212cc754803f0b8611bc00d862f077e16d411d875d0cc63cac0818b63190631ec5c384070b3602ac163821f17f9040e2f385e3112900862e185c9007611bc1df81270036178c2f38021183a314c0818c588043170c2e4803b08de006c1da81270bc6179c01087a918423184081c23b112900861df803b0b86172423785e50bc6179c0108c8700f7016c06a8385149d008609383b5077e00ec08185c30b9211bc00d85e50bc6179c0108b511856114c02d80d5070a14445234021824e00fc1da83bf0076040c0d285c30b9211bc00d862f0b6a18c42f285e70bd202f411d82750eba0a24054866b04aa101c329816d004231a45ea84b10a1201ea081c01b020500ee00d83bf076a00ac09380550076040e6178c63191a315411d875d0cd63cd405dc28d1761015616e85250df500ee09380551742049c015801b077e015408182fb034a02ec01f813f1856321c05e823b04ea317401d80a8827f0efc5da8127003618bc1df85b500562e6c01f81a5020602f411d82750eba02a433584070ca605b40a28bab0032113c63440bb876a2e9202ac3bf076a006c05d80550f523084191823b0df627ec6258c7f0cd5015600d80551856321c11d83230eba1bec3358c7f18a5015627180550cd2190409f4159817a14ca093c5c30b922bac0938ac102b22b9c2378453003217942f185e70bd2016c02680d5158e138c5278a7500ea1c4a0accaeb024e2b040d1801b077a0f1c5708add08b2102c38487031d3e2d2455e81350dc9049e0158aeb0bce04bc0938ae7157a00645278451086e2b841da8adc82ab006c1a041459632049c5a1413f8332202a087c64704da055202bc01b0bca18cc31785e900ad03c60d2840b013a156a02bc1c700ad022600d822904462b4a040c52b04bd015e3f581ee805f015c2f285e70bd210d2015c6e5003700bc31985cb130e020400d802b0cbe116c184801b0056020432f86330b96261c22d8147064632c2017c5b3005d016e1d888ea808b17942f185e70bd2013444a880103b60ec453c402f80b601142f285c70b86178c2f4802f021e0a3c0f7816117a20224431854901e1043e02d828f02bd00be02d802e81e3178c12f82131931016e0ac81b900b5011602285c30112218c628813e811318cc18487fd06bd016e0a3830918890116078802f011601cc1de8c86805f00bc02280890bca17a414785e302c203c4324805a811317a42f285e3051e05842f3810d149e2a6455088970ef5016e2f185e70bd22a0448e89af14ca2a940008144808b178c5db402f8bd217942f1828f02c207bc0788285031a2e4c5df84b712fe00bc17d8359061205cc5e58b1d19b20b144cc8bdb168e298c264805b021e011455a402f816602240c685e30bd217b4017864914c505ce2f185e905f604d406884e717b105be2f285e308950276383809c81e303c40b785c90d0502262f285e30bd207bc044416f8f4e03c405985c90359057e2f285e30bd206ca0a4c0c102c103c62f285e9051e07bc0a482850bc603c40ac81610ded056616585e50bc61ffa078c0f1027f17942f4828f03de178c2d6813f04be05845dd8bdf0a522f8a0a4c35d01e3083c01582130ffa1b72075c52301d502b600089ab0d9a3e0c0564021804203c206ac2db01a901fe0f7807e823f1b3c325811e827f0b0c27d4139821a3a5c07f4119815e137a07dc97903fe2342079ce970d3500760bf801c81af23c4413401d81ae1f142c8856903d2306400e803107e205bc1fb86110d0a2c0437d83530b460564278849f0aaa041458640d7851e0ccc2c8847d17c1034e0008eba81a30434550895d030e03fa062c4f7172103063238096806b00d432586470c1a05fc4af80670ffe0c242b48042806b192c0dc81470c8e29dc41685f10c2e022c3d783090c46161c1bd834913de2a6c01a8a8f12bd02fe1828a8e808b034402240b781a21002055c0d105d902a6068879c8143034430c409d81a219fa046c0d10409018651e8943048e27e2003c55f09e22acc2af80070722018419183990f2e181c2f284f10292051c3b883cf0766145c45a824f078e0272003c1470c0e1dc41e783b30722018419183990f2e093c27885e5076e027400388e50df60bc2030c4f116ae01842af84f101422f5c0a38e590a4608ac66980a91242398464087070cda023404085851a7502360a3855f014239642918061015224847308c810e06))) (q (q (ReplayFast.packedGroup 6 0xca402c8007001e0e5403581e302820a74196887f18ad001e323805900e213c4003858d0aba22141c1801b1282052c0f2401b80e6019c306808b00361dac3258b5d0e323ab453b407180d2001c02c88e1001e2c2c00e85690c9603fc08880730c1a12ac47888a905a101a602c802d803a01642c68569001e15c41a78068800f016403980670b1a01c40f3829b060a00342b480070086311c4b487f501161f2c1778e651176009c4198129025a1474260802d02322142038c059006a1dac3678067001e074c3fa806d8c9604e202fc76d0b9e017c18b86390875016630680590ffd01ae0f581e680cf192c00080591216029427c405d874e000a02cc0a3059601640588099037200d43b5873903a614342de811e80b71d4c00540598596026401a876b0d9e074c02d80590c8e033c3ac405980b20a3c15d800c80b7074c02c80bf00b206e401a876b18120e1439c87870d9e016c0bb8e9702ae27da02dc059037200d43b58c09070a1b3c39c80cf01da254c4fa8e971309016632382cb006a1dac36781470a0a019c067893f00b2025c74b892680b30164033896b0b0e0b2c01a876b0e7206e428287310466074c0fd85a112a6259a02cc2cb006a1dac39c81b90a0a1e1c0e987310181015e258800a804b03940124055866a18a402a828f04cd015631585d9066a22ec02a8263027a062a02ac6250c460cd40b880e906c23b6458b8f7b00aa0a1c126834b05160fd41f28f7910d201744f68eca80ab18ac313833506c203a41b28131163e0622026c72516f901161638001029a097a01bc335006d0106199858f00810026004845c80830024210403f80120d5201dc0090f8d00de0048252805f00243c4402b80123a72010c0090c75007e32380f28037191c30b864b0741006622f88cf0df62d82009c3df006d00461c286b90879002e337806c801300241ea800b00220024015862f0c6604c409b812b0c620b246438b69193e3232005c0090056004c2f285c90256170c00883e1026e08ac00585c70bc6179c2a783c10a92007c12f805b0aa62252009c02b001204dc009800b001217942f185e70bd2006c0108019078a0eec5ef8c67086e1bac4c740198026008400c80db0056002409588011959008600d800907aa321a00dc00b0036179431985e30c5e17a40108bd904ce0582010c02f0026002c0158009079604ac00c80db195a008462f845516b100be1e08008804317942f185e7086e142452c401f97fa321c2e385c30bc631b42a48080802700241ea800b0056002400d86310bca18cc2f1862f02622c7459282c9045e245428483cb1655002e005801180220c240154011803618cc42980ee801700ac004800b026e0042005c02b001204dc00586310c66036c0c480db001217942e185e70b920f541e083cb08d600840dc82cb13320ec45b18c9b175e320c63084591816102c020400b805600242e185c900160f541e983c108d6004c00f8021991a321c63984510031007e2f385e50bd206e408740138c62179431985e30bce18bc59982c900b6155c44a40118016179c00485c30b922ccc09583e10c01002e09880098012002c31885c30b9200442468471035e1e32008c009003618cc6a5836080170efc00580090c62170c2e585e30bce2bbc1de802101ea2b9c5608ad900222b3417c8089059e1ac2008c00b15de0c8c00d801e8017002400d86310c5e0ed41df85b501ea002c6258c21017a004c4fd866b1e6a0a345d2400b803618bc1df85b5005e30cc005823504522f0c4038be88017008400d802f16a218c400480f5183a00fc03886631e563c5c01d8be90e960044005403b877e006c6198323003f18bc2da801f016500be01f86310012006c31783bf0b6a03d405e8013005e01aa009c23b002500be335802f003618bc1df85b5076a0ef429a801f0fd900be01f802f17e209d40ac402f9e6a02f45834021801211a40d784de802708841168c05100e2f7a004c02b024e016400d862f00120f441de83c70b6a004c6178c6318de323405e803f06d21d74191823b0cc619943358f911e563cd4329816d00422d9409a8b351762030c0538195051a302c05082c718aa17f422b81bd053208440598c01035209cc0e28b8b0a3e1d1c2d24021803630bc02a80bb18a9004e1e883c7077a04bc09a8021017a004c2cf8323047619a43358f35005e2d6c5968ba7051a313405981a900f22e02017c59f1f22198c05e80590816128c5a1819900fa2d32009c6310c6618bc6398c6716d2004c1644021803630846118b51164a004e205845900250026093801b0bca170c2f185e70c5e1724004846b004200ec02d80d5005e16d41e48895008a013402b8c21183a308c61b838508a2190c524405780b202f4110805717ee2fd45f8827501e1015e00d8057199a2f3c5e580f117a1013600d8c2f17b6088402b8c00805f17242e1800908d600ec09385a907ae006c2f185e7005e22540228bc304762f7a01dc0210012049c02c801b190630ac6298c6d017a09d40d2840b011a198c01d85a90b3e321a01dcc83001231b4205802118a6069400d8c2b04ea049c05e80590c5e16d4644854f016e00ec296803f17fa02a402b8154804317242e1800908d600ac0938059003600841c183d70b5201346418c2b18da322420780bd04ee01ec5b1845903460274384407b8c62) (ReplayFast.packedGroup 6 0x2845c6829705a201345be84ed16ba1b84219869c801b00240068791006221dc326823e803702dc0228048802f00240038027091a005c2b48077008612e200bc3310012012c003835f0e5e123408b809301cd004e07c804080230cd40104007804a00b4313802902860ca41568b5d000e24ac3ff814900660042003c02d0052004c0038029055a00b404c863502862d7400d87ff0292004600b86d30daa199c33d80111061006e03e802d0c4e00a40a1832901ae0ab42b488810072027c04d81d3074e02ac00b8003063e1b34054833d0db20152009c2ad005a01c400d802b00da004c04787ff0ad200e404f805c8067001c015c02b007d00a61ff8089005100be0b1806a805b00cc016803d0a8a30940628448805b121420e80850caa10fc0d7802d109e025c040402d8076021421f841d090a19540d7856308f60ebc3028ec1013a1ffc01980c9024a12041c783d712420e0c22280a3005a01e40178166807703dc20e8485010a195404880af05a6158c01d40af875e158c04885550c4e0cac17f803a810b02c404e80ab0122020e3ff83ff00b30164324825102a6200a00bc2b9056e0004149801680771214427862b10f60e5c048841d075e19542aa8113007501e6041808500f10276243886681231fbc18486a9166218e40408351012d01e6057802c80c715a401c406187c60182012c0090de20094031407385f6063a031c0790ffe025405a807300121fd40c680630b0e02445ae806900920a4c04e83d907ce02ac0a98250813b1d0c39582510da2011a03cc7ff012a02d40ee82ad00e600243fa818d05d6018c2c38a4f013a024420981e100d207bc03c8def015603841f340898656022205ac9cd07fd01ce004818d171a3b044e680090fea06343ff80ab0b0e02445ae841500f202d4060864900b301640a98072816b1ffc0558ec1001206342c38b5d0122105403c8213029207bc6dc848d09ce375203cc07910061dcc08640958012344a012c02503190246313832f00430244010402b8056037400d402f812a00ba02bc08100ad028e38d83e705a213b41ff87ab1a2620c404781dd0dbd01a62678067098a01a204cc4990981025e24c84dc801711cc005409582ca002a048c4bd0015020625d800a80fb109400540558bf6034a027c00102b9011e00088be808300044d5403d887200f2016c4df11321372014c34f1651007650286b4802b0a54149802c802701cc036802b00ea00fa003c649000d002600482d106660a3c00e858f0d8609a402782e717c201040094009951e0c340408009015600542c7828f183205fc01482fb0a9e00743ff84ed0666015403280d90082307c005874504a201f4297844f008e0302040c7c5069e2c0202ac28f0666163c00a8c1902fe0bec2a7856f003a1ffc0488c1b0da601541ff4065815615bc2ca8095016a080403940558146301c3dc802c802b15bc2d18009803a1ffc27683330f8a0a3c2c7856302fe30642c983f701b2010402a80150df6019403e83af0c0a191423684750bb6032c004407d8016025c04c849d1061011e051841500fa00743ff804701561dcc024c64900b1011e00e87ff09da126419987c5051e163c2b18c190b26032c5f08049008e020404b849c80fb126400e87ff00f2200c06182eb006627143b980ab01da0b4403384ed14d201f404e870f07f9030e00e87ff082e1dcc05580ed0ac60b4460c84ed0b261d3c03e40a396ba0b84019800b003a1ffc27680a300f20bac40184170bfa0a4c365811a81472d740198831003a1ffc27680a3028e15bc06182e100163dec04b84d907c60c2472f40c3803a1ffc0618bc5044a2e1426a40a38172033c00582e1018600743ff8649178a028c02c8479052623ba067c499012e033c1f18830819f02e4324806900b2105c1498746818f130c0fc8096800f001c3304045800e0112061c0070bf1030600380fa817f001c06840bd800e23da05dc007116101fe003807e80c3001c030403d800e00f205cc007032502de003811c816b001c05a4091800e0242055c00704bd02a600388c2814f001c26840a5800e0d5a051c0070ad502860038338813b001c44b4099800e1dda04bc007044d02560038856811b001c531408b800e0aaa044c0070f9d021e00389d08103001c514407d800e28ca03dc007138d01e6003891080e7001c48e4071800e25b2036c007148101ae0038a1c80d3001c5404067800e2a9202cc00713e100fe0038a64806b001c4fc402d800e26e2015c007135d007e00389368037001c4574019800e23b200bc00711b9003e20f800a800f01640078101000d003e02c801d00362cdc00d8561000e037c1cd802d11c201a40eb801b00ce0e9c00b800f003e00d2007c007119e02e4342858909e6003c3b686230c1a182c3798569022a1da401584a7007e006200bc01b07360e9c00388cf0d0a15a400b81150df61aba034c39b03a6001c27980670c1a061437983830c8e048443583211295007e3b586cf003d00c6018812d1081006e02c81e7000e233c085400f971a001e0348007003600d43b586cf00b2019c00781d300d9001e05880068037016400e8059000e003c00d80fd02d6042200dc059000e003c00d84b90246014e1ca86f300a6038c18d401b80b2001c1ca83f906520164003800f072a006c2c686f30ad22204099805e8037)) (q (ReplayFast.packedGroup 5 0x3c29e401183820052005cb990a1615540834001801a0024002801702921ffc04a800710620ffc128800100162e34168400d800a005c00481ef0292004400184bf006e0b4401280050012005c3ff80950292006c039800d04a20ffc005c00b00262de2006c9ad00da00640068242803720c40018009000a005c0a487ff097e00dc1688025012a09441ff8147005e004e0208295048e1b4c15480130cea0fec3824017800e305c00140078012001c0028003002e006c0b580528037001c2248002802f001c2b480070006001400b8395000616344408bfb005a1c84559845f00b605ac066805f05a2008c03481e11d0601847204017800616344414015801e015a003c007000a020c0554007800e001400481ef0292000c311858706f600460018493028e002418481cf0022346a003c147000a1ffc1688309000e00543fa8064802b00140048149028e01fc0f785a91bd9001e05585530c360292002c0b10007001c0018025000a0c2400a80091a26094402386cd1f06005c16881010ffe01645c680aa802f009400a800b0c9201ac027806f16f9002e0338803015a03fa001c0050016002400180db061204d41d380071a262d741288d27106200440eb8d111a3a01d427387ff17821dc410880b71a31000e00580170012004404f8002802f006c1ff40119a261eac0478830800b002c004800503de0044004800b000a05ac2c68007065209443fa80d701d602ac2ae8a5d10b602ca008c0050016002400883a71a262d7412884630f56000400b80510bfe20c200bcd1305a2009c6b14011800e00140e9800b00120cd40f7816902020b441b282851a260944000804f16f202fa003c00b07fd001600583ff04a2002400281d71a2500161288001001600240028d1316ba20c43d58463011e056a002c00704a200045e48831002e16343b88bc10ad2040400880ab1bd6083c168808b00d213bc2948004802f20c45ae8025066a094400080090ffe01d41c280db0039001e12880010012001c00b8d5b00360cd403187ff16ba20c41c2801d86be379c0a7801c8037002c019401781b62d74418807500c61ffa006c0ad0069002e186800b04a2002439888110eea0a7c3ff8291002e02e400d800d0929006e19880ab008a154c03d8087003e029c28c400d8ac60eb2005c251061a2a2c0048d130662003476c8001000a006c00b8331001a3b646a58563000200140108009102200c41508379063a2e3416883f30016009e046824702c5002e0008e371b4e38ec71c8e35093608a40058cc307860412010c009001a20440188331002e02e40e980bb017a225401380450b5e1ffc1af833d06f2) (ReplayFast.packedGroup 1 0x1426000c0048007000a00b400b8563029207bc006800106522e3416880c71062002c00881e10102))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29694 : (runProg 6 (evenMask 217) (s29694,get4 s29694 0) p29694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h64 h76 h80 h84 h85 h87 h96 h100 h104 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u100 Z2062 100) 104) 120)
  have u102 := (R u120 (R u104 (R u100 Z2068 100) 104) 120)
  have u112 := (R u120 (R u104 (R u100 Z2073 100) 104) 120)
  have u72 := (R u120 (R u104 (R u100 Z2075 100) 104) 120)
  have u56 := (R u120 Z2878 120)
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
  have good : Claims4 f s29694 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4566,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z938,Z5557,Z938,Z938⟩,⟨(R (R Z1949 u46 46) u54 54),Z6438,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3047 121),Z7578,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4975,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5816 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6672,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3412,Z7839,Z3412,Z3412⟩⟩,⟨⟨Z491,(R Z5159 u84 84),Z491,Z491⟩,⟨Z1403,Z6052,Z1403,Z1403⟩,⟨(R u121 Z2551 121),Z6913,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3645⟩,⟨⟨Z695,(R Z5339 u127 127),Z695,Z695⟩,⟨Z1706,Z6266,Z1706,Z1706⟩,⟨(R Z2769 u85 85),Z7244,(R Z2769 u85 85),(R Z2769 u85 85)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4655 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z976,(R (R Z5710 u102 102) u112 112),Z976,Z976⟩,⟨(R u121 Z2117 121),Z6502,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3123 u128 128),Z7619,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z5040 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1271 121),(R Z5848 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6737,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3469⟩,⟨⟨Z538,(R Z5201 u112 112),Z538,Z538⟩,⟨Z1496,Z6120,Z1496,Z1496⟩,⟨Z2612,Z6957,Z2612,Z2612⟩,Z3715⟩,⟨⟨(R u7 Z722 7),(R Z5401 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1787 u36 36),(R Z6314 u80 80),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u120 Z2852 120),Z7322,(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4730 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1025,(R (R Z5752 u102 102) u127 127),Z1025,Z1025⟩,⟨Z2171,Z6556,Z2171,Z2171⟩,⟨(R u64 Z3221 64),(R Z7685 u85 85),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z387,(R Z5069 u84 84),Z387,Z387⟩,⟨Z1338,Z5962,Z1338,Z1338⟩,⟨(R (R Z2396 u102 102) u112 112),Z6817,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3530⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5261 u102 102) u112 112),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1565,Z6172,Z1565,Z1565⟩,⟨Z2659,Z7023,Z2659,Z2659⟩,Z3783⟩,⟨⟨(R u1 Z817 1),(R (R Z5463 u102 102) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6356 u85 85),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7413 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4929,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5784,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2222,Z6614,Z2222,Z2222⟩,⟨Z3339,Z7757,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z467 76),(R Z5106 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1376,Z6002,Z1376,Z1376⟩,⟨(R (R Z2453 u103 103) u127 127),Z6885,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,Z3593⟩,⟨⟨Z638,Z5301,Z638,Z638⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z6212,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R u120 Z2697 120),Z7105,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3837⟩,⟨⟨Z897,(R Z5492 u112 112),Z897,Z897⟩,⟨Z1877,Z6396,Z1877,Z1877⟩,⟨(R u121 Z2964 121),(R Z7510 u85 85),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4588 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,(R Z5565 u127 127),Z943,Z943⟩,⟨(R u7 Z1993 7),Z6448,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3060 121),Z7588,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z259,(R (R Z5011 u102 102) u127 127),Z259,Z259⟩,⟨(R Z1205 u56 56),(R Z5827 u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u76 Z2272 76),Z6698,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3424⟩,⟨⟨(R Z515 u12 12),(R (R Z5171 u84 84) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z6068,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2576,(R Z6920 u85 85),Z2576,Z2576⟩,Z3661⟩,⟨⟨(R Z701 u80 80),(R (R Z5372 u102 102) u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1734 u36 36),Z6280,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 Z2803 126),Z7262,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4670 u112 112) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,(R Z5723 u102 102),Z980,Z980⟩,⟨(R u121 Z2125 121),Z6512,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3197 126),Z7628,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z315 7),Z5047,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1279 121),Z5855,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2330,(R Z6782 u80 80),Z2330,Z2330⟩,Z3498⟩,⟨⟨(R u76 Z576 76),Z5208,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6136,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2620,Z6969,Z2620,Z2620⟩,Z3733⟩,⟨⟨(R u71 Z745 71),Z5408,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1791,(R Z6324 u80 80),Z1791,Z1791⟩,⟨(R u120 (R u104 Z2910 104) 120),Z7353,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4905 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1038,(R Z5760 u127 127),Z1038,Z1038⟩,⟨Z2185,Z6568,Z2185,Z2185⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7714,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5078 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1346,(R Z5972 u80 80),Z1346,Z1346⟩,⟨Z2407,Z6835,Z2407,Z2407⟩,Z3547⟩,⟨⟨Z606,Z5275,Z606,Z606⟩,⟨(R Z1578 u32 32),Z6180,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2663,Z7055,Z2663,Z2663⟩,Z3799⟩,⟨⟨(R u65 Z845 65),(R Z5472 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6364,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u121 Z2952 121),(R Z7442 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4260⟩⟩,⟨⟨⟨Z141,Z4935,Z141,Z141⟩,⟨(R Z1125 u85 85),Z5790,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z2233,Z6628,Z2233,Z2233⟩,⟨Z3355,Z7767,Z3355,Z3355⟩⟩,⟨⟨Z473,(R (R (R Z5141 u84 84) u102 102) u112 112),Z473,Z473⟩,⟨Z1384,Z6016,Z1384,Z1384⟩,⟨Z2507,(R Z6889 u85 85),Z2507,Z2507⟩,Z3606⟩,⟨⟨Z647,Z5308,Z647,Z647⟩,⟨(R u1 Z1663 1),Z6226,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u100 Z2704 100) 120),Z7159,(R u120 (R u100 Z2704 100) 120),(R u120 (R u100 Z2704 100) 120)⟩,Z3858⟩,⟨⟨Z909,Z5499,Z909,Z909⟩,⟨Z1893,Z6406,Z1893,Z1893⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7524,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4624 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),Z5575,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2083,(R Z6468 u85 85),Z2083,Z2083⟩,⟨(R u64 Z3088 64),Z7593,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z268,(R Z5020 u127 127),Z268,Z268⟩,⟨Z1235,(R Z5834 u127 127),Z1235,Z1235⟩,⟨(R u100 Z2282 100),Z6708,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3430⟩,⟨⟨(R u76 Z522 76),(R (R Z5176 u84 84) u112 112),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z6096,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6932 u80 80),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3675⟩,⟨⟨Z705,(R Z5381 u127 127),Z705,Z705⟩,⟨(R u100 Z1741 100),Z6292,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u126 Z2816 126),Z7289,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4688,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z984,(R (R Z5734 u102 102) u112 112),Z984,Z984⟩,⟨Z2136,Z6524,Z2136,Z2136⟩,⟨(R u126 Z3205 126),(R Z7641 u85 85),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z5057 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5862 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2342,Z6796,Z2342,Z2342⟩,Z3506⟩,⟨⟨(R u76 Z586 76),Z5216,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z6148,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2637,Z6990,Z2637,Z2637⟩,Z3754⟩,⟨⟨(R u71 Z751 71),Z5423,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1805,(R Z6338 u80 80),Z1805,Z1805⟩,⟨(R u120 (R u104 Z2920 104) 120),Z7360,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4914 u84 84) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1047,(R Z5772 u112 112),Z1047,Z1047⟩,⟨Z2194,Z6580,Z2194,Z2194⟩,⟨Z3319,Z7730,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z424 65),(R Z5086 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1363,(R Z5984 u85 85),Z1363,Z1363⟩,⟨Z2417,Z6842,Z2417,Z2417⟩,Z3566⟩,⟨⟨Z620,Z5283,Z620,Z620⟩,⟨(R u96 Z1585 96),Z6190,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2668,Z7064,Z2668,Z2668⟩,Z3806⟩,⟨⟨(R Z859 u85 85),Z5479,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6374,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u121 Z2956 121),Z7491,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4313⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4946,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u7 Z1132 7),(R Z5796 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2239,Z6644,Z2239,Z2239⟩,⟨Z3373,Z7791,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z479 76),(R Z5148 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1389,Z6024,Z1389,Z1389⟩,⟨(R u121 Z2535 121),Z6893,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3613⟩,⟨⟨Z652,Z5319,Z652,Z652⟩,⟨(R u65 Z1692 65),Z6240,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2732,Z7208,Z2732,Z2732⟩,Z3863⟩,⟨⟨(R Z913 u84 84),(R Z5508 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6414,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u57 Z3021 57),Z7548,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4644,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z972,Z5582,Z972,Z972⟩,⟨(R u57 Z2100 57),(R Z6488 u85 85),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3118 u128 128),Z7601,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R Z294 u72 72),Z5032,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u57 Z1250 57),(R Z5841 u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2295,Z6720,Z2295,Z2295⟩,Z3446⟩,⟨⟨(R u76 Z529 76),(R (R Z5186 u84 84) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6110 u80 80),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2607,Z6946,Z2607,Z2607⟩,Z3708⟩,⟨⟨(R u7 Z714 7),Z5393,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1754 100),(R (R Z6304 u80 80) u85 85),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2839,(R Z7297 u80 80),Z2839,Z2839⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4717 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z988,(R (R Z5742 u102 102) u127 127),Z988,Z988⟩,⟨(R (R Z2157 u46 46) u58 58),Z6532,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3209 126),(R Z7649 u85 85),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z5064 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5871 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2347,Z6808,Z2347,Z2347⟩,Z3521⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5221 u127 127),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u126 Z1545 126),Z6162,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2652,Z6998,Z2652,Z2652⟩,Z3776⟩,⟨⟨(R Z782 u32 32),Z5429,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u100 Z1847 100),(R Z6348 u80 80),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u57 Z2941 57),(R Z7398 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4196⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4919 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,Z5777,Z1079,Z1079⟩,⟨Z2207,Z6594,Z2207,Z2207⟩,⟨Z3323,Z7752,Z3323,Z3323⟩⟩,⟨⟨Z436,(R (R Z5095 u84 84) u112 112),Z436,Z436⟩,⟨Z1370,Z5994,Z1370,Z1370⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),Z6870,(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,Z3572⟩,⟨⟨Z626,(R Z5292 u112 112),Z626,Z626⟩,⟨(R u96 Z1637 96),Z6202,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2691 u36 36) u56 56),(R Z7078 u80 80),(R (R Z2691 u36 36) u56 56),(R (R Z2691 u36 36) u56 56)⟩,Z3824⟩,⟨⟨Z877,Z5486,Z877,Z877⟩,⟨Z1871,Z6386,Z1871,Z1871⟩,⟨(R u121 Z2960 121),Z7500,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4340⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4961,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),Z5805,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2243,Z6652,Z2243,Z2243⟩,⟨Z3385,Z7828,Z3385,Z3385⟩⟩,⟨⟨Z483,(R Z5153 u84 84),Z483,Z483⟩,⟨Z1393,Z6036,Z1393,Z1393⟩,⟨(R u121 Z2544 121),Z6898,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3635⟩,⟨⟨Z663,Z5325,Z663,Z663⟩,⟨(R u65 Z1700 65),Z6252,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7231 u85 85),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3875⟩,⟨⟨Z917,(R Z5540 u102 102),Z917,Z917⟩,⟨(R Z1923 u103 103),Z6424,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u57 Z3031 57),Z7563,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4548 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4568,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,Z5561,Z940,Z940⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6440,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z3048 121),Z7581,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4978 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5817 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6690,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3413,Z7840,Z3413,Z3413⟩⟩,⟨⟨Z493,(R Z5163 u84 84),Z493,Z493⟩,⟨Z1409,(R Z6056 u85 85),Z1409,Z1409⟩,⟨Z2556,Z6914,Z2556,Z2556⟩,Z3647⟩,⟨⟨Z696,(R (R Z5366 u102 102) u112 112),Z696,Z696⟩,⟨Z1712,Z6268,Z1712,Z1712⟩,⟨(R Z2770 u85 85),Z7245,(R Z2770 u85 85),(R Z2770 u85 85)⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4666 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z977,(R Z5715 u102 102),Z977,Z977⟩,⟨(R u121 Z2119 121),Z6506,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7620,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z5041 u112 112) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1274 121),(R (R Z5849 u112 112) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6746,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3470⟩,⟨⟨Z545,Z5204,Z545,Z545⟩,⟨(R Z1497 u85 85),(R Z6124 u85 85),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2613,Z6960,Z2613,Z2613⟩,Z3718⟩,⟨⟨(R u7 Z723 7),(R (R Z5402 u112 112) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1788 u36 36),(R Z6316 u80 80),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z7329,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4731 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1027,(R Z5754 u112 112),Z1027,Z1027⟩,⟨Z2177,Z6560,Z2177,Z2177⟩,⟨Z3231,Z7690,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z389 1),(R Z5071 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1339,Z5964,Z1339,Z1339⟩,⟨Z2401,(R Z6819 u85 85),Z2401,Z2401⟩,Z3531⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5266 u102 102),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1566,(R Z6174 u80 80),Z1566,Z1566⟩,⟨Z2660,Z7033,Z2660,Z2660⟩,Z3784⟩,⟨⟨(R u1 Z823 1),(R Z5466 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1853 100),Z6358,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2949 121),(R Z7421 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4930 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R Z5785 u127 127),Z1114,Z1114⟩,⟨Z2223,Z6618,Z2223,Z2223⟩,⟨Z3351,Z7758,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z5108 u84 84) u112 112),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1377,Z6004,Z1377,Z1377⟩,⟨Z2461,(R Z6886 u80 80),Z2461,Z2461⟩,Z3594⟩,⟨⟨Z641,(R Z5302 u127 127),Z641,Z641⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z6218,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u120 (R u100 Z2698 100) 120),(R Z7108 u85 85),(R u120 (R u100 Z2698 100) 120),(R u120 (R u100 Z2698 100) 120)⟩,Z3840⟩,⟨⟨Z899,(R (R Z5493 u112 112) u127 127),Z899,Z899⟩,⟨Z1879,Z6398,Z1879,Z1879⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7513,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4368 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4590,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,(R Z5568 u112 112),Z958,Z958⟩,⟨(R u7 Z1995 7),(R Z6452 u85 85),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3069 u127 127),Z7589,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z262,Z5012,Z262,Z262⟩,⟨(R (R Z1206 u32 32) u56 56),Z5828,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u100 Z2276 100),Z6700,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3425⟩,⟨⟨(R Z518 u12 12),(R (R Z5172 u84 84) u112 112),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u96 Z1427 96),Z6076,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6922,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3663⟩,⟨⟨(R Z702 u80 80),Z5373,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1735 u36 36),Z6282,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u126 Z2807 126),Z7264,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4671 u112 112) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z981,(R (R Z5724 u102 102) u127 127),Z981,Z981⟩,⟨(R u121 Z2126 121),Z6518,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3198 126),Z7629,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z316 7),Z5052,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1280 121),(R Z5856 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2332,(R Z6791 u80 80),Z2332,Z2332⟩,Z3501⟩,⟨⟨(R u76 Z580 76),Z5213,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 Z1533 126),Z6138,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2623,(R Z6976 u85 85),Z2623,Z2623⟩,Z3737⟩,⟨⟨(R u71 Z746 71),Z5413,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1793 100),(R Z6326 u80 80),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u120 Z2911 120),Z7356,(R u120 Z2911 120),(R u120 Z2911 120)⟩,(R (R Z4164 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4906 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1041,Z5766,Z1041,Z1041⟩,⟨Z2186,Z6570,Z2186,Z2186⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7716,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5081 u84 84) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1347,Z5976,Z1347,Z1347⟩,⟨Z2409,Z6836,Z2409,Z2409⟩,Z3550⟩,⟨⟨Z609,(R Z5276 u127 127),Z609,Z609⟩,⟨Z1579,Z6184,Z1579,Z1579⟩,⟨Z2664,(R Z7056 u85 85),Z2664,Z2664⟩,Z3800⟩,⟨⟨(R u65 Z847 65),Z5473,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6366,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u121 Z2953 121),(R Z7475 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4284⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4936 u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1126 u85 85),Z5792,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨Z2236,Z6632,Z2236,Z2236⟩,⟨Z3357,Z7768,Z3357,Z3357⟩⟩,⟨⟨Z476,(R (R Z5144 u84 84) u102 102),Z476,Z476⟩,⟨Z1385,Z6018,Z1385,Z1385⟩,⟨(R u57 Z2509 57),Z6890,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3609⟩,⟨⟨Z649,(R Z5309 u127 127),Z649,Z649⟩,⟨(R u1 Z1666 1),Z6228,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u100 Z2706 100),Z7169,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3859⟩,⟨⟨Z910,(R Z5502 u127 127),Z910,Z910⟩,⟨Z1894,Z6408,Z1894,Z1894⟩,⟨Z3018,Z7529,Z3018,Z3018⟩,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4630,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z968 u84 84) u87 87),Z5577,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u57 Z2086 57),(R Z6472 u85 85),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z3089 64),Z7594,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z269,(R Z5022 u112 112),Z269,Z269⟩,⟨(R u57 Z1239 57),(R Z5837 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6712,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3441⟩,⟨⟨(R u76 Z523 76),(R (R (R Z5177 u84 84) u112 112) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1447,Z6100,Z1447,Z1447⟩,⟨Z2596,(R Z6933 u80 80),Z2596,Z2596⟩,Z3677⟩,⟨⟨(R u7 Z707 7),(R Z5383 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1746,(R Z6294 u80 80),Z1746,Z1746⟩,⟨Z2825,(R Z7293 u80 80),Z2825,Z2825⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4707 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z985,(R (R Z5736 u102 102) u112 112),Z985,Z985⟩,⟨Z2138,Z6526,Z2138,Z2138⟩,⟨(R u126 Z3206 126),(R Z7645 u85 85),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u87 87) u103 103),(R Z5058 u84 84),(R (R (R (R u71 Z333 71) u72 72) u87 87) u103 103),(R (R (R (R u71 Z333 71) u72 72) u87 87) u103 103)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5864,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2344,Z6804,Z2344,Z2344⟩,Z3512⟩,⟨⟨(R u76 Z587 76),Z5217,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6154,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2645,Z6993,Z2645,Z2645⟩,Z3756⟩,⟨⟨(R Z754 u80 80),(R Z5424 u112 112),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1817 u103 103),(R Z6340 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 (R u104 Z2923 104) 120),Z7361,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4915 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1049,(R (R Z5773 u112 112) u127 127),Z1049,Z1049⟩,⟨Z2196,Z6586,Z2196,Z2196⟩,⟨Z3320,Z7737,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5087 u84 84) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1364,Z5986,Z1364,Z1364⟩,⟨Z2425,Z6846,Z2425,Z2425⟩,Z3568⟩,⟨⟨Z621,Z5288,Z621,Z621⟩,⟨(R (R Z1605 u87 87) u127 127),Z6192,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2670,(R Z7068 u80 80),Z2670,Z2670⟩,Z3808⟩,⟨⟨Z864,(R Z5481 u112 112),Z864,Z864⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6376,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u121 Z2957 121),Z7492,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4316⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4947,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u7 Z1135 7),(R Z5798 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2240,Z6646,Z2240,Z2240⟩,⟨Z3375,Z7792,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z5150 u84 84) u112 112),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1390,Z6028,Z1390,Z1390⟩,⟨(R u121 Z2538 121),Z6894,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3620⟩,⟨⟨Z653,(R Z5320 u112 112),Z653,Z653⟩,⟨(R u65 Z1694 65),Z6244,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,Z7211,Z2735,Z2735⟩,Z3864⟩,⟨⟨(R Z914 u84 84),(R Z5534 u102 102),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1920 u102 102) u103 103),Z6416,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u57 Z3022 57),Z7554,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4646 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,(R Z5583 u127 127),Z973,Z973⟩,⟨(R u57 Z2102 57),(R Z6492 u85 85),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3119 u128 128),Z7602,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z5034,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u121 Z1265 121),(R (R Z5842 u112 112) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2310,Z6729,Z2310,Z2310⟩,Z3454⟩,⟨⟨Z531,(R (R Z5189 u84 84) u127 127),Z531,Z531⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6112 u80 80),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2608,Z6949,Z2608,Z2608⟩,Z3710⟩,⟨⟨(R u7 Z716 7),Z5395,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,(R Z6306 u80 80),Z1758,Z1758⟩,⟨Z2840,(R Z7298 u80 80),Z2840,Z2840⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4718 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,(R Z5745 u102 102),Z989,Z989⟩,⟨(R (R Z2159 u46 46) u58 58),Z6536,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7650 u85 85),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z5065 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1328,Z5956,Z1328,Z1328⟩,⟨(R u126 Z2380 126),Z6811,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3522⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5231,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u126 Z1546 126),Z6164,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2655,Z6999,Z2655,Z2655⟩,Z3778⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5430 u127 127),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u100 Z1848 100),Z6350,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z2945 57),(R Z7401 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4200⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4920 u84 84) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R Z5778 u127 127),Z1082,Z1082⟩,⟨Z2212,Z6596,Z2212,Z2212⟩,⟨Z3324,Z7753,Z3324,Z3324⟩⟩,⟨⟨Z440,(R Z5096 u84 84),Z440,Z440⟩,⟨Z1372,Z5996,Z1372,Z1372⟩,⟨(R (R Z2449 u103 103) u112 112),Z6881,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,Z3575⟩,⟨⟨Z629,(R Z5294 u112 112),Z629,Z629⟩,⟨(R u96 Z1643 96),Z6206,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2692 u36 36) u56 56),Z7085,(R (R Z2692 u36 36) u56 56),(R (R Z2692 u36 36) u56 56)⟩,Z3830⟩,⟨⟨Z879,(R Z5487 u127 127),Z879,Z879⟩,⟨Z1873,Z6390,Z1873,Z1873⟩,⟨(R u121 Z2961 121),(R Z7501 u85 85),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4344 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4962,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5806 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2245,Z6658,Z2245,Z2245⟩,⟨Z3386,Z7829,Z3386,Z3386⟩⟩,⟨⟨Z484,(R Z5155 u84 84),Z484,Z484⟩,⟨Z1394,Z6040,Z1394,Z1394⟩,⟨(R u121 Z2547 121),Z6899,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3641⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5326 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z6256,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2757,(R Z7234 u85 85),Z2757,Z2757⟩,Z3881⟩,⟨⟨Z919,Z5547,Z919,Z919⟩,⟨Z1931,Z6428,Z1931,Z1931⟩,⟨(R u57 Z3033 57),Z7566,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4556⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4582,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z941,Z5562,Z941,Z941⟩,⟨(R u7 Z1990 7),Z6442,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3058 121),Z7585,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5005 u102 102) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R Z5821 u112 112),Z1182,Z1182⟩,⟨(R u100 Z2270 100),Z6692,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3415,Z7842,Z3415,Z3415⟩⟩,⟨⟨Z509,(R (R Z5165 u84 84) u112 112),Z509,Z509⟩,⟨(R u96 Z1421 96),Z6060,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2560,Z6918,Z2560,Z2560⟩,Z3649⟩,⟨⟨(R Z699 u80 80),(R Z5368 u102 102),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1729,Z6272,Z1729,Z1729⟩,⟨(R Z2771 u85 85),Z7255,(R Z2771 u85 85),(R Z2771 u85 85)⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4667 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z978,(R (R Z5716 u102 102) u127 127),Z978,Z978⟩,⟨(R u121 Z2121 121),Z6508,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7621,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),Z5045,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1276 121),(R (R Z5852 u112 112) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2323,Z6769,Z2323,Z2323⟩,Z3471⟩,⟨⟨(R u76 Z574 76),Z5206,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1498 u85 85),Z6126,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2616,Z6961,Z2616,Z2616⟩,Z3725⟩,⟨⟨(R u7 Z725 7),Z5406,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1789 u36 36),(R Z6318 u80 80),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u120 Z2905 120),Z7330,(R u120 Z2905 120),(R u120 Z2905 120)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4732 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1028,Z5755,Z1028,Z1028⟩,⟨Z2180,Z6562,Z2180,Z2180⟩,⟨(R Z3237 u61 61),Z7695,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5072 u84 84) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1340,Z5968,Z1340,Z1340⟩,⟨Z2402,Z6829,Z2402,Z2402⟩,Z3534⟩,⟨⟨Z599,(R (R Z5267 u102 102) u127 127),Z599,Z599⟩,⟨(R Z1574 u32 32),(R Z6176 u80 80),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2661,(R Z7053 u80 80),Z2661,Z2661⟩,Z3786⟩,⟨⟨(R u1 Z827 1),Z5469,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1854 100),Z6360,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u121 Z2950 121),(R (R Z7430 u80 80) u85 85),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4931,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1123 u85 85),(R Z5788 u127 127),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z2226,Z6620,Z2226,Z2226⟩,⟨Z3352,Z7764,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z470 76),(R Z5111 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1378,Z6008,Z1378,Z1378⟩,⟨(R u64 Z2464 64),Z6887,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3595⟩,⟨⟨Z644,Z5305,Z644,Z644⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z6222,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u100 Z2700 100),(R Z7114 u85 85),(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3841⟩,⟨⟨Z907,Z5497,Z907,Z907⟩,⟨Z1885,Z6400,Z1885,Z1885⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7520,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4596 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5570 u112 112),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u7 Z1996 7),(R Z6456 u85 85),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z7590,Z3071,Z3071⟩⟩,⟨⟨Z265,(R Z5014 u112 112),Z265,Z265⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5831 u127 127),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6702,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3427⟩,⟨⟨Z519,(R (R Z5173 u84 84) u112 112),Z519,Z519⟩,⟨(R u96 (R u76 Z1432 76) 96),Z6080,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6923,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3671⟩,⟨⟨Z703,(R Z5375 u112 112),Z703,Z703⟩,⟨(R Z1736 u36 36),Z6284,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7277,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4672 u112 112) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z982,(R (R Z5732 u102 102) u112 112),Z982,Z982⟩,⟨(R u121 Z2128 121),Z6520,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3199 126),Z7630,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5053 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1288,Z5858,Z1288,Z1288⟩,⟨Z2336,Z6793,Z2336,Z2336⟩,Z3503⟩,⟨⟨(R u76 Z581 76),Z5214,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u126 Z1535 126),Z6142,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2632,(R Z6978 u85 85),Z2632,Z2632⟩,Z3738⟩,⟨⟨(R u71 Z748 71),(R Z5414 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1794 100),(R Z6328 u80 80),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7358,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4911 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,(R Z5768 u112 112),Z1044,Z1044⟩,⟨Z2187,Z6574,Z2187,Z2187⟩,⟨Z3317,Z7719,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z421 65),(R Z5082 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1349,Z5978,Z1349,Z1349⟩,⟨Z2412,Z6837,Z2412,Z2412⟩,Z3563⟩,⟨⟨Z615,Z5277,Z615,Z615⟩,⟨(R u96 Z1580 96),(R Z6186 u85 85),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2665,Z7058,Z2665,Z2665⟩,Z3801⟩,⟨⟨(R u65 Z851 65),(R Z5474 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1859 100),Z6368,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2954 121),(R Z7485 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4288 u112 112)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4937,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1127 u85 85),Z5794,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z2237,Z6638,Z2237,Z2237⟩,⟨Z3359,Z7778,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5146 u84 84) u102 102),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1387,Z6020,Z1387,Z1387⟩,⟨(R u57 Z2512 57),Z6891,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3610⟩,⟨⟨Z650,(R Z5312 u127 127),Z650,Z650⟩,⟨(R u1 Z1672 1),Z6232,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 (R u100 Z2709 100) 120),Z7185,(R u120 (R u100 Z2709 100) 120),(R u120 (R u100 Z2709 100) 120)⟩,Z3861⟩,⟨⟨(R Z911 u84 84),Z5504,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1897,Z6410,Z1897,Z1897⟩,⟨(R u57 Z3019 57),Z7530,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4632,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z969 u87 87),Z5579,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u57 Z2089 57),(R Z6480 u85 85),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3091,Z7595,Z3091,Z3091⟩⟩,⟨⟨Z270,Z5027,Z270,Z270⟩,⟨(R u57 Z1242 57),(R Z5838 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2284 76),Z6713,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3443⟩,⟨⟨(R u76 Z525 76),(R Z5181 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1461,Z6104,Z1461,Z1461⟩,⟨Z2602,(R Z6937 u80 80),Z2602,Z2602⟩,Z3679⟩,⟨⟨(R u7 Z710 7),Z5386,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1752 100),(R Z6296 u80 80),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2836,(R Z7294 u80 80),Z2836,Z2836⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4708 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,(R (R (R Z5737 u102 102) u112 112) u127 127),Z986,Z986⟩,⟨Z2140,Z6528,Z2140,Z2140⟩,⟨(R u126 Z3207 126),(R Z7646 u85 85),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5059 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1312 u58 58),(R Z5865 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2345,Z6805,Z2345,Z2345⟩,Z3517⟩,⟨⟨(R u76 Z588 76),Z5218,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z6158,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2646,Z6994,Z2646,Z2646⟩,Z3763⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5426,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6342 u80 80),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R u120 Z2926 120) u128 128),Z7384,(R (R u120 Z2926 120) u128 128),(R (R u120 Z2926 120) u128 128)⟩,(R (R Z4188 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4916 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,Z5774,Z1076,Z1076⟩,⟨Z2198,Z6590,Z2198,Z2198⟩,⟨Z3321,Z7738,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z430 65),(R Z5092 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1365,Z5988,Z1365,Z1365⟩,⟨Z2426,Z6852,Z2426,Z2426⟩,Z3569⟩,⟨⟨Z623,Z5290,Z623,Z623⟩,⟨(R u96 Z1633 96),Z6196,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2675,(R Z7069 u80 80),Z2675,Z2675⟩,Z3809⟩,⟨⟨Z866,Z5482,Z866,Z866⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6378,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u121 Z2958 121),Z7497,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4328 u102 102)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4950,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u7 Z1137 7),(R Z5800 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2241,Z6648,Z2241,Z2241⟩,⟨Z3382,Z7821,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z481 76),(R Z5151 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1391,Z6030,Z1391,Z1391⟩,⟨(R u121 Z2541 121),Z6895,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3632⟩,⟨⟨Z654,Z5321,Z654,Z654⟩,⟨(R u65 Z1695 65),(R Z6248 u85 85),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7217,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3866⟩,⟨⟨Z915,(R Z5537 u102 102),Z915,Z915⟩,⟨(R (R Z1921 u102 102) u103 103),Z6418,(R (R Z1921 u102 102) u103 103),(R (R Z1921 u102 102) u103 103)⟩,⟨(R u57 Z3029 57),Z7555,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4420 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4648 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z974,(R Z5586 u127 127),Z974,Z974⟩,⟨(R u121 Z2112 121),Z6498,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3120 u128 128),Z7612,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z5036 u112 112),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u121 Z1268 121),(R Z5845 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6732,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3456⟩,⟨⟨Z532,(R (R Z5192 u84 84) u127 127),Z532,Z532⟩,⟨Z1485,Z6114,Z1485,Z1485⟩,⟨Z2610,Z6955,Z2610,Z2610⟩,Z3712⟩,⟨⟨(R u7 Z719 7),(R Z5397 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1763 u102 102),(R Z6308 u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2842,(R Z7303 u80 80),Z2842,Z2842⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4719 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z990,(R Z5748 u102 102),Z990,Z990⟩,⟨(R (R Z2161 u46 46) u58 58),Z6544,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 Z3219 64),(R Z7669 u85 85),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5066 u84 84) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1336,Z5958,Z1336,Z1336⟩,⟨(R u126 Z2384 126),Z6815,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3524⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5233,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1553,Z6168,Z1553,Z1553⟩,⟨Z2657,Z7013,Z2657,Z2657⟩,Z3780⟩,⟨⟨Z811,(R (R Z5457 u102 102) u112 112),Z811,Z811⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6352,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u57 Z2946 57),(R Z7408 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4216⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4921,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,Z5781,Z1088,Z1088⟩,⟨Z2217,Z6600,Z2217,Z2217⟩,⟨Z3325,Z7755,Z3325,Z3325⟩⟩,⟨⟨Z459,(R Z5100 u84 84),Z459,Z459⟩,⟨Z1373,Z5998,Z1373,Z1373⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z6883,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,Z3579⟩,⟨⟨Z632,(R Z5296 u112 112),Z632,Z632⟩,⟨(R (R u96 Z1654 96) u128 128),Z6208,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u120 Z2693 120),Z7096,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3833⟩,⟨⟨Z882,(R Z5488 u112 112),Z882,Z882⟩,⟨Z1874,Z6392,Z1874,Z1874⟩,⟨(R u121 Z2962 121),(R Z7503 u85 85),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4354⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4964,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),Z5812,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2248,Z6664,Z2248,Z2248⟩,⟨Z3388,Z7837,Z3388,Z3388⟩⟩,⟨⟨Z485,(R (R Z5156 u84 84) u127 127),Z485,Z485⟩,⟨Z1396,(R Z6044 u80 80),Z1396,Z1396⟩,⟨(R u121 Z2548 121),Z6900,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3642⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5336,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z6260,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2766,(R Z7235 u85 85),Z2766,Z2766⟩,Z3886⟩,⟨⟨Z922,Z5549,Z922,Z922⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6434,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3034 57),(R Z7568 u85 85),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4584,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z942,Z5564,Z942,Z942⟩,⟨(R u7 Z1992 7),Z6444,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),Z7586,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z247,(R Z5010 u102 102),Z247,Z247⟩,⟨(R Z1203 u32 32),(R (R Z5822 u112 112) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2271,Z6694,Z2271,Z2271⟩,⟨Z3422,Z7851,Z3422,Z3422⟩⟩,⟨⟨(R Z514 u12 12),(R Z5168 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u76 Z1423 76),Z6064,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2563,Z6919,Z2563,Z2563⟩,Z3651⟩,⟨⟨(R Z700 u80 80),(R Z5371 u102 102),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1730,Z6278,Z1730,Z1730⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7256,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4668 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z979,(R (R Z5718 u102 102) u112 112),Z979,Z979⟩,⟨(R u121 Z2123 121),Z6510,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7622,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z5046 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1277 121),Z5853,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2326,(R Z6780 u80 80),Z2326,Z2326⟩,Z3472⟩,⟨⟨(R u76 Z575 76),(R Z5207 u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1499 u85 85),Z6128,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2619,Z6968,Z2619,Z2619⟩,Z3729⟩,⟨⟨(R u71 Z742 71),(R Z5407 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1790 u36 36),(R Z6322 u80 80),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u120 Z2908 120),(R Z7333 u85 85),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4904 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,Z5759,Z1032,Z1032⟩,⟨Z2183,Z6564,Z2183,Z2183⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7701,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5073 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R Z5970 u80 80),Z1341,Z1341⟩,⟨Z2404,Z6832,Z2404,Z2404⟩,Z3545⟩,⟨⟨Z605,(R Z5270 u112 112),Z605,Z605⟩,⟨(R Z1577 u32 32),Z6178,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2662,Z7054,Z2662,Z2662⟩,Z3787⟩,⟨⟨(R u65 Z840 65),Z5471,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6362,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u121 Z2951 121),(R Z7440 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4256⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4932,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1124 u85 85),(R Z5789 u112 112),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z2232,Z6622,Z2232,Z2232⟩,⟨Z3353,Z7765,Z3353,Z3353⟩⟩,⟨⟨Z472,(R Z5113 u84 84),Z472,Z472⟩,⟨Z1381,Z6014,Z1381,Z1381⟩,⟨(R u64 Z2473 64),Z6888,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3596⟩,⟨⟨Z646,(R Z5306 u127 127),Z646,Z646⟩,⟨Z1659,Z6224,Z1659,Z1659⟩,⟨(R u120 Z2703 120),Z7126,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3854⟩,⟨⟨Z908,(R Z5498 u127 127),Z908,Z908⟩,⟨Z1888,(R Z6404 u85 85),Z1888,Z1888⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7523,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4620 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5571 u112 112) u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1997 7),(R Z6460 u85 85),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u64 Z3077 64),Z7591,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨Z267,Z5019,Z267,Z267⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5833,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u76 Z2278 76),Z6704,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3428⟩,⟨⟨(R u76 Z520 76),(R (R Z5174 u84 84) u112 112),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u96 Z1433 96),Z6092,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6928,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3674⟩,⟨⟨(R Z704 u80 80),Z5380,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u100 Z1740 100),Z6288,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7280,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4676,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,(R (R Z5733 u102 102) u112 112),Z983,Z983⟩,⟨Z2131,Z6522,Z2131,Z2131⟩,⟨(R u126 Z3204 126),Z7632,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z5056 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1302,(R Z5859 u127 127),Z1302,Z1302⟩,⟨Z2339,Z6795,Z2339,Z2339⟩,Z3505⟩,⟨⟨(R u76 Z582 76),(R Z5215 u112 112),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u126 Z1536 126),Z6144,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2635,(R Z6980 u85 85),Z2635,Z2635⟩,Z3739⟩,⟨⟨(R u71 Z749 71),(R Z5417 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1799 100),(R Z6334 u80 80),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u120 Z2917 120),Z7359,(R u120 Z2917 120),(R u120 Z2917 120)⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4913 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1046,(R Z5770 u112 112),Z1046,Z1046⟩,⟨Z2189,Z6576,Z2189,Z2189⟩,⟨Z3318,Z7729,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z422 65),(R Z5083 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z5980,Z1358,Z1358⟩,⟨Z2413,Z6841,Z2413,Z2413⟩,Z3564⟩,⟨⟨Z618,Z5280,Z618,Z618⟩,⟨(R u96 Z1582 96),(R Z6188 u85 85),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2666,Z7059,Z2666,Z2666⟩,Z3805⟩,⟨⟨(R u65 Z853 65),Z5477,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1860 100),Z6370,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u121 Z2955 121),Z7490,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4308⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4945 u112 112),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1128,(R Z5795 u127 127),Z1128,Z1128⟩,⟨Z2238,Z6642,Z2238,Z2238⟩,⟨Z3372,Z7783,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z478 76),(R (R (R Z5147 u84 84) u102 102) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1388,Z6022,Z1388,Z1388⟩,⟨(R u57 Z2518 57),Z6892,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3611⟩,⟨⟨Z651,(R Z5316 u102 102),Z651,Z651⟩,⟨(R u65 Z1689 65),(R Z6236 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2719,(R Z7200 u80 80),Z2719,Z2719⟩,Z3862⟩,⟨⟨(R Z912 u84 84),(R Z5505 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1914,Z6412,Z1914,Z1914⟩,⟨(R u57 Z3020 57),Z7543,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4406⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4636,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,(R Z5580 u127 127),Z971,Z971⟩,⟨(R u57 Z2095 57),(R Z6484 u85 85),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3095 u58 58),Z7596,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z290,(R Z5028 u127 127),Z290,Z290⟩,⟨(R u57 Z1248 57),(R Z5839 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6718,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3445⟩,⟨⟨(R u76 Z526 76),(R (R Z5182 u84 84) u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6108,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2605,(R Z6942 u80 80),Z2605,Z2605⟩,Z3707⟩,⟨⟨(R u7 Z713 7),Z5388,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1753 100),(R Z6300 u80 80),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2837,(R (R Z7295 u80 80) u85 85),Z2837,Z2837⟩,(R Z4121 u84 84)⟩⟩,⟨⟨⟨Z35,Z4716,Z35,Z35⟩,⟨Z987,(R Z5741 u102 102),Z987,Z987⟩,⟨Z2151,Z6530,Z2151,Z2151⟩,⟨(R u126 Z3208 126),(R Z7648 u85 85),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z5063 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5868 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2346,Z6807,Z2346,Z2346⟩,Z3519⟩,⟨⟨(R u76 Z592 76),Z5220,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 Z1544 126),Z6160,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2649,Z6995,Z2649,Z2649⟩,Z3775⟩,⟨⟨(R Z780 u12 12),Z5427,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1846 100),(R Z6344 u80 80),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u57 Z2940 57),Z7394,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4195⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4917 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,Z5775,Z1077,Z1077⟩,⟨Z2204,Z6592,Z2204,Z2204⟩,⟨Z3322,Z7739,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z431 65),(R Z5094 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1369,Z5992,Z1369,Z1369⟩,⟨Z2440,Z6867,Z2440,Z2440⟩,Z3570⟩,⟨⟨Z625,(R Z5291 u127 127),Z625,Z625⟩,⟨(R u96 Z1634 96),Z6200,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2681,(R Z7073 u80 80),Z2681,Z2681⟩,Z3823⟩,⟨⟨Z875,Z5484,Z875,Z875⟩,⟨(R u100 Z1868 100),Z6380,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u121 Z2959 121),Z7499,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4332⟩⟩,⟨⟨⟨Z194,(R Z4951 u127 127),Z194,Z194⟩,⟨(R u7 Z1139 7),(R (R Z5801 u112 112) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2242,Z6650,Z2242,Z2242⟩,⟨Z3384,Z7822,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z482 76),(R Z5152 u84 84),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1392,Z6032,Z1392,Z1392⟩,⟨(R u121 Z2542 121),Z6897,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3633⟩,⟨⟨Z657,Z5323,Z657,Z657⟩,⟨(R u65 Z1698 65),Z6250,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7226,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3868⟩,⟨⟨(R Z916 u84 84),(R Z5538 u102 102),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z1922 u102 102),Z6422,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z3030 57),Z7561,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4528 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4649 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z975,(R Z5708 u102 102),Z975,Z975⟩,⟨(R u121 Z2115 121),Z6500,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3121,Z7616,Z3121,Z3121⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z5038 u112 112),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u121 Z1270 121),(R (R Z5846 u112 112) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6735,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3458⟩,⟨⟨Z535,Z5193,Z535,Z535⟩,⟨(R Z1495 u85 85),Z6116,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2611,Z6956,Z2611,Z2611⟩,Z3713⟩,⟨⟨(R u7 Z720 7),(R Z5399 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,(R Z6312 u80 80),Z1765,Z1765⟩,⟨(R Z2850 u56 56),Z7310,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4128 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4720 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z992,(R (R Z5749 u102 102) u127 127),Z992,Z992⟩,⟨(R (R Z2162 u46 46) u58 58),Z6548,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 Z3220 64),(R Z7674 u85 85),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5068 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1337,Z5960,Z1337,Z1337⟩,⟨(R u126 Z2393 126),Z6816,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3527⟩,⟨⟨(R u76 Z596 76),(R Z5234 u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1564,Z6170,Z1564,Z1564⟩,⟨Z2658,Z7018,Z2658,Z2658⟩,Z3782⟩,⟨⟨(R u1 Z814 1),(R Z5462 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z6354 u85 85),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u57 Z2947 57),(R Z7412 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4224⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4922,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5782 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2220,Z6602,Z2220,Z2220⟩,⟨Z3326,Z7756,Z3326,Z3326⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5101 u84 84) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1375,Z6000,Z1375,Z1375⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),Z6884,(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,Z3589⟩,⟨⟨Z635,(R (R Z5297 u112 112) u127 127),Z635,Z635⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z6210,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R u100 Z2695 100),Z7097,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3835⟩,⟨⟨Z895,(R Z5490 u112 112),Z895,Z895⟩,⟨Z1876,Z6394,Z1876,Z1876⟩,⟨(R u121 Z2963 121),(R Z7506 u85 85),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4356⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4965 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5813 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2254,Z6668,Z2254,Z2254⟩,⟨Z3390,Z7838,Z3390,Z3390⟩⟩,⟨⟨Z486,(R (R Z5158 u84 84) u112 112),Z486,Z486⟩,⟨Z1398,Z6048,Z1398,Z1398⟩,⟨(R u121 Z2550 121),Z6910,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3644⟩,⟨⟨Z683,Z5338,Z683,Z683⟩,⟨(R u65 Z1704 65),Z6262,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2767 u85 85),Z7241,(R Z2767 u85 85),(R Z2767 u85 85)⟩,(R Z4052 u84 84)⟩,⟨⟨Z926,(R Z5550 u127 127),Z926,Z926⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6436,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z3046 121),(R Z7576 u85 85),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4564 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29694 ok29694)
