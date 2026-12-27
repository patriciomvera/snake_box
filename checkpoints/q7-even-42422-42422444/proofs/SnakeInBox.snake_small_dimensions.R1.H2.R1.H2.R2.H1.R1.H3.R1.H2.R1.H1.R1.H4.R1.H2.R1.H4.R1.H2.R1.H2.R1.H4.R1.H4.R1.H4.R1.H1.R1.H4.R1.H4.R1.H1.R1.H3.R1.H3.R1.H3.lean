import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s37564 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 11879637129) (lf 109963645616186) (lf 11879637129) (lf 11879637129)) (node (lf 13490495625) (lf 1103483074916057126) (lf 13490495625) (lf 13490495625)) (node (lf 16040943847) (lf 7010555462912068419604) (lf 16040943847) (lf 16040943847))) (node (node (lf 112161729912964) (lf 6863008534118911098904) (lf 112161729912964) (lf 112161729912964)) (node (lf 12550840499) (lf 15435874400) (lf 12550840499) (lf 12550840499)) (node (lf 14027432137) (lf 1130514570298343492) (lf 14027432137) (lf 14027432137)) (node (lf 1693419988264484920) (lf 7305793441184017317910) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1237015) (lf 102265050841116) (lf 1237015) (lf 1237015)) (node (lf 136901614297241) (lf 9150621006130030886998) (lf 136901614297241) (lf 136901614297241)) (node (lf 136353670561944) (lf 7010510420318724866056) (lf 136353670561944) (lf 136353670561944)) (node (lf 3162391) (lf 8781478932684030279718) (lf 3162391) (lf 3162391))) (node (node (lf 103914386186381) (lf 116560312827956) (lf 103914386186381) (lf 103914386186381)) (node (lf 97926090784102505085681668) (lf 1130500272888872972) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 195720049893474) (lf 7453160222693544607756) (lf 195720049893474) (lf 195720049893474)) (node (lf 3195205) (lf 8191291218610912624696) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 9150548933142830039098) (lf 102815948431523) (lf 102815948431523)) (node (lf 1053962173263995074) (lf 1130507971483648042) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 974899) (lf 7453376399873705295892) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 128653061865496) (lf 5435957257) (lf 5435957257)) (node (lf 12416622771) (lf 9150539933640156676168) (lf 12416622771) (lf 12416622771)) (node (lf 1744981) (lf 1103496271471706186) (lf 1744981) (lf 1744981)) (node (lf 1126034063100707004) (lf 6494001596149522546714) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 963870386017198226) (lf 8043681221830785957916) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 105015911276699) (lf 1144039658134208608) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224362949183415074970) (lf 7231952413996934955016) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178785) (lf 7010555475006696325162) (lf 3178785) (lf 3178785))) (node (node (lf 122058542629014) (lf 9371909858729212428340) (lf 122058542629014) (lf 122058542629014)) (node (lf 117111747289221) (lf 1130507970007253012) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526599) (lf 7453250294686092181516) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440973) (lf 936853183077679166) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221601413) (lf 786439) (lf 13221601413) (lf 13221601413)) (node (lf 12684992683) (lf 136352864600136) (lf 12684992683) (lf 12684992683)) (node (lf 130305886871693) (lf 1130525564072607792) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056371) (lf 6494001593950499291158) (lf 2056371) (lf 2056371))) (node (node (lf 14161207443) (lf 8412679151501408124952) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 8043744298613848326220) (lf 34638307581975) (lf 34638307581975)) (node (lf 47834326425623) (lf 5460866824533992112136) (lf 47834326425623) (lf 47834326425623)) (node (lf 991329) (lf 8191183115727181119514) (lf 991329) (lf 991329))) (node (node (lf 10268893321) (lf 9371927859933582409756) (lf 10268893321) (lf 10268893321)) (node (lf 69823216705591) (lf 1130485978969063432) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451407) (lf 882780300735184904) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440941) (lf 7305739412282139934768) (lf 3440941) (lf 3440941))) (node (node (lf 12013887651) (lf 116560447045686) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 1103486372377247766) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 7453367388276404027404) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408215) (lf 8781560015069509140550) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13490004101) (lf 8412417942723020161048) (lf 13490004101) (lf 13490004101)) (node (lf 7449468967) (lf 136353669906516) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 138001058168888) (lf 6376005711) (lf 6376005711)) (node (lf 7986798679) (lf 7453277321781414592534) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283283) (lf 6641602571436743295004) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 981901273442500692) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 6493929528659879837704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293449) (lf 6789167522324991524902) (lf 3293449) (lf 3293449))) (node (node (lf 120407060603027) (lf 11543511084) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033746499) (lf 1103492968507588616) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 6493920523659648335884) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 7674701319752812838968) (lf 3408183) (lf 3408183))) (node (node (lf 1368103) (lf 963870382258569270) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 1130496975293464602) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224435015574619766954) (lf 7010438369321756573716) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3457381)))) (node (node (node (node (lf 548869) (lf 3424627) (lf 548869) (lf 548869)) (node (lf 1515657) (lf 119859250413626) (lf 1515657) (lf 1515657)) (node (lf 58829979623499) (lf 1103489671985922086) (lf 58829979623499) (lf 58829979623499)) (node (lf 139654017663206) (lf 7453313349478921994260) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 385041) (lf 8043600154838469885976) (lf 385041) (lf 385041)) (node (lf 12282388643) (lf 126459138850916) (lf 12282388643) (lf 12282388643)) (node (lf 6107603027) (lf 134703328591940) (lf 6107603027) (lf 6107603027)) (node (lf 2056427) (lf 7453376400973216923670) (lf 2056427) (lf 2056427))) (node (node (lf 10256777044238889312274) (lf 8633913981795782049820) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 16711622809) (lf 1026940568519573594) (lf 16711622809) (lf 16711622809)) (node (lf 1558297154224275530) (lf 8191102041038283653128) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293463) (lf 855775195645329446) (lf 3293463) (lf 3293463))) (node (node (lf 846763051944411276) (lf 125356405981236) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 117111478853827) (lf 1130512367516958732) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789637) (lf 6272586616372495335436) (lf 15369789637) (lf 15369789637)) (node (lf 3211591) (lf 1071957873766760504) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 10200743947) (lf 872488965) (lf 872488965)) (node (lf 128654404575394) (lf 1116994970223116346) (lf 128654404575394) (lf 128654404575394)) (node (lf 44535388921869) (lf 1130514568553513002) (lf 44535388921869) (lf 44535388921869)) (node (lf 1666396739890462770) (lf 7674755343157132083220) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1204243) (lf 900803494800850968) (lf 1204243) (lf 1204243)) (node (lf 12148170901) (lf 981894676372734024) (lf 12148170901) (lf 12148170901)) (node (lf 1531270608053633044) (lf 138002266128458) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523604031) (lf 6789167515727921758234) (lf 8523604031) (lf 8523604031))) (node (node (lf 31337759301653) (lf 9150503880653881835548) (lf 31337759301653) (lf 31337759301653)) (node (lf 9224227824150619963546) (lf 1144050653250650208) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853149) (lf 828737105206640648) (lf 14832853149) (lf 14832853149)) (node (lf 3326241) (lf 7305739408983605051434) (lf 3326241) (lf 3326241))) (node (node (lf 158336117080080) (lf 1144013269855109172) (lf 158336117080080) (lf 158336117080080)) (node (lf 7822338331541218279556) (lf 134700107366420) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726941351) (lf 7231952416195958210572) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178833) (lf 7453376426261984362564) (lf 3178833) (lf 3178833)))) (node (node (node (lf 73735) (lf 16643981323) (lf 73735) (lf 73735)) (node (lf 11879686285) (lf 119860458373196) (lf 11879686285) (lf 11879686285)) (node (lf 121510062301325) (lf 1103486374658949176) (lf 121510062301325) (lf 121510062301325)) (node (lf 9224480056518695862450) (lf 7674593214670058078230) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1220629) (lf 981868288093667352) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 9150566957436944203852) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856248672278) (lf 7453115184498247565320) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3219847) (lf 7305793443383040573466) (lf 3219847) (lf 3219847))) (node (node (lf 12416393353) (lf 9371972895929856196636) (lf 12416393353) (lf 12416393353)) (node (lf 1432213954964668462) (lf 1103475376321282056) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 12913288357382577635406) (lf 891787499989942280) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3178801) (lf 8191210149419573297200) (lf 3178801) (lf 3178801))) (node (node (lf 1876131) (lf 125356540198966) (lf 1876131) (lf 1876131)) (node (lf 127007083520195) (lf 1103490770423824406) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076604459) (lf 7674737324360576057356) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391835) (lf 999907975907491910) (lf 3391835) (lf 3391835)))) (node (node (node (lf 221195) (lf 6715389545532692463640) (lf 221195) (lf 221195)) (node (lf 1369121227842879504) (lf 125358687682646) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 7449731147) (lf 1103490773108179006) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 7010591492808599076886) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108257235077) (lf 6715425576528734748700) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515577) (lf 9150611997831264501844) (lf 1515577) (lf 1515577)) (node (lf 16711868617) (lf 7305586267904576503816) (lf 16711868617) (lf 16711868617)) (node (lf 3244301) (lf 6789194543922755797030) (lf 3244301) (lf 3244301))) (node (node (lf 14698373275) (lf 139649520484396) (lf 14698373275) (lf 14698373275)) (node (lf 15235326147) (lf 1130525561388253192) (lf 15235326147) (lf 15235326147)) (node (lf 15772459235) (lf 7305577262904345001996) (lf 15772459235) (lf 15772459235)) (node (lf 3359035) (lf 7305793459875714990136) (lf 3359035) (lf 3359035))) (node (node (lf 10847144907794593103878) (lf 8486484158687564480566) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 1130507970409906202) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726061) (lf 6125012668180596998164) (lf 15906726061) (lf 15906726061)) (lf 3408231)))) (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (node (lf 32438747504683) (lf 128655343566906) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233317385788735498) (lf 1130517866820010022) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906513073) (lf 7305766418486741418004) (lf 15906513073) (lf 15906513073))) (node (node (lf 647215) (lf 109961363914776) (lf 647215) (lf 647215)) (node (lf 6863008549520194945170) (lf 128658296356966) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916739) (lf 1130514570432561222) (lf 14295916739) (lf 14295916739)) (node (lf 2056413) (lf 8781541974282720559126) (lf 2056413) (lf 2056413))) (node (node (lf 100615582834835) (lf 117658213859356) (lf 100615582834835) (lf 100615582834835)) (node (lf 1414164371814629418) (lf 9150612001129799385178) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610379350219) (lf 7305676339897124077576) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195163) (lf 7674737338654227218470) (lf 3195163) (lf 3195163))) (node (node (lf 8117414155484147122316) (lf 139650057355316) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377182403) (lf 137998105378828) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616135) (lf 7305604284502109274124) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 882809987549134910) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630618117) (lf 12080021515) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 112163608428616) (lf 1417261) (lf 1417261)) (node (lf 1495237412451287052) (lf 1130534359763107882) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007251) (lf 999880488116797460) (lf 2007251) (lf 2007251))) (node (node (lf 3422740499) (lf 9150503878454858579992) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424759956) (lf 1144024264971386952) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916741) (lf 1130525566220091472) (lf 14295916741) (lf 14295916741)) (node (lf 140204310257855) (lf 765696606027989018) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1677893641) (lf 8486457122796149047324) (lf 1677893641) (lf 1677893641)) (node (lf 12685107373) (lf 9371999957110039068772) (lf 12685107373) (lf 12685107373)) (node (lf 995415378645057692) (lf 7674701293364533772296) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3260711) (lf 8781505956480817807402) (lf 3260711) (lf 3260711))) (node (node (lf 6644097059) (lf 8043618185729653817398) (lf 6644097059) (lf 6644097059)) (node (lf 8412670172896167501956) (lf 1103473178237517846) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108016365720846502) (lf 8191183108030599725068) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342673) (lf 7674755369545411149892) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122313) (lf 117654187327499) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 136353133035596) (lf 3288719403) (lf 3288719403)) (node (lf 8707854109071898132676) (lf 1130512370469748792) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007221) (lf 7231889371298733047830) (lf 2007221) (lf 2007221))) (node (node (lf 46732801187861) (lf 1035911484024815640) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 1117004865827766348) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134471) (lf 5682263782215928414216) (lf 14430134471) (lf 14430134471)) (node (lf 3350935) (lf 7674737332057157451802) (lf 3350935) (lf 3350935))) (node (node (lf 10404224881745549475850) (lf 7822230229749414133804) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 17114325179) (lf 1103483072902791176) (lf 17114325179) (lf 17114325179)) (node (lf 17114587351) (lf 909801898499457032) (lf 17114587351) (lf 17114587351)) (node (lf 3309873) (lf 7453376415266868084784) (lf 3309873) (lf 3309873))) (node (node (lf 1417349) (lf 139650191573046) (lf 1417349) (lf 1417349)) (node (lf 126457260597442) (lf 1103496267982045206) (lf 126457260597442) (lf 126457260597442)) (node (lf 1630361895557480490) (lf 8191264172823892541452) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539291) (lf 1071967769371410506) (lf 3539291) (lf 3539291)))) (node (node (node (lf 42334217805837) (lf 8486276976612030644248) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450157) (lf 139652339056726) (lf 1450157) (lf 1450157)) (node (lf 1712209) (lf 1130517868430622782) (lf 1712209) (lf 1712209)) (node (lf 17114783959) (lf 8191183113528157863958) (lf 17114783959) (lf 17114783959))) (node (node (lf 117110136348821) (lf 6863008536317934354460) (lf 117110136348821) (lf 117110136348821)) (node (lf 66524279119897) (lf 8486484176279750525014) (lf 66524279119897) (lf 66524279119897)) (node (lf 14295834777) (lf 6493947543058389352456) (lf 14295834777) (lf 14295834777)) (node (lf 3162383) (lf 8191147093527231856678) (lf 3162383) (lf 3162383))) (node (node (lf 1946378261) (lf 1116987273641721900) (lf 1946378261) (lf 1946378261)) (node (lf 14161633475) (lf 1103463281961631756) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 666609717644263436) (lf 15504007363) (lf 15504007363)) (node (lf 3506491) (lf 7453376419664914595896) (lf 3506491) (lf 3506491))) (node (node (lf 12282290339) (lf 1116992771199860790) (lf 12282290339) (lf 12282290339)) (node (lf 12101424440460528091144) (lf 1130514567479771162) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906676941) (lf 7231817312605183361044) (lf 15906676941) (lf 15906676941)) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 1204357) (lf 1204357)) (node (lf 58827831894059) (lf 8633977048683239768122) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314768067) (lf 1130534359494672422) (lf 129207314768067) (lf 129207314768067)) (node (lf 15973613744) (lf 7305793440084505690132) (lf 15973613744) (lf 15973613744))) (node (node (lf 3288473613) (lf 119856968712216) (lf 3288473613) (lf 3288473613)) (node (lf 1387139475112869908) (lf 139653681234026) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14430134419) (lf 1130525565549002822) (lf 14430134419) (lf 14430134419)) (node (lf 2007229) (lf 8781559988681230073878) (lf 2007229) (lf 2007229))) (node (node (lf 118209782161559) (lf 126454307012636) (lf 118209782161559) (lf 118209782161559)) (node (lf 105016045559963) (lf 9371999951612480929882) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245001371) (lf 7305703361494888349704) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326235) (lf 909818391173873702) (lf 3326235) (lf 3326235))) (node (node (lf 1826971) (lf 8412670159695316156468) (lf 1826971) (lf 1826971)) (node (lf 125908377215173) (lf 1130496974890811412) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029808136231) (lf 6789149493632830849036) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 8191246185913173721150) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122437) (lf 12482723851) (lf 1122437) (lf 1122437)) (node (lf 164929965760524) (lf 13422559304) (lf 164929965760524) (lf 164929965760524)) (node (lf 114912724082829) (lf 1103490772168654896) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 7305604289999667413014) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 8486457120597125791768) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930775) (lf 9371981927318366765128) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832803989) (lf 134705073422430) (lf 14832803989) (lf 14832803989)) (node (lf 1148555359906676926) (lf 8191147086930162090010) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 84122774184073) (lf 9371909845535072895004) (lf 84122774184073) (lf 84122774184073)) (node (lf 12684992669) (lf 1130480481410842632) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701911) (lf 7305793433487435923464) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244331) (lf 7674737340853250474026) (lf 3244331) (lf 3244331))) (node (node (lf 1859747) (lf 9150422830154240180278) (lf 1859747) (lf 1859747)) (node (lf 56630151028807) (lf 1103478675795738646) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870067985174806694) (lf 7453340366678639755276) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473749) (lf 999906876395864132) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9740205143286557491204) (lf 85772107743256) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3154468903) (lf 14227865684) (lf 3154468903) (lf 3154468903)) (node (lf 8707854107422429315212) (lf 1130517868027969592) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147447) (lf 8781415873493153955862) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516071190675) (lf 9371972893730832941080) (lf 99516071190675) (lf 99516071190675)) (node (lf 100617327796375) (lf 9371999943915899535436) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967038103) (lf 7305577260705321746440) (lf 14967038103) (lf 14967038103)) (node (lf 3178761) (lf 909811794104107034) (lf 3178761) (lf 3178761))) (node (node (lf 10537361555) (lf 112161729380396) (lf 10537361555) (lf 10537361555)) (node (lf 4765294659) (lf 1103489669972656136) (lf 4765294659) (lf 4765294659)) (node (lf 794719) (lf 5534689831825006821388) (lf 794719) (lf 794719)) (node (lf 3473717) (lf 8191264192615101841456) (lf 3473717) (lf 3473717))) (node (node (lf 1876101) (lf 7896125297933001785398) (lf 1876101) (lf 1876101)) (node (lf 1646665) (lf 134700241584150) (lf 1646665) (lf 1646665)) (node (lf 131407411765419) (lf 5682272796012252938260) (lf 131407411765419) (lf 131407411765419)) (lf 3514795))) (node (node (node (lf 112710479093893) (lf 8412526029114077249560) (lf 112710479093893) (lf 112710479093893)) (node (lf 3959873587) (lf 128657491050586) (lf 3959873587) (lf 3959873587)) (node (lf 12396576851988690042896) (lf 138001460822078) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577650871) (lf 7305766419586253045782) (lf 16577650871) (lf 16577650871))) (node (node (lf 7822230220957885309074) (lf 7896026204447548293148) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107974297) (lf 1117010363385905238) (lf 101717107974297) (lf 101717107974297)) (node (lf 117661972889752) (lf 693629116385280008) (lf 117661972889752) (lf 117661972889752)) (node (lf 3293455) (lf 7453313359374526644262) (lf 3293455) (lf 3293455))) (node (node (lf 1279038238836817932) (lf 8043600170231632674868) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734412161093) (lf 1130488178260787212) (lf 46734412161093) (lf 46734412161093)) (node (lf 8634112179769926238370) (lf 6272568601973985820684) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244351) (lf 8781541992974418231352) (lf 3244351) (lf 3244351))) (node (node (lf 1450151) (lf 9371981917422762115126) (lf 1450151) (lf 1450151)) (node (lf 114912455614601) (lf 137999044902938) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438324327) (lf 6789149498030877360148) (lf 69826438324327) (lf 69826438324327)) (lf 3441003))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 12416508041) (lf 112162668904506) (lf 12416508041) (lf 12416508041)) (node (lf 14027399305) (lf 1130504672680280102) (lf 14027399305) (lf 14027399305)) (node (lf 17114718443) (lf 7010591491709087449108) (lf 17114718443) (lf 17114718443))) (node (node (lf 112161730035853) (lf 100065759117336) (lf 112161730035853) (lf 112161730035853)) (node (lf 12148170915) (lf 15704342624) (lf 12148170915) (lf 12148170915)) (node (lf 14027423944) (lf 1103496271069052996) (lf 14027423944) (lf 14027423944)) (node (lf 16712130745) (lf 7453367393773962166294) (lf 16712130745) (lf 16712130745))) (node (node (lf 47832447000599) (lf 7379535384781250838556) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416622745) (lf 9371981935014948159574) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 7305658325498614562824) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 7231979452087373643814) (lf 3211543) (lf 3211543))) (node (node (lf 121506572230797) (lf 117659824472116) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926681079912863791333380) (lf 1103483073171226636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603338648727339076) (lf 7674521151578461880332) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227973) (lf 936849884542795832) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 129205167038635) (lf 981886979791339578) (lf 129205167038635) (lf 129205167038635)) (node (lf 128657491845314) (lf 1130511270018580522) (lf 128657491845314) (lf 128657491845314)) (node (lf 811091) (lf 7674737328758622568468) (lf 811091) (lf 811091))) (node (node (lf 401425) (lf 136349643374616) (lf 401425) (lf 401425)) (node (lf 101716973740181) (lf 8043744296414825070664) (lf 101716973740181) (lf 101716973740181)) (node (lf 46734814781461) (lf 1130517869235929162) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089087) (lf 6789149501329412243482) (lf 2089087) (lf 2089087))) (node (node (lf 1253401) (lf 900805693824106524) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 1117019159478976608) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956382669815962) (lf 7305739390291907379208) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211553) (lf 7305703380186586021930) (lf 3211553) (lf 3211553))) (node (node (lf 6509797401) (lf 981883681256456244) (lf 6509797401) (lf 6509797401)) (node (lf 125907840311429) (lf 1103489670777962516) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526567) (lf 8191120057635816423436) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457357) (lf 8781587032269226901566) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1220741) (lf 786443) (lf 1220741) (lf 1220741)) (node (lf 11611234445) (lf 139651399532616) (lf 11611234445) (lf 11611234445)) (node (lf 121510062301381) (lf 134701986414640) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859795) (lf 6789149499130388987926) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 8486466127796380549144) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 963882476886474828) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232641372183) (lf 5682227753418909384712) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 7453340374375221149722) (lf 3162371) (lf 3162371))) (node (node (lf 12416393367) (lf 1035913683048071196) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705583) (lf 1130488177992351752) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364418639) (lf 7453376393276635529224) (lf 69825364418639) (lf 69825364418639)) (node (lf 3457325) (lf 7674674293757002055728) (lf 3457325) (lf 3457325))) (node (node (lf 15235113123) (lf 117659958689846) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768226848774) (lf 1130507970141470742) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1621361843598311496) (lf 7674728317161321299980) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3424599) (lf 8191291226307494019142) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13490135177) (lf 8486204919017992585240) (lf 13490135177) (lf 13490135177)) (node (lf 7449600047) (lf 139652204838996) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 1130534360702631992) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 8191147084731138834454) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339658901) (lf 94568469331996) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076626847213796245654) (lf 9150566961834990714964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430150857) (lf 6789077433839769534472) (lf 14430150857) (lf 14430150857)) (node (lf 3326217) (lf 7010528451209908797478) (lf 3326217) (lf 3326217))) (node (node (lf 120409073885339) (lf 126455380754476) (lf 120409073885339) (lf 120409073885339)) (node (lf 13356277955) (lf 1130514566271811592) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 6789068428839538032652) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 8191210153817619808312) (lf 3424567) (lf 3424567))) (node (node (lf 30239724199971) (lf 8486466144289054965814) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535120453641) (lf 1130500273828397082) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941739) (lf 7674521155976508391444) (lf 1941739) (lf 1941739)) (lf 3506533)))) (node (node (node (node (lf 155659) (lf 3473779) (lf 155659) (lf 155659)) (node (lf 12416589961) (lf 12483035194) (lf 12416589961) (lf 12416589961)) (node (lf 58829979639883) (lf 1130511269750145062) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040960209) (lf 7674674278363839266836) (lf 16040960209) (lf 16040960209))) (node (node (lf 647185) (lf 819738701508034584) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 128658162139236) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 1103512763743715396) (lf 6107619411) (lf 6107619411)) (node (lf 2056411) (lf 7674737329858134196246) (lf 2056411) (lf 2056411))) (node (node (lf 10256777044238889312262) (lf 109961632350236) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1116994424628740248) (lf 1035947767908532314) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1558297154224275482) (lf 747672311913824264) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326231) (lf 8781505954281794551846) (lf 3326231) (lf 3326231))) (node (node (lf 990878240020267148) (lf 126455917625396) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907571876035) (lf 1130514566540247052) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099008066820260036) (lf 6789095450437302304780) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3227975) (lf 7305793463174249873470) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 10469212171) (lf 1409359877) (lf 1409359877)) (node (lf 128655344107691) (lf 8634112156672061128762) (lf 128655344107691) (lf 128655344107691)) (node (lf 42336231399437) (lf 1130517867088445482) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 909808495569223700) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 9371846792941266337816) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 9150566955237920948296) (lf 103916265447573) (lf 103916265447573)) (node (lf 1531270608053633044) (lf 1103512764146368586) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 69826438225983) (lf 7453250302382673575962) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1677910025) (lf 7896161312436369653788) (lf 1677910025) (lf 1677910025)) (node (lf 9224218816401005428890) (lf 9150621013826612281444) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832804045) (lf 8781478916191355863048) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 7674674290458467172394) (lf 3162407) (lf 3162407))) (node (node (lf 158336117047312) (lf 9150611980239078457396) (lf 158336117047312) (lf 158336117047312)) (node (lf 8412634141899923931268) (lf 137998642249748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143297191) (lf 7305739392490930634764) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211601) (lf 7674737355146901635140) (lf 3211601) (lf 3211601)))) (node (node (node (lf 188423) (lf 17046683659) (lf 188423) (lf 188423)) (node (lf 12684992653) (lf 13690994764) (lf 12684992653) (lf 12684992653)) (node (lf 130306155323533) (lf 1130507972423172152) (lf 130306155323533) (lf 130306155323533)) (node (lf 2040053) (lf 8191102048734865047574) (lf 2040053) (lf 2040053))) (node (node (lf 29139004497941) (lf 9150566928849641881624) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957911) (lf 9371927886321861476428) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104419007622332438) (lf 7674476113383164837896) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227907) (lf 7674728324857902694426) (lf 3227907) (lf 3227907))) (node (node (lf 828746454143238280) (lf 9371981903129110954012) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11732696719070832541742) (lf 1130496974085505032) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 140202699612375) (lf 8781541966586139164680) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211569) (lf 855780693203468336) (lf 3211569) (lf 3211569))) (node (node (lf 15369347235) (lf 126456051843126) (lf 15369347235) (lf 15369347235)) (node (lf 127008023060679) (lf 1130512368188047382) (lf 127008023060679) (lf 127008023060679)) (node (lf 1630363545429098570) (lf 8191246158425383026700) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3440987) (lf 8781650087062056714310) (lf 3440987) (lf 3440987)))) (node (node (node (lf 352267) (lf 94568200896536) (lf 352267) (lf 352267)) (node (lf 1369121227842879504) (lf 126458199326806) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6375989319) (lf 1130512370872401982) (lf 6375989319) (lf 6375989319)) (node (lf 16712130775) (lf 7231952421693516349462) (lf 16712130775) (lf 16712130775))) (node (node (lf 117110136316053) (lf 98966515908636) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772813337) (lf 9371981933915436531796) (lf 31339772813337) (lf 31339772813337)) (node (lf 14430052505) (lf 7674521149379438624776) (lf 14430052505) (lf 14430052505)) (node (lf 3260685) (lf 7010555472807673069606) (lf 3260685) (lf 3260685))) (node (node (lf 120409073868947) (lf 963864884700430380) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624729795) (lf 134699302060040) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 7453151215494289850380) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 7453367412465659838520) (lf 3391803) (lf 3391803))) (node (node (lf 10847144912192639614982) (lf 8634058111277509328950) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 1130511268944838682) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941733) (lf 6493947549655459119124) (lf 1941733) (lf 1941733)) (lf 3457383)))) (node (node (node (node (lf 548883) (lf 3375481) (lf 548883) (lf 548883)) (node (lf 58827026571307) (lf 136351925076026) (lf 58827026571307) (lf 58827026571307)) (node (lf 120410282221763) (lf 1103503965637296166) (lf 120410282221763) (lf 120410282221763)) (node (lf 15973843152) (lf 7674701299961603538964) (lf 15973843152) (lf 15973843152))) (node (node (lf 9961593105863934033926) (lf 112160387203096) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1482805) (lf 136354877866086) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 1103496271203270726) (lf 14295916691) (lf 14295916691)) (node (lf 2056381) (lf 7674755344256643710998) (lf 2056381) (lf 2056381))) (node (node (lf 118207768879251) (lf 119857237147676) (lf 118207768879251) (lf 118207768879251)) (node (lf 1414164371814629402) (lf 9371972930014716657754) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610379350171) (lf 7453250292487068925960) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244315) (lf 8191246172719034187814) (lf 3244315) (lf 3244315))) (node (node (lf 990895282651824268) (lf 900818887963639860) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 117111747322053) (lf 1130534357749841932) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029942616103) (lf 7453178237092054122508) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457353) (lf 8781532989073698357310) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630683653) (lf 12214255627) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 116561655005256) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920055308) (lf 1103483075587145776) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2007219) (lf 6493947550754970746902) (lf 2007219) (lf 2007219))) (node (node (lf 5570224147) (lf 9371864807339775852568) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 9150611991234194735176) (lf 1499191) (lf 1499191)) (node (lf 14295916693) (lf 134704133898320) (lf 14295916693) (lf 14295916693)) (node (lf 1148555360443678942) (lf 7010555466210603302938) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3825410069) (lf 8043744272225569259548) (lf 3825410069) (lf 3825410069)) (node (lf 12685107357) (lf 9372063007504822370404) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 8191210127429340741640) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 7305793452179133595690) (lf 3309863) (lf 3309863))) (node (node (lf 1368227) (lf 837769592691966006) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 1130494776001740822) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 828739304229896204) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375445) (lf 909834883848290372) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9739988966106397196292) (lf 6346382606463792283672) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719399) (lf 139651667968076) (lf 3288719399) (lf 3288719399)) (node (lf 8117504253868195217548) (lf 1103492971728814136) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023543) (lf 7305676347593705472022) (lf 2023543) (lf 2023543))) (node (node (lf 83417800140907063963435012) (lf 1143997876692320280) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802102669463) (lf 1144026463994642508) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134423) (lf 6493920521460625080328) (lf 14430134423) (lf 14430134423)) (node (lf 3416479) (lf 8191246166121964421146) (lf 3416479) (lf 3416479))) (node (node (lf 10404368996933625331722) (lf 100067101294636) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 17114325175) (lf 1130504670667014152) (lf 17114325175) (lf 17114325175)) (node (lf 139652943790294) (lf 8191291192222633558024) (lf 139652943790294) (lf 139652943790294)) (node (lf 3375413) (lf 8191246178216592326704) (lf 3375413) (lf 3375413))) (node (node (lf 1876141) (lf 900819987475267638) (lf 1876141) (lf 1876141)) (node (lf 1035945575462789314) (lf 1130517865746268182) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 131407546245323) (lf 909804097522712588) (lf 131407546245323) (lf 131407546245323)) (node (lf 3277151) (lf 999913473465630800) (lf 3277151) (lf 3277151)))) (node (node (node (lf 80999653353768227677749252) (lf 9371720692151699734552) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 14630518874) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 1103503967247908926) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114783927) (lf 828744801788035094) (lf 17114783927) (lf 17114783927))) (node (node (lf 117110136283269) (lf 100066027552796) (lf 117110136283269) (lf 117110136283269)) (node (lf 1405154423445291032) (lf 9150566962934502342742) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 16711852185) (lf 7231817306008113594376) (lf 16711852185) (lf 16711852185)) (node (lf 3211535) (lf 7010591501604692099110) (lf 3211535) (lf 3211535))) (node (node (lf 1946378253) (lf 1144008871808598060) (lf 1946378253) (lf 1946378253)) (node (lf 15235375299) (lf 1130484879725854732) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 8781316788803793485836) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 7674737348549831868472) (lf 3522875) (lf 3522875))) (node (node (lf 15503515811) (lf 9150611981338590085174) (lf 15503515811) (lf 15503515811)) (node (lf 114912455614661) (lf 1130517866014703642) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676909) (lf 7305604288900155785236) (lf 15906676909) (lf 15906676909)) (lf 3342697)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 9150503897146556252218) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119860459299010) (lf 1130500274902138922) (lf 119860459299010) (lf 119860459299010)) (node (lf 15839396016) (lf 7453367392674450538516) (lf 15839396016) (lf 15839396016))) (node (node (lf 5435957261) (lf 10201333784) (lf 5435957261) (lf 5435957261)) (node (lf 169328347856916) (lf 139654620758136) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698569923) (lf 134703462809670) (lf 14698569923) (lf 14698569923)) (node (lf 1941725) (lf 936831192845123606) (lf 1941725) (lf 1941725))) (node (node (lf 12282159251) (lf 128653330300956) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648939) (lf 9372063002007264231514) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675210) (lf 8191147077034557440008) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440925) (lf 8781559997477323096102) (lf 3440925) (lf 3440925))) (node (node (lf 1564823) (lf 8486457135990288580660) (lf 1564823) (lf 1564823)) (node (lf 117111478853765) (lf 1103478675661520916) (lf 117111478853765) (lf 117111478853765)) (node (lf 108203214782563847118798918) (lf 7453232280287582666764) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260747) (lf 891817186803892286) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221568645) (lf 14227767307) (lf 13221568645) (lf 13221568645)) (node (lf 11879686315) (lf 125357748158536) (lf 11879686315) (lf 11879686315)) (node (lf 121509793849541) (lf 1130512369932877872) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023603) (lf 7674539171474529533974) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 9371900836136794882072) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 9150639012831959007304) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295802005) (lf 138003608305758) (lf 14295802005) (lf 14295802005)) (node (lf 9408965512754617893054) (lf 7010591495007622332442) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 101715094462613) (lf 981870487116922908) (lf 101715094462613) (lf 101715094462613)) (node (lf 851282596235411612) (lf 1103463281693196296) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 69825498701903) (lf 7453367386077380771848) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260715) (lf 891806191687614506) (lf 3260715) (lf 3260715))) (node (node (lf 11476983971) (lf 9371783759039157452854) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 1130500273559961622) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 8191210129628363997196) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490133) (lf 7674755370644922777670) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9740205143287027277830) (lf 7379400274593406222360) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228243499) (lf 125358553464916) (lf 4228243499) (lf 4228243499)) (node (lf 8707854109071898083468) (lf 1103503966845255736) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523800679) (lf 7010555464011580047382) (lf 8523800679) (lf 8523800679))) (node (node (lf 117108257235091) (lf 8634112137980363456536) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642742935) (lf 8043744303011894837332) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577650887) (lf 7674512142180183867400) (lf 16577650887) (lf 16577650887)) (node (lf 3211529) (lf 936833391868379162) (lf 3211529) (lf 3211529))) (node (node (lf 12550643867) (lf 116559775957036) (lf 12550643867) (lf 12550643867)) (node (lf 5033730115) (lf 1130511267736879112) (lf 5033730115) (lf 5033730115)) (node (lf 794705) (lf 5682263784414951669772) (lf 794705) (lf 794705)) (node (lf 3506485) (lf 7231979461982978293816) (lf 3506485) (lf 3506485))) (node (node (lf 15369412781) (lf 918834385984782390) (lf 15369412781) (lf 15369412781)) (node (lf 44535120453701) (lf 137998776467478) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444023324234498250) (lf 6272568606372032331796) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3375461))) (node (node (node (lf 112711552966797) (lf 8486313005409049673752) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691405347) (lf 136354072559706) (lf 3691405347) (lf 3691405347)) (node (lf 12396644407632502292496) (lf 1130534361105285182) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9372063017957162926262) (lf 8191210135125922136086) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7822230218758660702340) (lf 8412535038512355262492) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 136901614297269) (lf 1144031961552781398) (lf 136901614297269) (lf 136901614297269)) (node (lf 136353804877976) (lf 6272640657369000624136) (lf 136353804877976) (lf 136353804877976)) (node (lf 3326223) (lf 7674674288259443916838) (lf 3326223) (lf 3326223))) (node (node (lf 86322065875085) (lf 819754094670823476) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 1130494775330652172) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 6493929530858903093260) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 7674755362948341383224) (lf 3277119) (lf 3277119))) (node (node (lf 1515687) (lf 9150639002936354357302) (lf 1515687) (lf 1515687)) (node (lf 13490512009) (lf 1130534358689366042) (lf 13490512009) (lf 13490512009)) (node (lf 61030076833871) (lf 7674593213570546450452) (lf 61030076833871) (lf 61030076833871)) (lf 3457387))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 155653) (lf 155653)) (node (lf 1515697) (lf 116560715481146) (lf 1515697) (lf 1515697)) (node (lf 936859236700815496) (lf 1103486373450989606) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17114718439) (lf 7231952420594004721684) (lf 17114718439) (lf 17114718439))) (node (node (lf 918828892453707908) (lf 7527091320773662916632) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12148170899) (lf 16643981408) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 1103503967650562116) (lf 1728595) (lf 1728595)) (node (lf 136905708437688) (lf 7674728322658879438870) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10256632912558071889926) (lf 7527109337371195686940) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 16711622837) (lf 9150639020528540401750) (lf 16711622837) (lf 16711622837)) (node (lf 52232909840411) (lf 7453232278088559411208) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 7305766428382346068006) (lf 3227927) (lf 3227927))) (node (node (lf 103914386137229) (lf 119858847760436) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681115943860034904068) (lf 1130507969470382092) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 195719848542276) (lf 8781325796003048243212) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342661) (lf 8781587028970692018232) (lf 3342661) (lf 3342661)))) (node (node (node (lf 106663500726404) (lf 702645106632753163) (lf 106663500726404) (lf 106663500726404)) (node (lf 129205167022243) (lf 8634058113476532584506) (lf 129205167022243) (lf 129205167022243)) (node (lf 1679437) (lf 1103490771766001706) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 891794097059708948) (lf 811059) (lf 811059))) (node (node (lf 663569) (lf 139648178307096) (lf 663569) (lf 663569)) (node (lf 12685058227) (lf 963880277863219272) (lf 12685058227) (lf 12685058227)) (node (lf 186922681647172) (lf 1130525565817438282) (lf 186922681647172) (lf 186922681647172)) (node (lf 8523735135) (lf 7010510430214329516058) (lf 8523735135) (lf 8523735135))) (node (node (lf 1677910037) (lf 9150485866255372320796) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029098) (lf 1144040757645852768) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853205) (lf 7674674271766769500168) (lf 14832853205) (lf 14832853205)) (node (lf 3244321) (lf 7453277332776530870314) (lf 3244321) (lf 3244321))) (node (node (lf 158331553644560) (lf 9371927873127721943092) (lf 158331553644560) (lf 158331553644560)) (node (lf 125908377182341) (lf 1103490770289606676) (lf 125908377182341) (lf 125908377182341)) (node (lf 127008828350631) (lf 7010555458514021908492) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490125) (lf 999903577860980798) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221666949) (lf 15704342539) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 116561923440716) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323589) (lf 138000521297968) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859763) (lf 7231871356900223533078) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 9150548914451132366872) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 9150548943038434689100) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 7231754255613330292744) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 8191210137324945391642) (lf 3187075) (lf 3187075))) (node (node (lf 10268876937) (lf 1116978477548699676) (lf 10268876937) (lf 10268876937)) (node (lf 1432179320012849198) (lf 1103473177297993736) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 12913153249393756520526) (lf 7674737322161552801800) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3506477) (lf 7305766433879904206896) (lf 3506477) (lf 3506477))) (node (node (lf 1417379) (lf 119858981978166) (lf 1417379) (lf 1417379)) (node (lf 98531217821735768159698950) (lf 1103489670912180246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621361843598295112) (lf 882782499758440460) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3490135) (lf 936857581124190278) (lf 3490135) (lf 3490135)))) (node (node (node (lf 109961364447364) (lf 9371648634557661675544) (lf 109961364447364) (lf 109961364447364)) (node (lf 1450033) (lf 119861129461846) (lf 1450033) (lf 1450033)) (node (lf 5302214727) (lf 1103489673596534846) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 792716004769005590) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525703317) (lf 7379472334386467536924) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651826838) (lf 1117009263874277460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711868629) (lf 7010438362724686807048) (lf 16711868629) (lf 16711868629)) (node (lf 3178765) (lf 7231889380094826070054) (lf 3178765) (lf 3178765))) (node (node (lf 12550627475) (lf 128654404042796) (lf 12550627475) (lf 12550627475)) (node (lf 13624713411) (lf 1130517864806744072) (lf 13624713411) (lf 13624713411)) (node (lf 6913024035) (lf 7010429357724455305228) (lf 6913024035) (lf 6913024035)) (node (lf 3178809) (lf 855785091249979448) (lf 3178809) (lf 3178809))) (node (node (lf 56628540203047) (lf 9150548930943806783542) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259986953) (lf 1103483074110750746) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726117) (lf 675621314945531924) (lf 15906726117) (lf 15906726117)) (lf 3539301)))) (node (node (node (node (lf 286731) (lf 3506547) (lf 286731) (lf 286731)) (node (lf 101166882275464) (lf 125356808634426) (lf 101166882275464) (lf 101166882275464)) (node (lf 99739700883462732043010058) (lf 1130512369261789222) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040960177) (lf 828743702276407316) (lf 16040960177) (lf 16040960177))) (node (node (lf 385035) (lf 8633895965198249279512) (lf 385035) (lf 385035)) (node (lf 12550824099) (lf 136354743648356) (lf 12550824099) (lf 12550824099)) (node (lf 14430150867) (lf 1130534361507938372) (lf 14430150867) (lf 14430150867)) (node (lf 2056379) (lf 8191246163922941165590) (lf 2056379) (lf 2056379))) (node (node (lf 10256777044238822162438) (lf 112160655638556) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1531963) (lf 1117012562409160794) (lf 1531963) (lf 1531963)) (node (lf 1558297154224209946) (lf 8781397851398063046664) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3408153) (lf 8191237165519779430438) (lf 3408153) (lf 3408153))) (node (node (lf 990895282651873428) (lf 128654940913716) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 117111747289283) (lf 1130525561656688652) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 7010456379322219577356) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 7674728344649111994430) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630585349) (lf 11543085067) (lf 4630585349) (lf 4630585349)) (node (lf 1053944578930204834) (lf 9371981919621785370682) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 44535388872717) (lf 1130525563669954602) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056437) (lf 936830093333495828) (lf 2056437) (lf 2056437))) (node (node (lf 1812111379) (lf 918817893310365720) (lf 1812111379) (lf 1812111379)) (node (lf 12416622741) (lf 9371927884122838220872) (lf 12416622741) (lf 12416622741)) (node (lf 186922681532436) (lf 1130534361910591562) (lf 186922681532436) (lf 186922681532436)) (node (lf 140204310388959) (lf 7674611231267590848538) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3825410071) (lf 8043735265026314502172) (lf 3825410071) (lf 3825410071)) (node (lf 9224227823600260169882) (lf 9371981942711529554020) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832803997) (lf 7231979435594699227144) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 8191210146121038413866) (lf 3211559) (lf 3211559))) (node (node (lf 1335331) (lf 102266795671606) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 1130534358286712852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805189808295) (lf 7453313345080875483148) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244369) (lf 8191246189211708604484) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 1026932871938015243) (lf 319495) (lf 319495)) (node (lf 15906218125) (lf 125358016593996) (lf 15906218125) (lf 15906218125)) (node (lf 121509793800333) (lf 1103489673193881656) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007269) (lf 747680008495218710) (lf 2007269) (lf 2007269))) (node (node (lf 46731190542357) (lf 9371927857734559154200) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015777091751) (lf 1035940071327137868) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104422856248573974) (lf 630578721601978376) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3252619) (lf 882790196339834906) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 9150638988642703196188) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 1103478674856214536) (lf 12819325111) (lf 12819325111)) (node (lf 14967070935) (lf 7674755336560062316552) (lf 14967070935) (lf 14967070935)) (node (lf 3244337) (lf 8781505959779352690736) (lf 3244337) (lf 3244337))) (node (node (lf 15369412771) (lf 128655075131446) (lf 15369412771) (lf 15369412771)) (node (lf 127008023044291) (lf 1103492969447112726) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545429098538) (lf 8781541968785162420236) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3473755) (lf 8191291228506517274698) (lf 3473755) (lf 3473755)))) (node (node (node (lf 614411) (lf 7822194189957278826520) (lf 614411) (lf 614411)) (node (lf 167129056133136) (lf 128657222615126) (lf 167129056133136) (lf 167129056133136)) (node (lf 7449731143) (lf 1130514569895690302) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 7305739397988488773654) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516339626117) (lf 8412526031313100505116) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279136309) (lf 981902372954128470) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711868569) (lf 8191029983444245594120) (lf 16711868569) (lf 16711868569)) (node (lf 3293453) (lf 7305703377987562766374) (lf 3293453) (lf 3293453))) (node (node (lf 981886983818403986) (lf 9371909854331165917228) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14161600707) (lf 137997836943368) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 7674512144379207122956) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 7674728341350577111096) (lf 3440955) (lf 3440955))) (node (node (lf 10847144912193109417990) (lf 9150566945342316298294) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874249) (lf 1103490770692259866) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941709) (lf 6789095454835348815892) (lf 1941709) (lf 1941709)) (lf 3178857)))) (node (node (node (node (lf 548899) (lf 3408249) (lf 548899) (lf 548899)) (node (lf 58827831877675) (lf 139650460008506) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206375243971) (lf 1130525563401519142) (lf 129206375243971) (lf 129206375243971)) (node (lf 15973843120) (lf 8191210134026410508308) (lf 15973843120) (lf 15973843120))) (node (node (lf 1140957193) (lf 116558433779736) (lf 1140957193) (lf 1140957193)) (node (lf 169328549208114) (lf 139653412798566) (lf 169328549208114) (lf 169328549208114)) (node (lf 14698602707) (lf 1130517868967493702) (lf 14698602707) (lf 14698602707)) (node (lf 2007277) (lf 8191264178321450680342) (lf 2007277) (lf 2007277))) (node (node (lf 12282175639) (lf 10469769244) (lf 12282175639) (lf 12282175639)) (node (lf 1414164371814563866) (lf 8634112174264247173210) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 121510733439179) (lf 765686710423339016) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277083) (lf 891803992664358950) (lf 3277083) (lf 3277083))) (node (node (lf 1269911) (lf 9371846808334429126708) (lf 1269911) (lf 1269911)) (node (lf 125907840344261) (lf 1130485979774369812) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273252903) (lf 7674539165976971395084) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490121) (lf 7453376422963449479230) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9463472261) (lf 981884780365135879) (lf 9463472261) (lf 9463472261)) (node (lf 164929965760554) (lf 117661166649416) (lf 164929965760554) (lf 164929965760554)) (node (lf 114912724082885) (lf 1130507971886301232) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056439) (lf 6789095455934860443670) (lf 2056439) (lf 2056439))) (node (node (lf 10134659219) (lf 954846690329395224) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796951) (lf 9371972920119112007752) (lf 31339772796951) (lf 31339772796951)) (node (lf 117112149942421) (lf 1103512764549021776) (lf 117112149942421) (lf 117112149942421)) (node (lf 1148555360443678910) (lf 7305703371390492999706) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3825410057) (lf 963856088607408156) (lf 3825410057) (lf 3825410057)) (node (lf 12685058221) (lf 9150639029324633423974) (lf 12685058221) (lf 12685058221)) (node (lf 53332690034775) (lf 855758702970912776) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326247) (lf 882798992432857130) (lf 3326247) (lf 3326247))) (node (node (lf 1400995) (lf 8486340043499488362550) (lf 1400995) (lf 1400995)) (node (lf 47833655337027) (lf 1103475377260806166) (lf 47833655337027) (lf 47833655337027)) (node (lf 1108012517094375590) (lf 7231979437793722482700) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391829) (lf 8191291225207982391364) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760533807327459983364) (lf 6715317487938654404632) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 117661971955796) (lf 4228259887) (lf 4228259887)) (node (lf 8707800064226900869260) (lf 1130514569493037112) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121147495) (lf 7453250300183650320406) (lf 8121147495) (lf 8121147495))) (node (node (lf 83418980732527781374738436) (lf 8486529178191163850776) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015642841255) (lf 9150611993433217990732) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967038151) (lf 6789068426640514777096) (lf 14967038151) (lf 14967038151)) (node (lf 3449251) (lf 891797395594592282) (lf 3449251) (lf 3449251))) (node (node (lf 10404369013426366930954) (lf 102266124582956) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 139650796044470) (lf 1103486371437723656) (lf 139650796044470) (lf 139650796044470)) (node (lf 6510338129) (lf 936823496263729160) (lf 6510338129) (lf 6510338129)) (node (lf 3391797) (lf 891809490222497840) (lf 3391797) (lf 3391797))) (node (node (lf 1482885) (lf 8633977046484216512566) (lf 1482885) (lf 1482885)) (node (lf 126458200129735) (lf 1103503964563554326) (lf 126458200129735) (lf 126458200129735)) (node (lf 131407411962059) (lf 8781559983183671934988) (lf 131407411962059) (lf 131407411962059)) (node (lf 3318163) (lf 1071978764487688286) (lf 3318163) (lf 3318163)))) (node (node (node (lf 81000833945388945089052676) (lf 6715425574329711493144) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 125358956118106) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 1130525565012131902) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781975) (lf 8781478923887937257494) (lf 16577781975) (lf 16577781975))) (node (node (lf 6641530511650192507012) (lf 7527091322972686172188) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1405189058262908952) (lf 1026938369496318038) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 16711753881) (lf 7305604282303086018568) (lf 16711753881) (lf 16711753881)) (node (lf 3244303) (lf 7231952430489609371686) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 100067638165556) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 1103464381473275916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442819) (lf 5682272791614206427148) (lf 15772442819) (lf 15772442819)) (node (lf 3162431) (lf 8191246182614638837816) (lf 3162431) (lf 3162431))) (node (node (lf 15503646887) (lf 8634112154473037873206) (lf 15503646887) (lf 15503646887)) (node (lf 13490512069) (lf 1103503964831989786) (lf 13490512069) (lf 13490512069)) (node (lf 15906480301) (lf 7674539170375017906196) (lf 15906480301) (lf 15906480301)) (lf 3359083)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 8043744288718243676218) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128656552321218) (lf 1103483075184492586) (lf 128656552321218) (lf 128656552321218)) (node (lf 974947) (lf 7674728321559367811092) (lf 974947) (lf 974947))) (node (node (lf 139273) (lf 125354526933016) (lf 139273) (lf 139273)) (node (lf 169328549208084) (lf 8043699260418551283784) (lf 169328549208084) (lf 169328549208084)) (node (lf 14698569875) (lf 138001997692998) (lf 14698569875) (lf 14698569875)) (node (lf 1941693) (lf 8781587010278994346006) (lf 1941693) (lf 1941693))) (node (node (lf 118209782145171) (lf 136349911810076) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916399648923) (lf 1053967664244621408) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675162) (lf 792708308187611144) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490077) (lf 999890383721447462) (lf 3490077) (lf 3490077))) (node (node (lf 1826967) (lf 8043744285419708792884) (lf 1826967) (lf 1826967)) (node (lf 125907571875973) (lf 1103483073708097556) (lf 125907571875973) (lf 125907571875973)) (node (lf 108203214782563847118798886) (lf 7010528436916257636364) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342667) (lf 8781541996272953114686) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000375941) (lf 14362001419) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511147) (lf 126457259802696) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713566560397) (lf 1130514568956166192) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056419) (lf 693636812966674454) (lf 2056419) (lf 2056419))) (node (node (lf 10403111059) (lf 8043744270026546003992) (lf 10403111059) (lf 10403111059)) (node (lf 65424767508503) (lf 9372062992111659581512) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002017000365523092) (lf 1130534363252768862) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040505) (lf 7305739400187512029210) (lf 1040505) (lf 1040505))) (node (node (lf 10268893333) (lf 8486484144393913319452) (lf 10268893333) (lf 10268893333)) (node (lf 1564735) (lf 1130484879457419272) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 7674728314962298044424) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309867) (lf 8781541985277836836906) (lf 3309867) (lf 3309867))) (node (node (lf 12013854883) (lf 109963377180726) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 1103483073842315286) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273498697) (lf 855760901994168332) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539285) (lf 8191264204709729747014) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10268778629) (lf 7822122132363240767512) (lf 10268778629) (lf 10268778629)) (node (lf 7449468971) (lf 126458065109076) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 1130525564609478712) (lf 5436465227) (lf 5436465227)) (node (lf 8523800663) (lf 7231916392896497319958) (lf 8523800663) (lf 8523800663))) (node (node (lf 99516339626131) (lf 9371981900930087698456) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 963886874932985940) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430036119) (lf 666607518621007880) (lf 14430036119) (lf 14430036119)) (node (lf 3227913) (lf 8781587012478017601562) (lf 3227913) (lf 3227913))) (node (node (lf 14698127515) (lf 117659287601196) (lf 14698127515) (lf 14698127515)) (node (lf 5570601027) (lf 1103490769484300296) (lf 5570601027) (lf 5570601027)) (node (lf 1859683) (lf 6124985642184786214924) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 7305766438277950718008) (lf 3522869) (lf 3522869))) (node (node (lf 15369412741) (lf 9150503894947532996662) (lf 15369412741) (lf 15369412741)) (node (lf 57729259987013) (lf 1130534358420930582) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234498218) (lf 6493929535256949604372) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3391845))) (node (node (node (lf 94568470126724) (lf 8633886957998994522136) (lf 94568470126724) (lf 94568470126724)) (node (lf 3959840787) (lf 139652607492186) (lf 3959840787) (lf 3959840787)) (node (lf 12396644407632502259728) (lf 1103490773510832196) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2039929) (lf 855766399552307222) (lf 2039929) (lf 2039929))) (node (node (lf 7822230220957683957892) (lf 8486322014807327686684) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639129) (lf 9150611998930776129622) (lf 12416639129) (lf 12416639129)) (node (lf 1117010369560772760) (lf 6494001586253917896712) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 3195157) (lf 8191183122324250886182) (lf 3195157) (lf 3195157))) (node (node (lf 103914386186389) (lf 109963242962996) (lf 103914386186389) (lf 103914386186389)) (node (lf 55531042054213) (lf 1130496974353940492) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139264581) (lf 7231799293808627335180) (lf 57731139264581) (lf 57731139264581)) (node (lf 3350935) (lf 909828286778523704) (lf 3350935) (lf 3350935))) (node (node (lf 1368201) (lf 9371999931821271629878) (lf 1368201) (lf 1368201)) (node (lf 14027399365) (lf 1130496976098770982) (lf 14027399365) (lf 14027399365)) (node (lf 61030076833839) (lf 7453250299084138692628) (lf 61030076833839) (lf 61030076833839)) (lf 3506539))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 286725) (lf 286725)) (node (lf 1450121) (lf 117660227125306) (lf 1450121) (lf 1450121)) (node (lf 1663051) (lf 1130507971215212582) (lf 1663051) (lf 1663051)) (node (lf 140203773485287) (lf 7305739396888977145876) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 139275) (lf 7822239225953552613400) (lf 139275) (lf 139275)) (node (lf 12550856883) (lf 17046683744) (lf 12550856883) (lf 12550856883)) (node (lf 5839167571) (lf 1130525565414785092) (lf 5839167571) (lf 5839167571)) (node (lf 2089211) (lf 882787997316579350) (lf 2089211) (lf 2089211))) (node (node (lf 10256777027746147745798) (lf 8043618171436002656284) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 136901614280857) (lf 9372062999808240975958) (lf 136901614280857) (lf 136901614280857)) (node (lf 50033349713947) (lf 7674593206973476683784) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277079) (lf 8191210143922015158310) (lf 3277079) (lf 3277079))) (node (node (lf 121506572181645) (lf 12080382004) (lf 121506572181645) (lf 121506572181645)) (node (lf 112713432342723) (lf 1103490769752735756) (lf 112713432342723) (lf 112713432342723)) (node (lf 195720049893444) (lf 6125012663782550487052) (lf 195720049893444) (lf 195720049893444)) (node (lf 3162439) (lf 999900279326097464) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 10200743943) (lf 1089541) (lf 1089541)) (node (lf 102266125508770) (lf 9371927876426256826426) (lf 102266125508770) (lf 102266125508770)) (node (lf 44535388921925) (lf 1130512369530224682) (lf 44535388921925) (lf 44535388921925)) (node (lf 679987) (lf 8781541973183208931348) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 7527172385566955733016) (lf 5436219409) (lf 5436219409)) (node (lf 103915996995733) (lf 9371909869724328706120) (lf 103915996995733) (lf 103915996995733)) (node (lf 186922681647124) (lf 134703731245130) (lf 186922681647124) (lf 186922681647124)) (node (lf 8523735103) (lf 7674593216869081333786) (lf 8523735103) (lf 8523735103))) (node (node (lf 13745439023113) (lf 9371846795140289593372) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150620029082) (lf 1117021358502264928) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853197) (lf 8191183105831576469512) (lf 14832853197) (lf 14832853197)) (node (lf 3277089) (lf 8191147095726255112234) (lf 3277089) (lf 3277089))) (node (node (lf 1297089471120080912) (lf 1116991671688233012) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 8412670172896167502018) (lf 1103503964429336596) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135805726941383) (lf 7453277316283856453644) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539277) (lf 1071961172301643838) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1613957) (lf 16643981319) (lf 1613957) (lf 1613957)) (node (lf 12685025453) (lf 117661435084876) (lf 12685025453) (lf 12685025453)) (node (lf 114912724033677) (lf 1130534360165761072) (lf 114912724033677) (lf 114912724033677)) (node (lf 1728691) (lf 7305658333195195957270) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 9371909843336049639448) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104703966975552176150) (lf 9371909871923351961676) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104422856248672326) (lf 7305541231908302716936) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195139) (lf 855768598575562778) (lf 3195139) (lf 3195139))) (node (node (lf 12416393365) (lf 1144000075715575836) (lf 12416393365) (lf 12416393365)) (node (lf 1432213954964701230) (lf 1130494775062216712) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 12913288357932669026382) (lf 8191246156226359771144) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3522861) (lf 7453340386469849055280) (lf 3522861) (lf 3522861))) (node (node (lf 1482915) (lf 12214599734) (lf 1482915) (lf 1482915)) (node (lf 118210990497987) (lf 1130511268676403222) (lf 118210990497987) (lf 118210990497987)) (node (lf 1925227) (lf 7453376395475658784780) (lf 1925227) (lf 1925227)) (node (lf 3359067) (lf 8781587036667273412678) (lf 3359067) (lf 3359067)))) (node (node (node (lf 106507) (lf 6641602569237720039448) (lf 106507) (lf 106507)) (node (lf 1369121227842879504) (lf 14362083414) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6375989323) (lf 1130511271360757822) (lf 6375989323) (lf 6375989323)) (node (lf 17114800375) (lf 8781442895090918227990) (lf 17114800375) (lf 17114800375))) (node (node (lf 99516071190661) (lf 7822194192156302082076) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653868811560468630) (lf 1144030862041153620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430150809) (lf 7231799291609604079624) (lf 14430150809) (lf 14430150809)) (node (lf 3195149) (lf 8191120071929467584550) (lf 3195149) (lf 3195149))) (node (node (lf 14698111123) (lf 136350985551916) (lf 14698111123) (lf 14698111123)) (node (lf 14161584323) (lf 1103503963624030216) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 7231790286609372577804) (lf 15504023779) (lf 15504023779)) (node (lf 3309881) (lf 8781505964177399201848) (lf 3309881) (lf 3309881))) (node (node (lf 10846928735012479320070) (lf 981884780768084022) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874309) (lf 1130504671874973722) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726093) (lf 8781325800401094754324) (lf 15906726093) (lf 15906726093)) (lf 3359079)))) (node (node (node (node (lf 548875) (lf 3539315) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 126456320278586) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 1130514568285077542) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040730801) (lf 7231979442191768993812) (lf 16040730801) (lf 16040730801))) (node (node (lf 647179) (lf 102264782405656) (lf 647179) (lf 647179)) (node (lf 12550824083) (lf 139653278580836) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 1103492972668338246) (lf 14698586323) (lf 14698586323)) (node (lf 2056429) (lf 891795196571336726) (lf 2056429) (lf 2056429))) (node (node (lf 10268893331) (lf 116558702215196) (lf 10268893331) (lf 10268893331)) (node (lf 34638576050203) (lf 1144034160576036954) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558295504352788506) (lf 6494019600652427411464) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162395) (lf 7453376409769309945894) (lf 3162395) (lf 3162395))) (node (node (lf 990895282651873420) (lf 136351522422836) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 125907840311491) (lf 134699570495500) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273482311) (lf 7231817308207136849932) (lf 57731273482311) (lf 57731273482311)) (node (lf 3293511) (lf 8191237178713918963774) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 918828887084204043) (lf 1409392645) (lf 1409392645)) (node (lf 128655344099490) (lf 9371999934020294885434) (lf 128655344099490) (lf 128655344099490)) (node (lf 1495239061920104516) (lf 138000118644778) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007267) (lf 8781587009179482718228) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 8486421091800106762264) (lf 1812127763) (lf 1812127763)) (node (lf 12685058197) (lf 1117002666804510792) (lf 12685058197) (lf 12685058197)) (node (lf 14832804051) (lf 1103503968455868496) (lf 14832804051) (lf 14832804051)) (node (lf 140204310388927) (lf 8191120065332397817882) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 31337759301641) (lf 8412670146501176623132) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685107381) (lf 9150639028225121796196) (lf 12685107381) (lf 12685107381)) (node (lf 14832738461) (lf 7305766411889671651336) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 855777394668585002) (lf 3227943) (lf 3227943))) (node (node (lf 2886000675) (lf 7527109351664846848054) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 1130488178931875862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720846534) (lf 7674674273965792755724) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3260753) (lf 891820485338775620) (lf 3260753) (lf 3260753)))) (node (node (node (lf 581639) (lf 1053954470104891403) (lf 581639) (lf 581639)) (node (lf 8707709976289488486540) (lf 128656551526476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 1103490772705525816) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007253) (lf 6494019608349008805910) (lf 2007253) (lf 2007253))) (node (node (lf 46732801155093) (lf 1026904284635856920) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091735) (lf 1053954470105055308) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967038163) (lf 5534689829625983565832) (lf 14967038163) (lf 14967038163)) (node (lf 3318163) (lf 7453376403172240179226) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 9372062967922403770396) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551866551) (lf 1130500272620437512) (lf 140200551866551) (lf 140200551866551)) (node (lf 17114587355) (lf 8191264170624869285896) (lf 17114587355) (lf 17114587355)) (node (lf 3260721) (lf 8191237171017337569328) (lf 3260721) (lf 3260721))) (node (node (lf 1482925) (lf 136351656640566) (lf 1482925) (lf 1482925)) (node (lf 117661167575234) (lf 1130514567211335702) (lf 117661167575234) (lf 117661167575234)) (node (lf 1630363545428901930) (lf 7674755338759085572108) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3490139) (lf 8781587038866296668234) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1155085) (lf 774702705234247704) (lf 1155085) (lf 1155085)) (node (lf 167129056116752) (lf 136353804124246) (lf 167129056116752) (lf 167129056116752)) (node (lf 7449862223) (lf 1103496270666399806) (lf 7449862223) (lf 7449862223)) (node (lf 17114783975) (lf 7674674279463350894614) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108525670533) (lf 8486313007608072929308) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524279136281) (lf 8412697199984778100822) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711852233) (lf 675614717875765256) (lf 16711852233) (lf 16711852233)) (node (lf 3326221) (lf 7453277330577507614758) (lf 3326221) (lf 3326221))) (node (node (lf 1286173) (lf 9371927868729675431980) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 1130534357481406472) (lf 15235342531) (lf 15235342531)) (node (lf 15772475619) (lf 8191020978444014092300) (lf 15772475619) (lf 15772475619)) (node (lf 3473723) (lf 882806689014251576) (lf 3473723) (lf 3473723))) (node (node (lf 88859811120685952352403462) (lf 9371927874227233570870) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101532530700077023300) (lf 1130512368456482842) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1941677) (lf 7010456383720266088468) (lf 1941677) (lf 1941677)) (lf 3211625)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438747488291) (lf 8043681238323460374586) (lf 32438747488291) (lf 32438747488291)) (node (lf 129207314784459) (lf 137999850209318) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857723101360) (lf 855765300040679444) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 139277) (lf 117657945423896) (lf 139277) (lf 139277)) (node (lf 1387139475112869908) (lf 136355146301546) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14430134467) (lf 1103503967784779846) (lf 14430134467) (lf 14430134467)) (node (lf 2007261) (lf 909809595080851478) (lf 2007261) (lf 2007261))) (node (node (lf 14429659287) (lf 125354795368476) (lf 14429659287) (lf 14429659287)) (node (lf 1414162721943142426) (lf 9371981937213971415130) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066955) (lf 7010555456314998652936) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 7674755353052736733222) (lf 3293467) (lf 3293467))) (node (node (lf 1564827) (lf 918833286473154612) (lf 1564827) (lf 1564827)) (node (lf 112713432342661) (lf 1130494775867523092) (lf 112713432342661) (lf 112713432342661)) (node (lf 56631493189671) (lf 693631315408535564) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162443) (lf 7674737351848366751806) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 100062001020939) (lf 10000343173) (lf 10000343173)) (node (lf 164929764409356) (lf 119860189937736) (lf 164929764409356) (lf 164929764409356)) (node (lf 121510062301387) (lf 1103489672657010736) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023651) (lf 7010456384819777716246) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 8412670144302153367576) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930791) (lf 8634112164368642523208) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832804037) (lf 1130534362313244752) (lf 14832804037) (lf 14832804037)) (node (lf 1148555360443547838) (lf 7453277323980437848090) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10330428896601853558792) (lf 9150548916650155622428) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685058205) (lf 1103458883646619656) (lf 12685058205) (lf 12685058205)) (node (lf 69825498701915) (lf 8781505937789120135176) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195179) (lf 7453376411968333201450) (lf 3195179) (lf 3195179))) (node (node (lf 1466531) (lf 8633913996089433210934) (lf 1466531) (lf 1466531)) (node (lf 47834058006599) (lf 1130496975025029142) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365720617126) (lf 7305766414088694906892) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424597) (lf 936856481612562500) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9740205138888510980100) (lf 6862891440528599253016) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 119860995244116) (lf 7449485359) (lf 7449485359)) (node (lf 8707854109071898132620) (lf 1103496270263746616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147479) (lf 7674611229068567592982) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321931657363) (lf 8634103130781108699160) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015642841239) (lf 9371981929517390020684) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577716439) (lf 7010429355525432049672) (lf 16577716439) (lf 16577716439)) (node (lf 3514795) (lf 8781541976481743814682) (lf 3514795) (lf 3514795))) (node (node (lf 10404369013426299748362) (lf 109962706092076) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1597507) (lf 1130507969201946632) (lf 1597507) (lf 1597507)) (node (lf 6510338129) (lf 999873891047030792) (lf 6510338129) (lf 6510338129)) (node (lf 3424565) (lf 8781541988576371720240) (lf 3424565) (lf 3424565))) (node (node (lf 1876149) (lf 9371846809433940754486) (lf 1876149) (lf 1876149)) (node (lf 126458200121538) (lf 1130525562327777302) (lf 126458200121538) (lf 126458200121538)) (node (lf 131407411962027) (lf 936825695286984716) (lf 131407411962027) (lf 131407411962027)) (lf 3342687))) (node (node (node (lf 81000834017446539126980612) (lf 98966247473176) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 126458467762266) (lf 3959857203) (lf 3959857203)) (node (lf 101553310987325458780586000) (lf 134702925938750) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781943) (lf 7231979443291280621590) (lf 16577781943) (lf 16577781943))) (node (node (lf 7822122132367603810436) (lf 7822239228152575868956) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639157) (lf 1035945568885276758) (lf 12416639157) (lf 12416639157)) (node (lf 136353804878024) (lf 7674539163777948139528) (lf 136353804878024) (lf 136353804878024)) (node (lf 3260687) (lf 7305739406784581795878) (lf 3260687) (lf 3260687))) (node (node (lf 1946329101) (lf 7822239241346715402292) (lf 1946329101) (lf 1946329101)) (node (lf 1613893) (lf 1130485979237498892) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 6124994649384040972300) (lf 15772442787) (lf 15772442787)) (node (lf 3211583) (lf 891813888269008952) (lf 3211583) (lf 3211583))) (node (node (lf 126456052375714) (lf 9150620988537844842550) (lf 126456052375714) (lf 126456052375714)) (node (lf 14027399367) (lf 1130525562596212762) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 693635713455046676) (lf 1957999) (lf 1957999)) (lf 3391851)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 963872581281824826) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128657491853515) (lf 1130504672948715562) (lf 128657491853515) (lf 128657491853515)) (node (lf 974931) (lf 882786897804951572) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 126454038577176) (lf 3288473609) (lf 3288473609)) (node (lf 103916265447603) (lf 9150503904843137646664) (lf 103916265447603) (lf 103916265447603)) (node (lf 8043744303020015894674) (lf 1130534361642156102) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1810621) (lf 6272640667264605274138) (lf 1810621) (lf 1810621))) (node (node (lf 14429905047) (lf 139648446742556) (lf 14429905047) (lf 14429905047)) (node (lf 105015911276715) (lf 1117018059967332448) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029609626) (lf 7010591485112017682440) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522845) (lf 8781650069469870669862) (lf 3522845) (lf 3522845))) (node (node (lf 1827007) (lf 963869282746941492) (lf 1827007) (lf 1827007)) (node (lf 125908377247941) (lf 1130504671472320532) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214755541699262988326) (lf 7305676342096147333132) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375437) (lf 8781560010671462629438) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1155205) (lf 14630469643) (lf 1155205) (lf 1155205)) (node (lf 97318390292621) (lf 128656283091016) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 1103503966308384816) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056403) (lf 6272640665065582018582) (lf 2056403) (lf 2056403))) (node (node (lf 12013723795) (lf 963853889584152600) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680279) (lf 9150539935839179931724) (lf 34638307680279) (lf 34638307680279)) (node (lf 1761367) (lf 138004682096744) (lf 1761367) (lf 1761367)) (node (lf 1040481) (lf 7674674281662374150170) (lf 1040481) (lf 1040481))) (node (node (lf 101715094462601) (lf 9150566931048665137180) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576148527) (lf 1103464381204840456) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451415) (lf 8191237149027105013768) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375405) (lf 8191264189316566958122) (lf 3375405) (lf 3375405))) (node (node (lf 15235080355) (lf 112162400469046) (lf 15235080355) (lf 15235080355)) (node (lf 98530627489893313900199942) (lf 1130504671606538262) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 8781505939988143390732) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359063) (lf 909835983359918150) (lf 3359063) (lf 3359063)))) (node (node (node (lf 110511187370117) (lf 702645111196188696) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228243495) (lf 128657088397396) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 134702523285560) (lf 5436465223) (lf 5436465223)) (node (lf 8523800631) (lf 7305703369191469744150) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108525670547) (lf 9150638986443679940632) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 9150548947436481200212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577650839) (lf 5682272789415183171592) (lf 16577650839) (lf 16577650839)) (node (lf 3260681) (lf 6494019617145101828134) (lf 3260681) (lf 3260681))) (node (node (lf 102814874558611) (lf 119858310889516) (lf 102814874558611) (lf 102814874558611)) (node (lf 6644342851) (lf 1130512367248523272) (lf 6644342851) (lf 6644342851)) (node (lf 6913040483) (lf 6272559594774731063308) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 7453340390867895566392) (lf 3359031) (lf 3359031))) (node (node (lf 1026919682631024772) (lf 9150539923744552026166) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 40136939708425) (lf 1130494776270176282) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 6789077440436839301140) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424613))) (node (node (node (lf 112160656171140) (lf 9371756720948718764056) (lf 112160656171140) (lf 112160656171140)) (node (lf 12282405043) (lf 15301640288) (lf 12282405043) (lf 12282405043)) (node (lf 12396644407632368042000) (lf 1130512371275055172) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121147449) (lf 8781505945485701529622) (lf 8121147449) (lf 8121147449))) (node (node (lf 7822230220957885309060) (lf 9150404801462079504412) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711622839) (lf 9371972927815693402198) (lf 16711622839) (lf 16711622839)) (node (lf 136353804779672) (lf 6789149491433807593480) (lf 136353804779672) (lf 136353804779672)) (node (lf 3227925) (lf 828753597881057318) (lf 3227925) (lf 3227925))) (node (node (lf 121506572230805) (lf 112162266251316) (lf 121506572230805) (lf 121506572230805)) (node (lf 55531042086981) (lf 1103478675124649996) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727339076) (lf 7305586270103599759372) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3547567) (lf 8781560007372927746104) (lf 3547567) (lf 3547567))) (node (node (lf 12416589991) (lf 9372062982216054931510) (lf 12416589991) (lf 12416589991)) (node (lf 114912455598217) (lf 1130500274633703462) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438324303) (lf 6789194534027151147028) (lf 69826438324303) (lf 69826438324303)) (lf 3539307))))))
set_option maxRecDepth 524288 in
private def p37564 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a24346911b20fe066c0cb819f0c121d9488e81f506a932ee025912304a2418c88f8c9916d2448465d512380962d2c6178c27224304ac1f2805aa23f11ac2338b5f2232324288ec68b0c7a18d43448bb317fa30542da804b04a2028c806906308ce303a883c46b08ce441a88dd11b20de028c12981e1009a18f431a86870d12067c30481970b6a1d941d9911d20c6445c2338c2ca23b094c02686870d1218242c6900b218d446e132907ea1f709dc87d51198d161a2480690f1179600a40958052a22f1a2c3448c29201a309a88ac68b0d12107c8788425222700a403a511190221cba887c725221b204436e510b82e20692884c68b0d122d8c8068b5ea1df013487750f580d243d2883cc0f201a3032882c04b012642ac0865103815e43d2880c0930de21b1636290ff8e9209b287ec25704d943ee14a904b062543e64118768a1ef164c2cc8c9ca1eb065c5ef50f3857627d2878c68b0d12403420f8b8908723252859c68d0d0e0bf41aa421d843a1cdc8598268a1df00ac02950ed981e166464850eb903e1b9a874c68b0d122f7c5f88599201a2fba873c6f1012543962c090738c5241cc3ed4b198d4a2c62871c03f00f94386035804d035e431c10e872d103e1cda854d0a90e5d437e02690c6a1bb05cc86dc09300ea4366378881d0dc9435e01a807ca1ab1a4c34890d500ca04e40c650d58d261a4401a803703211b463c880930da21bea367c72b0e661b1436786d90f1e428a869c6f50125428e8518056a1a3024c1e086f5219f20443c550cd809a013c60650cb83d243260d6822ea18f06bc0f4506d8d161a2483650c58d1a1a1c320863505c60d52861c36109860f12860c68d0d0e41d285fc68b0d1211a42368c3d201a30ea85ed00d193142ee3828104a1732fbc8068bf0a16f014c0028104a16b01cc13386e72167207c3a550b1a156024a853d0a7012542be4088704a15b028c83150ab8e0a42a640886f4a14f1bdc8008104a14b1b3c3a850a380120f023b2c06900d62f82179c2f3020a1d94850c81d0e0141f6025907ca0c3014c04990610db1427e4008714a13b1a3434481bb045d426e2c683c4a0eb0acc1aa496ba0ea1caa364c6c912d6092483f5097903a1caa364cb9312d6425404b8067212e30c40cf819b032e32f45ee8bfb02e61b24095909a8d93012c82e86c9012609640fc8c18a137081c5b75099903e1c4284bc96b04764256349868f0d1a1a24849c24f212306d4117508f903a1e1a366c45f009e024c37886f50d8a1b343d4878b08ee14d41df508d8e22422640f86f2a0ff1a3c30a496ba0fe318c4b5906f186201ac0cf819b032e32f45ee8bfb20ba04b45d680af2112025c04e80a517262dbc65b80350102109421c8447195a3234282835b02a61034845c71510021e6a844c0af009601ac346868b0d121a1c36480930422084c5178151144a1c3c29b86c5210f1c840d346c9815e012c3645085a0c21c82841c68d0d0e0d5283fd07f040a311a840c6c50db2014a83fd06f186225ac1198b93007e08245b7907f02de01f283fc04901460944035819f0336065c65e8bdd17f64174095907d815e024c364c6f10de61bd436286c90d9a1c843888705034e054c29a8106a0f71c1c4008730a0f3041402990778e0241d640e86d8a0e3207c37e496b8d16257c4b59070a0e7208c40250718d161a24343863f0c6a067c0cd8197197a2f745fd8505195a403464f84e1098625b2837c68d0d1208aa836c439083d41ae367873292d71a2c344863f0c6a067c0cd8197197a2fec29f85370a0a32b480684e112d51fde41087f6a0d31ccc833c0930d9e1be2832c1af03cd418e13380930e92418640e86f0975b05bc0b88173175a2e4c82fc03d00f94176345868908d6119c82dcc9f201a32b282cc6890d0e182282bc6050d69412e8258768837f06f40df8648a0ab0464171475590421d52828c65120a1414e33083bb098d414613f82b0a09f06e4012504d8666038c826475f90461d7a826c64b05020c1c158504b90461d4a824c64f050203ac15850478912129a822c1030589202640486288f6f205c3db50438d0e199c35a46d38a1613263e486d30f821322820c667207f192c342503d8a160c4c3b8c7cf0fb21dc281dc7b30f8f208c3e35039829e0c5a36ac7c30a121b543e550378a1640d631487cb102e2022819c4c70f661efe41187bea0630344253502f8d1a0c9c194902d851a08a2815c2970daf1d6c36b87bb094d1d5e40b8756a053199426450278916142a812c01f004215e2811c1c304514086332901f8206132280ec5e70a4e105c228501b890e129280cc01900420ea280bd009202b06d41145013836a09041135011855202e407a500f86d6106a806c36b08450006003800104a607a4805c2690e5620743a4432b8d1a0cc419550098d1a0caa803c25504d60d1c3a48775903a1dd2802c3d10cea0f3a801c78d2003200438341b9836e06e43244fff8cce19ac2a94ffd880601927fdc45d08f53fe64b3833114253fde40e87a89feb2d8c2828b689fd70d947f54ff387e63fc61b183d09fdf0fe41e84fed87fe01927f5c43508353fa61fc83ce839b07740e680249fcf14bc19c86a09fcb14bc3504fe38376089a3eec8210fb93f86204850e9fbf124424980249fbb06ec0fb4fdb8a6a3f6624585089faf11d41f7c3bb07dd) (ReplayFast.packedGroup 6 0x1a348ae80930de22074372915f16ee00a48b08131172a02dc0b6816f00ea01cc2128231083e41bc5e78bb7085217248b1cbd30c1e2f728b0c19522be2ddc014819917ae45640cb8bc304be0274024915d20c1420684086f0a2bf06540cc8bd722b2065c5e1825f013a01248ae80930de2207436c912f172a00ac0988052a2bb01ac0338bb722b745245bb51598d161a24233846b179e40345e55157832e012434586890d1a0b04898809d0256014c36c86db103a207c37887010dce454c046825304b230d4610906f229208bc1188b85003e01cc8aac16f02d9454e0cb812b013a066463a80490d161a248a98ba10156041c2618c6b201a31b403684670125454e0cb809d033231d4024868b0d1a44bc05b8b8502da019c0b7809308ce1184235911518d9454661a82c11775422600b809321121b1a39ec7d50e79453e344868d2122306a8a6d14d17f5450e0da9142a29b0c3c618514b884630f23c1c8110f051e463be8790a2931a24346823f0455436686c8092a2571bcc049508d861e024c84681509fef024c23e8ff70de1034e0158049013a05c402a912b01a5451e05680ab17be06545d95145871607328a1c6890d1a08ec116513fa21e069289ec049012a01cc02a913ba21a1ba289cc0af020944d6187821aa2431b04558511d891614d428551198a6a2c824fec6930d221a2c3468019008600fc4fe476b90421daa877c049013a069408290e1a15e1c9239dc8010e752fe63d8877d0ddd2f9e12490e293fb064c0b647c990421f22446c6f9012521165f4819517851ed641087b48ec709dc14b46fd84ee0c4a094c68b0d121a34094827d0dfa1d8c0ca8845186a2f0c02580a3033231d44468c21045e42740118c070846094c636806d08ce418a446c0a30d0e1a240358251111a31ec304858d20c643842358c070b5631aa446c46f04a201ac856487d845e3082422c195057a190431a876985ce07ec17047638dfa04a43b186890ed207d44b2862d0c6a1a240fd81d30d0a2fe4545914315211da65f482bd8d121a3415e8a108ec72f7c026827d17c61bf45f4825502521a2c32086350d0e1a2434680a31422211453c8a99057a418c1738541033a2fda37ec27d02521a1c346907f032e2f8c8908bdf009a094c1aa9059056616340f680a3201509f6094827c857b1a1c344913b227d09f6344827112c90846408872f20c904a609486890d1a2842094c129032e1a241088687057a27f4094827d0c8218d488c9126842308c4094906f17c2084413e8765057a066c5d78be70d16190431a8689033e2fdc09686fd223a27aa37ec04b0a7e1504085870710021bdc398809320ca02745ef831583fa2d0a13ec129057a09f43b488230ea61a2417490b30336065c5d78209168604ac44682f710fa0bce13b829482530c540948c35040a0c5415e913917d104a615e831517d206545e1804b046241bc61082110dfa301c83287330faa1c2413e876910461d4c1198b85225e2e8405582f304ee0a5409481048dfb065432086350d1207ec89a42bd862a09f43b688170ec61da4411875304f244f40ca8197178643bc60381fb18960af437e50ef832e06545e182bb21dd4506636846918f543be62582310d121a3414a8209040a2d5c61a90ef170a08cc6109133836a08b2877c09f226206545e1912f174202ac09390ef225644ca37ec195032e2f0c02582310c5a18d4344868d180e0b0c17481fd036607e45ab822d0d0a30d4898812f1842027c1198053170a1b6c897881f17421bf4055913305da2a5a89ec2b3062a1a1c346835517d10c56343868922760c5419e86410c6a1a2489e427d8c8218d4344827d067a0c5418b8279227b44f40ca913903f60b9c4e6513d84621a24346822b17c10c5619e8211062a44f48a0820903f608145a18bdf17c6012404f90650d8b1b1439551418c8218d4344914104624514149862d0c8218f431a868f0d122f8c11989cd16f20b7c01f81f103ea077c548868517f2162c54b85bf147e0ff430d51458c5a190431a8689131a27340eb82df151607d4548868517f2450e2dd8a96a28307e416f89cca27f1a244e6513d8d0e1a2489d43158d0e1a2418a913b86822a6218ac33d062944e60ca86410c6a1a2489a4315832a190431a8689062a44d617089cc862b0c5434489cd0d120bfc35e8a96862b1a1c3448a9884fb0c4c18a827d04f209dc10882f2a23b0b8c88cd11d03f241fa179d119226a065c5a182f322722de4119820717c50bce1048be703362ebc02582f2a27344e40cd8baea27300d40918065025a2f9c105820307f6449483f513597d22d5c0ca8bc3226a2e148978ba1024a06545e1804b020a1c1c400873120ca44de0fe8c06a26b08cc1038c34a23344645f48195178602740959131009208c402986d90db6207440f872b0dfa41946039133170a08cc0fc8c34a2671a2c346912f1742034c0b7816d003201f2897c68b0d1a44ba898c68b0d1a00a40158b85174244be05b817b02d94466024806b032e066c0cf8baf17ee027409581050e021c1c40e88010db21bdc049846b08ce118488c8bf0a25b111c040512b8dfa207c36d512997c217245f84ff59fea2d0a893c19b05c5449631e86350d0e1a242da8608a19b43345fe8c2703da1654617512184ca447e83f911d8d0e1a341aa81f520b1446e83782650d0e)) (q (ReplayFast.packedGroup 6 0x2bc0348101034204ac04e8049229e041c380881d0dca2e842418425088e444c5c24ba182e205cc5d08b85007a454e223807ea29f1a2c3438afaa28f0f641f183e918d6319c883c363079d42ee34986910426063c346868705660d541608be9015e04040d0812b00921a2c2a984bf020e1c0440e86d921360f6426a8c6b07be0f8c6338c712147111c241509b8256420604e8c958092016a631c68b0d0e1c4c4088705172b041c57dc4bf0aa527f60a3818c843300a45ca41eb825602741098a1f03d62f8c8a189fd17c107ae50f82190256027402491390e02207436c81eb170200a40294a1f82560274129907883d7012409591390e0e20043988701103a1b6404e86870d12287c83c805304c2001c57d81eb183f16343044b9582e601ca57dd1431861287e095809d13fb096483c49578c12311a10cc0490256086489c8701103a1b6438388010e6204ac04e80490d0e1a2483c805304a609641308007229e07ac8a4858d0c1230c210cc12b013a084c83c825304b22f8c8a48be084271a2c344868d03322e5485182130432305460f8bfd20de08bc118801f004605b4211816f181e01b409589fd013a06948778727228e20045cb86eb225e01cc5bd4219a14606640ca86930d161a1c3478689213a318c1a1821908ce11bc230846b20ba445c30485ab193a3254648860f083e43c48368435049e30ec2408c7f04660fac4ab43438d1618d4344863f00d6019c0368b7d1852445c806906d09861384615855710a10866631909d0426428c0cc8197032a012410c8c21013a04ac1a180930dea4204408800521750d0e84e86350d0e1a24346863f04c609546188c1b0c12183c2d58c2b09c2309c2ab84c315f60d0c50f5081a14604ac04e80492101086604e81970432430c024909b0125430e12d82511869086663190a3029a04a40cc8197032a012431a86870d121a3431f809d2136024c12d825d043231ec304860f0b5631c42708c6b0aae130c50f509b8426426c8514c63a13a084c8518199032e012463a8c2d013a01ac12d8c630126426e37886f5103a2044390870522a9318e84e8199185a01ac851812b0d161a243468c63194a40342118c9900420d9422f846d02da321c6588cbd02de00b41ef906d171a183c89e82331881084e8518b950332065c1098c1518ea0ae465dc1fb18b9318e343868908ca11a464c8cbd0dcf16ac3044213a1462e540cb80490d161a243468213013a301c095862d13fa307c5fe906f045e08c400f802302da108c0b78c0f00da314440f86e700e62dec8a48bff04aa418a628c7230349307e5ca89fd0c5a428c0958197180e0274024806b04b641824fec02900562dec8978b968f0f012401683eb00a918b63458689220d084e851868b0d0e1a24346909d0426023c233846f08c211ac82e91170c1216ac6488c9d192a107c21190f1025610d43078021005231fc61d816d07d608cc0b7913c842707ec0cb90a3213a27f4628878d10021c1c3c588110dea1e1c40e86d90dca0acc0a6812903320654028868f036607dc0fc862d0d0a01b42e48c630b56186c2388c1f22a630d404e82131975307e024825b013a024a4fecc210572307a316c199032a1a2c31a86890c7e4034270862c8d0b31b415c8c548c5b1a3c30d862d0c6a1a144fe86930d221a2c31e86890d1a107c211906d086a1204010824f0b1605b40ef819301c613fa628c2b32146065c024868b0d12430c84d82b9036607ec0fb8c550b1a40342118c6118a20d5c1f283c0a1371a2c3448c6d201a108c635802306ae130c84d81f6a1874274851814d0252065c86185c918420ae40fd8c1ea1870acc8518197009245742c690c318c616ac63582b903f63142631cc7b057207ec631515d836607da851cb95029a04a40cc8197032a01245d98bc317ae427404e9159176e01ac12d80930de21bd440e88110db21e2c8ae82b322ce2f3c2e490a317b9459e024868b0d1240342118bcb00460d5c1b281f7178e16348b0c3df078145760ca819917ae45640cb8bc3172a2ecc84e8bb704b60274024806b01261bdc400877b0dea20443c586f1103a1b648518bdd0d560d22851c0490d0e1a2430485ab0b1a2f2c5ed83e5214544c62ab847c972b06640cb819500922e548988bc317ae027412f915922c2457404986f510221cbc864c6890d1a41940f390c9176d45860ca819722622f0c12f809d172a190431a81e105ce01245dd883322bd41e602490b70faa1ccc0f38011000e41e2898cb9503320124344868d2262097c04e9161025642dc3ea873320ca079c8b2d0c9185942de02486e10e1242da8b0d13104be2e5402486870d12458440086f70e62079c0f6800d0b1a024c304846f20b945865ca916522c142a685481eca2c32e540ca81970c8218d40f082e70d162712898cb95032a065c320863503c20b9c0cc80490d161a1c346913118ea027409580530db21b7436f881d10222004380872522ca041408589ef015214e48b051658e4e1c1c024868b0d1a04ac082810b015214d48b0c16d02de069a8abc6f710021dea8aac0490d161a340958105034a02a48aa4b95a2ae2e52842c093210a06aa5cac197032a0124343868d1786027412f8b9522a2457c41c83411095457e0ca819917ae45648804b95832a06645eb9159032e2f0c12f809d029a04a4024868b0d12) (q (ReplayFast.packedGroup 6 0x1bb685e8ca48bff152461681af04262fdc03480490d161a2404986f30dea207c40887370f16087c2e48ca5201a108c64c835706ca16648b08c868a931a2434690908433027415e819b00921a2c343846f043215242ff806901261bd4408878b0dda20846038c0f0d56141453e482188de012403480930de220743a4819b10421a243468c21186a08ac118826890431aac034846f0d161a1c53e8b970a0a30f22ffc2bd033611bc109868717be2fa45f186ab10962e5a2a4c21908de084c03585ff17be2e5c5f1421988de027410980490d161a2410c812917be15243b28be12252024c2e4900d08461bd48748bef06ae0d944088beb0f1645822a4c21300921a24346822f2292008c0d68b7900ce00a40498bc70de216342cc881d17de1b64410421988de0274024806901261bd4408878b0bfe1bb437b88010fa61bc440e86e5057a066c344868d144a2ebc35585490a0a30a41159149046208645c54baf80d21a243468c210456452411882191709152631e86350a92151c25f85572286309c61583f7163316c41ea4a2588de0274024806901261bd4408878b0bfe1bb437b88010fa60af40cd863d0c6a0ecc2dc8a25180e303c35585050ab2151a512c46f009201a404986f510221cbc344868d0b32432c3458687184230a43558505162d1bb6024868b0d121a34203842300460d5c1b2822f18462ff451291168bff11bc04e804900d2024c37b88010ef61bd4408872f0de2207437282bd03361a2c34486ed201a107c21184250bfe0d94238906d175e2c645c4817322292ebe0348c0b16f600b40b98074963301242cc90c6944b16648b045ff857a1a24345819b08de012403480930dee20043bd86ed083e109480686f1103a1ea42ff8c7118d6155c1f184768ddb1a2c34386890bfe1bb463645ff8d560c3c1a345fb8b92289215ec26703d6084c0248baf17662f5c03485ff22b217ec5db8b1917ba098415e8bc7013e02548ad8bba963307ac1098baf04ce2f5c344868d0bf62edc5d9822b22b217fc03480490d0e18242c68b19178e094c1388bba978f41a40f445fb83d6099c5eb9159176617fc1098baf00d20124343868904b217ec5ee86090b1a07a439987d50df2024c58cc09f01422eec3078bd28bf707ac5d9825904ce2f5c8ac8213175e1a2c34386890bf62f3c376c5050b922c622fdc5ff00921a2c344900d08462f2c1ab83650b322f1c1ef83c10f1e1f5439981e8868b117404942bd8b262f6a133c1eb033a2ecc2ff8213175e01a40cf8bc304be0274320863505ce012434586870d12099c0f4858d057a18245dd8bdd0b322f2c8068bcf08d2024c37886f3103a207c3728737068a2edc18785c9043d0af62ff8213175e01a404e8bc300920af45ca8bdd0bf62e5a2ffc6890d1a06b40d7822f176d099e02481eb033a067c5e18213175e2ecc04e826704be1cac40e87490bfe09b48a845ff833a07ac04e8213175e01a45d9819f1786097c02487330faa1be4049872f10221de439c86ed0d1618f431a86870d120d145db81af061e0d1c10f85ff17ba182430785b517a6403422e8bce868b084c0ce8baf00d20274344868d04564524118821916ed099e034825f0d161a2434690c90e661cac39787d5103a204437c87490ef2024c1a2830f176e08bc11580230462108c1338bcf177611a422e916298c7455c04946c58d0e1a24304858d0d8a07b25cbc2610092027c8804b9584a61a1c34486090b1a1b140f4482187a20f6402b48079042201c314470784a6096461a8c210e0309c4115425d8d161a1c34689c514fa0d0450441eb8d0e1a345ca9075172e2e540f5819f182a18b488190f504262f7c095809d009244e487787010e0e05cc40e880116f61c8437b91490356024c5fe855704ba30443078c18972f2e540cf81eb182a440c095809d0202012431e86350d0e1a3c34490c520fe182460b861b0b6a318c02d80530f0e0f6401380290056302c5bd8b97088e0d8c25d83a898c71b6436e881d10221c04392810703561a2c34385350a7242cc46641eba18207aa5cac12b04262e546318a1f21762fa461a80af21de05bc0b98be7170942ee5ca8c630256027412f907898c72e540808213034204ac0248bdf180e02bc89c8c6321de1c145bd816f02e220445cb877920be090c5fe825b17430c3c1a24b958202084c0d0812b172a2f7c60382b918c62dec5d0816f02e22e5c82f824304262f7c6038bfd061e300c346888f0d1a1a1c50a83090d7a284a633d10d0e992e866318b7b04262f7c095809d00921a2434681a517421c9c19f830f10022ff43a7822b229208c41338bfe98c7084c5ef80690256027402486890d1a05cc0d28ba10e4e0c3c4008bfd0dd608ac118802900e52e86057806918c605425cad0bb04260b045f4806910fa0274080804917422e546389147004e00a40168b8518ce01f403f8be7046210f48a88c6d04a61174831514784262fa4057806902560274024868b0d12015436c881d0d861c0400b810706ae12fc2118c6d06b60d846338c6b22270fd41e74b959742084c5f480af02020684095809d00921a2c343911300aa1b6440e87011729444e0138029005a2e148a98c6690fb1a2434681ad035e21f25d0c10104260684345868707b2444c6388ba118ce0f7c63584d50aa5444e1f1914709aa31aa5d0c21317d2) (ReplayFast.packedGroup 6 0x430e0249060a18311941358c6aa17742ec5ee50bf87ee186a2ffd0c30bfe306a85ec3b30b5d42ee2e48bb6a17330c42cc8bfca167097c5fe50aba11e1b625ebc09317ae1bc2854cc070d921a2c31e86350d1216e46358599162941d616f825ca0db166c834c8070fd141763558599162d3266347861a944f1a2c343868d061e1aac51345fb8d161a243468c99185a32f4806830f0bf6329282dd0e103552e4634586870d1a2e445134cbba152024a64ec25920c91b760b986dc8f33207c3cc46ed8d161a24230845d0dd9323602480930de2207436c8057000e2f1a643c42508f12e165c29149184131fe04990ab020d30ee04986f10dea207440886d90f1630ec1df4c7b8d161a242114c678582311e2e489b6988b0fa423b4bf780d22fda61dc00900ad30be25f910498470b0483c4c0b84aa097c5ff4bf7815e0b048824a2b8b2228aa5f7c59914551b263648c7a97d700a403b4bdb995a18f431a86870d1a16e48768a2c97af20745d7c7a908f10af611982bc975b1f543a8826c85b70b6c2da4b978d1a1a2411780230d16108a5c8ca1d0a72288a5c4cc2d16fa30ac282906d1851016e04e805a945f0fdc24146fb8df6024a316c30f0d0e1a24346862c944b2f5c2828bce92af32f4282868b0d12416a481c68b0d1231ac63a900d0a0a31b2472d1170a0a30b2410c6910d161a3c344807d01060074020842308a11cde34786128e57024c378881d0db2015a383c4bb027a14020f5c0490256041a02dc1eb03f2016a373c12922522fea36ec68b0d0e1aac282894084cf155c7fb4213a21a1eb202dc1eb04260124343868900b62f8c1338c350336067c83f8bbb18821824135812b015e16346228c3b07ca11ac261810720060f0a133c1eb213a016c60d821317c61a4c348868b0d1e1a24346830f04ce42fc623826b0c36311461d83e508ca30f420f906d0902063c5c081731205099e0f5909d00b6306c1098be3061e1a2c34386890d1a099c61d900d187a09ac623862d8b921a9c517426b8d0e1a243734267842607ac84e876500b6306c12d804901261bd4408878b0d161a2462283e504ce0f041ab83612295099e34386890b1a16444ab421b825643ba02dc68f00b6185210ccc75033a2f0a02dc26700b607ac09a862d033a32ea02dc21b04d608cc118868f03d6186c34386890c1216ac109909d0eca012436e805b193a08645c8846520da32a236ec26b04a21b74408874d04d918b6095813503f62efa02dc04900b61e1c02983e518fe009c8968b8884d707ac34386890c1216ac133909d00a230b40cf819d0bfe2edc1368c672245086e34781eb0c361a1c34486090b56099c109909d0eca01243498707049e41b410d8c2d184e30a40cf84650bfe418a10dc68f03d6186c349909d0e0e093c83686870d1218242d5826704261d9402482510c5a067c10d8bef04d62fc2316c1eb0d0e1a2430485ab042642743b2804919323294135c46520c5086e128868f03d6186c349909d0e0e093c83686870d1218242d5826704261d94024868b0d1a18b4187906304d62824508874d0e96102c408881f1952324436e873707ca086c00380568e0f07ac34386890c12099c84e868d223617fc316895512d20d040fa89528c5b07ac34386890c1216ac0248c7518f231ac0ce83e5178609a4095875100b61f5437042bd861e2552133c1eb213a084c34986910d161a1c347868904ce1184237846708d60af482e91170c1216ac30d8c91193a107c8368feb21e212040c7824f18fe05cc11983eb11c9099e10981eb213a1d940248267220217fe86182551841099e88f81ea843342746178251220107ae109804904ce17fc0f58bdf182a18b4034809d01261bc440e8749043209b45ff421983d602741098bdf00d217fc0248267182a18b404986f1103a1ea410c860f182e30442ab83ed08f907ae2ff86870d120864304858d04ce084c024868d03d62fdc034809d0e561f4c6208b95035a06bc38347d38d121a1c304868b0c7a18d430785b51962403422e8ca48e57024c37a88110e5e1a243468bc7218e4592383c22f185907ae2ff86870d120864304858d04260124345868d03d6027415e86cd045e008c0d68423178e01b45f846cd8eca2f840d78bc6857b1a2c344846708d642e20f5c06903d617fc3438689043218242c680490d1618f431a868d013a16d41d9900d057a06b40088007035e08bc88b84670a0a024c37886f30dea1bdc40e881f1022200436c87110e5e1f4c029815702a607b41a081a30a8d0af65e381e908c2119c3958ca3103a183c3a4826d187907ae2ff86870d120864304858d057a066c13381eb0092211443e8c7500d202745e3868b0d12119c2358c6d201a31aa2ffc689057a066c34685ff04be1c1a2ffc689057a066c3468c0704b609545fe870117fd086615e819b043215262a4826104c6301a2a4cc1904be31ea10cc09d057a066c133821300921a2c344868d043230645fd8c7b197a417403480930dea20443978549186208bc01181ad084632b428281e7056609722a4c21317f601a4024905d01261bcc40f87370e221a2c344830f035e086c1188bad02a2055400980050a0a32b4806841f0846327c212836521ba32345c983df20da1b3465b4219813a0af40cd826704261a2c3448219182a31d45fb8549185a0c3c2ff846908da)))) (q (q (ReplayFast.packedGroup 6 0x87c20580a3012518b6320863505ce1a345ff91510dba2e022fdcc0b18362ff45db804d01460b0436245498d261a3c127805b169617ec5a7413f84321a3c2a4830f0c3604fc60a85050dcd15265fe813f0a9117ee02d868d057a2ce22dcc6f7012504fe0268219181601a4344868d0bf618b409f830f0b721b9c28280a31422102c04986f710021dec5d082b7041231722dccc410a0a08242dc413f806a01bc2388c0b00d2190431a8c1b185a2e24051825d08ce16e404982b305ce1bd409f881100ca1cbc1fc90cc8c5b1a4c348868f0d1a093c0c7862d061e1b343738505057a2e32373c68b0d1a2822366c68b0d1a2e0462081730a0a241a316c68b16fa30b40b98505122517ee02d868b0d1a2d2c7fa830f141116e6320863520e915263458c2d185614142ab8a7284331a24346821917d2152438086e68a932f7c12f804d17e201b434386890d1a183c3048bf30b1a11742a49149045e2de40d6862c8a932fc43078bf308ba1a1c34486090b1a2f7c052825f009a1b3210cc05b0c7a18d4344868d00d208642dc8b57180e013443e85fb0a921b248a0873718422e1411780230b6231e47f785930c5a31c239bc5b90bf61b246038c6d00b62d5c10c86410c7a18d434485c90e6e0b9c5e185b118f2082c2c990f318951cde3648c0707661a2c31e86350d12067448185b118f2164c58a462d81362f1a2fdc5b918da183c638845d0d121a1c304858d00d21a3486e8701180e21f402690b3178d16e632086350b7217ec607862d05ce2f3c16087a9195a18f431a86870d121a3418789bb136e17e42d889b48c5b16e42fd8cad00b62d8c3498691033a208465286ab0c5a0c3c61491491716063c105817318aa23ca316c05b16c61a1c34689bb041631522fdd1430c5a190431a85fb05ce16e410c863d18ce1cdc1fc85b10de713541ea46dd82e623c2316c6410c6a17ec17385b904320ecc31e86890d1a18b411780230e6e1b742d88fee8dbb016c3458687168e2d045b78ff516d20b044f7462d8c5a0c3c51286f28c5b30c45fe8bb7058242e22fdc5b904320ecc344868d033a18b437683f921aa1b7400d8035045e17ea36ec63d0c6a019408b8b188bf71a2c34686dd061e23942fd8a271726241a472c6890d1a14144ab8b8d0b9205cc48446f38d161a2434689b7136217244ab46dd98622df436e8c2c8ddb016c349869116de3fd45b48a27169645240c786dd167118b60ce85b904320ecc34986910d1e1bb4410862d2292115c0c790c90de518b6472862d0a0a289c65b48218c8218d487846ed80b61a2c3438b6f1fea2da45b286ab0aae2c3a2dcc21900d21a1c344860f0c1216342dc8c0f1952013412f86ed179e0b043d481af03de1cbc408877917411ea6344868d0e0230a2376cca3076606748748ca50dda024c378881d0f5244c41ec83e719021f4e1b1871189ba0f3a2dcc6890d1a1c042dc46f384ba23f40a788f28b73190431a85b905ce1a1c34486090b1a183c03490b30fa626bc18789e91766304402580af08ba029404986f3103e1c440a8816f04e220824f4c05b13d20b0415b8b4104162efa4f4c1af009a1a1c34486090b1a183c345868d136e26c40f7840b0e661f5437c8093040e432a4d7c06918562ff45db845d014a241602682c119751f4e34986910d1e1a3422b818f0fa60c3c47e89af058230444828b7a935f1a345e9890516ed1f4e6158bfd16fa2edc2148173058223d22dcc6890d1a1c040ce860f04320ecc03490b30b7223948628c15035e01340ce86870d1218242c6860f0fa643bc65848e58d161a1c3468c2b11ca30b42ab89e7161e0d04511490582e610a4482493d80b61a2c3468ff516d243d45b248fd8d161a2434689b7136210244d745b9833a190431a811f05be082c02d8ff516d22d2c1878b908433449447e8c6d0d9208642e491431841086610c8bc30c8218d41738c07224a1b24635859900b62d5c31e85b90d1227d210ccc07224a1b2463585990c6a18f42dc86930d221a2c08082190a0a42a42e48c21170a45240b9818f127923f631a91250c7a16e432088fd181e32b48768c47224a32b487686350c7a16e434986910d161a1c0ce8ca50d562f6c58b830f029e30a44a59149031d23f689286350c822fbc17388fd228618d431e85b90d121a346138bcb181a2ff460b830f0b9228aa47ec6350c7a16e434986910d161a3460c8bdd193e0b0465f8595136a27a48a6814f2292063c47e4bef8c6a449431e85b90c8206745f7820b05be09742828c1518ba0adc65e4c4785ce2f3c16089ca97970b045e5830f176d309e344868d184e0c3c6234c6780b62d2c1878c66997b1a1c2828cbd21ee445a5f7c6350c7a16e402d868b0d0e2d1c5b78b5f1fea41745b44a2584ba141451282c1182927d688a89f497971a2434682c117962f7485d8bee98cf016c344868d168e2d046338b6ea1731a2c3438c2d11ca27be35589ee984f30c431e86350d0e309c2dc90b9222f1a9c4fc51158576082c625510397660adc5df4b9382e62e4a65bccbd220632da316c62d1979440e345868d061e43d62ab8a22842308443bc50f184160b7a877c0a5178d43a60528ca2a1bb029463850cb80b602945b250b3a166096c12c8c06a16742cc61050c98566016c12e8ff5041631542828c15056e317262acc0f056e3152862c50504b9) (q (ReplayFast.packedGroup 6 0x5a366c09d00921b323bcc049013e04c401581710d991d960268c9c8ea302bc082c04b02091d0e02091528e771a1c82b4739865e412239bc0432021177634485dc8d771a1c35d46b98d0e1ae235ac6870d690c9e34683268d671a1c35946b78d0e1ada28ec68b0a39178634485e08a3f1a2c28f45218d16148228dc68b0a35162e326858a897b193c25e45df8d12177a2edc6890bb50ac632882b0865b1a3419643298d1a0ca2192c68d0649148e34585228213101c084473380b64422397c36b079d1c5602d8b688e1f016c5b1470580b62d4a380c05b169d1be602d8b4a8def016c5a346f580b62d02378c05b16711bb602d8b428dcf016c5ab46dd80b62db2125c24b0d410876128806b04391b3689f80528d9301a4056817102a11b162ba80248d1f179c350468590061d0a2ffc25504d917262f1861a831717c4350418983161a7c0c4421f80d60c3c10f81508a8343840d2453d8a7e14f4631834a843f150410f45498c061ae22a0c73b0e29084612f804d04222e821a2c253013e04bc18ac2bb20f1097612f830f20ca0d2c39788110ef1042604981970126042484142198efa1e72084c0930c6a1904893820b021104fe240845082130acc0848093033e016c34586891fea29e2084d143021104a640e870e8213082c02d8b47169609642e4813f16dd024e02d809316c607f40498219187a1b1460786410c6a04240ca82e10d0e2f3c3428c6d13a21a344d688330096095412e814d0252028c18a8c2920de08c485685410332329218ad065042a402a049c1090c8218d40ca86c505c208642ff8093189630d489b814d108a012c03681290d161a3415d8253138a26b420590ad046208548378c208127042410c85ff03fa04240a686410c6a065436282e10252086412e840b0bfe01b4344868d062a0d14605854903321b24366868f21221a340519063012626b437a821510222e64382827c8d1f0424348868f225e115c22c81450bf51b363438c410d522742364c1951776028c8af46c582120864362805b04122d8a362c2090bff01b40a68129032a016c320863516ae2d3c5a082550096028c2ff906f213a08c41739063081609722ffc06d032a016c5a780a31682012c2ff8b3d015604940cc8b6908ce024c37886f5103a204439087050356041408382b30a6a09722ffc05b16962d3c34986870d1e44bc59c824f046606644b486a916d109f6055812502090866084814d00b6086413e820116ae086484e805b16c62d2c2ff85c916dd18b601083ae8bff01b484e86870d1209ac3078c1f0d990d162ff9102843304240ca8315029a04a402d8219108a2d5c6368c070416312c15d914300da301c8598c2120ca172439986c90faa183c37c8c7121ba0d122a4c54904b908660848207043115262048549137e17fe15c82c1180515265d98bbf056e26fa18ac04b009a2eca10cc14d0252065402d8b4716c62d0412f82c1027e2dbc2e49143169504fe036804d00b61a24346860f16ca432c22e80930dea2044397813f03de06b40d7822f169504fe3438689183d0426084813f00b60c5209fc109213a1d9410c813f18da41fc61a80a3213a17fc13590c10a9231aa09fc10900b604fc0fe8b62827f042410c81fd027d15260279100827f427402d868b0d121a345a58549061e04fc1358a11141232645af840914062db4240844714020f745ad42198212016c362810900b618b410c81090402427409f42198212016c36281090d0e1a2410c86090b1a09ac307909d0eca1a2c36e8c29194643a46488ca904b6013c22f83e101261bd4408878b15f60f0a36ec1090d0e1a24304858d04d6183c84e876504021b3602d8b4b21962d945af8b6d04b61174027836107c2434210cc10900b60864362c20116ad0866084805b043218b61008b628433042410c82010dd90866084909d0c1e080402d8b4b061e24f2084c10917be01345f8806d04322fa46058be3014618b45fd8469220118b60518be917be0134094862d0816097415986c48c5b01b4051804d220117ee01d8fec8213042410c907f186a301c43e862c82130864084907e83d301340f442bd8d7e247a09fc05b0d121a345b78b4b0b920c3c5084109827e1a34344822f035a086408482bd181d042610c868f0d1204fc346822b045e06b401182310c7a18d434386090bf6067408486cd0c3616d426a8fe88d9b016c5a3862d814601345ca41098b1a06b4011801b1816016c31e86350d1e2d3c5ff8bbb22a2013405781ef0c3616d439983f91fd21f5403284bf0e12048c08445fb8046006c60580690c7a18d434781a10c5a17ec30d85b507f23fa408b80648bf7016c5b484670bf518b6011805b0c7a18d43478b4f1882141430d85b504ba047c7f445fb80b62d1c051804d20c504fe10c813f181e30a40d782bd809a30f40518b94827f1a2434386090b1a086460580690c8218f431a868f0d1a04fc0ce82e704ba0af42fd830f0c5a00d430d85b507f2019409186dd0d9a028c5d9826d009628443a8840b20cd1b3618780690d991b766058bff1776454402690c720f644e2316c05b0d1a2d1c5a082c1135917ee0ce85fa857b1a4c10c86410c6a1a1c3448609027e0674173825d0b1a302c03486910d1e1a34127818f0bf60c3c31686cd057a2dea366c04d218e06bc02687330e5e1f5440886f90e72) (ReplayFast.packedGroup 6 0x45563f08758a2a709d40658296a2a309d414b50ff9c9e0b0476f4c45988a43fa8a7c5610b01453620485caa29717dc8a4c561042a17328a3c4090a1137666ec81731ab141163329044a2871d6c8a0c7bb213944fe2b082150812174289ec489019e40aa89cc297226f1d743de51358a661ada898c7eb0edd44be3f0857e9d6308540a78eb0986300a42328c3099471224651876ca24712542a585229b1b448c6c65129885612aa892c4950a4137be0bb81711b2936366f781771b19448e0b881731ac91b4636883bea23f19c435b51178f0e41dc082511580820202311c61d0c46131a889c1c103861922884c64903864022881c081067201fa880c0af18fd43de20e84230a4e03fa87ac06d08ce1e5a879c25f21a543c611f8080a1df08ec876c1b5044d43a66d9802f1c19439e01c8064a1cb125465450e18ac2161286ec429084e359a60ccc19077d4356282840ca1a3010c07d50cd8b5607da865d09f0dd601d2864d13b00e5431e05580af1ab5112e22585ef0101431636386da98ff012c63f50c1808e009285dc5710cee192285cc46d0b220f02858d0b1021542d613f8337056142ce1918226a15b14bc03d8192860f0c1c15850a98abe160284ec487094d42363ea87daa107157c872507f81c60ac283cc66d207d03fe24a851c81f303fc00c80f8a0eb0dac1e850698afe419e3ec87f8876317ac30d43a7874e00741d85065808210f482ec3650751415e13a90498eba0a52808c6250afd402e3da87dd0afe188c2524ffd891e12f27fac16303213fbe33c84e09fdb1edc2564fcd8c86162c023836707511cfe3eb873e997f412c3b14cbd8cf204641704cbb8f6e1db265bc5690bb532c629384170a3532b62948ca982c61472652c7cb19471edc2534c9f81de12f2408c56d10213276247851a99330cc43504c9182ba1472640c67118f3065c35b4c7181a205e2636c2230bb931ae87c831698cf088c1924c638f461f3262ec277062d3156036806b18a315842e84c4b8912143a623c04d0f1e433c83590d3001a07a2622c06d08d21e5a620c5270a4130f61b191128b3b41a42ce4c35808201fa1a5c30f069530c61b083e518570f04614d0ab00ad309e85086e4984300b404f83eb00ad307e2b785da983700b41ef83c1183342ac02a4c17806a01fa60ac2b902093046160810496d317945b44c0f84920202606c029181705cc03a46c58aee1b12603cc0708c211ac7dd4c079f9a117c7de4bff804202e405d83d70b42169c3244bfd8af219225fdc60d0d412fde34e861297e714b43504bef89ba0fdc09083cf17d70b2c1698be986de0db43244be380d6096c8464bdf92d607a25eec44f07512f6e1fb83d497a71f7c5e7c7cb0a112f2e3428234978f14d40d34bc38f4a1d6a5dfc4dd02412eee1fd8064976711843cb4ba180520fa42168055173344ec03a4b95808602d4156813b01e92e4e2f385e09723178c3504b8d8ad2162a5c4c5e30c06177a308c6110d412e162af8584970302540148052920f140c0ab424d97ce09344834151861e05425bdd09918a12d3e5a786ea96f30d641df4b778bda1a825b7c1a700ea43ac3914b6d889e0eb25b4c5690bc12d9637f86e896c70aec3a8907b03d92d7e2f185e096b7443c0d34b5784ee0c425a9c42d00e92d3e39381a4969706143504b47830e112403f4b4389aa0f3a5a0c36307512cf601183aa9673192c3504b198f2e421a58ac01f03bd2c3e274830a95f700d47fe4a2b8d3a186a513c36307ad28961868150944714ac35049f58372077a4f7c05713d325ac3b249bba21a015a4dbc6510c960c2a4dac6cb0ea526be2ca83590781255e33886b2927b120430d490985761d9483d8750920f06140c386a09207131c47ec7c50f1523c68868c9491cb0d8c1d6487d82e204c401586cc908b05bc86b482190421b82411d07700a520868528268889f0da41b38648849b00fc126844f0101092e126824a903f014c83b8750903b1d7c3a94817837219240ef88118ad60092407c12b0ea10b9626e83d485bb0b7431d82e4901b019c85a480b809a2f1a404c04d19751b3e02786ce843f096c10f425d809a0972402c06b2269200e0508c449003118489843438a660d0a3fdc25f17ed034e05680d28feb019c89e47f380ce2faa3f8c05b1fe9015e024805680a7012402940598092016202ac04900a90546034815083cf01340f3407780ce01da0a9c06902a5055e03481568783013c1e0407380ce01ca207c06d081d0efe02783be878b013c1e243c3809e0f0a0aac06902a907be02681ee83db01340f6410d80960432083c04b020d042e025810a881b01b4206407580ce01d2208c06d0821152634385488fbf205c40447c3902e1f0a3ecc8170fbd005e40880168dff204437f4797903a439a361c81d0d851dfe40e87968ee71dfc3b9475d8efe1d723a3c77f0e8d1c7e3bf871e8f9f1f643e747c58fb21f123ddc7d90f751e963ec87a48f2b1f643ca471d8fb21c723f5c8030ff51f9e40187ea8f47200c3d1479390061e4a3f0c8030fc11b2e41186ca8faf208c3fa47d590461f9a3bec77d0fe51ec63be87d68f531df43d847858efa1e123cec7d50fe11d9e3ea87668e4f200439346c7903e1b1a3c0c81f0f0118a640786288f172034314477b901618a2365c8050c51005e36580168d8f1b1c00b46c38d86))) (q (ReplayFast.packedGroup 6 0x49d61769150a4e712041ca8404a4e309c449e526f8c121852858c04b216149b606780d110bd49ae1be90e0a4d30d0487d526783462272932d2010959498e3608a60a12305a4848424184821a82930c6bf13214976889822ea4b3199c35b524b816e03f28d0c68d23412fbe0a18bee96df025c5b751b1814246c28bcc37b22f143ce02690f28697096c1a5523d8c8a492a90ac471247947c61f291f0a2fb149c8be518f8c9e463a5a9c09b16a524f62f6893c9743026c5d0480584b62012400c0a510010d0e0808342a3c3028c2ff40d38262034a3fac0290fe92136292884c982b117460a507f866e41fa872c02f24292fc629791e097c314a4872427d809609f23f9c0950fe52e5e034806d17e201ac5cb8be0a4a31a2c346816d00421a242118197012532de2f28cb6a30f038c8c34b47807a2d1a811c5d7204520be2f1882e9bfb00fc0ef482f9bfa20bc033806d0bde01ac80a8da0a49f107c20e848f1e7f0d9425e4ca9883e10740118371195208b2417c82f084a49642f7882f084a17ac20e802303bd37f6927925d0bde20bc2128081007a00d4041816f010e000c036806b24a23cfc6898dfd0262014c92fc6df0e4e15640d3525d905e10942f7925b8102496600e841ca4ab1a7434d81630a3a191c804525380d201ac62e524fa49e494c92a5257807e020292ac06900da01ac0cc8eaaa4a717bc927925300ce01b403481991b25494e4179251884a020400d8228a49f20bc2f7842500d2019c035841d083e008c00e8519045202046c44c5589aa30f2427c63b064921360b1923a905f17ac41785ed109920be2f685ef00ce01ac41785e3109e08dc39f8c54a49b0a1c16f524b864e0cb41989022a49319142da5247825616da922d07700a930ae140832f064d1b3e61586cea487152c07f5241808603f291fc37f21c148f61f1920495f7050457d4541825a02bc0b980970a8148ee247851ca473192422792378ae6009260ac35b084e10322a0c541182948d62f38575082a176a6ffcdff040e33527fbc255014e3fda919c04100f9422603480af211148c62978192a45f193c3258500a45b14ac25e522b8c6218ac2705229891212925b7c02f16dd489e30085b2a44b138427b5223814631fa910c0a31a39487e033806d1b354876281840ca4370f7c7db41e3884a0ea200bc02f00ce02ac90a80970dd21b9485780170f2e078c08252198986041a902d20507d20fac7e2521787d631f290ac177012e01d2909c67905cd1bfe06a86ff0e252dbe0bb8b6e96cb00bc04b8b64a42314ac1cf84bd0c86162a907c59504a6028c62383c5001e00548d7520d8a56123425e520984a64822905c3db19d547c61f091f0a413096468752078db2014a902cfab07da3eba901c5eb22f515162a287b10e1547d68fa8cd8a4031ef43ae829ca3ff191c31d84e0a1bf096486f51fd8b6e3c528fdc5ef0d4147e6084870e999735342158ccaa3ef1d548a851f587da38928f9c6cb102547c61ee8d3ca3df03dc7f2c6511fc9308e095881e8b6f097c61145b38b6e18dc2d95061805241828f6c12b1cd53d061ef8f6c9e533ca41198f4096cb05dc5b251eb82ee05c46c851e98c4e188426351e78c9a4562411c02b0156208c0f551e5882e176a8f1c2c104be42c28f0c5f500f6116a8efc361081933468ef8cc102e633428efc17702e2330a5b2c07516ca03528eec5ed0bc610728edd1cf1a4547662af91b4a3af431402a51d585fe41e2615c015000e30aa8e9c5632369471e19991c6a3a317ac2c551cf87c60fa47b451cd87c60f846ab45f38be61a8260dc359183526d64da8294a2d345a485451cb8f020e02667c12d199d338e0928ce2a0f704d409581311bbd04360f7907b02194726675812519b53c7e7ea8f1d1e26164478f4fd59faa3f242c98fca9fab16542cc8fd4a15b0ce485651c78a52058c0c651c58eaa0a5a8e1c12b0262378a8e0c32f0d413f9619b8fe4a37f14a435051bd819e46cc8ddd1370ec546e61849040a36f159c2da51b58cc223f482951b3819e42728d8c6df0f1a0f8c1df800900a946be129880a8d9f1b3c0f451ad86620c9a4ddc9bb0f5946ae01a8064a35310f48d3c36508354696056817502a5468e33986b4a34301f4040919f86663f928cec0af0219466e025888ca333125c8cbc3730c91465628c900e837706ec11451938c9226662ea8373083924be3f587cc91db1f5c3a9487990f222dc43080cf125d22de06580d1116d21e643c88ed019a2662434c86900e2215281bc279029e40da8c8c6050cde1aca8c7c48d231b19e4324429986fa12b43dc87bd0fc21d742c286250531462e1be91898ac215fa8c3c2f92169461624a851b20ea13828c1c37b0b8215fa8c0c69d0d36063c0c6917f807a02028bec41708b145ee2b3858aa2f316f42af857f085e1e943f151778b16011c82e50118eae1f648088296a0d3158483485caa2eb15843ed87d70b9545ce19c85f500f6093a8b8c38b073a0092316c0190c5902160208084a2df33fc77a83df1ded45b62b0916b8b0245a682487e497bf2f7c02b473b8cde1cea8b3c33d0d694596335903e9afb45946c184271af94596214842b1d09458e334903e9e0f3d8c73d82bb1e0d38d61b0908899bf38d409a8cdea2c31e2c8afc7bb0949456e3dd878aa2b317ac3504ded9bda05cc6b151578b02) (q (ReplayFast.packedGroup 6 0x2bca4b2c5eb12c94a762f592ee86031b0453f4017809a005a120c301048217b420f5295a0e643828cfc0cf094d402e244837d094931c6346919e957b2af435f8aae9663011c1d64b1d86fe402a120c3010482259695784228483090418087a7084509061808241083d10c6335864886030c0434a869b0bd617b42188b1d25ba25948c8898114c2296c52e89c10b7609d41769168963b10c49434acf898635ba218c43106021a6c83349658d1a199c92c86b3083a26641b8851d064219224a7c20f18a110c618085ed0bde101c638894f123617b434d898d12ca2c742188ace963b17ac59886bf163925962f78964929f0c042f785ed18e2101c93e931126260dfc91f92e10fc61f943d287bb0eba10bc93a894f0d7e24524a7d29d129e251c23a84f5124d253e94a894ea6270c042f5928ca6230c0498886bf0bda292a988c5ed14a54b8606892e121c14c3e33587a0a4ab15fc7f6cfed0fc531c634d8ca924a90c0663885270602419e0b483510a3a18e435b473f8ac2172c833873ea61b121c53752a58ac64a92980c2050c350c6692183190d6d4bae13a92a58cc61b2a180c301250d0c7e13a8294860331c418f830126160ccc29381630a3a191c80b529f8c8a405a40bc67705c50c06346831f18e2149c28a92eb102e1934203927d0d4a49dc35080d1254a1afc18084950cd603fc81f831d05d219242b38a8125da4a7c3fc43018d7e1a949408301090e271c98084a6a0f341e43de52a58d4a49f40688a87261a13b4952530d8d4a4a04180909d13a24c063de827520f31d7414d4301a0f20c0427c4817872a12042c586450c9a0e5422d858b0c8618dc01f8816a5d731c4293930125d64c2e15e8914a5d71a34199816325d51cfe2b090e106ee116c309861b00de17dc13285cb0e7e08e2980d27718e249f494692ff01a2101c352930126130a6c13a930793a24c1635f89c6a6070df425653018ac21d643f585cb0bee1f84870837d26021afc97d8a38a6031d643ad87e10f76438484e837d250213a452152ffa3aa1a9289cd13923654bf62e0918aa5f7120430952f98cce1aca218c37f00e210c297bc2e920814bd61a886b8a5e71acc2fb85ca8c2f11c42fb8616a5e309d41768294a32f0dc48cb4c71a5de0c7c20e87a7804600740ef47a185d240fa38fd2f1052d10c606884310f421e9c3db871f095631c4242814d0a394bc67f6875aa5df4abc20e52ed8ac617e42e552eb8a3a2b6631886a0959f2b3c35f8ad8a59b09d414d4b3396661afc58f527b807e01fa18fc331048249ec18f841d003a01fc96652e9923a4b9e360891485870b0c40e9150a5cb455414d52e18fc61f943ae87bb24eb0a6c31384aa9fdb1eec256431f84820cc47f69283063e4a1a7f6c24124f60cc47f6831f25c249dc107840724fa4a3462887f90f6e49d4203820f251a31443fc87d9247e292a96fc3730af149d635f891f14a603441bf84ac9fdb4b8c7f6824125be49ec203820f0d4a4afc96e9275123a034454989cf0ac609d42e887f90eae0a6a93ac6c1150224544e3856301a249d447685d09fdb083c120927b080e1a948c892dd1fda4b8e54b90118d822a0a7f6d2bf202229447f680d11239404636092bf14fe24544e38a81149631441bf80d105da16ec80887f89fdb2a34628837f1fda1fe2970d2df047649ba96fc5670b16464e1b2841c8a2b12740b5851c863f1a34325866724b22ce4359831f0a2a464a96ec34f25b719cc35b52d984e2186a96bc37f20354b5633a85aea5a70dac20e527b8a52058c93d52d18c12184a120c24106624b4412092d306a20cc43468b390d494b4e19883250c663264968c43f2599213e42786b6a59f29f47ed8a70a59b09c412752cb8d7e212a64cc68d19314b0634386710c914ace7ed8a6ea51f037c01252678a7e142279fc02501ea3cfa48bd267122d2bbe29c8aee993f14ac1d08c9e8b9f02dc07a42418482173c95992ac8ee31dc418b45cfa55a173c943928f2507498c52c45cf841e4b0494192770b9e1a9635292c98d8240c635e8a868d4b2a6c35f8a848b9f101c3529281090e4b24543891514e6173c81852c98d7e247c53e80d120751a9627692c7150e29cc9368489094e173e3dc87b30fd61f1c2e786a50a114b1e35f92c5923e4a960d188a4a507083c203928f23224b0c32986710ce64a9436089c714ce2a0c5408275090e158c94152a5952e29ec5498a8514de273c24492a4a5870d4435b52c1a4fa4a3c95fc98f257b1b044c352bb8042007407d52b985da272295bc0c9052d4ad624b8024a56701ec19c852f02b6063a825d04b16ad4ac63dd87e2a55f0dcc1b2858aa55b08bc0118422a5570e548bd52a986ee162a953c19505c14a967ed82750ac640d281dcfdb20764272951c34d05c14a8633485aea53f1d5c14e4adb8a6e14e456d529d81a2033c432528f8c96108c1b88373251d4a6e012828f2533126432452978912312c81d84a495ef14fc57b52958d7a247a949c499023a3fba948c0d1019e2162947c6670d1a192418f86b6a51b2a3c35f8a7ea517285435f8a0a98bb3174944d04b05e54a1e52c92858d7e298a941c7df0ff21742940ca7124ff1afc533527da4c2261a848c37d2035090684885270482147293bd2771505090631885270d16090293dc51d0c621a2c64c5279808e116a93bc6bf1531) (ReplayFast.packedGroup 6 0x1fac4a79008a6d74dac2a78cac9657122c5954bc38d1a4ce4804801f17854db60b1835118552cae29a8b2b22394d263e387daa68f186c996c207080945165f483d69787008c24f911295cb0dfc8af496595ca1a945728bc3265a4d24199868d24ee4a1c9a3852914e612245258409228a4db40a68fe10f9a1fac94b837726e6480c4b2536da28a0ccc80b863b274a40fa8a2cae524ee2f0c3468333268e14a4539932d149647549a492870bd64514977936d029a05fc27a848908123f843e587cd0f6e1fac93e935127624e8c253856727594ec681f8e090cd24eb6067896511a54db69b690170c764e869d1903e95cb4e840eb8ae4a05709d4244902aa7434e8482093a58bd64cb410293978906186a9c5c18d25ab063c8acc03d01f527f64fe904097874d245e19287272e4cb45e1938b22b22b9294fc0cf24c9456635f927d24ee29f4529840926fe290c27492812076033c27a88a497874e949cb8ae526be4cb49a483331302291452f89c122b217ac13a8a572082102417492d5146611d40ad929f06ee10bc5e18294a5ab17ac199815b25a94e969cb8ae520820ba48ac935f265a4d249d293ad131a273453c8275227a0c2445053ad85d24eb427693af27564ecc9bf89bd276222429d9c893137e4ec613a913ca75f27144c2889926ea09d4067871ea75b0c2427c53ab92fa4dfc4bf53a98cc24e9e2439160a74b4e5c57293a1a0824e8c32293a0a74717ac8e883fd26014e86199815b202d4e5e9a49397250e4e5c9d086bf265a49dc53e8a5326fe451452153978d824cb49a493a3272e29829d1d3a327421b0499692e314f629449bf914514814e8e9a4932d272f199c9cb53a186664e7e1408163202d32a62948ca90a3d4e5e1998281202e057c3469145272d4e762fb853325f14e6e0608120a6c7125c960473f8e7e3f6a9a2c497078e0dd28a2c33303ba4d8c9a291d102be45129ccc4970c914e5e32685eb1f9a19242b581cca72b40fc33584f8a7271f2c3db9228a6d7058c294833326d54e46299833d24b14dde9bb938f808206429c6c48b0a6a40829c5c68d06662b942949346a7130c2481f5387a2e2162a9c2c63b207d44e60679138a6d7191c24e933900364daa9c1c33302c64cbc6564ae595ca4566294915895cb2b9495f52f38a664bca9bec5f70d652b9657292a594f641263608a7295cb4cb457290490d4a4d7c54293490666498c52892e3139e12249a2840904ea05349528377252d4a962f59203254a198c54953458bd64b5680b929f051a0a3c8b850498d4a4b8c9af932d25aa12243608333138e4d1452585eb04ea196482452d58d824e0a824d2a506ee4122952d29f0b1605342ae90351fc10f2e1e592d495cb4afc996938515ca1b0453d92a509121b04971840926fa2902952c6c114a12b969c2932d26ba4d249c389f115a22abc5728b0d164e09d41bc86a524522b4420487b30f8e14242999191254a2c8a9c3ca731496271c13a82ed20920de451c5049a45241243de5385a692498c9c1d34914b14e0640a8680a6ff12249bf537d86f211d49be537f86f211d4204937d894a4dee21787a38f461ee29bcc4890a154dde0408190a6bb0ccc9ae86a4a6eb28dc1bc8a48a6e72b4c1bc8ab0a6c715b42b59362a6e3152c5f0536f872a162a9b6c6450ada4ce29b5c0fb26cd2b96586848915c94da64d28876a6b34d145425341a6b60c924d2d35726b126869a084bc933b26744d285351341267629c853713394d9e199818ca6cb4d6c193536386664d6c012936182be4ce29afc33326bb056c97a535b851a0a3c0125359939e0bac451535785da0bc44415355884611629a8d351138d4d4e0cc932ea6a30bac44d49e18cae19644f0534f850e0d3c339933b05cd4d368118648a6971934346828d0ada19229a4c52d22b30ccc326868d22b14ade2428627256e12f29a3c5eb16714a7e94f858aa68b0bb44e35343879e16d2997c19f205d4aae2f892aaa65b19342f88c70a4cf122c93352f5850e0d3c19352eda1ae1012959c3730b1548e63468025051a48e2595c7cb0f864082210c36508411cfe3e187ca84834cb420f932d0e7e090459592e2a2d717bc64c4f3f8d1a4cba39fc73f04824cb4595841e95df14dc5774b2b8c9e17b42958c710846008c010801d06e213cc79f4965a5da2a0239fd32d0e7e107a3e7c56316551cfe95f932d04821cfc24884228e7f4cb48b582410d4a17b4327868d0a561a844b28a7b080e4b745468561061a1f3c54289cf1ff209d439f93270bee1f2c3598fdb0ffb19c453747cfa65a45ac12086a50bda193c638852b12ca101c54685611fd6108c97a84bd004200742fb80f50b96139c3fe87cf14f64acc542534181ca13fa99fc6770ae6192299ec53f0a6e2be28b5d16b257d4cee0dd8324a67308a48045337850e274299ac06308094cce3e392cea65f0a1c8c7516ba65e1584352919125ba1b0454089c70b7609d4176916aa65f4cb49974af58a7e2bd2998c64506494cbe4b28300a64f1d5c3ec829b264e1612996c2412657123c29281690a394ca633a8648a64f0ddc06484bca64b14942479323808e4c8602184bca63f17ac957531d8bd6184a98dc64b0d1a0a1c3368648a6330a1c19649b584ea26d298bc4892315457e8af9188a62b121c8c5c37d2316457e8af87e2a6270dfc9705311890e))))) (q (q (q (ReplayFast.packedGroup 6 0xa763ec8757053a0a540648625279212f289cc2fb26ba0bec826911d25c644dc3d1864f05f615843698a6f139e294413a8432a26f0bec95f511d8f460bec53d90bd891e4e0a826c7a319530bec19980f1056214b49b0868d0d4a0c0c0ea81c70ca2318c7ef84bd089e0e2433884fe98c7071c0ea80248f470bec3d186a4979f17b422d4ac386fe3fb491f47a38f46259418087a313c3259417d8a8c8f8741cc85447a38f461f0c5e78ac313c24dc417d833325c64afc2b08a73091226d49a784d925b926d64e393590cb226d25f0cbf908ed2f3e3d18a5895871e8c526c2fb15091e8e36087a293fb17b456147a38f4627845268bcf09120bec9b8867112ca0ccc54b86b50d6e1cec2fb8533205e053428589fd0f9a18cc3f58325041e4f125e7c2fb26e229ea3d1c2fb13c24dc452687a314f612241a7898f152e273c89e88a317c2462c5e74be197862a4c2de8bcf89d629025e1c19f23211e8e36087a295db1dfc37249fd8ac229ec36986b514a217dc99d47a3850219449b882fb06661e8a4f0c2fb0f8627f49718a59257e15849af9359150a278453389c7090e26d24fec7c305f6293497186c1257e1584537848713fa29ec9af89cf04ea4f549d587cb08124474528814d15d927f6243833302c627f497a8a51139e0dfc13a866522c12bb63698633132d2b0e30292fa949b0bec93149fd8da6279e3198163132f0ccc1a883268f870ccc328828126da1f0c369899714b1276e181907e932f4f74541494f8fba453a3e1d36d0502194417d833324c61b043d1c6d314f62a5c4a78a508da717b46384623880e3142255d1370955132633282750f1510ce20493aa864309d4175913885f70bec190896514fd0c864b282fb06661a349e684c912ca0bec946935f13920c844c482750d1a0ccc9e68a4d1516199c534843314ea102429a8fdb27561f2c2ae85630f862a243118605217910ce17d8965251a29a499b896505f60c844c4868d06664f34946935f1392296c2198a75227a4ed427a889c8867259417d8a5b06421a3419993cd149a4a340b1852926d613d40c793a5147601bc1bc901b0f4610ca190c68d06660bec4b293cd064213265f084e509d229d49da8a5a86430bec4b2904d113a4a349af89c914d21994081832109424f6c9b9814d09910c864b282fb0c964a349af89c9209a227453481030cca0ccc140868d279a199c52d8487195229d45e18535029a1b4a17dc32117c24f0417d8a8309ca292c52c8a7306fe48fc4cb87e28643318c9e082fb064232a493b8a4b14e610248ea8a7313b6122c533432185f62a0c19093c109de4d7c63182fb13ce27f2524d15521c127f62b08a4b130e299c4e38a3914921994245827506f64a524f3d3370643318c9e082fb06660c846549277250e292c53984890812276c143894e93b7158493e8a73150e299c4e3853f179d0c8617d83211505265e3dd922886430bec631935f13fa29649e089970642276c4f34321866627f417d9353064229624edcaed259e268a4cbcac313b64b3c4cb49fd93fa318e140833318c60bec9e08a8305020ccc9cf93dea59f09d42b084870cca18a43ae92f6a05b4ac48704c6381e24eea17dc6bf205a14b49998c63195229f4529927708120bec27286bf132249dc2b09281259e1f2c99391d513a10bee53e84e505f5318e199835126a510be631842ea75719949bfc48b27a1292652489c514f2261451b856104ea0dec2c287e50eba0a5427982eb11314cde2a7884ca66740b429683330d1a4ce2816c6bf27824f849f1902d14fa294c93b937f06fe10242b08a430b0a13a499987daa05b46e49f293e327c24f0435f8333205a29f44c888a5279644f499b502da7ca4f8c9f0935f205a2734450898d227a29e2816d35f27ca4f8c9f093c1205a13a49d693ab27624dfc448913d13794eb64e28899130a0bac9d7502da7c24f049f193e526be4eb4199935320820ba49d98321929e0c8481653b3a76625fa9d6ca49138a22644c2837f27594f969f193c10d7e0ccc140929727954f8e9e08ca8a7c34f049438a5f148a4d7c4e093e1130209d49f18a5727ca4bde97b8294a7cb10243ac87530fc21f1c8708fdb06f629542748a32a7c74f8494389fd8666058c29489fd26d54f8694b9286a7830ccc34693cca6a74d4c92c533b88124f02926c287267649325e7d3d5179d499e2049266a6c30ccc00f9360a7bf29649eeca73129e292a9edc52d01e24d9a816c64b0666199c5e1902d06a20ca25f0c54d17c14f6613a82eb27af033c14b532784ea4f542429326a7ab09d433287dea7a71e543f153d1a06a3f6a9e7c04316294f362979338a04303c415842fba09a0a041998a5314e22a6445293cb0812122c29a80f1259e0ac43e582fb0f8640844e853cb94a629f454c894f14c54f261bb8584917b14dc29c88bca67317b459c532f8ac21732654d3830c8e32a2884c68d22124ce2654c163066640249978ca8a78f4adc40353c58b9a15842b18a888993122c29a84c922394f0e8cb8422a783312c9dfc92f0b954ef6011849ea7770c14158513d84ea0bac89e5393a7264de29dcc5bd21514ede204842ea76b293451d937f15154ec65188893137e0df49d6c0cf05d649929b9ca5b26e629d29d2ca4d08ea28ea9b9c52501e2058c9b35297860a41024a7c40906fe48a494b87b9029a) (ReplayFast.packedGroup 6 0x3bdc1608f5c92470aec15c8f048f0b1e143774921924e248c29b8920a8f300dc07d5477824200640324c4786d60f5a00acc470782003c00a880aa8eb14e4a39c89703462442962d2c5150d50fe2f2943ea8e3105c620413b827651be05a8120a38b033c8e2546d937e0bb44bf546b81a24542a34c09f1042015aa33d45f273e4152a32c45d08f1518e02381dea8c30a1401280d90561517e2b883cd0b69517607890b4a8b71a2c2948b38a8b314ac22d53f98b164eac21a93f8a8af19dca2ac56f0b61514e2a185b8a8a3106428d544f808e4f9a4b7c54b12dd3f3e233846108de3f3aa26c5051d45512e2cc85931eed1cae024872aa89300ac0568171013a054ca008054a88f11941b083bea88b02b40a941c38456089c0e185da84fb4394613827ca887100c2414eb5887201fc00e841a9c673ad471984c31d715106098812b1bb950fe2b485dca87b180c30a543b8c06177291dc5252475450e8a19150a26b0cf489a5439813e015aa1bc09d04fa00ac92254358c7618e428e869f064d349e738812b1a4d50ce1998326a863176420e542fa2d60a72a16c487098d443e04e81a5221e0152a15c39923a1392e15c82b71c9550a624a854b09c1509e13b86caa84b09cc36550c5a18a015aa11c603196d319e1988c6698db17a46365421873245ea8d8c45f2361507e09293e4980f14cc60353ef8bc64fba91bc529246d04fe295813ea7d71a1c8f352ad8bb24ab28bec5e722f94fa629493eaa3c70cbc9f450a7809a478a83ec04b214d1156034907c88a7115434d84528bff42942ff541d87d200b402a4c19825646c41f1900103d6004c0028c18a20301a4880541b8ae20f3aa0cc03700c92f0e5e1873aa82f162c0e49170a82b0cd43505413808a0ea29d8d39f276150464e882ed13215036a068984a81f0444171540d85da2712a05c6390c76031aa04c56b0722162a816d359130d269681689a524c530c604a8c30a80f04c40928ce0a80b07e416e54038c8a18dc1705401a1321b6a9ffc189032a052a9fec5a90c914fee0a3814504194fe62f5856922ee4eba9fbc1990a414fd633b85b4a6cf14b49b38024a67b064c0c780b721a12c3602280fa95bb4cf456e8b0c82bf00940af9364a793125c1ba41138226031a9ccc679273107760ee93c8a7e7085411a4ce3a0f6338c66a48ed91da173237cc7010df21bc240dc75d10361a029f8c391092212f29f7c6010bb94a6633a92989d033f8c74053ed8332067c1934e818b663a0439753eb82c24b3a8c6c4952319446e10a8310a0df011c2c546f9a0de446c11986f896a700c45a953e985020ac29f3c36500494f960558106980f119c60353e38046065c9f0cc7b01254f7e1b8841aa23b191c322911ca7bb12248b053c9866e4f229edc4c322010976160825ca7a314a424e8161226d4c4620e92f685f70bec9888ae2a6cf037c0af9366a793073414293c8a79719dc9cf8648a793037415853c58056015250aca15042a2a629ddc5eb275608b29dacfc9239a3f4a9d9c3e107da348a26bc4cf09ae06e29d8c67925314ebe2f58569275b17840da93ab844e17829d2c0dd00490a16141828500494e7e144939ea25b0104896497389be134c324496f892a4bda4b6c97312de14d44b6539f851600929c1c6090c314df667784c31a912bce5098341139d2b7629c8af295b72b6c56e5127a24e0b7a9b9c9cd0bf2272a9b6c15926d7035c0c453698cf212641458648a427067c2a9819d2425415633c9054a6c3046416e535f8c8e0b7a570c8a5019e298a56ecadd0a7e2b8245ec8bd119214fc45f535d919a4d4e29a88c6a69f28141a089c0a67714a40ae85209fdf047c7f753278cda4c9a99bc0b901761922999c5e90d121a82993c28b05bd4bde294851a936709dc13a89b2a5e74f3459c852908354b3e24e851c8653067c194529593820bb44c04e818cea16c24dace8519ce0f8c74046d58cca122c204853f0daa26d28c1c5612305498e33e936905de25d291bc1630a4144de20e8520a23b0dd49ad50bd86c60f4a816c9a5131d407e2b085ca9fc3439c10649b58a7e26d2526c27522d9292624b919906e92786244848714c926d6245901e925f0dfc4974997a05a48a24b2c7990f5524be1be8a9e8f47056c4cb42fb8912122c56f429d853a25943d182fb06022c7a3e5c92f1fc11e8e36089e1053b0bec14e92e28867292414a429d949a1f2c85e87a30ac210cc14e82870c6609cc17d93590da6292c14a89b50eb21f848c184e3147129362198a4ca17b42f43d1443388660bec9714ca9a5ca4382219c6c1086514362e5892f0a1910ce3d1843309ce0a74143863304e60bec3e589a5052a1d643f090e109c62904369837b14a110ce3d18561053a0a1c319827305f629bc4e786d314a242f42198a7a8f970a741409136853b0bec97187a3217a32a43e5852d0c9e0bec1998561223a1a9453986d3149610244da848d0ce24d7c8849359053926d6539935d14ce122c4da513989224d0a88ec7cb14990a760a6829c8ae715c491b413f8bda0e4c09f41f38ae607cc2da4ca98f460bec65492bea09b0e3425e47cb8d821e8c89c848d0c9e0ccc3e5867902b644223e5c7a322721234273911d0a5a193c17d904d06664afc4d292e30d4a158433886d3221229440a68409053b0a743e587f925e614328c5c53326f9)) (q (ReplayFast.packedGroup 6 0x1afc4e38a0b292624523a7c69f0d120cec0c4874f171a37f2683c6bf138e261c9348a0a962b07fc30a42aba3aa33ac81f81470556338c07c83330d12192c58a8045161a51f499b856907592c5602185e3171a33ac81f814719c60aac07c8339162a03ea14cd287251a0a6493e4ceb999e0542671c151299613942a98483033252d2667c6391ffe120c0cc94708a83053c81e415182a215023fdcccf19c51506a65821b94861afc51c41518bc6186c10385e30c2618043798151033e086c2a083e507c234c430d81f91a0e165416091d51395086e0ce85e30c261804379815104360f941f08cea843706742f186130c021bcc0a8821b07c633ba2a0c5e30c261804379815104360f8c2a0819f1a6915062f186130c021bcc0a8821b07c6186c2a082c10572342c0ff8d288a83178c30986010de6054410d83e3014a117c2a0903f1a5219b4096819919f201a4057907d04b6097c68a8fdd1a1515062f186130c361804379815104360f8c052845f03fe342c0cc8cf904be01a43fd83bb1011086e2f1861b1aaa08142a094cb207e18e43358f83033e06740cc8fa11d363b6c6e182b9015e086c0b78c3528e2154a2a0c5e30c26180437981510a8247c437f8fb707be355237fc3e307b635022a0c5e30c36184c30086f302a2532c10586ff00ca067c10f814104e2066480e80810a811bfe01a819f033a06642a0c6ff1b860f6c7438f6f1f2237142a08ecc9b873b6c7d08f831d3615046eb46ff87ba0f847b68f8d1d0a3b2c2a08dc282a3178c30d81511f8a1bfc6a480a1224a048c0fc8f15033a067c7478f9b04be0c548fe8f76a24b05447e286ff1a9202842f1861b033a067c7478f9b0256467489251fd81423e6c095919d83fe47f2892c12b1f3640fc7bb866d21170ae444146ff8bc6144e103861a82a3178c30d820702a1087e276855282a3178c309861b2996546c6a283e71a72087c0528553033e06740cc84bf1a5e33a467a81f9015e340ca8e82c108ba46746a187030bb246a484c8d11198e05cc0a8421f8bc6186c10f81f91a05104637f8152843f178ca65861b0c26351420881990b8e33d428984171332176468881af211612ec66c819f015a05c410f8d2ea11745dc1d345138a42449431c84b108774e2427c4411814a171c25b843b03f2350c681845d2a3a140c29485270a260e9c67a8b69008e2f9c87783a9198e0c341ab81730822422c0aa551d8aa6067c0ce8199097e34bc67487fb19e910ee21d8511234d546e1f685e30c3607e4788809d040a3dcc09a819d1d16067c2db8f96aa33006ca8bc023075954566a983e51f8545362b1914caa2717dc238931caa17159c30291910cde542c2d75329891a4ca2a88c2e90419543e24480cd094d431602490c4aa1b09c40ef53bf88124efc284550b98aa480a97dc5ed25f5542612d907c9fcf17d47f35507860a458aa82c63b0c8a16baa81c0290b8a3f44a80c77d0dc553fe0958e68a9fb0f949024e3588ca38d26a5c5951a953ca67948daaa3d705240324df3a3d637caa7dc56729f319a42da81fb207d492631d9248a9ef05cc0d354f589760eb2a79c4ef075d53c624a8522a9df120434f869d072a116c5f3893ca4e7159c2b584e9127a0f5c93954ed8046008414854eb8be2162aa74c5ef16714f56245840927aa1fe42e554c38936530aa73c197201153962a58956a9bf1b04533513b8d82271a443cb6b29be32ca43ac55703551fce89d87f290ab21d444380d110a9538e34a861aa9c3193c28054df87c6326aa6dd4db0db1537636c8bd929b742849f254d985da270a4ffc6bf13fd18963128294a9af2f0c46854d5a156511aa69d0730afd53468558058a99f157c975541d8142507294ad29514c14d7632586a4917b22f49ae88d28a1b102428654cd89c2138c1e854cb8c0652c2a64ceff1ce60b047b254c78c9e0ce45f954c589aa1cba1b8c3710a2e108aa61cc412983066428d54bfa22608a28b3c5f722cd2cf600d8b3ca97b0dfc81953b1a7620092548c6710aa21ada303c66f0c0e16c24b1c9631522085450754bb8092012c0278ce8a9731a6c34e818ea96f008c00d8333268152d62479470a967193c34585250d4152c697c94af833e410a939c20724e552b634d869f049d52ae01a8080a067406c2439032a9530d0413c8310a94f122c8a353ef8ade4fba8bfc43922fd529629684bc983f180460f4d8b82ee362a6c3c17702e2361a7aecf5d0b2a3bcaa51c65105621a4c32454a18d7a22929afc63926bd527e12985950029527633a81f328be0092a4dca95141e0d044e554998bb208a27e8c09500ad3c6e1bd857e8c4f189c2654f199e363c647df85991fa13c6ea4c8f0f0b223c6aa4cc5950b263f026c7c17102ee363a6f9cdf31ad137a66f48d5c9bd705cc6f5549780420f3a6f8c1731be137ce0b98df29bd305cc6f44d8b82e2362aa4acd7102e637daa49c3411b191d3e125912c835306a4393874ea923013c1dc8796a91f02bc083548da66e03d2a45c0af02a5522671683e31c49521e095910ea90b444c1135483a4a21bb2367c5950d9d0fce1f99106a8ff0d8423283c0a88300a402a5407803251fa83dc2790625333e0998cce99a75104a038cd2999f41ec6678ce2a90301ac0348d88a8ff00841d5547d80460084148844ea8f7416c0824927824a04b46b149239246) (q (ReplayFast.packedGroup 6 0x94c10490e71ac6048c136874d215e44440a08d59057649a408240159ae2027443a800f1aba202c6b4859507ca005412f8d65159e54d4493d0771929202e0078d5d10ea2dcc5b889271ad601b41fb880b159e3594879911117be356426e83cf026a00845f78d6297bf097c160880903ce16340088c2f07a92b3e0cd93da9017249c6b5806d001e35744838d6f10ea2dcc5b892071ae62b3c3c380531ace009c0038c3d06c63fcc33a84d10b1a1684324880b235e4d6c12c8d6121de357a567c00f1aba013436c90f504a6183c6b0492787ee249a130c26117bd249e1b5800f1aba241c5b98b7120ea1cbc802858d0366359c01683eb00ae1b6484b90df1abe249c80690f7092a05a492e49278ade17642d848758116241c6b784671ad621d41ec83eb124d21d68cd8d730116241c6b7846b1ad221d436c84671ad6015c01683f7124f06cc6b34907801e35740ce819f1ab2491c6b24875a12e04a48508091001e357443a858d21be07a40f68d5f035a00444838d59058235940cf8d6f03d6119c25f94b4920f06540ce8d5b1ade119c6b5836b0bb208bc211830d120d21d6850808b001e35744938d6510ea35bc0ce92471ab1249e0cd8197033e35648638d6f03d6119c25f8c471ad521d62338d6b0bff0fdc83a400faa5e003c09a951e8a8716ac1fb82e4836710d4241400f801e358410081ff198206cc6b19523009254ac6b786df221a1c9c04e85ff10ea35646b681951ab601a43078d732a5a11bc869400f8146003a0d9d5332142150c0cd81972a6a35648638d69124e041c6b98acf2199003e007874d221a54c2007c543001e35a40d990cd21fa35ca007c1fd198254ac88680492a6642842a195351aca09548ae8d710b1a548c6b7846b21a6003ca8d55358336065c0cf8d59218e48646b755338db254c6a95952f83fa3302a95cd712a56150c04f8c21192a359c1f28d6922ba16ac61e8d7309ba249c6ac454383ea07f466081f91ac235c404f85430db2308464a8d6707da0f94a978d6c8a8707f4a918d6f198207e46b0809f00920acc3ba90a12116359412a85ff0692356408f8115112e20a42a1951caa5f3fcc6b4508b8336065c8458d58aa53066435b5523833a067c2ff8d58a7b704ac6ac519b88da11bc23184691ad235bc6b68d6b07ee53125d6c4c30785249e4938197033e356c6b7919b00d204ac5d68cc0924f359413193db0402080c6b08d63124e028c15c826d0e9a1d2485787750ea20d246ad86ab2a454f6e660812b0bfd466e0cb819f1ab635bc03493db175b11bc1008d6104ae028c5d6919aa7b7067c6b7846f032e356c0348cc1013a54b49ed508b901e356a2ffd08b0566330404e8d6503f235842ff90b6a11704046b281fb1ac6052c84553dba7b654a46b4552d84ae54ae0fc8d60aa5301a488090c3097e00b461e8d66a40f0124130859310161e5c0039206959f54a42d58aceaa5312fc01183d7159f2b3c6b455278b560f5a43ac0a1026a21d2a92c45d06b6103aa91c1991add54862128482821b012c160810d21a64414888801103dd0436005800d0219099e2308266aa3f07ec6b1551d84aa1e5aa8dc3e5078242ac64a550980d6096c86954cd92d607b2a5acd6b29270fdc397546583ce25ac64a50c1889e4302a2ac3e11ae14fe62ca8d70959f067c56752698022079a926c59503d147f60a085faa30304541704ce3886a464a5efc59319c6000c0068bde997f32fc37e501d849244b26f6c5ed23012726339834f065e1ad4301924c84d716ac13589c907ae311c6f649c9a03a13a44e4501d84d616ac83a83d11bdb008c1b781f716be0d4c30449c984d627241a986a49b171234a664af38d82226a506c301151927262d5915c931f362c6f6495593920d04506495189b6134432448e792a625541a0896891c32bcc54d486d938e0d04505426b8b5609ac6238a911f6e41d2433ca61123a03444c7485390a6219c47380cf11c1219e06580cd12a1214e436885301a2219a648c529192109ae2d5901d07ae0dbc5af826aa3db122c9df519d9586292a85fc52f08a109ae80e85ab04d60f540fc90bea24b04d48f64e1da1ba3872714d1251c5210ac6b65125885a109c6b5426b8b560f5c01181f70c1219cc513836f23a2007413586950bde451413f81dea03b16ac80e85e3207b2a4430449bb814226ec675501d8b562a4430485e106de0f447dbc4e90d493b2e095810a9d0f0d6485c4e4b803a0f426ebc06b2a11371626e81271779342e01e80fc9a0f011407e4ceb884e5192671c26119192f1e800909f0e4e041c5e38152999f065c0634bf997f211e2570c169185524c6334860128a923be00983be8e9f0ba47258f068557218c49880cf11dd0a660a88ccf207e0c14a6581510d12178c3258299199e40fc3508ae105561d3c1748d0725893296138822695c3087c29384828e9f532c671928685574f34241429999c6532c943874f19d6338c81f8309060a0ba4a6582ab05311d3e675815119c640fc18484f9099e178c344864b0ad22e340ec81c903a619249fc929b06360d942f0429985322b8493e42998532086a26bc489194a1422155cceb02a2338c81f830909f20c148ea82ab05d2178c344864b033e135c3a783331a0f1afc44d8987122a28e4066926506ee0df45c68a7e8e9f0ba434f86891a0e05343a783390496) (ReplayFast.packedGroup 6 0x546e19c94e8aa2f09e482254ffa25e424297ac287069e0b7c170819502194a9e33992f5050e0d3c95354f58bea3262a60c39f240544be89787b8a96b157c2de859a8353028c0d454a981a212b2a3dc0472a2e077a0a8c15125a15046a088a9aa8ab53fc68f506180ce012404a90608d77153ca2a851f0a36065c31c86baa8ab1a6c00a54498a9a3242a0bc67306a60b7aa0ac33328b54ff634f830527f340fc31d82b0a7b70e548e850cb8976432a99cc04529e94ad6a768be8a547040c163525b9c8604ac67f47cb88121f2c2e5524784f2201a922c45f08f11e1601883810f0a01d2312c7dd0eaa18942c052079686190ca384b5f8d8a2d7a8f5c1f50b5206ec0df8290835306a48f051e588020e9a60cc45f183146b60989448a3371914145828922e247428bec0cb019e243a8b4cb0b0af2409400d80f4a2ab157c3308628a26315a45a1917d007e090c03e50fd8b7645a286ed4c102d934f669e84291a7543566be8e82a197011495d83ac93372fa41e748b98036007c07b487b855a4342155c2ab11720334068887a917322e4065899aa18f034493250b180822db2853c45b0a4e108c2294b0f961e0482521c3411485422e23390d48323010c01f81909c6b01b471a508581764ad283ec5cd22620c4283bc58b171a15ac9aa5055807a01fa829cbe907a540f629a848b0e7e414a7f9cadd16513fbe2f391e49bdb008c1134d73882e2e226b8c031012e05cc86581529adf0514a0c4d6d8bde37b26b5c553033e1cea6b4c52b2671359e2f180471719359630186b497231a245c84d63a82e35860ec88109abf045414392a29abb0dfc2bf4d5b874248b217cc27f05f232f22d7c3390319160e8aa85828ae315c41e685ae9ab309fc17c90549a4f116c22b8ced86ca108a660c5511fdd2c2e010801d01e92bc65788539161532b66938135025a33b2646c6390c8e0b822f9c64d0be530be03382510466418a217c409085e529a5f9c0d1237612b25efc68b0a4e1944a0a4bb386662eca5ddc2152951268629689a097674fb46564b7384e218525b8c5e9044617825a1c41717252b3e199868d0c9e2fca54ec883114a0d0444749bb806e2eea004c461013610a428281530e32427c10c86eb081a002403a4927832e0622483c43924b524160528bb290eb10e4041480b887a44520f3c0490f2e434c3958c3b0db244440038c950206079a2d6c02d07d226ea16cc3e719d506f60de82d903ed16962ec822e8b471b7c64a44738baa0f0e211841d0a4e1472133c22f235a08a2130c5a50b5a19220ddc5a327f904368d681bb06590056359800f8c6e176a001c00f1aba00546b680a5000609846b7819d033e06646ac8d651ab6431c12f82c100d2043483e847328f504361308d6f021a330400183d904ce35a40918065003a2d0a130c10d1982000c1ec80151ada098409180650076359c1f38d7084c300546b6855708c202940078d5d009a09846ac819b032a35946ad825f00d24212130c0151ada11840868cc100060f6405282671ad2003c6ae83c3032e359412f82c104c216341ea9075097e35ac03690b08787003c6ae810d19820f0c12988748787356c03490c7002a35b4230810d1982000c1ec80a504ce35a40078d5d220241f425f82bb079e358c00e91ea821b000c00a8d6d07da35c2001c0151ada029400184611ade04344838cc0821b00546b6800308ba35ac2308d6f04ce35a41fd94c4800700546b680a5000633040868d65033635641e1819f1ade155c0cb90c7001e357440581491ac60aeca3d480b8006330413381e51ad10f0e1338d69024607961fd90e6821b00546b680a503ca000c660810d04ce35a40078d5d009a097c2dc872704c235640ce8d6f0aae06ac09183fb09ba0f3c00e806484c3003c6ae80151ada0294086825f1209043600a8d6d014a099c6b4800f1aba01b4034808d1ad6356c1b58195032e35646b2810d097e0fec1e74003802a35b4052800f1aba098403480030016356c0ca81971ab2359409592451821098600a8d6d014a07940078d5d120e32346b7825f1aca2b3c64a86e30f5220020f2c58d04ce35a40f28cc107f6098211dc1b5047608a2130c2671ad200546b6800f1aba0f441ea9075003a0d8c1b684bf1ad6114c032806d21ba048c08b8d59214e35940cb819f1ab6148c6b78505153907962c682671ad2079413083d120ea0d8c6b58d6700da0f0a0f2c00f1aba097c0f28d65159e249c84542618b1a099c6b4800f1aba0fd46b88d6704c200b46b9872b00d601b40348d5f1ad6356c62385d9032e40f21e1c02d0e55099e00a8d6d0786356405281951ab601a40078d5d009a066c6b2825f033a35bc4058cc107c6099a405c3c31ab2202c0a090e6935f0f6c5bc480b802a35b422f83c31ab206546ad8069001e357402680a50336359412f90d3219e202a1e1c0151ada117c0078d5d009a02941e184c31ade067c0cc8d651ab6431c12f82c100d2434c83e90cf024604ac66090e710170f642008d71135e359a1e1c0151ada029422f800f1aba01345b88d65032e356c0348b731016434c86794550785202e0078d5d04a6358400a8d6d08be029460c880a96e7003c9fc8d5c96e300546b6845f014a003c6ae825f27f20432405c2071981005600a8cc1101621d61038d60901700546608403002a3304051800f1aba)))) (q (q (ReplayFast.packedGroup 6 0x3f12752cebb1d4a0aec71b5565a90a178290ac4071fb51bfe90a86ff1a91557e13c827712f555460ce819b24b148462f89210aa9305ac19d5539a7221332a77c64d0d1a4d2c94d44b58c9e4cdc25a904ea7630d4c54853998eaa0bca918c34f1ac9387e918852f0d3a116a4d1c6bd151d251e0b98171000524ee49d89350a7e251a4cfcecd02e2387a4cec99d133e268a7ddc1771b653eae0a094769d8337247dd842b1f55364e033806d1b25145e28b93de9b6336c40b98ec09d2b3f7c25e4e89a7324ec26bdc0a3012e35ea3bbc7771d12119c746477788d6119474a434b86960c3c3bb909902a953462458a56a97b1a2c32490d5893a126c0124d7d9afa43546c0842d1d2552d61dd8df2a8035114a008052a6f30fd483a536180ae3f4401580029643127406342d9814e0b624d4c253013e0004a344821813e2084610499f935214fc4cf4af595ea2c82553c5370a6a2a9a9acc5750aee54c28afc5bb22bd288e3278a22a4ab090464e52338096013472648d9857639f2459c8b3118e52f446c51b586aa3d8289ad003291d014e015809d0262014a894c46b20e70f7c83950b580d60944869507396f200b4a684d9f80d6019c6cf505b85ee42d2818c4910926318a7fcc37f1fda357278dc457246611425b9c69d16e53b66765855f20e53b2e2de855f1e35349e1a991a297e7122c29a91b48c2f16f41dd86610d3a1f6c3f187d50f2a52d430b83ee8c3f0ce448e450b9a4e142c5f983390662187c5058a73122a2a1433584e514b2034440dd551207d187e5f983391a4e187c285881b14f6244c53b84e514ae074c53a8ecb09d228da765c55f01a216f41be92549037142c76c83391d96206c53084e70346228a76ccecb06721394285881b09da068c44a481b90362472765cd270a160ce419882311d962474480930f237613b49484ecb81a2411c3d987c71d963fe4276888f227a47544d64ecb829e15649bc4e3d8cc64582693ce3d2a7103160b68195018a00841e884e0997b1a7c34e8d268c3f55ac7658e3d197a187c76c80d10196139427688949db319d476c84e5207e554452c4ed989da3b648dd81a309ca225276cc6750f413b2e1988bc3251538f665e8335130e13b40d188768c3f13a465e867517e6139481f82e9066a0cc45048985146e187caa48a56997b2fcc19c8913066a0ce4285891d23aa13b447988eb10b244f440dc4e5121d142e19c92e70d82142a30fc1d314e9142e76c95692aca557c5f98339066229cc0a7850b0b82074c53f450b94e640c465e86710cfa142c17482f126b2226c0fa9361067a139c37e8ca314b1142e13b876310361d4c30f87c721f2142c89a8312997b2a0432a8cbd05e2206a65eca810caa19f425f889b10360ba41769359197a046471e8df7028a33e404e905b1d95206e40d87629db31b0476c8a3917e629cc2718a59091255a419c8915029e5594aaf94ef149655bc3b187530eb61f1c38e87bb189644a40bc556faaca0bc4275889a9db30c0434e833917e655a4ab7867d0d4a4b9c51c8a73029e09c493886151496180c548819725c6107c2048ed8aadf16ec540956d8cfa55ae5e186a4aad30cc4ab3c6c11415559633e9539866a4afa65ed539032e32f2ab1c17702e2365aaafc339066a557c973867d01a24afaaafc339066a557aab0cfeb0bb5557e33e86c125064afc97384e70196226aaaec01d26a9556e010801d01f9556608e80c6aaab55544805557838a07440125555aaaa247a683d0191a0d55561a088f2aaa70f6402b555185d246ee8dd904697e7551c5f986a4aa9f02742db4bf38d3e19ac5f9854b18f2490aa9fc6bf14a52fce3358339066a0cc434e84e909ca40fc174953f250e49f410d954f26162fcc945554f86ee0df48bd928caa7f13a4335869f2a7e15348c2554d914a552e35f889aa70f19141459386aa930df45f955478d3e3202734ce03024a39a2aa2d4072a7551b6a368a50aa87097c12d8ee0a7a74f4c5414c818a9632049215541a30a54fe26c819501fd25564aa8a8eaa7b180ca72553ba1ba1482a9cc0c302d910be29a8475085d2c6e56e8b1aaa63036c0748024975b11ac5d646ff87c21bfa994c64f2651530e20994c2992b027c64a51df88ca477aa92c4272a4942563179530935f117c4d74bdf8bea2f7a2b8c6750ae126ee0a289baa09b14ac82646f9a12a1be2303c56f0c0d510604a94409fa300a47e8545f8cea517aa22c171288950ee2f1943a993b149464e5481880635ba5c6c5e51719307e2f18c1ea6af019ca40415f8666057a979c5e3275547768ee92f2a113012c8444017824a005a99fd2b915194636345918ca4c74d5c93150678a9e419a556c289267d2aa61b1836d09792a8e5518aad0a722aa22a2c54527c95036a068a7aa09f010c82754f7812e53da934d1ab09ce4192926c7910dc6014a5b1c2532499207e09782bb103e02245b1496588ce109c2ab8c1512ca200a608d0af222249a4608553786660ce411355358a32108aa99c5d92029203604c880c9d0f0f7474351dba3b63dcaa98c6370c8a18f4829552f81de037c2b9552d872a1142897c55f0b7644ba9e9c8a10346246a7ebd3d31fad50be294942eaa5717bca63528f8cd6152c92c819b2309327e2f8839f28124744321856d294a327c9475523867a4112a8fc66903f646da897d12f2035) (q (ReplayFast.packedGroup 6 0x47c469c83e71a8957960a384bca7674ecc69283e51ee5578e177889cabc3033400155df832e405a2d9c61307e616caad3d0d502ce31024e9c6bf13a54ae695c89888223569c96495df02210b8e0fe820905c5577e339919b06a61da4ae6c19d0d6d044608895d90cfa13fa088d5a72b9a4b2433986870bd60764a0481c9273e570c08883530ed1571e32685892b8d5736aec867d2b9a13eaaeec6c112c1573617e92c92b4e57740ec81c90ce617ac8cd95cd02220d4c17055ddabb219f427b518186a646028dbc567236e0d8c9a151858a9614948c255dba0be4d52aecd3b12591575e1cf94eaa553157495455d5a1aa146aae9c1d903920092ae8d3f30d0a1ee2ad4c019074a5024326858b0c8618f431b95a899b70f941f08cdaab6356c404955cf81be5292ae6d1711022162aae5c11505b9572680684d527d1571e2588648ab8b49ec12755c38c9a204486091d0ab830094408838f871e4742adfc535164956f62b193beab77409499b55a7ab4e0c02adcc4810bda14ac09f839324e24bb662392ed08b5349e3018d26ab4f16ecad393698d822a02958d02526d12cb69588584956b435429146bd8806052a2e0c5c10d7a2ad2584c67d09f52bd624684e0956b2ad42df8b2c95732bd458445c18b76170435e8ab8a91b45a4a465449892a512296acded0835177e1fe84bc8387070c2ef415da57603e429493d102ba4b52adbc48f0a4a56d6a9d80b70a4153c60ca94f0ab67193c345848f0c9156c68fc86f8ab5f1a7430a540f81e6503aad6ce6f02563492a0dc5b3283616c2858c4512162115aad5c69b0c2956a682784bcab4f4b241a9873aab43123cad055a5816e05b2ad1c25528d1503e070802496430a2ca07416182c22c82ad0c64f0d164c944fa559fa02e478cacec0b701ed4a269448b56957b0c4c8908abc954b2a8c29b853f1549448635e831322413f9619c807b0a5e063a521c5ed1fc928064de8a431401143e13c82150a1d52a62b0848b17a528ee143819d0332043417343138d0e0c4c51d907b287a52a28aad4071d29285e30185e3142d28ee189907b1476566c8ea929709ca280482082e9178628d451b897d147a26f4245827722aa0c7aacdc54f24b2065c91d539d92164e7451c47719aca152431d8199064d188e3f586228a1f1024245814f0ee2143aa1ed52b0c9e14b4a1e55999ad64642311c623193955ee338854b0d6d50f6199957a942f285ca1e51d7842a31427b5c0c71ab600926d6d24f2a7536a62a591d698f3066463c4ccb9afa33140979599199610a42138da899973dac2168dac998b33146658427085a3322acccdaf1ef610ac7b6559784a23b82acac1971521564e078905aab2303c48f1547da8fa0eaaac7c9270d6d563601d8064a0f306540c64a3fa9da266a189ca33062628ec83d907912fa28fc518864b0da652a64858a3923724e760d18890947f0dfc51f890b29521ef43ae91d5137a4104174946a947f328ca658a3e98db088ca1e432b8c0631b411186450c6e0cac0cc86b2a723180c30953718c6e1aca51fd371147e142451b53638aea4d8a9c0d39d0bc10c4e189907b0cce4e042939391092a152ca9e92592b17065c29192d32b07066c270538186264e049c8cca320f54e062a5919123ad1aee30184170d7535ce2f68603082e070c6b9519f8c0615243598639032e147281bc67306a61ada651d1b909f12c76230847693ab2c749c04313946641ec8ea907b13aa41e45008bc3146e122451d897d147a26f448580d104ee157c331814f19460c4c9c89036a0f34a5c83d49d5a0f627542f686871fca280451b897d237209dc83c8890a2ab1d748aa50798912033c83c919e862f560c3b68316ab1319141418227287545ce1389173036a08bc3438fe70c564f7e30191bba77a359283dca411c7b1b0451c4cbb8c0617b400a84370c25329606782eb23752ade0a7950f197641ea50cc1f50c0d27564ea8a30942f1a1c0e193df290927565198ca51476532c50b8a3706fe14244ea8bc3156d27562448a1923aa275250cc55f04f238f250bca170a122862a1ecb89287a50ea652cca51461560e13c86590fbd329651b8a3b194a28cc5e1848906fe290451f915f147941a62049068994b4e9400a841b00460dcc652943a802b178c30180150bb6067c31b8d64a77b067c359539da7be1922284c40906fe122491487b90f661fac3e3901f273a1422998c01f27793ece067881a9d9b3ee47d985051d990e8e32693310c720e8a998c16928e144c60cf8cb09687088c9988b7095670e9499046758cea13fa1d1c5e5154215a4ac183a322612a8619991be87472d0c1d18225063652f2497caa1125e2acaa28d0d528a200927fac3331fe9561e3628648ab0b036463155838a4e1a3aaa0c37f146550f62ba841aa74b178ca1e51d78ce2550269ec02d013a475a076c0ed2749331669e8cc4ab0304d4677557f86b20e02abec5ed144555ee5c8829ca9ff0df42af94fea74f157c9d3423980e208e2abcc0f129493ff62928ffcaaef117c1df55758a06106aab9c081031155c67d38f0b0b2a3e72ab7c0f1066e529432382b0a24b44946904923924639e2673d125025a339a726c2b9056e393246cc8d91e1155a61be93a69c8f248c73c82b71c8d4e3e1cc8b8ca43708948044fc5808a4e3a2a0c48b0a811bfe37f8d552436) (ReplayFast.packedGroup 6 0x122c299876f0c4629ca0edc0eb0fba076a44ec39f1ff91f9e1cf904d2bd248b20edc7e72312460c2428377245a292a02fc1dd03b6075c17783950cfa1b041808a672ada018c0e78a8109e24a0c243912f15ca0ddc525848100be01f4afb47e78ac2196492395e71415077633e87c303ba076c1ca86590d0220543aa867d0fce206694192e728d64afa3f3c89d072a196434088190fce1e4c40a8755102619f436086a5257e41ec8a88a672a160324540856325d6122c53990bf1ff922761ca86590d02205433e8c6b0cfa4afc1ca8659122214ac34088150fba0c042b0918906ee2272488c681102a1f7436083012242460c52541dd8cfa07743e1c2ed257d07760ed82ef072a1f0c27886590d0220542f5867d257e1d5432c867d04ea4a0c0ee946b122144de1ca86590d0220543aa867d25ce51ac94147c38cb20e5433e87c30d022054635cc6b257e196413a83010fba19f42b09189100e128c9414c6b8f6a47dc6354c818046555a3e1c4f105dd07763da848720364aa440341db8cb207740ed86c105d20bbc1ca867d14b2299c816848701c60cdc158956d03ae09cc5408a7f0ac61f0a0edcc8103ba1b0452c8a67090e0e5432c8681102a1ed4409867d20361a941bb8bc323a22a042ae92eb248e261c50581db053931ae4c0909d1305077629682ef01ca0e5433e913705d21b0481683372ade07741588739039e57fc9bb837714fe09cc5058961029a462410a8c6b0fb544de17784f119020e543608a671472196434088190fce1e4c296867d0d4a38f45e183371502261c2b192b7217f0ddca895039891e44da640c3950cb255e2628c50b0d41188614a86210d01293e0d1896083bb55bc1c881dc942b4a448be8894934704843fd496381de037c408489d8eaa09d49e342ef85de44ea3fbd02525810bbe17790108ed756ec07b42ef85de075cb0642ef86020bbc81c9607072a4b2432c96090d02275440a87b50d82226c48a8a4b2a1e29cc2938c8085df40e4b069263134640e444e960d24c61dac17794a08ed70a74ab68659072a1a044ea88150fba1dac3fb92fd231244841bb8a4f0bda120485f8407203e314450a85f912c5293e5278a52a4c7290c18096090cb20e544ea91858d82292a521c687148522768c29039039e0e5432c95e30d0220543aa889d27ae26228c2c1cf0cb20e54931894f8d02253c40a5039ac165834b0481cf2ada581c271960f06020e5432c8681102a1dac3ee867d0d82448497386a512c2460c3438a4b0a5655f48c2832f14e640e450551858ce246140ca9242ac1f0e5432c8681102a1f74a8e837723120c02b06d263072a196434088150eaa0c7c95e560b8cfa4a0a9ebc27527ad55ce0ca946f2ae5581e33e92e30d82581c4e3960985de2bcab03c6c125e2271aa89c3bb07de544c2cd52f1872a55b4b0389e30d0220543aa86c103ae4bc44c35607872a55b44f195798d0220543ee914f060154768189578a9871a1ca9552b7902a1d5440992b725d5245e48b8a7e94770d3451d4aa18d1a2a821b9c64306e5306604e8c18a2a70bac8a94ff58a523fd25a1c3311685519e29394c2a7a300849e8438f8ad60e3a6c9c0691b254136248904c9877013c61d529b8cf2519a939c68d253538d60278e34985f02646174bc7815e2f1a8eed27327b51b3e1f286cea0ef17c483b4473814654721b9c37308e531ee63d91dcac0b3dbc7bb83db1f05580e7dc8fc907be355ab00cf9b1a6a0f7c7c855b7883a56daaffd031209a57ba527ca4f12b157d60fa91268507191c8268283281e356c14255178682545a313c1030c4e4112a68d4d114a957261819461003e318aac2c3032b0a478aa96c403041950f6346943ca6db094ca3452d986aa0682577c5ef25b12ae65778ab8a65b190c3228637018e3aee0ce819b0d6d255e2a889569c073aec7af8d1f1ec6380c2829400872b0e540e995f4956b05a455a45bf8662008400c816526c90e562df8395265a56a4afa532d872a4b24ab685bf022219f497695f50bd650241cc81c909e210740eb81f70616329427183d7268e1b0433e8403041a4b8c3078a731502292c2048f18a14f457410648c18b762302652c54f19390e562df95f50bd655b433e90a71ac600641ca8081194a4db427d4ca5abea17ac85385bf1ac6075c088867d09d655b41ca802127a20a74360928315e64afc50589c7194a29ca1cac5eb090214bc1ca893d2a5a4cb4ae48c46a14f4b242df95f50bd6429c6b18021083a072411495fd2bf614c49f581d7067557f6147835102ca0cb2afdc49d0a9e059c2914de99be616546c3cd871bd1429e2f58481072a4f6c49e8be70ad6429aafcc2810f4557de24085ed08a6429c2028413201957d6ab695ceabe70d4454855cf8d820c042dd8a8093c719544f1405f803a0f5c1cb805f080956a62f58af78a5a50ac1cc95a90c86573c4084af195e214dc57b51478912451a976c5ed0902138c295839325da04faaf8c0f1066e55bc158839b07120a1250aca1512d157be0ea81c7066e03b414282b0abdb1afc452486990d22212aefc28117770cbcaef95ec949f280c5dd8a4eabdb0a041979015064957ae1bf8a5293c7195c32c89e2abc301c4af0536981a21c7a71ed3eb0d4916fe71e956d0b7e4da2af4c493039940e613c82152071579e1818738a9fb17d451151f1a9fa))) (q (ReplayFast.packedGroup 6 0x13da7fcc4f50d493556183810903aa56146aa8fed8cd61a92796cebd060e04240e781d5217e577a6aad1e30046421414093ed1aa93af618381092b0a075c39c81cf0ca21a9481f84f50c7218dc3358669074e577c5c8853108322ac270ec6012bbd29263358a4895d310641ba4ad59a6a3e841f18f9a860f073c1834abf957e2b545744bada69e298a183c109175a1a940eb8e1d09ea40fc31d830701924a3410d9277250e0df47f6926a9c3b1a940848e1d038e075485f903f0c6e4bca70ec1091c3a071c0ea94609c3b2eb4328857500464bcc7fc8b9095ab0de41be8ad4957f0dec1be8abe975b04244a7c4f30d490426084954c8d532a741aa8553117a21bc796821527a504260ea81cf129e2eb408482812b3d04265d691190d4a04244a793f9039e0d5427481d503ae032407b8aa528de567405d807d0d523394103893d258a36c69469277250e1afc8ce46a989d22554a4d855f0d52154c1eb8db1127a107429086092b5536c610381f90c1226d2354c6a90e9f0f0c29146a9aaaa0d5427486a9195a36c410381fd0e9e24f40ee89c5139a27444df9373277d1aa635492c4975b4464352810909d219f40ea81d7039e071c4a783d90ca23874186828123c62c1c0fb80c901ee2a94ace93ed015240241eb820f0bc62e448ed8503156a17643098403154e32b44da85c30fde1fb484c908f02ae337c5d68ebd025e33d28edc4e90a62120449e934704ca081c1bb8cad251a2bc44b682350e821edc256928695e32b6c57884ad0abe2cb270ec6a527f21a9408484e903aa073c0e3894f0ca2567481f863717224bcca3792d90a22387288cd5070d4926d64da8aa69fe7068c5424e1da8de56942a992d8962f40fc27d494f8212219627786a48e1f0f6c7c846f187c20f747c6468f8d121a3a084c1cf02111b9e1aa8a9d1b1a19d642f86bf10c904265928b172bbe042470e82b08213075403e8109283219d47f984ff1ad2120a33ac3550dce520c37881732aa904260e381d5129e3f7c87384bb0552008432891191a1a1c3c1b5836f021219244a8867507a9473e54e8b1b154d44660908ff389ca1a9270ec63b207e1a9233ac6690ce934361aa8a0111223396a2a8135025a339258bcb17164b13e48b285009637526c2de89548e1f0d5470e870f15392c5e34485e30d4a2ce425c93fc9627008429284192a752c1e0ca819b064d2c0e20f837495d7446458947cfa03e1f3c2e54ae5882a2e4a56ec40104192ade29a8cac954f2a9c694812b1ce528b65788b170a6a2c0a4fccaf1164926d668681351a95252e5788a2d15d627e458b8ab7129521ce56e8ff3163614d4583486f90de1afc43947e98a6a2b1a387c7e9136a2b92084c0930e1e1be40fc8108a37f39bc7b082c11df5355609e84e0999b4b4c9f79074915b22b436088b0801333746aa8ccd19f233446a880ad001144ee6c382c11b1938a62828d509bcb04c40958de4999f066c6674e1d9c3a44ec1ef83e91f2d38767c68d2d07c63e2a6f8cdf319a20f7c6c7cd8f1be2000a70dce291c3a386a8c1c6890ade4ca2228c45120ea1bfa8bec021075945d6296852f074d452e0928ceea27734bc1ed8d309f133e2467f4ae595ca04b49058ce8929f0a144a751378a56116285fc4152b91352e6a585930b2a3de26a5cef70b223c02686cd4b1a0616446864ff9883214c27c4cef707c63bea738ce7107a93d0636285dc9e0f01141d64e718e5e0f3c2d391f917d1357621b84829a97164c6a54d218e9e3c1c73882c11df92ac61ea8374954f04b4ac04aa58042007407b4aa3954a2a8c5538ab098d745d48a749e1805600a400141ab813a06aa37fd1f10dfd26d609789e113692b9609689b493c30fa41ef8e8a92df4ecc4b747e9a3b61fa47a08d2492df34a47c183e31eed253ea0782b0903310249bd47e9a39e0f6c69047e79ef23c042ca8f8883970e7c29585f127e24d5401f8e95039601f23e1c48f20720d942904657a17615cc9e546558caa195c535476f8ce607d4302941a8cb3292c1bf8a58862f535c469405f80be44ea177c0eb0fcd017e808805f03ae196202fc7c30ede0bbc02f87e90cb2139c32888190602253c33e86a52a8e0c5a4a7c5ed129d0c5e33e85610d824b9c9418961141629cc13c8215062d253e33e960b0d821a94973830112c2282c343856104f20854350852714e60c5e244814f062d206602f95f325911f0e32c87e90cfa290c352476f839e196602f82ef072a139c3b7867d0fba196433e8681102a1d5440c476f8ede19f414e87c30cb20e5433e8681102a1b0495f939914151dbe0e9876e90270decaa047e98fd2075c409805f05de19f436092bf205a139c89b48138fd2075c177805f09ce1fa432c83950cfa1b0435292bf250640b4a85868115024a74409856325d625bc2448a7292231a2c8df47e980be0bbc3b787e9060219641ca867d0ac21b0435289611496139c9418d5d1ff2275457287db01920ba424487d723c629cc505914b29c91fa60e7876e8fbb1b04816476f8cb20e5433e86c1060240b44a741dd93c253420edc56129a5017e0ee805f03b6075c1ca867d0d820c0489092830c474c5453341db83ba075c97882e905de077439c805f0cb20e5433e8abd0d820c045338a0b0ac255b40e78279150225841dd821503b61f043f4859f05760adc26584cd0622) (q (ReplayFast.packedGroup 6 0xabe1d38293090639c45fb4293956e580213ec6a5207e18ec15781d5038e04241978337066a541c0eb8135010a13b4464863706aa1a4c34e865105260a6431a901303ee177410d86f100fa183c85381330282109425485f907ba383c7ad8db51cee3c0c15d827c8bf3384473c8db7124609f2254cf9b1e5e36f47a59233145a3e92149d07507a2008c58b4135929e0212099c207272d0216084832f06aa0cd419b869f0d3a0a4c88c82af14060ddc0eb80850bf20f64240893d07263c6c968841722ba081c35284e9207e3ffc56184a92a9a25645248195119a252c7ae8133026a335a254d555175a2a7406684a88bf317e49ca86a48bf30abc0eb808514064464084832f06aa0cd419b904d0d4a40fc335958d07a2429c5f381f921de071c631862d0bf21aa4686885b032a3632354c355084a128405488570c6e18ec33584b1209a1b9c7b5819907420d5438784351726327435488bd1a422202387c69d233a22f438792d090af385c5b28dbc8dcf06540ce88bb1b1a22f443188610b7a3e922fcc959149206540ce88bb1b1a242c2fc84351c061b9c0998e148dcf27e42de8ab9129117e62fc813312dd18b6aaa8a012936473c2c381952969021642b8109066a0cdc5018085055e0cbc34f8ac70c5a1a94274903f0242100431c87fb038e513c86e86e6958f219442bca0310ae075c1d3485782124464501958d066a0cdc04282af065e0d5434f86930ca2075c59e94072062089c0ea82a5289e4304a9d90dd16be1a9433581211a1a1fec8e786a91b1a215a560c6512181280e08483371406552c9624a0382120cdc1978355055e2b0419a869f22322b1c04186a509d2280c0eb8acb12b20654566cd8d26152b2eaaa8bad153a255406684a906fe22164428a52958f120449e8be7179d2b0e62383d700460dbc97992d095830abc084869f0d4a40fc31c84bd27292ade55b8d2d07ca3e2a55bc3eb07ba34ba464c8c91401280e15781090d3e22d2157c2af021125667348133025a3782466ce151d8a034c699463596da18d41d348c992aa526c58d8bad29fe161a45dc195033a48ea45ad031097922ce01083c2910b26fc1a08a028c6b0eb431b86348e1f105cad345f99c22384c1f18cd68ae355545008587296a526a218c57912a108b686a851c825f02040c94109821204bc140959123c657bc0e7907f038e032414e8b070aea08b421885e30bb6101c1b593ed0ae207dc2fc8615040e1c3c45e88850d7e231c45d903b1199221645a84d711911c3e4da89f9195917e60978281021257bc0e7829d0aea194434683070d4915c61b58571254213ea218c1630a52126c20c8520860f125c218422d821204bcaf78281039e0a742ba91e320fe2c1c06481d503ae564434686511b621a942748e1d0bc64f3481f94151672468431c86531ffe05fc804820f2a660c1c2fc91e5045917e61ba83b307f60fdc2fc8cad116622ea2fcc8bd19962b1c569853515950c1e183837723ca17e45788ab8860f0dd41fd83f7214e099418385f9995a552a183c8bd15b6332c4ac8307208e4274560430797961ee2116c553114a29c453e8ab7150d04be08495ef039e36c40eb8109060e3af4af8801d0042008c1aa822d0e1e1a9497d903f09d2020427a863b0cd2048415880c90bf23d9c7988dbf1cfe2214097836507fa3e7c2148fa28bf34a1c2fc928d158649da2fccacd0bf249da566cacd0d7e2b5a442c3551ece3e4c7988dbf1cfe04bc2158d54825f25641198f4d040e07e469b8f0b025e0aec442470f82120c1c6d88ebd00be57c447088e7175a075c97d903f09d2255431c863b0c6e19a42c382b129360324387837706fe49dc7968407185e17e62fc8a529e5b121c93b837507ee186413284a72ba24a2a75ec01d0042008c2f18f41039e089a6d8c1091b621a926f6cfa71f3a0f9469b4db1a07e36c431d90209b6340fc6d88b248b37157c2cd908d0b0136c631d907e8e1f25545d6949b0b0e12a42af8585090e198406487db284a0ac22c9c5930b223c12378c70f0de23e2c1f38f968e1f3e6c3878fa095cb36f47d0842d1f210c1e08495ef02120c1c572802306de36c4352903f0cd218226d8c1cf25e52b961b595ee8c6b37b45724307860e042435293cd0c6a40fa183c3070d4a40fc31b8669039e071c9798608895325545d6949b0b0e121c2af8b2d09512fa631c903e962f15d49794a499a6a04d47b243078d4a0c1c084938520fd0c1e08495ef06ca55bc4cc8651060e0ac40eb80c9162e29240118365080e17dc27c84fb0cd22fa46aacdb1251a49dc943901f15861fe456387b7213930be4aa8bad0b0e42743dc87eb203e49da2c3c58714e12fa62e9934703ee183ca964a498ca2266408495ef060e29243524b17803a008c8cb94bd0d12107a524c36514921a24345841e945b11ac61747398bb208b2183c63b021257bc1b2956f060e2c5a2c3c9c30682281a183c1092bde0d94ab78fb7164904260848307039e3cb475e95850b0e0a04346865117d20dbc1b191e312a2417caef8453246a0fdc2d383d48b0f0c1c8f18109028a35547968ebd0192561401181d70e72073c14081d527da2ad4aef92350aea42fc31c837506ee0e1c27b8669214e183c9469287043612b43dc87e10b0e4ee48ce89f9945a27e28ced51507da47346a350bf860e042439c8ff9207e) (ReplayFast.packedGroup 6 0xeec2cd4431957e24ba158d197083504260b08109050b4bfc0424109839e042433886510ee20a142a584952b161ada152c6510dcd0a1608493b10a1e14c408480610ca21dc494b81d7083e05841588313038e07dc0ea86710d0e19442188645054a0a14350934515ba18342a886b28863071c33886870ca2116c2188c63092e1da62a8958315211b9e0ea876a8a1f04240eb850f00c24a5c32881090ee2075c158c2b11419143e27183128563294453d92e315262a1423a840922f1042694b86e7021203ac158806103ae2ada182c5bd15250ac60e7929713aa194418286e7021203ac4ed410982121b9c13f867306a604543b44109a52e1b9c158850f03ae04240308ab7941a2336560885792b21f8c94187bb203629ba084c4f1091e14940848ffc8a1f018415881cf252e143a158c9d50562073c3398651142d1fde565802485634a5c1588575839e276a158c6e703ae13c4158848f16263ff4a038c628563058437384f103ae073cac481cf0d0e194415881c703aa1a7434f87f7044e4e043218575075612f23fbc6390c6e12f4a0393e727591b9e94b863580c211b21c4c27f06a619ccae682e0860b19cc50b430385621a740ea81c7039e194481880c7129105860e7816105020cbc0e3833505ee1b9c192416182c20c0ca2482f70712075c18280610c5b2a344e78a9314a229845098a7b06fe157c331827927b9116e24c87f687130c0c19b80f10a5a215ca8e430386060c14030808307120ab431a88a287130bdc19281d702c20c1403084e30e1e28343388c7901060c4c54985bd08b50a862de8b2282c30ab40e786f9071214a4181833720f20c14150816111990e2637c82f706060c141c4829d0c5a13ea1c4c2f700c20c140eb8205064a1944546838910c62adc560ca5106fe4a0a55bca7b2506265c971438980c20bdc1828a8d0df20c94328951d07120ddca0383fd10c618642fb89590fb61f5c5288a7b25c610243e749598b0a43842af8b34919b13ec1c4c303060a0e2427f48b9a386472237cc061060a0c0c236469388360052287c967123a273c5288a6f142629ec2878a968c6b259c48e8a512bc2298222dc967123a294453d8a13029e01c46cb43c7832e066435c4061839e01821b7c54f19210be69de86b480c3075c0304119824e000a06ec6ad0836176a030d56d156e09fc5608bbb15822adc088863506de1be403084e728ba4bb429586790bda09fc32880dd01e60384a0c807d02320e3422c86dd233104660e3802481bb41343494061956e1be41b7863500c2461c82d80dd18c62c942f68481070e0f1c9a340618df20dbc5608ab7022218d408c8b250cf217b413f86510902018422d865105f10186240801b072e018420286dd0861116e78d827f0ca201f422d83870d2622e44ac8cec8d27194482886932562318a08cc6f915822adc31a81d500fa046237cc36f156e18d437c945d25da19f427f86f906de19f435280eb15822adc31a81c720a21a4c29581d504fe19cc46646f996122b0455b81110df2188e33e86c125064b8c506862322411be633e86f90d49232603195f68df32adc08880630dba071c1b78481158209fc3288673228a4cd41bb83870af21924242867d0d824a0c9718a0d22be2a021b7d2c9156e194431a827f1582505c0f8867304561a1c56b945d022207544648fdf0c9240940b686c10cfa4b9c9718a0b12c23ac453942f98d221a7c3b590508233071c32882f91ab204640fc81fd0df2052c958836e95af2b5c9644431878e10c256bcab72762196633e86c1250628345338659225e2a021b7c67904fe19440ea82f90232067c7449085004a0dbc2704ad3a5da13fa565d0d515d12b1e1a68ae095832b049644ac3832e067c28e4ac19a4e2ade02f86a900be28b41924a498de2017a4edc3250ca2276a516c60321da280ea1d86372375276e30189d510c64bec27b49d58c064e94877854f26e250ea4acd4670af246324a5c1f1224d252634486c5004a465c9d54923a94612f41b48578919b40c474a94a3204a2b02464c525091e56cc44092df2b692206ad98ffd204a4302436c69d071a465c42dc07d226d18d617b805f064a180c31a867d0d52255c42d82f7064a180c181865110c64bec27f48638bc6180c50b88618c6e50ec96a85da90b70bdc19285250a9e467a42bc193008204ba1c4d51d0712318a387c52509c636a231ac2f700be0c94174867d0ca21aa45e1870f0c6a1dc6338953d142d1c3e17b805f064a19f43548a0d2ace017c6b98bc305d21bc44f181dd0d82573c4e38a810d0209e42af91f28de3180c4ab46e7840a4e92354c325065e0d443b8463593c6283494186c12b9e2754525462d83aa071c14089db064a1944a8e936707124d8c27f45f98416186a2eec86d150d0f2e300856f079512a6a448cdc88db228c7f9891c88af17b4240839328b10cd6114827c864b021418286a4855f386c66281271af909f6a738324826b37948a58cdc8213493caa2408582123fe4042410984360424352827d2a0e1a7409a820724dd04d6084832f0d4a40fc31d833504fa44cc0ea83372a0e075c09a808509da232409183550d3e1a7432890a703f22f9c15784a9217a0eb41b2946708ae087c3078ded08da17742c989f88bbb3e641f28d3288db3e6c7978d351b7a3c24236825920c112a6149907508b1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c0ef431180c20c444ed459b8ce64bd2188d5d9062113360fa8b1686230184360867f099a188c09181110cfa4a0c3528a6717860c44540907b225e4bec24083770bee290c99a44cd89e215ec89081230cfa2c6c188c6c10cfe044433e92bf0d4a2a0453386730abe0eec854859b0fb617dc87c87bf0faa468c359859f067a0d3c2998a0b099a47a437e89090621188e311867d0af61a945e186588c47018427886230cfa15ec1748ab113921954964867306261b048c292bf2b422a045338ecb254e29cc2af87db0c5a282a58dc76f0d492ac631182e92ada2ac4964833b0ce6357a558c6550cfa15ec19986c1230a4afc352912114162a0453382771db21214245836f14e5188e030862293eb1264aac46238c46276a110c221296d188e31182e903ea074494d862304e207d4174820d00c627263b792c88c47576431146bd96360092311c67d05d21af431186a50ce62ac2311c1d104e227d4088867d05d227243118063041a07143528b038bde19cc6af861b0c2a04541a980e1045e500c96d8c8d273e09ac1fe854f16051af64e482710bde27d408882e92592188c0e8861b022a038414580fd0d792d0e3438fe693eb19f435282710bde13c4088857b05d20c4c9d283d50c2a17dc59a89f5022a0d4c0708c8d28060a2caab838d06ea101c6359010966b0cc495349f58caa19f44fa92be96370a2c0704ab19abe45ca311c57b0c4510561c6841515612c5e1a995ca93eb1b048c28a8114ce282c1bd855f1d96185c13b87db296627d4365494b8512252a589c35302360b82084c6390c860422584c63327d92c1e01d83ac96032b1c3524af18a5e01e493c4add8bce14bc344833315b22b72574c52927d25142570c35b21112b7620b923695a7155c62b415f95a6057a56bd433051e4e2a084c109287516667cd85991e112b4e112934095970c4c563c60325f52afe0cc8c40956f105c5b88b430c8644c2499c5391265290e1d9859a945b142c19d49f7a7621a924fac48b14e5276e36082f185e2261a4eac34f0ce635924e4c9632591252632785e32966285a3eec67d00c21f7433e89490d821a944e38bc304ea43f4540496384e24e924a4c061257924bea6c8982860f192c183492d8a5208b23e1c5250f8524ae292903892470064ad3486d89ce21b242bc2c110ad189e332862691fb41347b548cd809234f2464c6892ac922d603091ea913b138cadc488180c227d21d1c689074521b627989a090c70a249c3485784be304240bc40913191fcea7691968f2b1bfc0a4960485e30bc444d4771a7ce57523b5c391074a4e7c9e888112b651c3e0e9833a8df319cc51d92dc8d53149435446e79ffa54c427f46a982d61f0a2f0c5690bca469c2f04635890e509a316c48b284d18363218963294915d61c48ffc873b0e741c5815e8a1f0344255946a87132c2cadb43378fe62e02197c58714020eeca4d432582864892181c6892b0d0bde37f840506250bbe2448a7a854f113c0ea42a5a66206fa142c81129790a0e293818a85035734173418b8d0e2dda073c5270315036606c80e70049075e5288a97081229ea0eac1b917f904be332812e839f00fc60741cb8d0e49720e3c1c71256122c49641c78912121c499412f91fa4e32089c11313ca19844fb41138cc6199458040f3913a072a078c6030bc62e242ed8637021103ae5c68394810b07d408f881680c3021403080eb04fe19dcafa40eb864a2f0c030408580c20bdc5e1832480c301848ea8061252e0c92030c08505ee01840e789c90d4902160e780612bbe01841978651064a1a3404285ed19761a82030c6a5010a290c35281cf0df20e2403040e18ce64602030c0850bda018432880eb01c2044c37880f103ae03ca078c0eb0ca202142f6811301e21bc407086710d0e075c15241138d0e04ba078c1d701c203ac338806118f218d407880f389d628349418313152616f453d931725c503c633881090ca256249b1943b18c6190c08940e181d619c404285ed0d0e1944295957d0e1e12340e380e101e60a9c43692c101e212ecaed41c781d619c463c80850df2075c246852b03aa0a0c0e3892283ab19c430195890606136435940eb810a03aca33852718c605862a78167259d03ae07581610df202142ba84f7127a12040e381d517ce232465e838728c103ae0b080850bda1a1c328852b05de03ac82688b5050235cc14181c718c62204142843519490a1630986ad02ce48ea140c0850a56058407588b506ee4bb41778313145a0a042388061141a25643f18795152629bc2de83ee8503021451685ed0d0e55f465e8be70c35058627d8ad3010904be29395470d4104269ef822a81e315dc4a440e3803601f2042c16101c6021430640e38d4a021608495f902c2038c04291d50d4a038e0e792970212038c8c39593276213ea071c06103ae03c40718109289218b2078c1d502120cdc078812e81c7075c0308281050a038c2788ab681c7075c03082810a1e075c084828501c6075419b812f8a5a04ba142c061050204240b08a8d09fe57c4466428182c20a1408483370ca2178c48881cf10c504260b081090dce0a0456380848503042414081cf038e0cbc19a81610212073c4e486a88dcf1b9c29886e702c2042425c91e28dcf19440848281038e073c1978b91066918368ea80848a1f10c442b8a0c88b7) (ReplayFast.packedGroup 6 0x4dac06480ed069a49f494384ad24ca1ee49a886850d7e08d44b441918c061a92099c0db1349003e87687b70bc6003c199813303221a9471e8569002a14b48bb41918f6e04cc030800f036a077c2cf8dfd003a3fd420d80150d4904ce199800f036a14bc099815b0322077a3dbc29d226504cea9b8e3c801f27242f5864b21da1b4c0998061139243b42f5864b053a1b4c5678fcd0ad24c6c8bb8c1f22ba2e346b383a906c640641bb82992996505410789f701922c34276800f27f6099410d8655133a280c4b682350e821d5c3db9275250d280e56d84ad0f7a1d7414d89ff8d7e09d44e349f793ee0c2410681cf27fd27de9ca820513eb120c1d849c9a1da272432586d30905276e54086bf1529003e2f18309041a40fc307800e9393077c01f8043007206d411485c921de0814a1e93ff2729077e0da806103bd256630189591406153c2a4835121d9256600a80610836008c00e931f03bd1aee4f886bb13fd024e1aa8092929f28fc1e7430b80c20c2a183c03f220649ec2258910839b4cdc86881cd05520c1a4a5c09f04a61b3a4a4c45d084e200a4a3c3db248924ce053906317ae08c421294aa91df428484784c308d623bc90c492ba66206e2484cab915d52326a3988be918f396c0958d1691570fb41f08d2e913b00648be486d9216068c51c467799a219dc1f18df28fef22ac46e83bb118d1f5630794b08f871654618476b803e00640ef47399dee11ac77e46bda3aa13fa06dc06101b519fe4fc83bb154519de4a38def1be9196629b893281b719640e980da8c47192c5a145f58a6a4efa178cdeb000503a614589f481b70ba406d92ff0ce619642f5919b1626358a06dc0db23aa41ea06dd2ff276203a42fa83d901b629fc17892ff23aa0ba427b85eb03920764a0486bc8beb1b04074459b83920764ae043058c4615b4aeb40e981d2475454240e98b364bfc9d885f52762149433983d923aa19642f581d927d603a41829409039224ac37380250ed6552232cd1d50cb10c16292848f0c9a19cc2f2856914320c14ad98ab307aa0a2c143939f0fee0d9446445f5a3aa19da2ebc22b0bae1ce49dd40e9891e17c41cf84ff03923ff443686e701d217d22cdd1d5257e475453d91d525fe19642cd93b10cef0f6427b459b8bd607245e1864d0ce61a1c0ec94091fbe4e7c324855d0ad24ec41748a9314de166c5f982771425196606d8a0c8cab46749da4623871e54c490845f58826216a2bad095217a162a24ec49d2ba513360ef94632641116e33b9126889f09dc2a0442f85d2339a20acb0b15510e260a786fc870f2c2c82643118a5a03bc7e294a4860b1a240dc40dba3aa036a16ac5bd08b5036e06d82e905a9036e35293b101b509ae37886a481b70c4403080db142609ac530956b1526157c5378661090e4afca1388a30f6646ca135c2e904d60b5635286730cfd09ae4fb831101b655ac549855f150a0ba453786a50cc21a1c339894b09fe349c135852b08ae0e4cabe889d00f2061474a426b80c24afc509827704d629ec0eb937e84d70184316857507121f0c0b3890883170dec7eb8eca81b70c14275830505d2018c97f80db04e249c40e2820d274a074458140db85d2036c18292ff099a19cc03182d50316120497d8b1701c2357c7f1826b080a0e1c1cb939e831747541888ac1152629442af818b14dd0c1618293b125fd0c1606d91d509ed0b5606d82a1a3aa4a0a125ca130faa2a5a0f8c65b077614e4819418b965a4b5a06dc4f10542036c074818b0c9e0c44174842f05aa17d429584e7060a475497f86870ce62c5c0f880250976519c1259137080e465c1a9827325b614cc5378a7b152e2a4c33094a8860b139c9ac844f0922105216ac4e705d2062c32a82a1085e0c4416a92ff0af60c4c33991d5060a0b548ea8b350af60c4c339868700c2036c064864f0a4a123ca9d95b7232e09cc52892bf06f64b944ac42d5a3aa036c074864f089e124435286731aca0c0c16a8b16889f036caab442f89e6139c58d42a189e2062c17492ff054241340e8865885430ba40c5844f09ce195497f8b3504e20c44279857b062619cc9d282a11ffa0c12150c57b06260ddca0389090c4610bc15049098a4a123c6d647d5850e0d3c633444f84e217bc33b81f51642555c826939683171954174844f25fe19cc295864f00c2062c19d867f869e359497a444f8caa0c444a784f109ce15ec27983130cfe19cc327844f0f4a0c16182857b0c460c4a227c06109e6113c339852520ce15ec1898a5106f64afc247852501921a1c327833b129256d4adb92e3232e09cc654444f8af60c4c27980610cfe139c182864f0af60c4c22787a50ce6188e5288a7b0c464b8a3d2c6732462285a311c37b231241a43ed87e30bee1f1c3d286b3276e14cc23a94a715f1113e33986870c9e3ff459e87d5050e0d3c22786232b651f567fe9407091e149419d89491b59195627986550edf530c352442f94de29045288a97085e29ea32ac3110caa253c27884f30af60c4c2de8a930cff139c3b742a185422aba32ac2e9129e15ec07286550d0e19cc33f864701c119fe3278d5b110119669cf80e08cab0c4427989670622253c27986550ce6139c327943d142e29ec52892e30812453c63587db0bee1f1c3eb86b3227e14cca538a208cab253c316c48f06dd188e6b285788b3f)) (q (ReplayFast.packedGroup 6 0x12fc26e81eb1c8519b6016801107b20fdc02a8ef70db61e04abf447980c2116e05a8a408553026c5fc807484ff0f9c77f40118246004467f827f1c8604946fc89bb00e600dca408ef71dea3bec1ac83db08be01840528eff05be3a8c057845b1b3205cc2168bbb16a60aa46b8866d0aae1bbc26b8ee90f520b6222dc27f1c86048c0928df9002233fc01b80731dea520477d89bb1dee0d641ed8061014a0b7c75180af00d2117c025853d0cda116c23c88448cdb00442d2c20719fd14f62128081040e11e677489330486565a22dc0691dd224cc23c82510f563b8484c81b50486289411342df816e03d407d816f02f612846cc82a9885a1e1213fc195002233fc09181c084cf066c77941c19d4601a40ce8efd21ce0f6420183fb1df63bdc39c8557009e066c7798ff7023f081c77440738802081c7f0401182460144098925b1bf202d458d8efd00e6004426e8bbf032a116c7518a27188e0f5477a8ef907ee14144b28efa802301cc0288b1b1dfa04c46fc925b016a02740918ef7023e3a8c0088155094212ec91d8ef522de00b41ac806101ea2c2c01e8d9902e62ac43c28ef9084a106a0aac06101f10046030819b286605bc05a809d00a2290477a916f00220484159935f05be324433684fb1dee0d64016816f03363bcc75187391dfa027402484a10972099c6cc818f03822ac43c2833902aa3be421292d484cf05bc0cd8ef3013a01241338155036a2f2a133cef7005a027413f401180a245bc77a8ef31d461ce477b80b50092300460184bf09a6137c0e08d99007a0044181911304cd09fe6148b78823f01440ca925a80e7014458d8efd026237e492d80b5013a048c323863b023e3664014853d05660b5c143828904fe290477a86d10e7a3bdc39c8073032a3a8a039c0291dfa02740b98ab11df23bcc0148efd00920aa403981559dc2550c0aa407380ce089c2d282311e0201cc13190d88e7b02d46008c03032a3a8c0b98ab11df20dac82746d1816a290477a802900a20f648b784dd0e5e0f3c0ca8ef916163a8c0b78ab08a7b047c6cc8051163604c46fc925b016a048ca378bbf097e3bdc39c82a922de011425d834b80c203ea154c1c11dea011425d82a901f507061ac83bf0f221b8c7e8411f80a22c6c0988df924b602d404e80490246066c0ca8ea3023e51bc5df87370e723bdc25f80691de600f46008c0302de061c0c28011038200941ab834b077e433c869825504c63ba45fd8f0086970f647c490a322dd004677b80691dc2550c5f19509111a004c00890cf0e7a20141df82311f1244b48b7411f832a3a8c034819b1de600f477e80b505660a1c144827f273e047c07a80fb06ae05bc49684bb17963b84aa1830f02aa28742828ef906d63bdc39c916f0da1055618780690a7a0c3c03481550696427ca294bcb8486089a5ddc42d17c22d4a394c729034d2eae0a980af1c852ea68d68ea296ef13545bb8ef69727117477c4b8988be10b423c4b77897e136460c8e4296e333ac77c4b6d88c611e25afc3e11dfd2d0e0a08e42966b0f9477f4b2d9dea2c861f58efe9637067492d4b1997562ea43504b17a6d613e218cca2d0a960c62589c5d7113d2c0e242852105f52bfe02f8a9695ef18dc9ef4af1828e03e2575c52d1c792b6e04e8b18959b036c94a48ff91fe03444ef4ab981b64ae2497c0db125e29ba559c51908352ac61ad842b21162bb403a4a438c8619140634a4189762c3251fc2b302060f641ea81231d1e04eca3b8e2502623522501c527251d26f6030927c934b0b347ee43ad89620eb22fac48b0be9242624186fe91db018495f48d9a992393446c4591840e34ac2c88d288fdf140c2a947ed971a077a2e2c0db137a0bb4520454da0961d8a24ec5670cd207ec9a14315842a23b43b14167996e15a42f5931d171a0a6421a8feb265645da096c56f183e1cbc95040d78bd64abc20d8a030762035c2f592af02cd035e48485eb255e04b434f80d7093a1472096c5eb255e193448880d723a2011c9b281cf12da574c0d0811b016a043c5669555153a068c2ee40d78d16146428885eb1406479c3098999048e54cc4b691d106ca011c030854d033a0c5451c919327de07e41bb81cf0a0619342bd833b2ba6081c102816f0312035c054940501924cdc06f867b22ee19f41ec85c50fde1fb484c90a102a628fc6728cdf025a269251fca9d1c6e3a940824315940617ac309899923a21464288868b23ce091ca99836512da081c0ce91d1008e28e40fc8247039e574c10294051b862a9c19d818901ae2a7473e8f651e123cbc69a80a504b20c5251cd35b0659059e0b395d2943343bc30a4a03890627de2f589f707fa2e324a5c46b129527de20e8ce3256527261fe8482934b2eb42ee86bf24ca26424b6d29d0a922e342a791a692d34744484c56b0ad210720a8c5eb02a111f6052847c8c3304aca0e45f9809e01b423290d28327064c0c780b728f1175e48c81a3150117262e4938288a752042fc4397aa5e529211ac1b50bda120411a81df072e00fc22995330c2503b60da800f01da17b42408af103be08d69ed85690451083e4848ab915fd03b607681df008600fc876815b031103b600787b7171a0ff400787b7171a06d4076839d21de175c30c40ed8f6e003c2f59391036a2e348b8838b06ee2bdc10790b3044e186c13281cf0312) (q (ReplayFast.packedGroup 6 0x5bc5d08d99030a05ec0c381a70aae3bf45bb81eb09f502ce059810b08f2390a085c0b107ea3bdc2008cff014a0f640728011183212fc26184fb1dfa41042d185530a0605bc84f948b01b3066475140b381ca0552058cd6f19fe02c477a810b01b22c8405940d981623bd421290551b3210b4a908efa81670044448813d1c8602cc2768a35208228c40588ef5097e03641ac85ba81b312fc0088d6f19fe02c477a802d013a015436d87810db21dfc0648381090e129c3d987bf01b23bdc3978ef9036e3a8c10f8aa308ce487210fc1991df906de3bf90a10ea2422c332942c81b3039427c80111ade33fc0588ef5005a027402a86d90efe06dc05988ef1dfa087c28191df1df206642098ea301b201a405781ad119906de0858d6f19fe02740588ef5005a02cc07280112ab603e4276813d1c8606dc1e78ef722de0d6402a8a350db21b6c26181290efe1e0477e8483084a0e0c2bd8313043e06642818ea32916477c0b98ef9087236620dbc0e5021603e409e8e43016613b46b78cff013a02c477a802d009203240088efb0836507451a86d90db61b8c85087810f5206dc01e90551a16492c21280a91d460414034866505ba3be439789471ded0b763bf835b2a4a30541c183810d861584244904704f6456a0dbc0111dea3beca0e86e30f5202746cc8b891dee1cbc5b8410b9ade33fc05980b11dea00440b7810b1df606dc5d08d98836f300c0c2817b05b9042e0598c03290233fc04e81b70216061416ec18703d735b459c410b81623bd4a408cff005a05bc008810a836f02c477a948119fe00b40b7801102f6042e6cc952100ea1ba488687871dfd02ce0598abd01ca14040a28cff01622cb2059c0e50a0204f4721814519fe13dc0588ef50af62c84016809d097e004402a86d90db61b8c85087810f5207ac0098383084a07345bb88011df902c605880e509f213dc1ab82dd086a02cc820903f0c720da2059c0e5016213e409e8e43016633fc0db810b1ded0da655f821e85bb0d5c21280e5016213e409e8e43016633fc04e84f7036e3bdc77d8f8908be30642618efd05ba3c1c1898365043e3be428191df0efe2eba16ec2dd09ed0d5e0598cff01ca02c427c813d1c8613dc0db8ef7074e120c77d8c1909863bf416ec5eb053241048b192d082173bf477f84c307ca28d2058c1b71dee12fc0598cff0162042c09e8e43183207362418efa8217039405980b128260da41d38c011806140433581cc8167051403940b1897e0b740db8ef701ca300c67f83571df6111429e87071c8633fc00884471b3210d477c873907ca11941b08095243e10941c283c517021b64a4890a10efe07ac085840f016202cc33185630bfa167229ec04509da47bc586438599fe0254014801124990d5e25f81b71dee00441f18b7718323bf47218557027a22a216ec0b51c8602dc751801105ba12fca47870321d6039480c8425113a06dc77b83570a02051467f809d18323bec2238c0d1b310d5e6008c030cd6162499b42dd81ca227416e90190be202d472180b7017606dc77b84f909ee051467f903f0cce3bfc1f28a3509863bf42a98c4128e2338c96842dd817203946008c030ace4a6499b866909ed06de072804511ca0d8c6008c03036e16248029336836f039402288e506c6009440880e5008a23946008c03036e254485e84f70cd246da123c19d1c85039625082471df612cc25d8ef501ca138c16e842506ae33fc4dd85ed268d0d5e20d80111802300c050802d283a1b6c37187810f5255fc1c08ef706ae0d6c77c8c4716da3c045ff85a7209d03961238efb0a7a109407284e7070914f61238efb09763bd420d84a1002214f4273814519fe00b4a0e86db0f0255fc1c085bb9dee0d6c3978ef88a7b091c77d84bb1dea106c2508011283233fc016941d0db21b6c85087812afe0e0477b801306b63be439784bf09ba041c721441b87b60fa477b89bb19fd0e1625d8ef5002210b46cc91ab19fe0fa444842dd85ba004427884e3112d0b761238efb002212fc07284f109de22b425d8ef505ba3bdc22f804f07b210b46cc803d20aa05bc0bd8ea300d20e1429e8cfe870b0294008941d0dbe0c1e393855b034d0b7627784f107b212ec77a84a100220fec67f8eff014200b4a0e86d90db61b8c09487810f520b7421684271b323be482a900f02de05ec2818ea3247606745d542dd802222c41c28b6d072a16ec7808601115d039625d8ef5048e3bec250801101ca3bdc4dd872f19fe3be41f4802d283a109c1ad830681cb12ec77a84b9048e3bec25083db06b20b74072813d028a41547218cff1b3200b430c842d060f472c36d42dd8022300c45384ff085a366401e90552a360202123c66d090612ec77a82470cda12cc25c84f109c613bc77f82dd002a3be40088c01072a22c446f842b0812366418388ca85bb1cf49fb8c9c848f12ec33680111802120c25c84f109c60fdc27789691dfe3bdc3c2841b083a489c36882dd17224e94123895885bb010c25980111802300c45d8e4309863bf40cf8ef305ba19ec82788810b7e2a723c2c4bb0cda120c4b484f1097212cc601802300c22c2ca9584cc8e7b00442a988bd1df91ce6a6a94408cdb109425d8ef5290233fc2508b210cd91b4646188c1118919b604e866d005a004402a86d90db642843c0957f07023bdc1ab8013079e) (ReplayFast.packedGroup 6 0xc46fc802f016202cc25f80d51dee041c77a80730026050477c8e430852507c6138074820f117c08340d5813600c46fc802f00220fec26e8e43014202ac38190eb20e22d4c03a80d51dea1094250803b168102ce0588efb013600c46fc802f01663bdc1fd872f1df210a422e80750dca1bbc3bf87a908f6078c62a81cc83c70fec3978ef91df63bd460a8503036e07362ab8efc836f35ac37940b39df600c46fc802f08be02cc77a8107885a0f6c15440b39df6117c0188df9005e02cc77c842916be0aa2059c0b100e60504721840100763bec5af83651df6117c0188df9005e004415481b7084a3bf41d5819f01ad02c677d80311bf200bc0088cff17423bd4059944101621b8c21284290f523be44008efd0332469c7518503078902ce77d8cff07da3bfa050c0311bf2004425f84dd27ca390a009c365097e004408383d907ea10041fe8ef719fe3bec050944108be02ec36c87ad211e0efc00983a91c8613640598efc820f0d9425f80311bf2004408381cd09ba390c9f28703200243ac36f944119fe00ec03984e703c64392083c10703663bea083c41b19fe041c27380728837026c20d8ef7006237e401784bf002246c402a909f0db643ac2318ea302ea469403a8503084a469a059c0311bf205dc2ab80b288c712fc1b28ef70836026c00880311bf200bc02a86e30f52117c36c908f077e004c1d482be888b352c77f43a9802246c4800845f291e48647518efd190e2aca083d0651b32106c1b28ef708be12fc01d8065075210940188df90022050472190e5020e1b9220dc36508e212fc0188df907b23e2401d926900e6139c1d48d99028210948728e430dd242bca0f41cd87b2531477e83d90e5e106c8078503039a12fc0188df90022118426e8e430aae151220dc3d90e5e12fc212843d1b32106c26e8e42883700c46fc801127ca0ffe38190eb21c90f160188df902ea02b436c812902a50e160188df902ee025c0089443084a2d3c8724369806237e4a0f870321d64394212842b1dea0ffc24141a588720d5c6cc86eb0e4e025c0188df902ee06921aed41f1c850b7e16f944319fd0b7e1ae8ef7006237e4008805106be1b6436f908f0e4e0b7c0b781771b323ad43a1851922de3bf447782be85bf00444e48ef51dfe3a1c780860f05be3ba21afc03100a637e21aec0311bf2004475180ad02e2510c67f802b013a0d743928723221a426402a8153069645ba1aed44319fe02740188df91d4605c40d2c01103490d5e0188df9084a10e48728d988697140c7f542df8146069216ec4c3057f0654721424d9c8602ac90c421f89862d0a109c207076104e62128429075201046cc40f7806237e400881991d4605c40d340e5a83a084c4a440b9884a10f45c98476816702540088b5b288102c6a208095173100c677f80b301723664018816f02723bd405883d900220fdc77b8359290233fca2087f50db208c484790b91e02183c774823301da3b8205cc031049a02ca018c0b9016600c421c9054806300c467f80e502aa018c05840319b32014405c813901ee007c00c80b71d460184106803112d25432018c0b107b20044a2086db21d6025409c8ef50062109460540f781ca018492040b981ca087c05a813d0172010c07b40b982723bd4072821f017233fc0168ef901620f64008816f057e3664a20809508562e6215fc21f016a04f4072806122b1093601e844b168e30046018b4a843f390c77c81391dea02cc058801129020fdc67f8ef708ca41cc05980b107ee3bdc02584c3043e3bf2123c02d290d087e05980b107ee3bdc23281391dea520467f802d1dfe01b41ec821f0db2423ca3f8d4b033e3bcc239860f1dd1087e67f801100b104e605983fd0161041e84790a1077e004c083410b814a004447887ac817302d401b8139069502ce77d80b107b2004405984eb028a04f467f8e4301723bdc1fa8ef5283a1b84852821f1dfa066475182471dd24784085421f8022507437187a90dbe1c9c052855708c2069c401816f043d091e008941d0db61b64850802d1dee01240528c01180601a4057948f101e199412389050f2e3bf4231845d1e023be40cf8bff06d63bcc15f824d0d8e06b40218024849b0d741af8902848f0044a0e86e30f5200b404882471de611f42ab819f1df9091eaa1948702de05cc6cc823f20bd02e6059813d1c86051467f80491df6029405883d90022117c60c84c31dfa0664751806901761c9486982471dd202e46cc855b29ed091e12a810b833e3bca05cc0b91802300c12640bb99fe004447840b9816605141d98405016102ce77d80b107b2039400880a501663bd40858cff137600dc77b806106b203e4a3c82df02de02e405d80b51d46390c0db8efd048e12fc27d90410aa6067c5d98ef3264e2a72123d135135d06de052855711de421a085c0b31dea029405883d90022507437187a90216087c0db8efd0aae2c720dbc1b7048d087e212842d20aa36620dbc0e5154a004477a941d0db2423c5bb84fb036e26bc77b916307ad06de0088ef5283a1b8c3d480a501620f640db821f1b3241542ad842508fd087e0b980d8836f0044a0e86db0f021b6409490a1005a012405883d901ca032442e882510be2e846cc803d20aa03dcace842501523a8c08281530cca0b7481d410b802202cc77a941d0dbe1c9c05280e51806)))) (q (q (ReplayFast.packedGroup 6 0x37e4055804b084a003c01a8ef901723bd41ad801308ce14cc036801118fe44ac25f84c30f323bdc20683cf07aa14d429f904d23222b9a007c00f1d46065c779825504c60364774400f805e33fc009800f080612fc06a8ef7079e007403281411c86022401a8ef901723bd41ad80311bf200440b88bc70f36038ea90908a81ab004c16e84c3043e0702017c089006237e405c8ef5006600d477c801308ce004401783d900aa1b641fb80d51ded00be05c8ef5164202e4028800f097e00c477a801301c63bdc1e7802f0296120c82684f881c700440188df90066022402a86d9006a3be423383b301ab306c4778e4301aa3ba43078444805f00d477c8195289a00ba06cc60f1e01003e0078e4301aa3ba43078f0104c6099a06ac25504cd003e01a8ef901723bd40188df90026507c06a8cff06d2366406c82071dd209447708243001e435a06cc0311bf202ac01a8ef908ce00441ec83f901623bda06ad0010dbe0d7a05cc013006237e405c8e4301aa507c80086df01b2014c67f40d5897e130c06a40b9817247f467f8eff07ca3bdc26e83f281ab0fcc77b40b981aa3a8c0ca8013006237e40088e4301b233fc015809d00aa1b6485088ef017103661c28d99088e510a06ac013006a3be40188df9002202b428291ad288a33fc38985fb215e050472192190173507c77b84bf07e501ce0b780b9186900ee2158b6480273bf40098ef7007601cc5af8efa81a74784239874880e700ec77e80131dee01cc06a8ef480e73bf407184830076004c77b84471b320e1459a8cfe807700440188df91dfa00ec67f802b013a015436c8129214200d477c80131dee1194027806d00e6390c05581050f2e06640cf8ea31de60cfc3644073833a3bf201dc0311bf200ec0b880d8807703dc0598d991df6029407180d300263bdc06c8073028200ec018814d020e30d404085af03a645d2083c44d1216053401a8ef908ca013c018818d066600c46fc8e430156067c7798be320263b82059c031016637e207bc0d301c6120c223811e81a700d477c80131dee0d842328ef5020e0f0408580d3013a028c774860f0b21034e01a8ef900263bdc232836101c6034c77a80f70e4600c46fc80110332442c751411f870a3662085c0351df2004c77b846506c2038c0698ef501ee1eac77d80a519d5041e06980e3006a3be40098ef706c211943c480f78f021e640188df9006600d477c81071df6120c21280f70819041e3c08799084e305407bc3830a0615ec189855281a7004c77b80351df200c40698df881c703dc07140d3897e1364a2380d31c8503de1ec83fd08023bec05280bb0e4a156c07b40e387b200c46fc8ef501c6100c67f8199033a3a8c7218171048d038e0098ef51dfe101406c8efb006237e400880e302e2029418387ae81c700d477c82d9023d004e01a8ef900da00c46fc801118aa3bd4019835b01c63bec052845d084e004c1ec83fb19fe3bfca0e86d90dc604a43bf87a9081e066416c85c71d463ba411d80ad0d92430c86282171dc1004e37991630025026e9fb85528027026c26a83cf06da007401880e318aa13dca52807f033236644c7801281371bcc26a83cf0062413404d40e389aa0fdc24183cf0de606dc2938aa90137458c27b4035813600d46cc80311bf205dc00981a505bd026e01a8d99006237e40bb801307ee524c050870321d60d5c2414035806a10e477d81cd088210fc04d8ef500223004601815302de038c08386d9283a33fc62890d681c700d421c8efb039a3bf42ab846101c63bdc052842503c61cbc23b83fb021633fa0e6c0e31dee00c46fc94c509aa06641ec83fb188e3a8c67f91ad0a064034303855282a702940088efd06ca155c0d340e3806a10e477d842501363bd40e68ea300d20ea42318153033e3bcc131954304aa3c0477485d9047e038c114446380620734751806902a600d421c8efb087e109404d8ef517e2063419983a9033e3bcc13195431e02106e2ec822a87530f6c22f804f014a2f5a0e6c19902a700d421c8efb01363bd41ed845f014a10940188df900223bf41b28557034e11dc0b887ad1d46433c16e89ae806b073477d809b1dea00c46fc83a9006a12fc26a84d91dee390c22f83db16f2034e801941e806b0ea40e68efb006237e40f180351dee403c39791950a060fec75191ad19fd00d60698cff295608c460b816f006a073477d845f009e0ea405280311bf2066475185af00d202b4294841f033e3bcc5f18ee10bb243c47808ee904c6418a069c1cd1df6117c04d8ef506b2013c0f183a90a6602940188df90066101c008941d18361b648478129135e19840cc8ea300d202b40b880d302a61b243618fd9091609dc2b29034878b01a40b88ada8753073477d80a501363bd40088efd0aae0d940d3816f182e33fc1f4810b10010d9604d8ef500221c94390910d020e507467f83651dee0fec39743658e42041c0f1801101363bd4392910d283a33fc8678efd135e0b7410f88ef0383070472141e381363bd41ec83db0e5e3bda0e6ca2f05bd041e25f809b1dea423c85089af01423bda06ac3dd1dfd02c690c84c30e161e445bc409b806237e404d8d99016202ce0bb801281630ff40d9409b808210f403f91a90a5210f488a804100fe0d9420e833918024cca03ac339266500be0188df9032a2ea2009cefb0136) (q (ReplayFast.packedGroup 6 0x13bc54242dd827e101c15f84e309de0b7453782df8e7e4e3216ec4ef0d4a13bc16e8d27139d0b762778bc315261a1c09f84070a06138c32792e30ac629bc4e7848b0a6a19843398bd304e64f0a125c4ef05ba0b7c18392e309de138c47686a50a06193c3018a6f139e14d43d291a32986092c19e844f12390c1e27788ed09de1a9415f82eb09c613bc1838b05271a1f043aa831e860f0afc27184ef060e122c53743078c06178c13a8a6f271a04bc3e0855d0f9248542ed42df85ba140c15f84e309de2be4593848b271e2c7c16f89f100c2269c17586a52b322c8c2af92eb0ea60c7a16fc4ef1a4e1a9216ec2bf09c613bc16e8ad115f21024245830705be27c403089a70d4a0c8c2fb860523da172c59185330fd6198496e877b04ee28a2191c67323461acc19e834f0a6628a47ec82770a821f444a287732986446c4b842df8daa2ca403082df134d0c1e277855d0ac250ac58f42df84ea0bac332848b08124f545e988070bee14cc3b095230d710b7627184ef14de1afc16e85c70a0613bc0eb8a9b123a3f6ca6195a9287a1f344b38a8d14261fac8eb42dd83460afe27882bf09de228a16cc03908450afe2788af284ff0e640754267891e14747fe93250b9d04b6300812c84b702740518d18849b0934233846f1f8109367de84691f95091e8ea915c84770b2c0904239824a33a211ac3e507d63ea210fc3bb147d085e6b0858a83c70f9470c41cd929a24fc2048928834b017c0eb4153898641ca09cc0610e1d04a61aa8a350b0e02c208fc0031c1a37fc70487c31c0d042e2f18a19287d00e608585ed0072149c345816306662b7409440398d16149c2f6811f021600e420b81a50746077c11a87a7264a0732094c6a10c66405a01cc21703c60dc4085868b0a4e17b408f81390f4e54d480a81290a9e054c4408043007e011c01c95f7298a086c6f8930a84330d3498c41e3842e042c09c868b0a4e17b408f87a702f6078c24795a10a9e3fb404d41cd8bda073210bc10b0d16149c2f6811f02721e9c120925502f6078e2f68481039b2cc487184588273149c09c85150b3504e608581c904520e3c0ec935b0b3605ac09c41c1827a116a0dbc25b1dd506960b4920682f717b478d4153848218ec09cc19f065904a634c86332011047e32891c08217042c19885ed0a4e1a2c35083311611042e08585270d160cc42f68ad90a35042e55b8bdf0481041e29489e722d503de038823902f21c743a240e5824602ca071d46f273648b206cc0db26a201844c340cd81b603349a8806112f5035635d89ec819b0ba4059904101b61afc4e840bb819a032c4bb40b980c221fa059c061026502c656a88ab1f2e0f9469840ad807a02dc0bd80f4814b30f4a8f40a1926e0eec49240898cd245ec81f951f008e2d02039cbc3250d01560ca819d27361472020c9e91fa100ee007944b0fcd00d67ae8f64806306645218024805f06b40124013864608ba008cb790f1a40049f2400f806237e40088013001e3bec05980a50aae366401d8ef500aa109461a816f034e1c94857802f1dee0224126402f801e3bec0598d9900763bd402a8425186a01040408339005e00d477c8c0306c604e41d5852d0be5015601d8ef5005e015472180730fa60226017800f0166366477b80891f1205048d54089806a3be41b0910d219e003c77d80a5006237e4008957701aa4f1467f4073801e004c77d8557014a00d477c87ad1ff501560188df9015600ec77a802f0026003c77d8557014a00d477c8467002211ec3d690af283e486425f91071ded00ee017800f00263bec2ab80351df2119c0188df900220d6c213827f00c200cc05284770f5a1ebc3c187270702069c0688992805f004c0078efb0aae00d477c801100763bdc0178ef501ca0fec67f403b87b200ec0178ef4807700d477c83610026003c77d8557014a119c008842701ca11dc67f87ad01aa433cabb402f87b2003c0598d9900263bec2ab80a50022100405d87250f5a01cc0d3400f806a3be40188df9002202e477a8033001e00bc1ec840307ee33fc77b809d00aa44342fc402f81723bd400980351df200c46fc8011015a00bc01d8d990856439405886e90a6a42bca0f82be807702b400780b9002600d477c80311bf2028477b803b0bf20364857808922dd0286056800f006a3be40188df90026119c03680111802300c07184bf09ba02847219001009602ac2dc9223013a169477440d9801e00c46fc80b91dea00cc01a8ef9002200ec2fc90cf221a042a017c0ad005e003c01a8ef901723bd41ad80311bf200cc0098467002203dc6cc81071dee00ec2fc80d9219e44343cc840d06f2042e02a944701aa33fa083c0351df2119c6008c0301c6028438187992a42103207bc35b08564394576840c81c70f3c1b6801d0042112c24184490d42060486e8c9900f9036600780351df2004c233806d009e00ec89540ad806a3be405c8ef506b6004c0188df91d461414a2287190432038a017c0311bf202e477a8033002600d477c8011005e3a8c05681710a0a1042058c42b16dd022657d82dd06b900ee05c8ef5006a3be40098467006237e40088097013a366467f8afb1c863bfc05583dd016100be05c8ef5006a3be40188df90022300460181950906390c055803b1b321124017809d014633fc774861104e2060486b402f8062) (ReplayFast.packedGroup 6 0x1b441480611062002c42480670e361d5c8a991d51065019e036882900c220c4033800b019601a40bc406d909246e4158400b9056002c424406b81ca22f2006c0cf14b1002e006864b001620fc030882f1541002e005882d001a0184034806d00ce01ac4178acf1076312c3e68685046d021e21c8080801b0ac4005864b02de021c047806900d61a8c34380610cce003403a808d24b24be420d93571d5e0d4c3f986030786241c87b84231d5a140c24785570a8e29644c3883710a21ec41908728811b01d4006800b0cce192c034806b011a067c6b281050d0e01842a78107a78653b4211410581b60bfc754408d84561764a57407583320b32006c0610d0e192c006807500160184034806d00d63aac115808d105e070a046c06d00d201ac755800b0c0608aa03ac181030608fa006cd93001a066492c400d832e364a005c075031e088c6c982cd00ea088c6c9806700da002c0cb8db8801701b4111806700ea002c6ea818f050e3742005c28b00ea088c0c7806d00ce374400584e90906373c2ab8842801701d4033806d0446056c6c981971b72041c0ca8d81031e374441e84c31b8e30f46e0800b1b26019c0368b8b06720f54a7484f507f605fc45e81191991002e033806d00d63684006800b011a16342d58d9b1ba60b040f78731212e43bc80086d91b4e0414610812303ca3322145c07500da019c1118b8b0c963f9a111c18f020e01d4111828a859b065c92c428b8672019c0358b7d279a01ac0339357032a35e46d18b7d201e0a2c6cf84c310790a1e355884a8447056c08392ad031e4be4158418f82b6041c03a833900d2019c0358199033a067c6c98d891fca06240c78d75201e4ab46c890430aa612fc2748d6f1aba330c60c8d9482b74f0403a8107044601d40ad8d92847f20bc3504223883e088c0ad9356820f0ce416640758672192c0308287020e018403a8b9700f60ce4325806900da01ac11f852d298e4ccc122841f1d5508fe41d883f00d201b462588310fa21dcc9298838820f01d4158830d0d4601ec118808700d201b4035810718da107c755823f1d6e0d448038ec285634b2c421428b832a403c325866b23fe0ac203ac1830672192c03a82d705161a8216bcb9727c61a341178b97032a01ac5db8343033230b2166c64b12220a2e030882e850f20bc48842438cfa292435241f58cfa0184360826283ab1f743608061130e036c0888625102a044406d86810c4218748ab41b982ea0c52072c1b905d60394174903f0cce498409180d88373048c06640938d1a024a0c8c98f039a2494494894508ea3dea074cab9078226aa042c6f109ca021402f94c309ce11b2042c4e30109031604e9220810b0214272876e810b021427381d309ca06440628679091a193c074918f03aa0a9c0309169070e12f4138811d8d364e5a074c0db01d2044423640e998c2082436e408583a2047428594fd010a193c08e850b23f5021625c852d24f6031424681910c9e047485d81f50cf206e40428205295a03a401240858322021208ec0db091a1a44991811d04860084143870503f60474a2f8242850f07f4a4e42438c7a19e49f0819f05b62bd208ec05b0d160644062867901b60acc25f83b3079a40349f0819f032e13745cb82e30dea1ccc38287150dda0b3423380af2b621bdc8fc824324121c04051910481d319e408e80e900260b9a0c8c4e70c8254ac39b8191050e0314285848d294a483425e869b051349ec13890928323193c320850b096e47ea062c1d1091a031427284d519821a92062c0c50322139416b86790d6e1a920c8c0c505120a2c01286450bd219e424684e109ca0dac0c885da84fb0a544c340c58a160314111827c818b138c2838689231e460c33c85190a5a149406280e903a21b1228cc50b0c9e4cca283c50b0c9e12e4999449d930e0bcc505447f8a9653c4a14447d8ad64f22110c221053911ee5ce8b9f0d41114625f893b0a72114223cd39b0476192223bc64b0d0e199c8a2447383460c8452c446990ee15344474463861e223a05dc855017623dc06788e888bb1afc52c4415882a0f3a22dd5bd07f1114629a894085bf2cac16f8507025d113e4358a4f11c5113644a837f122d112e0238880885f10bc89242c384ea0b0a224d3d1067503ce01c852b070e03cc1cf95da888b139427786bc888319a4341857512dd0eb63dd84c8814b480c052916286f318041bc42d985b21072093c127286d0d9e1b383ac831716f40c5443f807235ca215c0db28d9109e06d94108823036c9a843f9a30a29421e0c0db267d08ee05f823a8757178c9c8411393c6044a1d4c01f19010e8e00f89228723036ca064325864a14021c0c3d908a10a16326828481bb18dc06e40c5833203121abcae9262102262f5838124060d5c1c88088870b274c4eb438385d21714820821a870319a481f838f09390de633489310bc62c5481f437183360cb2131c0db205905d62b08277042a0bcc62e84330eb21d4c01986850fd643e411b93f30b9a17445ab809902ea10ac131846921b50db613b82f30eb21d4c3f590f922921a9c88d436985d2391a1b2d14922ce446a1b0c3d11fe215ac8e8435f8cd24e221aec3d51eed0d5e24e9162869b33cc1ee8cf48647326c1ef8c88860f0254864936085bb13bc125c24b14f6219431684ef09e211b2125c24b05ba))) (q (ReplayFast.packedGroup 6 0x192207dc1430d060b4c18540eb88d614cc2338097030602e40a180eb0c720b4c26f819511660482075c46b0a66119c04b8183046202e4a998907017a050c02d80eb032a0b441b9847909a625cc05f8267037903ae299846b08ce025c0c180eb0b6a3aec30440eb8a6611ac233827d012d02f65c38c25046630e205cc2312a6608c401f8f28812f014404b8f710a86083204bc05b012e02e405e80b501f63b3a05cc05b012e3d440a180b901d60654767877910f6388207dc87d1c4103ae02d8097191e050c11880eb09a6137c27280fb1e6e408ca428f3f061503ee64782310466371c8969257209e4832075c14303363e54647805b032a08ec0908ecf05660b441698f0f0ef208447108f3709664d3205cc1430336016c04b8c8f0046007405c8fdf01d608ec09082d30cae0c0c11140eb803a008c7ef80970462137c27180eb1e6e408c9e4838d090502e6011805b012e323c11880b909a6137c0758f37204608a4113897327920c6c1fe848308861a3a075c01d191e08c41198dc7225a11f444040b9803a008c0a1819b1f2a06540908ecf05660b4478787790422388479b80fb1856089a04bc14307ee13740bf802117de193c32584fc81170154020805b08ce11ac23785330116025c235846f03063de40c18f5701d602e471340eb846245fc6e682331e7a03b45ca409788de11ac04b82051ef102e643e81951dad025e237846b00820154299846700b6060c045cf7f049a32ac1fb81e480ab01040ef804100aa08c4299877708ce183c7308179036a360202ac04108d60154045860f1cbd022e118828680ab01042ff804107ee1cbc26882310082016c02a85ab0b4e1634098802b00b6014c04b86cd0db205bc84b887516ea35dc86f81c31af101562d085a706d601545de8ddf07ee4cdc39784d1209d01561fb80550c1e377404580030872120a045c231046654cc6ed405587ee1cbc26885a10b4e0dac02a864f01d50156118814707ee0dac02a808b29d6024643d82ad279d022e1fb836b2862333202ac4352825010602d846708d61184237808b046214cc0208e6f1d263a74745836b00aa378c05c8091005200b46c18e85087a0fd425d941281730dac5e88c4709b6134405c80eba66e413a05ccbd106e602dc8274091828e3a6c5e8805b0b1a169c2d085ab266e39240f790970db2015c1ec83eb0e5e3a144a882a314810156230846f1d3a11ac7458467046201547498e9b17a2016c0988091188e41d44a884e909d617541ca88a280ab00ac064846108de3a742358e8b08ce3a4c1b58e9b00a208c4299863b00aa22e40488c4720ea4de46c583d909d213ac88788a302220e543ee80eb032e233c45b85490a7602e2048c58d0b563924029896b03dd015643e8e3a8083016c23384610462010402a84dd02ee0f541e78fcf1ef632842d385a117d6050c23c40558462010402d846b08c211bc04585331ee63f1c6038c93028601540ca8ed106e6024426984df12e602fc0cd8f9703863ce418781e109ca21ec711817102622dec36441e19ee6050c18541c38bb252fa02acc9300b60b4416782cb05a63c448cb8055038606541b9934283870acc649805b0462134c9498973155a195c81180271e7227bc860920480ab3e5c78882b3047e3ce40ca82111da1010623584610a66098402a8f73180e070c020819b032a3e5c768809105660b4411f8f1104223ce2048c19501223b42020cc0702861184235853309d20c2c649805b05660b4416782cb047e3c444b98f3913320f640288405087a01046e441c38286070c64981e100b606541b9924912e50786274814305a20c2a0e1cc9300b606541b981c31e220b442d48478838707840ca8ed127ea024609d887d1c45015613083d908ce1184045809109ba0fd402a8f7b1eda0dac623802d2a4e16340f4800e80ab0fd426e83d900b6119c230808b0122050c0e1858d0b4e16842d5805519423ec478b8479005a0acca66805680ab1184233805b03860f242d584dd028606541ec80910a660a2c80692d30786140c293923b00aa030415881ed10f638b48d68eda83db0acc2c681ed0e6a1df40c742b19d4e46b443d8dfa85171184233805b0c02070a130c05b08ce11ac230846f0a6632d47c28fcf1f8e050c0e184dd06d6065411d828b1dba0f0c1309457027621f4717428b8c72190c9cd82d10b61079626e949717dd077e235846f1d22119c74c83f70e5e13441b5900520ea39d40ef82051ccd077e118803f1b0a08cc72c81e503be159ca778e8083cb010c04b8de6836b44b474183f724ae3a5c0f283d100460e3c0308dfc82f30fdc5e68231046639540da9023044e05e4023828a82f33a5c741817903ca392a145c36307e640149394287850e54cc7294287846208cc6bf803f807e021a04bc131012d09f60ca837284cf22d40308240847f1764111d2db0c1107be86f95331cad079661083eb03c907a602b86d9212e07a486f81ad29323caa0f2d501031d070e26e8143188e0f5c650802117d62efa0c7c58d0c020e542e1418386d605fe1fb871082ef13743974097812e05dc92f805282f31fb480a415b819a228c176806110ed04664c389b304f904167c385951ee9023e2f7945b2b890236074837d159901b654f8aab157617d45574069873e17c45c68c9f071e099caed40678a220902005c8430d82) (q (ReplayFast.packedGroup 6 0xe3c241421785420c2410b42a1848e083210bc5eb0c360ff430a81d30c9a085c30480470cce49640368bdd033647fc27c42178bd6186c1fe8615073e13e410b8608853f1144145c93b0cb224e2143cdbb1a66540c7d2428583a60d5406b93ae8503033c18a427d8cc218d2133d409083a3272130ca59090e49b436b8762847f1d3c9578522845f14543b842118ce608420bac5ad1a3d057eae281c5045d04e62c98598817b0ccc0af407380e602f452d4073a50e01cc52e822714c205d40e991d52372532c8ee89c10272297a113c1d303de064402f40bd94b20a843ee8a61017a0ba48209284817b0a843ee8a6100e629744e0866314b2089c2de8a3309d213d40308a55112a26040818275063e1d4c3af82c70b2a1afc05e8a62844f0a844e0807314ba157c2c080610fca415c4c041758cce475481f83091382532c52f817514b6074c113813882eb532c52f8061130247544e082750cce40fc1748a330b7a45b209cc89500c2260417582750b8e0acc02f8a610cce29144ad813914b60c7c3ac875308661fac87c881306ca13a45028a55053a11cc48741398b8e0acc02f8a6100c2260413a889514b217ac5e194b125de29742fb8563027213e452a82df02ea295a09cc5c709d204e2113d1dd09f2085e8ee86671786166c1b084990ed104e603080e5253a04e410b8a5d148a295c8a687f90eae0c7a10bc275019e44f49ba871e80e305ac820806d237213e49d1855d23ba06440f7806112ea27344a98071053a52c42fb89c1042e033c4414217862a26b2038c061017603e4041800310d201c490091b3138101c647c807113b105ae0f7819100be2a4c4e781ef0322017c11f822704c223b44b3816b03de4b8a0b5c1ef0bd60ddc18f875323a215ac2ae8643047e064402f92eb0946122453d94e50a96085c2fb874f062a05ac5094261847e089c1bb91d10aba01840f7819100be4afc18f8753261a4baa11fc06d2505089e0f7819100be23b413a822725c6158c9d48a6e844f07bc0c8805f11da09d49b4822728924b8c13a86630ac60bbc8b0422783de064402f891c843f066419642138ac61f2a0c8d1d5276201b42f584f709f60bf40c8421186a60a020d2d5dd12cd064643180e082eb57ec6b14139aaf6065c891406d80da05d45e185eb28122a442a8819b1b1501b62f5817500da064430a942b204656a42f5942b0d0e19340ec8d63044e04e463c86a109724cb20c8c06d034a27d2036c1750bd65024036942107320f5c9a381818c1e0be2036c18100da17ac0ba823f0d0e13fca0495310ada06420c0c5eb02ea5024343818101de037c4088191896a162a0c0c1a5039e06240f781a5047e17aca04841d090608140368aeb079e06040ca8261042605da036c06103de06942f5940902ea10740368525091e52cc2908ffd04220cec18e83a526960a12036c5eb034a120c3098605047e07bca04841d079e08140418261152601842fb806d0322036c10f419183de06942f5940902ea1074241808304c231e40c84261872a017c10380db12de3ddc7c18e0d1b6643a47be845f1f7610a4154424d917204d41f683e10472336211fc5eb09de06949cb8233840a4102113d5fd1021088e1d285eb28124d6cae3421987ca0f7469f41a583de17ac03086872afa327c18280f3067505d6337866703de19cc02f8a930c6e50ac2f595d72812162c1e88219084245740ba81a51e3105d633786670ce6017c549867100c217dc0368175043f098c49781a5207a0e420bac05f152617dc036848302e901b651a8abb0ac601b210cc6370bd650242c595d703de0184a5995d304231aa422441ef83de508c98f8b8d073e1a4ca11896d032e067c91d41ef8c06255c30194b10ad213dc8e883fd075507b635f899482eb0ec4103820512dd002e005817481a7002c06941e78016079a0f4c00b1875079600590c283c3002c39541df801646ba0e1c00b21e506f60058c7e8373002c36341b580161bea0c1c00b21a505fe005880882f3002c83141778ff6052c451417182e22f1a08cc9872512282a085c555276d03fe54795eb14c503ee53e86bf14e503ae102903e81731a8c04b8bc3017216f453b40bf8cc20b5205cd1b911321a8c04b8bc30cce40fc8ea82e9017e2a4405c40bf8d46532c5e1809700c2067c1a892f90bee29dc2de855f01d602fc4af40eb81d626145268a7881d7002c4bc883513d606e44d840bf817e188c48991b91132068c53940bf817e2bba060d25d266208ba05fc6a3012e0f6424140bd8f7e1d7c33281032a72189a05cca65138a087c53b409794fa412451b809194f601844c284f5113213bc52b904105d213a45328321237a271402d8a0881171b0408c40878c06042a02dc34f0ce6275451d92da80ab134c9cd404190f6193c827403f80820154045860f08ce11ac1188533012e060ca99805b007e02f202dc46b0a66119c04b818301720244165814300b608c4a9980eb0baa03ec043864912e6065410c80bf05fe13ec2578b90817f08c4030833b017e00fc0c440bf80c212cc868409188d614cc2338097030602e40a1805b046254cc07585d501f6021c2e981950242134c4db8649017e1a7c14f80ff06162c3c27293970b3610e404881891be6244c479890f11d644f442c40bf8ba626dc350830b09d23572043c231003202fc0608087017a) (ReplayFast.packedGroup 6 0x224102903f0c6e474403481d90bd60724035822f096e45dc55a406b8112081481f863723a218e42f5820700d203b48ea806106aa0a1413380d7047e13e497b81951a0e052a034c0ed0bd6475405283d50012072404481f703a619f4326857b00d2066c1aa819700d60c249c4863720de081c8d080b1050e372c6a38e8d1e263dd4769860f00523f5440f406b81124754076806906aa17ac03081d309f201ac567860f0906059c07940b180c203b40e9808915464754034819706aa066c2f580a507aa00240e481f70cfa193409184f306124e240a586370192010c8e891a106ee03f4638829f016207c4220810f0252027406382bb216e1d9c17a412999ea05cc663410f9afe05cc71c40c79e2a0fb478840b1a3aa03b405283d50392043a034c0ed0bd6475405283d50012072404481f700c21934119812309e60c249c4863720de474410383770502052c058806901fa31c492581a08163351c1238f9880d32a8c058860f03da161c2ee86bf00d102c609480c701610a0611993890c6e47441bb8089040e17ac837863b09e603b48ea80a507aa00240e9867d0af604f40ca8281051650cc09480c71f3202c4551428b80fa37cc14f82878caa3f246a395031b950a068ea8195046617ac044813d271218dc8e8863b01da02941ea8009039207dc0e9860f203a07c40f681891be608a41969554846703b48ea80a507aa00240e4808903ee13e40ec806500d6183c0f6823328de48442414233846622f46a382479d1a553c7894233810227e410289b48103351c0958e8c80d7022410291d5011202942f584f903b2019407683d5001201840e9903f0c6e4744aeb84bb039e02040ca95731be6242c220806b0ca902063fd80811121085e8fa8e2283e3183cab041ed9f3a3e6409c89f8818f28045d6949b0bba19540f880698a6a29f2004c00923aa0334076819706aa066c1d985eb039201840e981ed03b250242798fdf159e4d6c0128065273a031c25d84b900d224220f6c08923aa002406680ed06aa066c1d980a500c213e418493890c6e474410383770296032407e8039042e059c30781ed00e6276c25692650f7a0e0c3ae83bb0536088e13a89c283db261c4ce865503d9085e8ea80ed07660724052810f83ee1824030807313b612b478f87bd133a1d7498440fd83a617ac8bb82231a0d03b60e991b900da13e2066c089033608cc27a91dd09de47542f58355032e358c01080190392018404481d3040a40fc31c86372816474407c80ed06ae178414e40098112081400440818caa093445e4009821e00242cd85eb00c2072404491d5076640fc31b906f23a2081c0878009042e13d49f3863924b202940fb81d30cfa15ec0408247050e052c07e92f7050202c43078ded027227e40664287832a148c24180b105032a8c1434247811217ac81f863720de074c0408061039247541d991d1040e043c004821709ea4f9c92c80a503ee0cbc1118d0702960654a1a8483048e28f44be8aa3070604140074247876619dc32a867f0515088e0768b690539085e8b884f8823f048c52089a2821f022481f8637040e47442f5906f24b20ecc8ea80a500c2074c27984ef0976575c08780e50ff655cc241896f10d9043e44d86bf0fed033669983e51f49002681f863723a20ddc04482070bd641bc31d863924b20ecc0e491d5014a07dc030826503a619f42bd810f07b213d48ee83fd0102035c98e80f7042e0e740048287117a27e40728034801303e41d98223032a033433a80e5001e047c2eb8131020a165400440cd9b0e263c15b80cc8447031c3fd814d112a22f469093931111085e92c80a503a64ebc30440f7a5ee148c07c814d032a1fec43b8895112619d406880f710dd043e044820709f2043c0d080b7029502262f5861b08e2475410b8051080652048739397242213b418491b9271205041c780891fd218e431d86370b364744667824706ee10d4221851b050201cc0ee84a50f721e4c1f8822315463dd2140c2811a424c1a140caa313f20eec940422386d20fc41c24217842e19342f5861b07ee072430a91d5219a088c1c783d10ace0f3c0e9917b225a10d4ad8895104e6464426884430a365304106837706120ba403989bd24ca033c14a875b0f7648a444c42238bd6186c1fb9396842f085c14089f5042e0a042f594fb05420c2430d84350552088c27c42a9839201840e981d91fbe14ac034922c850317ac30d893d13ed085e2f581c929f60a8434182e90c2a074c10b858b171a0764321855d0ad60a0449e925705520d5c30485eb03a613a4277893d0c2a01842fb867d2b1e01c404880c900e640ac4c38983131a17d44bf42a9850213bc2f5861529f607241508309042e162c322864300c241640ec868301f20aa4aa895c300ea031a154c5eb29f6085c30a8b8d0c110a062f594fb042e07642c582a10612074c11184f90c1a216c9cb42238bd618548ea94fb05420c245c6858b0ad619142ae864303a64054030868305d217dc27284e1032a1d3c4fa8223053a55440cd82810526086a140ca9d175a239c151928b050249f2151ca99139a0d045084223832a19f42bd90e3172a41dc34f90092aa2066c1118a011be25552111c293050e363449042178bd6186c1fe81c90c2a074c15083090d06416410b85691ace4ebc151822309f10a8e341864d24e6))))) (q (q (q (ReplayFast.packedGroup 6 0x18540b9858d0c0216ac5a2825321be09a45a48231202905ce05986950c2a2d341e8907500462d8417e90cd08ce2d14129818282cf2d9c0598b4d02c2192c327816709f612fc26e8b5d009e11ac28083d907fa2d645bc819b0f222d5412a80a30369041e0838b6a82cf050c5a880ed01b61a5c32686990c96193c328813d167603a40ca818d0fba219a0b0c0b329c5056e2d590cd00460f420a9c64b0c9e050c26e84fc812b02cc04f809516fd054612994cd287104e6326864b0c9e19440748acd06fe10aa094cc4d088e2e0a08ac0510646041e083921716b9041e1ee83e516b103865c78b8707ca2cda059c0e1016603de325864f09ed038607080b301e7192c32784fa81c302cc34b862b0c66192c31880f301b60bf408a80e118be0b84088819f158621cc62d40f3840a018c09180b30c5603cc07b8107021e029435b819d0a9e052c064812916a231245de809d0b6e07e400741298c96193c17d8651125e2b3413184a70f661efc094855b18dd04a64e782b92051043e3258651021e04a4097c6bf084d04a632686330d32192c6248c5b27da035a087c6330d32192c32882631892316c9f685dc820f193431586330d32192c32885330d6e041c1318c490bba0c9c0b488730fba083a083cad301fb192c328892f0a72109a07bc62b0c961a9430786b481e7018c09183d90336067c0cb814b019203cc1fb83fd01ee2d445de8c5b189e3134235815281ef1a5c318851d0c9a192c3278651125e03a456682630722121c84e85350f762d9c65c8bd517ea325c642809d015e13142be9117056a1e2a079c19f0d2e18c40cb851d0c961944079892f04c60e4429a855b195d03ce5a88c5b18ae42042ab86df0e4e06aa076c65101ca192c0ad40e78f2206d2059c0b317864d7206bc8e10fba2552059c20703f2192c06b80e71526228c32580b304e203b410286970c9a1a6432786950ca22d44007876b0b2a43446278dc508f503b61028c5e81cf02949ae40d781ae183c06ec62b05f24d7206bc0d70c96039c54980ed09d603342de80dc81db19343258b3281cf193427580cd0b8203764438b6b19663fc41f48c8881af193c05286950d2e1934315864b0c621da42758ff1019a0e042188b5919120fb46414045808a2392066d07b00120c4c10d40c78952336c10b40b180e60054971891b0f4247549718061131a03442bd89cd22a2450c3ad8a6d0f7613a49818312814b07541138300812300549ef4089851a486a038c1d50601005633980150fba199c50680150ce607bc02f40158cce4a0c00a80a500e2149c04886670cde2a4c06a81610b3501c603880150112199c0308671016229bc433848722821322058c63906dd01c600a8639014a140c04486670cde2a4c33986710ca6277c4f28071090e158c01c89b9284e1ecc84e836f11fd029605286670ce6273a052c0a50cce4a0a052c0a50cce19bc5498637016247440f78377018e158c54b40b1814a02c4333866f1526157c56080c7890e022413a865322c102c63338a8c814b199c3fe40158112199c3378a930ce619c4329863705f6029400a8adf13ca09d405891610abe158c57e81ef160902c6562837706fe474457e4015814a199c33882fb0ce618dc05889df13e227b44ee8535018e12943d987c71fb6451c203801513f5031e1bb837f23a227ca058c0a50cce19bc54986a30162031c066809703162b22066c6670cde2a4c063855f0162022413a80a50ce20bec329853517a6101c333801503ad031e33392830d46033404b83d9018d03363338a0d0cce022413a867105f603342f586670c6e19bc54986530b160ddc8b0856325c503363338089016214d413a80a50ce20bec3378a930ce6194c2f280c7171a07241bb838b03ee458481980dd0b2e163c78e40b181120294333867105f619bc54986530c6e296456880b10abe158c58f81ef164d02c613a916106ee0dfc8e88b1e814b199c33880890cde2a4c0308673014a02c406a80d7019a2a1206bc2fb13ca4bac3a9892f063d0336333866f1526029405880d50ce603344e740d58abe158c59740cd811209d405886670ce20bec3378a9309921eec0668bf315c6424458840cd8112199c33882fb09921f143dd82750162194c3518097062614d409784c711460ecc240933506ee129403940b18cce19c431b85f10161031e333867109ed02c69b784f6814b199c3388ac709ed024631b86391fde1ab4658408980c2199c95f407181aa27ea034c687054a07da018c0610d0e041a004c061001214cc0e9867d0bd602940189041299601b417485510a9e0664076807123ba02449d18d63265a01cc064902b09ae205c4bf403180d200240cf819d033217ac0e484ef09d2477427a8d630aa6035c00c802121aa4cec07c803128164e82034c009033e066405285eb0392074c3268299045202240a88609071e07642cd861527c228e4034855301ce0e8c19d8439193e2c5a052c009014a458c26a951e81130024241815080d704e4ab8400981120024274806989da139410293948013022403491dd039e13d41ec800900c219f42bd8205040e40fc820863723a20fd41fe828700d622f40728d231eee540c6d5406b80d202241029041207e18e410384f523ba13bc030826503a6033406b80f680d301840e9864d00d21a2c035803901ce166c9f4833a80d7) (ReplayFast.packedGroup 6 0x6ea073c0052909038e0028fe681c3001499b40dd800a451206bc005221102e6002916a8167001491c40ab800a2ab2053c005037d022e00286a080e30014324404f89de013a02fc6652545013e030804f049609fc27180712556044c15f80e50d0220543aa805f0115013e038804f0495017e00286d3000a01c429582dd00be179c64c80710726138c27882bf01c60c2c22b90d720be1fea052c06101c9027e73d812b1a65025e164924880e3025c16e81110a560e4c2f680db027e029404f807124e2417c22b40a58c7e318436e8453245901c664f8070813f00147fe84bd0c72191c9e14097a71e01c603882dc812b006c00e8578811b149c0084053814a4b22027c7dd0601012e30186b2809300149918880808b121c1d691b2807f0014369402986fa0332008d2a5001229d405c80fa800b0374002801108060582008c011000a052491740118c9e00a432584f7000a00440768141007e48ac3288263033e2a44097403f8022192c076800503ea00a4066808d0282036c0a5815b18122f1415d89ce8053004401480ec80230014059864b0c9e30cc008840307f6100462b8c4f189a029c03184fb097e26bc3c790cf214a1eb44a38425085a2e0ca55823104dd00a603180048023317c32594e1019a001434b864d0d32193c34a8011189e0f741f08c4d18ae520427b814123ca11ec25f8bbd084a04a4009c3ff283d004632594e1019a02cc61980050d2e1a643278695029631341f38c57290200a427b814108f6316c25f8bbd090600cc051804b0156507c21287030e1242bc3cc90eb214a43945c1843918a647841ad8467081e31240dc908b216a171c0d68be500263072002c053002200fc317862b008a16d4325800518d2301463b85951526044412140058c66013c34c8327002218ac02280050d2e025492184d905ce012204ac633009e1a641938045000a02549098048812b2a44008c04f002200fc317862b008a16d41ec80050a661a5c319864b0c9e18c40b0848100a64d7435180a51aca1ad404a8a93160617dc2908211012e116c57f409580a600140088161090218ac6b2854f083d014e0cf8004809f06640024045808a4d745e1915c8093193432580d6808b4d749d8864f000a067c31586330c96067417082fd09f500fe00883f702c10046008803f019a041c008864f0c9a1a541d3803f16ba013c0598b4d000a186c21a8b61033e11940698b548023004401fc0050053192c32784d509ed004600880cd0c9a193c1d381148023033408a84250c9a192c3278651002205842238501170e048c19b823128f500460b0864b0c9e03341f28501024600140598435088e025462180e1194e067c014846518ee09540f240058022193c326803f000a18c4315864b01ee0c9201fc0050022192c3278501028e0334022803f07d61a5c34c869516320044325864f0a02048c27b84bf000a18c4315832502a60334022803f07d65374029403f816618ac325864f0c6230dc04f832509ee14040a984bf0246051c5e2882317450046002804500920584059864b0c9e1a541ec83f707fa18540088c3f190a325c65c809f005a0d6461086d90db61b8488690a1214a1e740c7803f24562f5427d8147174e02ac09391e1283e06e41598c730cca13040d6827b03ee304c0cb825303622fd42fc8bd3235900fe0598c3f03364784639401181660ff41fb83d905d2192c327801109f612fc9158101033600fc61b8c39005a0d6423583bf0f221b8c04e8056807f012404f803f08d603a46448c7716f2095407340e988d603a46328b7921563082074c46b013e09540f4403f813e012463e8c9b18d2308412a910d104200fc0c1401181661a5430a83fd07ee0f640918143028e03a404f8011192a1b7c37090a50f3a063c0798bc9174a4784634819702e22fb2079cc950dc2429488686d9013e0124235894b11de2ec48f090b5178226945da40118d2e1a6434a8c9b19122f640088b1881d302cc61b8c3917722e6c008c46b09860042002c04502c200140798c5b01d202cc619804907ee313c235819b01a63122074c0050c96193c07494e081e7001406d80ed0166192c32880f304c608348ae819b232213ac07e810e81e70014076864f0c9603a608b84f6800b0584079922b07ee0334002808d01e6058491583f7019a0114074800581e6058491583f70c9a193c00280f7189900160b0804501e648ac09c83f7097e02cc0b38c37013e194407280db178a0d14604815b1916095c23781bd000a07920b3c16101e648ac1fb814b8c9a193c07b413987ee0334326864f18b6023464280f786c62cc2046c6510c9a192c327808c81e705840798c5b01ee12041fe8139190903ce0798bbd008a05840b38bbd17b20f94066848107fa04e45e240f3808a058407984c30296059e325864f09ee12041fb83fd027231f20a5cc4f07ee0fcc0a580cc81e70584022864b0ca203cc091892f0c96193c27b83f707fa313c8948c4c82973134074c3eb18bd01165b38167167e0584325864f008a13ec09180f707b212041fb83fd16ba2d64261846b16f21e3480093e51676051c09c8b50808b059c5b3816124560fdc25f8b3f0c96193c280817316a20334326864b0c9e19440a5807301d20df40228b5882e7048c1fb804b01662d340a38b3b01464f9438490af214a41ac0598b4d0d2a)) (q (ReplayFast.packedGroup 6 0x199c18c80f18cce40fc1848091ab3613e2047c2710062024404780310d3e07140e880750a9e08b2073c13907a1024601880910a9e4962048c0870062199c093848f045612540488153047a24f421d4091810e00c433381270456067c0cb85ef0936107428f869f0a520a22043d4cb006300c497180fb010e2bdc048854f0a910246a1d85e30c06176c21f868701221ac428b80e68123012c00a8525233d021e07d803125c6180c2f1808710c20452043c0fb00624b8c5638603246a178c04380610d0e03c437893df002a288c19d8091078e202c99c8188812303ec01892e30212268404840fb8062258c971409984563cea042c2f30eb21d4c3f590f904ee0d92018c1f9041e23b40ed80fb178608cc0d28061141a086404c8085021600c204cca0d01321d5c3ec831f277204cc27880cc8133085413b87410eda1fe411b93f322364cbc8eb8099067e31120edc20f01f6018495f806d03f206945e182330cc609dc00a8563042a4a0c17c85f720fa173419e87f90fbe122424380112af6013a07dc06103a628342f7827101f6033449e81db04364afc1fc931304f9076e2e3805302bd03ee0e98a0d010a03ec5e1811303a6283411985bd0bde1a1c045810f041e09e40fa8ed903b60df41fc852b250507d62f7804f141a2f0c11985bd262a122c00894b300e5043e2de89c7042e062c98a89bf0a5607d207dcbc30226074c027820f03f2018495f8a0d178608cc2de8279210628345e182330b7a158c13c956907b20184138848b0022043c1318acd03160fe4a3380fb038a1b9a087c5bd04f245b207dc3770c2e15fa065cbc31fba50ec2bb81f6816302c4545408584d64b8c352808501f6004403092bf0ce2043c0668bc304664ee42de87e50eba08bc35a85f7049600fc974826700b6032a117c2570109032e11780cb09ce090a117c061257e0a6c13a81f8810b1a943388281041e03ec00886a500c24afc08780cd010a08cc39d833d03421db43ab87d905e649ac09984e7250506863528061257e083c13b86870712446c97481a501c6014a042c6a500c24afc13b80fb002219c408780cd27721f6c3f190f90fae1eec1b2900b034a021403940fb8d4a018495f810f019a54f4a72854b2af64b8c2fb860501f60cf4119820f277216f43ed8c6b21f2101c37e814d2245043e3528061257e09fc119855f03420044a9e94e50a9655ec97185f7067a03ec107827720fa08540d285ef010a142c9418153021e0fe498992e881f74b8c03092bf01f600e492a824725d10686352857b045e109413287ff0e8e0684af9820e84cb08bc97d85f7127a09949718283041e452413881a4850757cc3524265960208be0f7928304fe08cc2af86a50ce20fe411785850fb61f5c1328281a7be4b8a132c2652316453213fc6a5079618148c889fd25c6539429983f90022099413ec1ef2505099691f9349228d06861ec86a507f22b2c938893d25c6069413293f28217198425f84f707b2157c2bd82770d4a4a0c00a848704fa1dec3ef87db0fd61db42c28365045e2b2c97140538d4a530c00a93df25c6014c08581d31419042e0308263257e083c13b822f0865014e35294c3250605bc0d080110912018495f820f04ee0fe497181d7178608cc2b1805303a607e450692eb0cc608bc3cf810b17a5014e971816f0342004424494c3002a0d4c029427b88ea0332133d31700e5095e1a886a4849731ac20483f8848f08bc970928283572134008405380a606aa0d0c0530341035602980d482ef014c0bb424380a6228a11fc05308d9028602980a0839b014c0e6423380a62a4a0ebc05303ad08be0298ac0844f014c17d422380a61f3a10dc0530c3d08660298846842f014c4f2421180a62882107c053142508160298ac483f3014c4e741f580a6277a0f8c053143507be02982dc83db16f406641e9a7d200420f1c48f00210776148807083b33ff400841d5872e01c20e5c13510ed06fe28d8010837b48ec00841bb876e0ee453541b98916409c3309034836b007c8aa41b1a38e00420d5c73b0d6e1ad454985330bee56f20d0c61f0bde043a0c7c3ef019903f6023836701f9063609a818307d604c40f1418383060634282834c831b08646a341839a760f746a1417386724cf20b3c6ff0199058600d8019003a025414880a5893e01c2027c04f014a225c01891b92501013e0b0816714d200c403091d51306270c13a927f14e22f0ca658a6b14da157c0b987590ea61f843f590f925d6013c0c18a66809f00c45e18a6b0cce0d949dc8a07019a00e402781dc830700c48dc895d0c4651ca0b9c03123aa270c030831f130505c62f7939682c30584018816714d2291c0b8818306f229b40b982230865060e1bf837b00e613bc0664173a3aa00c20b8c03102e247544e1417182ce29a4535855f148e00c40b885bd019a01844c1831f0eb21f845c2837f09de01ca0b8c16714d201844c19157063d059e004803082c301844c14031a9be29ba002c005006101a6002806882b700143f94153800a0a0a060c0050181052e002844a828f0014a464143800a51f209fc005054d04e600292b4825f00144954129800a253a093c0050395045e00290b0822b001450b4111800a414a087c0051221041e002865681fb001444040fb800a50ba07bc00524b903ce00294f481db00144cd40e9800a) (q (ReplayFast.packedGroup 6 0x12422c822704962f4c6f481cc80d34e94971806125ba1adc00a806d141a0834174830b00d20ddc87087e5257e1d7418f81f8810f4e9480a804a80f34e941a886b92b5e066481740678c1e0be41a886b90c7606641968067202901a600a86392bc9019e1a8860f0d720be431d93ed0d3e0664196801500da18e40308225099900f61038351274a0a7486b803d0cce40fc821925900ea100c0a4860b0a9e510c81780650bf61a7caae403da74a57cca2185ed127a185406685f7007a015e5e18233141a02fc027404b86a240bc0cc884e807b07242cd82292bf900ce5e180092a2205aa018c067086e107a017cd6f097a13dc27c8149207d00165e180610d0e1a8c01880090cce023c008803d005e021c03481612962001403a8ebb018200cc118804b17b6183c03c83d909ea100c24083fd2976026402b819f0122025467e8d0319f63414051825101490256a5d9209012a343c6888d13014602962328178812b52ec04a8cf119c2097468b4095835e028c0bc8269043a1d3420591111aa22d8c6a14091813a024404a80a504b206bc062936d02f209a410e802d0e9a102c886909b1d05031604e80c521360b048868f450bf23d1a062ce651cbe398423286ce814b029487f8f20814b4db44d4802d1e6a16547994095812a3b947718edf005a568a04ac0a5012a39047508eeb0256118a04ac09d018d024604e8091012a029406280c784d251a43a6802d221a426c72240c5813a3bb47208ea11dde3bac09580af08ca375a052c251036d025604e8ee51d3e38fc0168c228123024412f825904a63c82048c09d012202547918e4f1e4a11940f34095a6da287c0168e50812302743b281af13de4444a32802d0e9a04ac1378e5c80af015c04a80911a8d026681f82e9130e282c52c849d103612240678753062e233ca67888a8123346c6848d4f1aae028c232949e80af199c35b833d297608c481f82e900ae027404c8091014a3c9c7a78e631eb23ae412c81af005a02bc71a40a58cce40fc174806108d602544c38a0b14b2046440d90fb019e09641e2409981323bc475085051ddd026604e80991e1a3b9c78e825110410266030846b012a05e4128811881234db44d4802d0b2a3b3202bc5ef0462199c81f82e900c21a1c12d809102de0ce4a8d824f030e015c016802b1c31015e333806100ae1b7c3938099012a3c4c9b68f528133261c5058a591f66069a04ac535009d024607c807f13c237cc18380fb1b9614d4a394079806200bc01e8ca280972bbc019c0310cce1a1c0308bc30012023c01e802f010e04bc3d3876b052215e4052402f8062199c81f8209178600c4004866700c213a404a95510d0e039c06984cf0d66447c075803d0096126481f8647092e023caca90f7018e183c048848305d208ac06680111662063444788770132249c9e68079005e00ca04cd3d3122e0214227403389d2033425f8a2d006605bc04c80c52c063b3423590731a2a33bc68e8cf904a21152063c667207e0ba403080cd00121a1c08483a721962c1c2f681170a5e093406393d3122e223c43b808510a503ae018866700c21a1c5e184e901ce034c24b84992aad034e01886670ed102568dc8030807b00c427280310cce40fc0438bc30062199c27783d5019a023c008800900c20ba404a92590a6601d475d84f3007a432cac680d315de093408580e38916013a069c4ef09e6563425880f1090500f6030803109e62f0c33384ef019a023c04380951d7649642999043000a17dc17483d50022002434386a30212120c0c0860b1ad214ac22c80eb235600f424282932976038c0b786230f6e042c669825501a647840d4804f03761d243ba83470692040c595830f1ca5042e030888f10ee09dc027810b11aa474c46b410b80c221dc13b91d910e2021446d40e3922e2c4c2de8135111e21dc13b80e28213033410486fe81d7199c0048bc300c21a1c2f68d690a5648b401e8458812b00c433384ef00122f0c0308687299603ac258810902862cf4a03809503b9042601884f32aa213bc075958d09620ba403a80f18012018486583772996199c5e1868701fa04fc7f28273019a245c9e98b13086616f40e540eb841200c4a6584f32aa22f0c33384ef07aa033404780110012018434382f70906060400285ed1ad244dc03a819f05f217dc01e922d031a1214447887704ee038c31180790f6e3f7c0d6803303760264b018ecd07be34549be8cef1a3a33e412880c5220102661f281828067096c019818307d608d47d685051d9100ceb018ecd1c4a3d5404c8e8f1f7e3b54233803304a22b82071c91727a62c4c4648561077616f4330906c807b00f40c2814681230184868408f806203c4277904105d213d427480870122038c03080750a9e147c294810901e200c407584030faa13bc043854f09ea023c048806101c601d428f8529178613a4291864708ee1a7c0ae80832aa20f642818cd11786013c04e93610dc24294085826d04a645746c3410b9c66500417840eb8062199c043854f0122038c03a851f0d3603ac30d410980e6013c42c8901237a23aa07dc9871416098449a40f1978600c433380870122038c07880610d0e039c23f40e38cce0184343815b0839024601880e30cce2f0c81f830914060242071c0310cce03ac49e408f811e49c404781530062149c343806101c6) (ReplayFast.packedGroup 6 0x14fcadf40bf817e023c0508d24817f02fc69440e39a9a14146a940dd89ca00c206dcf6d1a4a02647b9408980064a3202bc3330a5a012c0f1806901120c4402b936681ab0914a5c40d386660ca2002c0051ef503167158e310a0a37da061c055002102ae70680ab1c0a42f4703808f2b1a3352055c08507aa381a054cd571c5233e204bc091014208e203bc1251cdd00167c085051d7d000601880090002001401840018002034c258852d018a01dc2b9952f0bbe06d4223857302b2062203bc03129f20312026cd33011e3e62000c3fd0001001627283f2800300c40628379096212dc671800100d2066406540018062034c00291d5018a00c433484e507e6018427981f3032a49440a680030bf60de425d84b10e8616342508483032e10941c68d69004a02a40b280c301ee0cec1188b7304e203a40268001015501362c38a9d0bba1afc59589d080030134051800104a609a43a6874b222243ac86f80771b3901364638da516ca3802002c031018a139433480030fde13cc2fd837919c60fcc8b18061096e12ec258874301a616343f880cd09060e346b4809703e60094002828f017223f41148370800b000c19d823106aa5554138800503f6028c055804d0002094c134880d0e9236e487a8dba815734040478f04812f025c0558107023623f2069c39b0742120a066ccd1011e37ca065c043037d031e321848d2271031601883fd0012000c94681ed0183000c4ed40bf812a3e0a046c063048101b6046806300d901661ec805881770ed406640b1876e0332052c3db019902861f080cc81330f7c066409587c60332049c3e9019902461f680cc811f0f94066408787ce0332042c3dd0199020e1f580cc80f30eec06640758a0605b2008c51d002101b628f801080d3148400840678a460042031c4170021016e0b4801080af1064008405388260042025c1630021011e294801080871494008403d8d16004201cc687012500ce00185c88063000c352402789e6100c87340159ab6047425e40059e8e3acc2828f488007000c00291d50066000c002867301b64b8c01c8a0d002a23b410780850349005603092bf006217bc30a85f700664b8c5e182330ac600540088003000a009c19e92db0a6600f49d8804304ee011c0af821b029e06e42868204808f000c01e80528087282c10885f503e100f60018005004e0cf496d853300664b8c5e18233002a00448b993b1041e158c13b803d029e4ba201ec1b9009d009e01c8a0d178608cc01880150022000c002802725b64ec40cc803d22e624f406683d50b7a3e6c76383bb0142053c108403d806217bc30a85f7000600cc9718039002a00445e1803d04461ffc3b981a0807b005401981d68073000c01c80048063000c00280310073074c0c84031800600148ea8271141a000c002803325c6018401840338006349c00240318ce6036c10781a5010a4afa013c00306a6001200ac54f000640dc0024003802a000c577401580060eac5e1805b004e18e433880150cce01b411992e3141a00cc0f78031019a13fc2de81490282051425e869b021e184c30d86af04022362019c027002a07bc013801500da19c40018bc307aa0bdc018c0270cce19c400a806d019a000c1d5863b0062184c2fb805680631a742f68b3d0669009e00180310c36081c0018027051e0a341d5829d006640fc01c8ebb02ed00e6030859f00da4902019c003260200c600183ab004e0a341148030804f000c1d5802704524b0c1a8821e804f0724001802714564fb4961402780b6000c1d5829d1786018434392c30aa203740138033041640fc1198a0d047e018c0668b3d0b7a1e54131892f031610aa019c023003e006c03082f7167a0ebc01982bf09e20c2c08f4027a586006c00183ab053a01f401c8cbd06a2009a019c023003653cc59e40278046006c0cc93648007016c0018bc30196009c0fb828d06a254a408640318d3a012a013c0030196199c31d8027002a01b43388351021a066435c85f703de015c066402780062f0c0138673075207da013c00317864f7c37c915c80072f0c03095f306a2000c19580b90b7e00c4013803f0f46120c323864517b60ff41ba9556804f000c19885ef06a21a1c0138a23090600cc30781810d7218ec9f64033817214940088687066217bc51183510656074caf98bc30c2a17dc01986b724b218ec11992e3064e05341fc80e3042500ce2fb8bc30a6613bc11992e301aa0fe48f6804e804f01841a88003065602e401883312be62f0c00a86b50d6e183c2a793ed0a6224f422183d503a24472001c35100ce4e9414e80790c1600cc92c80750a9e40bc34f80030cce00249d280610d0e13bc279848301fa0e1c8719354800700cc333903f00ce4e9414e806115e20d4401992590a9e00440338079274a01d43338a3b178657cc5ed8ebb001217dc030829d007a46e427c83d90902020c80a87a7016228e401380430176000c4348cd3026a011c6688d871bd20542023c8f511f6142447b404380c2004492c85330086071c48c95bd1219010e6c68cd11b0e37cc89d825f1bb235ec43c82ab03c237a42328c6a8067019c01e8033178657cc033807906a200f430580870d3e4e9414e906700d21ab451d8113033214cc008823325c6158c2fb80610d0e283480a90e30f4e0cb416c83d71472191c1398043008e)))) (q (q (ReplayFast.packedGroup 6 0x2f9c3d38b3102362452008c009009618ec00280a5027a0504037802b01f60b94853819501e209c405581f703da006ca8c894300fa046a004c005014a050401580fb05ca03c4001801103ee066ca8c80090bba3e2c696808f1f21004600280a5027a01bc0ca8189009618e40a0802b01f60b94078800300c2083401181cf0f4e066c01f852f033a2cc42ee80111f1e3e2c78181191f2102ae7ee819501e2000c13881f70336006ca8c832d00fa15c47c840a581f603c40028061009601647d581210ed609c4853404581c602540488fbf1f92141476a402384920832002c0f1000a03ec011804500de045c051804f014a1afc5408a7f0256271a052c061130e262c4c4853900f200a48194047808e02ea002c00508ba008a022c113000a008c07d8061014a02ac02780730d7e261c5408a7f0abe0112055d30500450296aa58022800b0224015800503de03ec05281ed113d0296052802b000a07bc06e802301f61afc46888bf00f20452052c02b000a008c03088770d7e1042002c0dd01f600ac0f780db07aa0014a4080a50bf6018407280ab1cd6021473940ab81ba00ac06d8005290203ec0f7806101ca049405540a580c203940758e6c800b037407d81ef07aa01840728005014a3ddc04380f8814b0184072802b03de037405080a51ce63dbc09284bb015503e603080e51cda3da425d80eb824a381a06dc061005607bc3fd90cb085e036c0028087154d036e030802b03de1fec865842f01ca037407d8bdb154e02140418d228047008c089804e804703ec03080db0046000c54a8991151e229413a855f014600ac03980292751036e01180fb000601840728103097e2a544c88a8f0abe011403981ef00f20f5473640d9a8ea4b1203dc07b02e5008e00189d08013008c00d8008806314d429f8a86804f009c01840c386f200c205fc12d006102eea8d8030816f206c01840b5853200c2058cc7b006102be1848030814713d4018407789d200c202ec68300610166335803080a319a4018404ba07e00c2015c4f30061002605e8220800f00c417f8309032a06740614005806200140038003001213d48b1812f009e005e01884f300e60224014901b0f721e4c4ed81ed031d0016003800500060036af680d8800f00c400391d500b1001e018802b002e3e0400384e920820034028804b09de017202cc031001a41040028a9d236900ae01880171f02001c2749041001a01440de805d008e2fa400840178062005c00384e9208200340288005033e3d840cc819d1d7e39bc0578127153a0c340ab87130e2e215c852800f040247847a1401780624754018800709d24104006805109de01840028877002e067c7b08a9d005603e450a8e0a8057011c199804b15ad005e0188007002e10147b984e92082003402884ef1a4a00140308f8100ba07a452081211c1639bc01584c329b6016202ec03100c200140068877000e410427480f91c16232444a92c50a7249b200bc031000e13a4820800d00a213bc692800507ea3db401680590db21dfc81f86390c7618dc3348c471ef60d6c00b8f81037e119c34d8047081a162c226401780620034003904109d200140cf8f6101362a7434f93ec801b00c427a8007806200341af8031001a01dc0a08e6f1f0602c47a180a3016a003c276801707aa3dec7b984650b2a483c02e8006816300c400684ed040e02c2003c0b5001e094c006800503be05fc00391bf03ca050469240b58062003427681fd016334947c181070106441c7b6405d8986067c7c0401780620034276872f1ee613cc7c180bf016a16540428141028a01746d78a6b1eda39bc705905d016202ec2128016816b00c400684ed09e641943978f6d010a3dca03bc0311a4a0034276810706be0f52037c4ed0061003659280fb001a3dcc002806f00f2227a037c0dd009d014600280f701d5003606e83d4800b00c403080e5000a34948ea8050800b00c403080e518b2048c00680771c1602d406d84ef02aa51e495d80b7000a01bc6d7818503d501be018806101ca02d406d800d00ee382c09184ef02aa4aeca3c80b7000a01bc103813a800b00c482080470a5e1fbcaba8004827700c403080e5001a01dc705812301b613bc0aa8a2b0325036e03080e5001a01dc7058123283102d6018812301ba13a49ca400d80624594018806101ca048c05a8e0b01b641040068073019e498206dc031024613bc2229476816b00c405a947909de5062028c03100a2048c03081312b5a382c0e080b528de2efc27480da81ab0374883405780ae0a72069c04b035603540694133800649f2097d30f006104ae13a866300524e9a093d1d50061047e6c78df3010a0476ab194948237363c6f9809919a1045e32d865d14d5038e05481170142038a08bc1171a8d04662ca80e6822f350c2828cf4822b00c48b1835c82274594018400d801a261a087c0dd0829043606e813b273612f2084c1090122021c0508d38821304246a080a51a91038e0718cf68217042c04880871a7d042e6a980831f69042604980951f5d041e05f8f7701223dca01ac58d006a311c1fa8bdb07f63d7c7ad81751ec103f646888dd0a7229aa07bc0f726a6234a07bc53f01ed03ee8b1803081ef14dc45f40f1801200c2075c7ef1f01018e29580dd03c6018c04d80630197078c06540e9890e197436540e794d6) (q (ReplayFast.packedGroup 6 0x7c1c38d5b245a02cc9ad816500e2333c91e401f803e00440f780f1002a014400380010d1a120c0a58022803f07bc000868d066253f40b84015802e00ac0f7800700de563400a401b855e008200ac01500c9005e00980dd002207bc030802b002e173c01b84bb0036008c0568b0b0972000424185ed017e0b6422c401b81ba07bc030801300562c2c1e740178022014425d80170d3a45ec25c80010d1a001c19880488033018409940178022014425c800700021a3400b828f01c215bc05c80d6802f12e406e81ef00c200ac00984bb01ea00dc20a802300021a34045801100a2001c05c860b0bc6541406b4011809603740f783d5001a037400880030fde0004a1e80f103de013c5898917006201e40f68fc8802307bc00b80cb00020184008808d0905004600180dd0056005c0658c4700224b140de8195004612ec00f800528ea226a00bc0070086005c0348003003207bc06e8c470906059c05a919280330004031805305b1005e02d80008023000456780d300ad001e31c84af03de018401581e30962037400180110026043c0788007122e07b45898045018d004ea1e8000802318e40f7807d018e01bc01380328003000c0938000800f1fbc02780311f923ee404c8d56800b001400b8fc30122351a002cfd31aae02547e4400183de004401380130022001425d84b70002006409a8007032a0d2c062813101510066008800501ba0fcc009802b014a0d5454e855900490016009802b00ba0d5406e8005153a006c63a80190049006e05280dd01ee006c06c4025809a3e92002c0dd002600ac02e80a506aa068c0278025057a14b400d80050a6a027a012d55501ba161c009805d014a006c29a87150032004c06e8587014a017400d85350e2a00ac2968005153a0184040832f03e600942598135011e021469f40258a5a12f40ea80df0521006e030803d037a032c0ec817d02b602c2009c0110056017406e8061014a1fbc01e804303c6026c07e815b097a004c54e81a32aaa037c020401381ba00443f7804303c603f402e8061007a04a425e809b02b6120c031802b014a0d5496380df01de009405381f30c1201ac06040118056017406e80110fde010c0f180132b1a00ba009c0dd00ba004405287ef007a0064015819d06aa059c25d8013153a156c083401980c204a2009c1e3008612f406a958d003d004606e802b00ba02941aa80110c7e190c32384b10966015424981e30922004c2c38a9d0a6a006c8d5807d00324d0c03a95550222047a00dc10b0269006606e8355014a017401580110c7e190c32384b1096601540f18491002646ac03e8e1f268655d44428111065e09ec7604013803246ac03e93430222006c6de8ae51f4a39f470b80310025004601580a506aa004434d852d096e00e428980188073042454e401181ba00ac0528039020a161c54e810102ce068c25d9555003e001c0ca8535031200442d7880a803f025c00f88b8820300ac0808039020a2a7402e80a500fa16d4924958d0c7a0754084c1a32aa9041605283550096042201cc05d01ba018439780390251040602e80dd00c2040462383d3007204e2080c02b014a0d5406e8101097a0414084832f153a04346a281311c4504362ab801f0262351a084c1070aae3e9400b8f98820f3e5c7d0808f1a61025e45c809702690416015958c8203037402e84bb005e008a052c5dd01ba029402740fd8366026a052ca0b005601844c3955f138e226c055881d014903ee2c180a480bf037403b802900e500160868004800f001c00240098012017a07cc0092a2d03ae004854c8083010400240e7801211a2072c00906d9002e004800a81c7002416140db801232fa066c23b000902f6004850e8177002438f40af80124da2055c00920890296004831e81430024863409380124712043c00922d9020e004926480fb080c002405d80ba0012037c20b000901b60ff800480cf002414b404b84120012022c1fb000900ee0048136806b00241624023880a059a010ca4b0a6e1fa200fc01f0142024466c401f99ba0254712401b8036021c0428f9680373e340508f8a8033006400d8087012634d200dcd3101063e8200ccf8d1a5a02447c840178142023c6a9401181c601147e9808f1f85003e004929e801b02bc002400985d2001609380050012028c001806101ca0032002c0090146001403b8121033a03ec001800f002203f407381e90bad004600780090146001403b8121004200640cd819d01f6000c7b1949b162616fc05e829c801f0024051800500ee048400f80fb03ee003c008802107ae00640cd819d000600d401d81050c12005c05e81e90a6a177200bc003001200140ca80a300aa067403b819b024200640108011003e03ec0fb803507ae00ec00781050c124b1429c853f0bba019c0369431147100460048077009d0026052802b00064a1c0258653014a00140a0806f01f60b940788003020200240278a89090e01e426587c10f6a406c1bb8109002d002600280a500de03ec17280030052002454a81ed0022247c00d8faf00f2013a00dc005014a04f40ca8189005603c40309519074e42b46fe4011800a02940ca813d028200ac07d82e501e20184008899f2a320e9c2238aef1bf90046066811c801300a400280a5032a04f40a0802b01f60b9407880610d7e0024008820d04e2) (ReplayFast.packedGroup 4 0x6406180a3001e005200cc00713b5004e0448003002611c400c827b2a7d006600080730052001c54080c315de0052009c001011201cc01480070266004c5408a4b01862a0c00a8017122a004440c9228802f000403980af04ea049c4e3401580022a0c42080730266258404180a1132e032400589150362282a009c001011201cc0148003001a003e000807302661afc00788a48013013c0748752800f001c00a800903da04cc00980290abe03ea004c00900060034aa6400980ee004c0998007009e033c3318275090e040c049870d0ec21f0401d80ab0012132c04e83bd03864434aa9802d09564b3200ac0f10111004e009800580060012009c1272609004601e8046800f00040394005824e2742000c01100a200ac06e81ef00c200040038005079e005c883922d09061a3407682730026105434d940903b2005400180bf0fde006c0858019122e021c9e9401b800e005c00881ef01ba0014883922d00260f3c00e807f00a2120c01580010d1a03b406681d90e5e005400d80f6800b007c00a801103de001c06e8003017e00842418023096e464c027809b019600c4002402181ba00440f780bf002e004c0158061000e000429580f3070e48b42f682d900da05ec30785b2803f005c009801100a200ac06e81ef00c2001c000868d017e))) (q (ReplayFast.packedGroup 3 0x2a7410a800b01cd0056000800d0a5e01ea009c00100e6033c13a800327b21d4c3ae875f0022013c24380ab0cca18a42b082a280230004039805f0175003e0008073000e04cc5078003001a049c13b8a95113e272ca4d865f019e4f6406d80e301d61d4c86f875f0e5a03e401a9099009e522c02c80b6800b003c0098003026600540028017122900160008077009e01cc24386bf123e02f4002400f8026000c003800f002200544ed800100ee013c03980c320361ecc3e3801914962a1c9338a8280331afc7ed8a5308122a6200ac0010112000c00a8072801f00040098089000601cc007801586fe03fc35f8a4a801f) (q (ReplayFast.packedGroup 2 0x1cc0068127142a000c00488a100162732001c001142a000c03988a513a2002e13a83210022013a004c0010ac2003450a812713fe0022002c00502de00fc00780c300150026000807300ce0044004400b80060014044803f0266003409380150016004c4a989d1139a03944d6400b826621ac450888f104e) (ReplayFast.packedGroup 1 0x3c40308001011201cc0038133000a000c48c800d024e034444f800b1395000e09980010186)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37564 : (runProg 6 (evenMask 217) (s37564,get4 s37564 0) p37564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h32 h64 h79 h82 h84 h96 h108 h112 h116 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u80 := (R u16 Z758 16)
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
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
  have good : Claims4 f s37564 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1002 84),(R (R Z5509 u32 32) u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u108 Z1859 108),Z6410,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 Z2852 120),Z7119,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4799,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1268 121),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u120 Z2068 120),Z6608,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7265,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z493,(R (R Z4966 u32 32) u96 96),Z493,Z493⟩,⟨Z1430,Z5809,Z1430,Z1430⟩,⟨(R (R u108 Z2294 108) u112 112),Z6809,(R (R u108 Z2294 108) u112 112),(R (R u108 Z2294 108) u112 112)⟩,⟨Z3422,Z7596,Z3422,Z3422⟩⟩,⟨⟨Z686,(R (R Z5342 u32 32) u96 96),Z686,Z686⟩,⟨Z1734,Z6060,Z1734,Z1734⟩,⟨(R (R (R Z2582 u18 18) u54 54) u58 58),Z6911,(R (R (R Z2582 u18 18) u54 54) u58 58),(R (R (R Z2582 u18 18) u54 54) u58 58)⟩,⟨Z3633,Z7760,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1054,Z5557,Z1054,Z1054⟩,⟨(R Z1922 u69 69),Z6460,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2941 57),Z7152,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4834 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u82 Z1316 82),Z5670,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2136,Z6654,Z2136,Z2136⟩,⟨(R (R u126 Z3210 126) u128 128),Z7321,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z543 u67 67),Z4994,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1485,(R Z5842 u112 112),Z1485,Z1485⟩,⟨Z2346,Z6840,Z2346,Z2346⟩,⟨Z3469,Z7634,Z3469,Z3469⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z5389,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1756,Z6136,Z1756,Z1756⟩,⟨Z2651,Z6976,Z2651,Z2651⟩,⟨Z3674,(R Z7789 u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z1107 82),(R (R Z5596 u32 32) u96 96),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1960,Z6524,Z1960,Z1960⟩,⟨(R u121 Z2960 121),Z7216,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4870,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,Z5717,Z1358,Z1358⟩,⟨Z2204,Z6713,Z2204,Z2204⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7359,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u108 Z581 108),Z5035,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1566,Z5964,Z1566,Z1566⟩,⟨Z2415,(R Z6861 u116 116),Z2415,Z2415⟩,⟨Z3530,Z7690,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5433 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z6198,Z1788,Z1788⟩,⟨Z2680,Z7010,Z2680,Z2680⟩,⟨Z3718,Z7822,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4745,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1148 7),(R (R Z5615 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),(R Z6564 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3032 57),Z7242,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z476,Z4921,Z476,Z476⟩,⟨Z1390,(R Z5761 u112 112),Z1390,Z1390⟩,⟨Z2241,Z6753,Z2241,Z2241⟩,⟨Z3357,Z7568,Z3357,Z3357⟩⟩,⟨⟨Z632,(R (R (R Z5240 u32 32) u96 96) u112 112),Z632,Z632⟩,⟨(R u1 Z1672 1),Z6006,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z6890,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,Z7736,Z3574,Z3574⟩⟩,⟨⟨Z917,(R Z5474 u112 112),Z917,Z917⟩,⟨Z1824,Z6248,Z1824,Z1824⟩,⟨Z2770,Z7044,Z2770,Z2770⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3837,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R Z5513 u32 32) u96 96),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1879,Z6418,Z1879,Z1879⟩,⟨(R (R Z2877 u87 87) u103 103),Z7131,(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩⟩,⟨⟨(R u7 Z305 7),Z4805,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1276 121),(R (R Z5638 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2089 57),(R Z6622 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7272,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z516 u15 15),Z4975,(R Z516 u15 15),(R Z516 u15 15)⟩,⟨(R u84 Z1440 84),(R Z5817 u112 112),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6815,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3428,(R Z7603 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z5346 u32 32) u96 96),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1740,Z6076,Z1740,Z1740⟩,⟨(R u82 Z2596 82),Z6920,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3644,(R Z7768 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3999 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5570 u112 112),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1928,Z6472,Z1928,Z1928⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7158,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z387,(R Z4842 u112 112),Z387,Z387⟩,⟨(R u82 Z1322 82),(R Z5680 u112 112),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6668 u116 116),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u64 Z3221 64),Z7333,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z549,Z5010,Z549,Z549⟩,⟨Z1497,(R Z5852 u112 112),Z1497,Z1497⟩,⟨(R u126 Z2384 126),(R Z6846 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3475,Z7645,Z3475,Z3475⟩⟩,⟨⟨(R (R u16 (R Z782 u15 15) 16) u32 32),(R Z5402 u112 112),(R (R u16 (R Z782 u15 15) 16) u32 32),(R (R u16 (R Z782 u15 15) 16) u32 32)⟩,⟨Z1760,(R Z6162 u116 116),Z1760,Z1760⟩,⟨Z2657,Z6993,Z2657,Z2657⟩,⟨Z3689,Z7797,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4463 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z1114 82),(R (R Z5600 u32 32) u96 96),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1965,Z6534,Z1965,Z1965⟩,⟨(R u121 Z2964 121),Z7222,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z440,(R Z4876 u112 112),Z440,Z440⟩,⟨Z1369,Z5730,Z1369,Z1369⟩,⟨(R Z2212 u44 44),Z6725,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3320,Z7370,Z3320,Z3320⟩⟩,⟨⟨(R u108 Z592 108),Z5046,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5982,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R Z2427 u15 15),(R Z6867 u116 116),(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3545,Z7702,Z3545,Z3545⟩⟩,⟨⟨(R u84 (R u82 Z894 82) 84),(R (R Z5437 u32 32) u96 96),(R u84 (R u82 Z894 82) 84),(R u84 (R u82 Z894 82) 84)⟩,⟨Z1794,Z6206,Z1794,Z1794⟩,⟨Z2735,Z7017,Z2735,Z2735⟩,⟨Z3735,(R Z7830 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4769,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5619 u32 32) u96 96),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u7 Z1993 7),Z6574,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),Z7248,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z481,Z4937,Z481,Z481⟩,⟨Z1394,Z5777,Z1394,Z1394⟩,⟨(R u108 Z2276 108),Z6757,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3375,Z7578,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z5246 u32 32) u96 96),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u65 Z1695 65),Z6020,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2538 121),Z6894,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3589,Z7741,Z3589,Z3589⟩⟩,⟨⟨(R Z940 u20 20),Z5483,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1831,Z6260,Z1831,Z1831⟩,⟨(R u126 Z2807 126),Z7055,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1025,(R (R Z5517 u32 32) u96 96),Z1025,Z1025⟩,⟨Z1897,Z6432,Z1897,Z1897⟩,⟨(R u120 Z2920 120),Z7138,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4826 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1282,(R (R Z5643 u32 32) u96 96),Z1282,Z1282⟩,⟨(R u121 Z2117 121),Z6632,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3198 126),Z7277,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z522,(R (R Z4982 u32 32) u96 96),Z522,Z522⟩,⟨(R (R Z1469 u30 30) u61 61),Z5826,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2323,Z6822,Z2323,Z2323⟩,⟨Z3443,Z7613,Z3443,Z3443⟩⟩,⟨⟨Z703,(R (R Z5351 u32 32) u96 96),Z703,Z703⟩,⟨Z1746,(R Z6096 u116 116),Z1746,Z1746⟩,⟨Z2619,Z6925,Z2619,Z2619⟩,⟨Z3651,(R Z7774 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4263 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R (R Z5587 u32 32) u96 96),Z1076,Z1076⟩,⟨(R (R Z1949 u46 46) u54 54),Z6492,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),(R Z7170 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4857,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1337,(R Z5692 u112 112),Z1337,Z1337⟩,⟨(R u108 Z2164 108),Z6680,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3256,(R Z7341 u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u16 Z557 16),Z5016,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u126 Z1535 126),Z5859,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2396 u112 112),Z6851,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3503,Z7659,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z827 1),Z5423,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1764,Z6182,Z1764,Z1764⟩,⟨(R Z2661 u116 116),Z6998,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3696,Z7803,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z141,(R Z4595 u112 112),Z141,Z141⟩,⟨(R u7 Z1132 7),(R (R Z5606 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1971,Z6544,Z1971,Z1971⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7230,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z459,(R Z4884 u112 112),Z459,Z459⟩,⟨Z1375,(R Z5736 u112 112),Z1375,Z1375⟩,⟨(R u108 Z2217 108),Z6732,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3328,Z7378,Z3328,Z3328⟩⟩,⟨⟨(R Z620 u15 15),Z5198,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u79 Z1595 79),Z5990,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u79 Z2446 79),(R Z6872 u116 116),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3550,Z7712,Z3550,Z3550⟩⟩,⟨⟨(R u84 (R u82 Z902 82) 84),(R (R Z5442 u32 32) u96 96),(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6214,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7024,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3741,(R Z7842 u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z267,Z4779,Z267,Z267⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z5624 u32 32) u96 96),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2030,Z6584,Z2030,Z2030⟩,⟨(R u121 Z3056 121),Z7254,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z485,Z4952,Z485,Z485⟩,⟨Z1410,Z5791,Z1410,Z1410⟩,⟨(R u108 Z2283 108),Z6768,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3382,Z7585,Z3382,Z3382⟩⟩,⟨⟨(R u16 Z653 16),(R Z5296 u112 112),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u65 Z1703 65),Z6030,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R Z6899 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3595,Z7748,Z3595,Z3595⟩⟩,⟨⟨(R u84 Z945 84),(R Z5492 u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1840 u44 44),Z6272,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u126 Z2815 126),Z7060,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1038,Z5528,Z1038,Z1038⟩,⟨Z1914,Z6448,Z1914,Z1914⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z7145,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4830 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1312 u18 18) u58 58),(R (R Z5649 u32 32) u96 96),(R (R Z1312 u18 18) u58 58),(R (R Z1312 u18 18) u58 58)⟩,⟨(R u121 Z2125 121),Z6644,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3206 126),Z7282,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z529,(R (R Z4986 u32 32) u96 96),Z529,Z529⟩,⟨Z1476,Z5834,Z1476,Z1476⟩,⟨Z2336,Z6832,Z2336,Z2336⟩,⟨Z3449,(R Z7621 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5376,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1752,Z6124,Z1752,Z1752⟩,⟨Z2632,Z6961,Z2632,Z2632⟩,⟨Z3663,Z7779,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4371 u32 32) u96 96),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z5591 u32 32) u96 96) u112 112),(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨Z1954,Z6506,Z1954,Z1954⟩,⟨(R u121 Z2956 121),Z7181,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4863,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1347,Z5701,Z1347,Z1347⟩,⟨(R u108 Z2175 108),(R Z6702 u116 116),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3261 u128 128),Z7350,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z574,Z5028,Z574,Z574⟩,⟨(R u126 Z1546 126),Z5956,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2407,Z6856,Z2407,Z2407⟩,⟨Z3521,Z7668,Z3521,Z3521⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5429,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1771,Z6190,Z1771,Z1771⟩,⟨Z2665,Z7003,Z2665,Z2665⟩,⟨Z3712,(R Z7815 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4738 u32 32) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1141 7),(R (R (R Z5610 u32 32) u96 96) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1975,Z6552,Z1975,Z1975⟩,⟨(R u57 Z3022 57),Z7237,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z469,Z4893,Z469,Z469⟩,⟨Z1381,Z5749,Z1381,Z1381⟩,⟨(R u108 Z2222 108),Z6741,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3351,(R Z7386 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z626 79),(R (R Z5236 u32 32) u96 96),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u1 Z1663 1),Z5998,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 (R u16 Z2464 16) 64),Z6884,(R u64 (R u16 Z2464 16) 64),(R u64 (R u16 Z2464 16) 64)⟩,⟨Z3568,Z7720,Z3568,Z3568⟩⟩,⟨⟨(R u84 (R u82 Z906 82) 84),Z5455,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z1818,(R Z6226 u116 116),Z1818,Z1818⟩,⟨Z2761,Z7037,Z2761,Z2761⟩,Z3763⟩⟩,⟨⟨⟨Z291,Z4793,Z291,Z291⟩,⟨(R u57 Z1248 57),(R (R Z5628 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2053 u56 56),(R Z6596 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3060 121),Z7258,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z489,Z4957,Z489,Z489⟩,⟨Z1423,(R Z5800 u112 112),Z1423,Z1423⟩,⟨(R (R u108 Z2290 108) u112 112),(R Z6777 u116 116),(R (R u108 Z2290 108) u112 112),(R (R u108 Z2290 108) u112 112)⟩,⟨Z3388,Z7591,Z3388,Z3388⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5319,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1723,Z6040,Z1723,Z1723⟩,⟨Z2556,Z6905,Z2556,Z2556⟩,⟨Z3609,Z7753,Z3609,Z3609⟩⟩,⟨⟨(R u84 (R u82 Z997 82) 84),Z5502,(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1851,(R Z6288 u116 116),Z1851,Z1851⟩,⟨Z2836,Z7097,Z2836,Z2836⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1004 84),(R (R Z5510 u32 32) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u108 Z1862 108),Z6412,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u120 Z2853 120),Z7128,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4800 u32 32) u96 96),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u121 Z1270 121),(R (R (R Z5634 u32 32) u96 96) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z6610,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨(R u108 Z3107 108),Z7266,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z503,Z4967,Z503,Z503⟩,⟨(R u84 Z1434 84),Z5810,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2295,Z6811,Z2295,Z2295⟩,⟨Z3424,Z7597,Z3424,Z3424⟩⟩,⟨⟨Z687,(R (R Z5343 u32 32) u96 96),Z687,Z687⟩,⟨Z1735,Z6062,Z1735,Z1735⟩,⟨(R (R Z2584 u18 18) u58 58),Z6912,(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩,⟨Z3635,(R Z7761 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1058,(R Z5559 u112 112),Z1058,Z1058⟩,⟨(R (R Z1923 u69 69) u103 103),Z6464,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u57 Z2945 57),Z7153,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4836 u32 32) u96 96),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1317,Z5672,Z1317,Z1317⟩,⟨Z2145,Z6656,Z2145,Z2145⟩,⟨Z3211,Z7322,Z3211,Z3211⟩⟩,⟨⟨Z546,(R Z4995 u112 112),Z546,Z546⟩,⟨Z1487,(R Z5845 u112 112),Z1487,Z1487⟩,⟨Z2347,Z6841,Z2347,Z2347⟩,⟨Z3470,Z7636,Z3470,Z3470⟩⟩,⟨⟨(R u16 Z771 16),(R Z5390 u112 112),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1757,Z6138,Z1757,Z1757⟩,⟨Z2652,Z6979,Z2652,Z2652⟩,⟨Z3675,Z7790,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1108 82),(R (R Z5597 u32 32) u96 96),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1961,(R Z6526 u116 116),Z1961,Z1961⟩,⟨(R u121 Z2961 121),Z7217,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4871,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1363,(R Z5718 u112 112),Z1363,Z1363⟩,⟨Z2207,Z6715,Z2207,Z2207⟩,⟨Z3317,Z7364,Z3317,Z3317⟩⟩,⟨⟨(R u108 Z582 108),(R Z5037 u112 112),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1568,Z5968,Z1568,Z1568⟩,⟨Z2418,Z6863,Z2418,Z2418⟩,⟨Z3531,Z7692,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5434 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1790,Z6200,Z1790,Z1790⟩,⟨(R (R Z2691 u20 20) u56 56),Z7011,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3719,Z7824,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4746,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1149 7),(R (R Z5616 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),Z6568,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),Z7245,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z478,(R (R Z4924 u32 32) u96 96),Z478,Z478⟩,⟨Z1391,Z5766,Z1391,Z1391⟩,⟨(R u108 Z2270 108),Z6754,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3359,Z7569,Z3359,Z3359⟩⟩,⟨⟨Z635,(R (R Z5242 u32 32) u96 96),Z635,Z635⟩,⟨(R u65 Z1689 65),Z6008,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),Z6891,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,Z7738,Z3575,Z3575⟩⟩,⟨⟨Z928,Z5476,Z928,Z928⟩,⟨Z1825,Z6252,Z1825,Z1825⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7048,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3839,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1013 84),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1885,Z6420,Z1885,Z1885⟩,⟨(R u120 Z2907 120),Z7132,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4806 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),(R (R Z5639 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),Z6626,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7273,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4979 u32 32) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1443 u96 96),(R Z5818 u112 112),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6816 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3430,Z7604,Z3430,Z3430⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z5347 u32 32) u96 96),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1741,Z6080,Z1741,Z1741⟩,⟨(R Z2607 u116 116),Z6922,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3645,Z7769,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4071 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5577,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z1931,Z6476,Z1931,Z1931⟩,⟨(R u121 Z2949 121),(R Z7161 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4848,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1326,Z5685,Z1326,Z1326⟩,⟨(R (R Z2161 u46 46) u58 58),Z6670,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3231,Z7337,Z3231,Z3231⟩⟩,⟨⟨(R u16 Z551 16),Z5012,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1498,Z5855,Z1498,Z1498⟩,⟨(R u126 Z2391 126),Z6847,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3498,Z7647,Z3498,Z3498⟩⟩,⟨⟨(R (R u16 (R Z783 u15 15) 16) u32 32),Z5406,(R (R u16 (R Z783 u15 15) 16) u32 32),(R (R u16 (R Z783 u15 15) 16) u32 32)⟩,⟨Z1761,(R Z6164 u116 116),Z1761,Z1761⟩,⟨Z2658,Z6994,Z2658,Z2658⟩,⟨Z3690,Z7798,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4467 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z1119 82),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z1966,Z6536,Z1966,Z1966⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7224,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z452,Z4881,Z452,Z452⟩,⟨Z1370,Z5731,Z1370,Z1370⟩,⟨(R Z2213 u44 44),Z6726,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3321,Z7372,Z3321,Z3321⟩⟩,⟨⟨(R Z593 u80 80),Z5050,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R Z1579 u15 15),Z5984,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2439,Z6868,Z2439,Z2439⟩,⟨Z3546,(R Z7703 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u82 Z897 82),(R (R Z5438 u32 32) u96 96),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1799,Z6208,Z1799,Z1799⟩,⟨(R (R Z2740 u54 54) u61 61),Z7019,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3737,Z7831,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4771 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z5620 u32 32) u96 96),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u7 Z1995 7),Z6576,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3047 121),Z7249,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z482,(R (R Z4939 u32 32) u96 96),Z482,Z482⟩,⟨Z1397,Z5782,Z1397,Z1397⟩,⟨(R u108 Z2277 108),Z6759,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3376,Z7579,Z3376,Z3376⟩⟩,⟨⟨Z644,(R Z5278 u112 112),Z644,Z644⟩,⟨(R u65 Z1698 65),(R Z6022 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),Z6895,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,Z7742,Z3591,Z3591⟩⟩,⟨⟨(R Z941 u20 20),Z5484,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1834,Z6264,Z1834,Z1834⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7057,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1027,(R (R Z5519 u32 32) u96 96),Z1027,Z1027⟩,⟨Z1902,Z6438,Z1902,Z1902⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z7140,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z4827 u32 32) u96 96),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1288,(R (R Z5645 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u121 Z2119 121),Z6634,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3199 126),Z7278,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z523,(R (R Z4983 u32 32) u96 96),Z523,Z523⟩,⟨(R (R Z1470 u30 30) u61 61),Z5827,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2325,Z6823,Z2325,Z2325⟩,⟨Z3445,Z7615,Z3445,Z3445⟩⟩,⟨⟨(R Z704 u80 80),(R Z5356 u112 112),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1749,Z6100,Z1749,Z1749⟩,⟨Z2620,Z6926,Z2620,Z2620⟩,⟨Z3656,Z7775,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4319 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,(R (R Z5588 u32 32) u96 96),Z1079,Z1079⟩,⟨(R (R Z1950 u46 46) u54 54),Z6494,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z7177,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4858,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1341,Z5696,Z1341,Z1341⟩,⟨(R u108 Z2166 108),(R Z6682 u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3258 u128 128),Z7344,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u16 Z558 16),Z5021,(R u16 Z558 16),(R u16 Z558 16)⟩,⟨(R u126 Z1536 126),Z5862,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2401,Z6853,Z2401,Z2401⟩,⟨Z3505,Z7660,Z3505,Z3505⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5424 u112 112),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1765,Z6184,Z1765,Z1765⟩,⟨(R Z2662 u116 116),(R Z6999 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3707,(R Z7806 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4734,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1135 7),(R (R Z5607 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1972,Z6546,Z1972,Z1972⟩,⟨Z3018,Z7231,Z3018,Z3018⟩⟩,⟨⟨Z461,(R Z4888 u112 112),Z461,Z461⟩,⟨Z1377,(R Z5737 u112 112),Z1377,Z1377⟩,⟨(R u108 Z2219 108),Z6737,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3331,Z7380,Z3331,Z3331⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z5209 u32 32) u96 96),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u79 Z1598 79),Z5992,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6875,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3563,Z7715,Z3563,Z3563⟩⟩,⟨⟨(R u84 (R u82 Z903 82) 84),(R Z5447 u112 112),(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨(R Z1815 u67 67),Z6216,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2748,(R Z7025 u116 116),Z2748,Z2748⟩,⟨Z3754,(R Z7846 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z268,Z4783,Z268,Z268⟩,⟨Z1235,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1235,Z1235⟩,⟨Z2035,Z6590,Z2035,Z2035⟩,⟨(R u121 Z3057 121),(R Z7255 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z486,(R (R Z4953 u32 32) u96 96),Z486,Z486⟩,⟨(R (R Z1415 u20 20) u32 32),Z5794,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u108 Z2284 108),Z6771,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3384,Z7588,Z3384,Z3384⟩⟩,⟨⟨(R u16 Z654 16),(R Z5297 u112 112),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u65 Z1704 65),Z6032,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z6900,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,Z7749,Z3596,Z3596⟩⟩,⟨⟨(R u84 Z947 84),Z5497,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1845,Z6276,Z1845,Z1845⟩,⟨(R u126 Z2816 126),Z7061,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,Z5540,Z1044,Z1044⟩,⟨(R (R Z1919 u69 69) u103 103),Z6452,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z7146,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4831 u32 32) u96 96) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R Z5652 u32 32) u96 96),(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),(R Z6646 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3207 126),(R Z7285 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4987 u32 32) u96 96),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1478,Z5837,Z1478,Z1478⟩,⟨Z2342,Z6836,Z2342,Z2342⟩,⟨Z3454,Z7622,Z3454,Z3454⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5377,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1753,Z6126,Z1753,Z1753⟩,⟨Z2634,Z6965,Z2634,Z2634⟩,⟨Z3666,(R Z7780 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4431 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1103 82),(R (R Z5592 u32 32) u96 96),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1955,Z6508,Z1955,Z1955⟩,⟨(R u121 Z2957 121),Z7183,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4867,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1349,Z5703,Z1349,Z1349⟩,⟨(R u108 Z2177 108),(R Z6704 u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3263,Z7353,Z3263,Z3263⟩⟩,⟨⟨Z575,(R Z5029 u112 112),Z575,Z575⟩,⟨(R Z1547 u96 96),Z5958,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2409,Z6857,Z2409,Z2409⟩,⟨Z3522,(R Z7671 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z849 65),Z5430,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,Z6192,Z1773,Z1773⟩,⟨Z2668,Z7006,Z2668,Z2668⟩,⟨Z3713,Z7818,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4739,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1143 7),(R (R Z5611 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1976,Z6558,Z1976,Z1976⟩,⟨(R u57 Z3029 57),Z7239,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z470,Z4894,Z470,Z470⟩,⟨Z1384,Z5753,Z1384,Z1384⟩,⟨(R u108 Z2223 108),Z6743,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3352,(R Z7390 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z628 79),(R (R Z5237 u32 32) u96 96),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u1 Z1666 1),Z6000,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u64 (R u16 Z2474 16) 64),Z6885,(R u64 (R u16 Z2474 16) 64),(R u64 (R u16 Z2474 16) 64)⟩,⟨Z3569,Z7733,Z3569,Z3569⟩⟩,⟨⟨(R u82 Z908 82),(R Z5457 u112 112),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1819,(R Z6228 u116 116),Z1819,Z1819⟩,⟨Z2766,Z7041,Z2766,Z2766⟩,Z3775⟩⟩,⟨⟨⟨Z293,Z4794,Z293,Z293⟩,⟨(R u57 Z1250 57),(R (R Z5630 u32 32) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2054 u56 56),Z6600,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3069,Z7262,Z3069,Z3069⟩⟩,⟨⟨Z490,Z4960,Z490,Z490⟩,⟨Z1424,(R Z5801 u112 112),Z1424,Z1424⟩,⟨(R (R u108 Z2291 108) u112 112),Z6806,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨Z3390,Z7592,Z3390,Z3390⟩⟩,⟨⟨Z683,(R Z5320 u112 112),Z683,Z683⟩,⟨Z1724,Z6052,Z1724,Z1724⟩,⟨Z2560,Z6906,Z2560,Z2560⟩,⟨Z3610,Z7754,Z3610,Z3610⟩⟩,⟨⟨(R u84 (R u82 Z998 82) 84),Z5504,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R u108 Z1853 108),Z6292,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2837,Z7102,Z2837,Z2837⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z5511 u32 32) u96 96),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R Z1867 u116 116),Z6414,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2856 120),Z7129,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z298 u69 69),Z4802,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1271 121),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,Z6618,Z2083,Z2083⟩,⟨(R (R Z3119 u116 116) u128 128),Z7267,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z514 u15 15),Z4968,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u84 Z1435 84),Z5812,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2310,Z6812,Z2310,Z2310⟩,⟨Z3425,Z7598,Z3425,Z3425⟩⟩,⟨⟨Z695,(R (R Z5344 u32 32) u96 96),Z695,Z695⟩,⟨Z1738,Z6068,Z1738,Z1738⟩,⟨(R (R (R Z2585 u18 18) u54 54) u58 58),Z6916,(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z2585 u18 18) u54 54) u58 58)⟩,⟨Z3641,Z7762,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3975,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1067,Z5562,Z1067,Z1067⟩,⟨Z1924,Z6466,Z1924,Z1924⟩,⟨(R u57 Z2946 57),(R Z7156 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4837 u32 32) u96 96),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u82 Z1319 82),(R Z5673 u112 112),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6664,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u64 Z3219 64),Z7323,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u16 Z547 16),Z5000,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1495,(R Z5846 u112 112),Z1495,Z1495⟩,⟨(R u126 Z2380 126),Z6843,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3471,Z7637,Z3471,Z3471⟩⟩,⟨⟨(R (R u16 (R Z779 u15 15) 16) u32 32),Z5396,(R (R u16 (R Z779 u15 15) 16) u32 32),(R (R u16 (R Z779 u15 15) 16) u32 32)⟩,⟨Z1758,Z6142,Z1758,Z1758⟩,⟨Z2655,Z6983,Z2655,Z2655⟩,⟨Z3677,(R Z7794 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4455 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1112,(R (R Z5598 u32 32) u96 96),Z1112,Z1112⟩,⟨Z1962,(R Z6528 u116 116),Z1962,Z1962⟩,⟨(R u121 Z2962 121),Z7219,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4874,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1364,Z5723,Z1364,Z1364⟩,⟨Z2209,Z6723,Z2209,Z2209⟩,⟨Z3318,Z7367,Z3318,Z3318⟩⟩,⟨⟨(R u108 Z587 108),(R Z5040 u112 112),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5978,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R Z2423 u15 15),Z6864,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3533,Z7698,Z3533,Z3533⟩⟩,⟨⟨(R u84 (R u82 Z891 82) 84),(R (R Z5435 u32 32) u96 96),(R u84 (R u82 Z891 82) 84),(R u84 (R u82 Z891 82) 84)⟩,⟨Z1791,Z6202,Z1791,Z1791⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z7014 u116 116),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3722,(R Z7825 u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4750,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1182,(R (R Z5617 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u7 Z1990 7),Z6570,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),(R Z7246 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z479,Z4925,Z479,Z479⟩,⟨Z1392,(R Z5772 u112 112),Z1392,Z1392⟩,⟨(R u108 Z2271 108),Z6755,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3372,Z7570,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z5243 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u65 Z1692 65),Z6012,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2522 57),Z6892,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3581,(R Z7739 u116 116),Z3581,Z3581⟩⟩,⟨⟨Z935,Z5479,Z935,Z935⟩,⟨Z1828,Z6254,Z1828,Z1828⟩,⟨(R u126 Z2803 126),(R Z7051 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3840,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5515 u32 32) u96 96),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1893,Z6424,Z1893,Z1893⟩,⟨(R u120 Z2908 120),(R Z7135 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z309 7),Z4809,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1279 121),(R (R Z5641 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2112 121),Z6628,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7275,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4980 u32 32) u96 96),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1447,(R Z5821 u112 112),Z1447,Z1447⟩,⟨(R (R Z2319 u46 46) u61 61),Z6817,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3433,Z7609,Z3433,Z3433⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5348 u32 32) u96 96),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1743,Z6092,Z1743,Z1743⟩,⟨Z2613,Z6923,Z2613,Z2613⟩,⟨Z3647,Z7771,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4203 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1074 u69 69),Z5580,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1937,Z6484,Z1937,Z1937⟩,⟨(R u121 Z2950 121),(R Z7165 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4852 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u82 Z1328 82),Z5686,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6672,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3254,Z7338,Z3254,Z3254⟩⟩,⟨⟨(R u16 Z552 16),Z5013,(R u16 Z552 16),(R u16 Z552 16)⟩,⟨Z1499,Z5856,Z1499,Z1499⟩,⟨(R u126 Z2393 126),Z6848,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3500,Z7657,Z3500,Z3500⟩⟩,⟨⟨Z811,(R (R Z5418 u32 32) u96 96),Z811,Z811⟩,⟨Z1762,Z6168,Z1762,Z1762⟩,⟨Z2659,Z6995,Z2659,Z2659⟩,⟨Z3691,Z7800,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4531,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z1121 82),(R (R Z5602 u32 32) u96 96),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1968,Z6538,Z1968,Z1968⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7225 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z453,Z4882,Z453,Z453⟩,⟨Z1372,(R Z5733 u112 112),Z1372,Z1372⟩,⟨(R Z2214 u44 44),(R Z6729 u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3322,(R Z7375 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z599,Z5052,Z599,Z599⟩,⟨(R u79 Z1591 79),Z5986,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u79 Z2440 79),Z6869,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3547,Z7704,Z3547,Z3547⟩⟩,⟨⟨(R u82 Z899 82),(R (R Z5439 u32 32) u96 96),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1805,Z6210,Z1805,Z1805⟩,⟨(R (R Z2741 u54 54) u61 61),Z7021,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3738,Z7834,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4774,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R Z5621 u32 32) u96 96),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R u7 Z1996 7),Z6580,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3048 121),Z7250,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z483,Z4946,Z483,Z483⟩,⟨Z1398,(R Z5789 u112 112),Z1398,Z1398⟩,⟨(R u108 Z2278 108),Z6761,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3378,Z7581,Z3378,Z3378⟩⟩,⟨⟨(R Z650 u69 69),Z5284,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1700 65),(R Z6024 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),Z6896,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,Z7743,Z3593,Z3593⟩⟩,⟨⟨(R Z942 u20 20),Z5486,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1837,Z6266,Z1837,Z1837⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7058,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,(R (R Z5520 u32 32) u96 96),Z1032,Z1032⟩,⟨Z1903,Z6440,Z1903,Z1903⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7142,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4828 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1310 u18 18) u30 30) u58 58),(R (R Z5646 u32 32) u96 96),(R (R (R Z1310 u18 18) u30 30) u58 58),(R (R (R Z1310 u18 18) u30 30) u58 58)⟩,⟨(R u121 Z2121 121),Z6636,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3204 126),Z7280,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u79 Z525 79),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5828,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2326,(R Z6827 u116 116),Z2326,Z2326⟩,⟨Z3446,(R Z7616 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5362,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1750,Z6104,Z1750,Z1750⟩,⟨Z2623,Z6927,Z2623,Z2623⟩,⟨Z3658,Z7776,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4337,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R Z5589 u32 32) u96 96),(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨Z1951,Z6500,Z1951,Z1951⟩,⟨(R u121 Z2954 121),Z7178,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4861 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1344,Z5697,Z1344,Z1344⟩,⟨Z2171,Z6686,Z2171,Z2171⟩,⟨(R Z3259 u128 128),Z7346,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u16 Z563 16),(R Z5022 u112 112),(R u16 Z563 16),(R u16 Z563 16)⟩,⟨(R u126 Z1544 126),Z5864,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2402,(R Z6854 u116 116),Z2402,Z2402⟩,⟨Z3506,(R Z7665 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5426,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1767,Z6186,Z1767,Z1767⟩,⟨(R Z2663 u116 116),Z7001,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3708,Z7809,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z163,Z4736,Z163,Z163⟩,⟨(R u7 Z1137 7),(R (R Z5608 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1973,Z6548,Z1973,Z1973⟩,⟨(R u57 Z3020 57),Z7232,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z462,Z4889,Z462,Z462⟩,⟨Z1378,Z5741,Z1378,Z1378⟩,⟨(R u108 Z2220 108),Z6738,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3333,(R Z7381 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z5222 u32 32) u96 96),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5994,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u64 Z2462 64),(R Z6876 u116 116),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3564,(R Z7716 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u84 (R u82 Z904 82) 84),Z5450,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨(R (R Z1816 u67 67) u103 103),Z6222,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2757,Z7026,Z2757,Z2757⟩,⟨Z3756,(R Z7852 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z269,Z4784,Z269,Z269⟩,⟨(R u57 Z1239 57),(R (R Z5626 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2041,Z6592,Z2041,Z2041⟩,⟨(R u121 Z3058 121),Z7256,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z487,Z4955,Z487,Z487⟩,⟨(R (R Z1419 u20 20) u32 32),(R Z5796 u112 112),(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨(R u108 Z2288 108),Z6772,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3385,Z7589,Z3385,Z3385⟩⟩,⟨⟨Z657,(R (R Z5314 u32 32) u96 96),Z657,Z657⟩,⟨Z1706,Z6034,Z1706,Z1706⟩,⟨(R u121 Z2550 121),Z6901,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3606,Z7751,Z3606,Z3606⟩⟩,⟨⟨(R u84 Z952 84),Z5499,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 Z1846 108),Z6282,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u126 Z2818 126),Z7063,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,Z5551,Z1046,Z1046⟩,⟨(R (R Z1920 u69 69) u103 103),Z6454,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u57 Z2939 57),Z7147,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z4832 u32 32) u96 96),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R (R (R Z1314 u18 18) u30 30) u58 58),Z5655,(R (R (R Z1314 u18 18) u30 30) u58 58),(R (R (R Z1314 u18 18) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R Z6648 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3208 126),Z7286,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z535,(R (R Z4989 u32 32) u96 96),Z535,Z535⟩,⟨Z1479,(R Z5839 u112 112),Z1479,Z1479⟩,⟨Z2344,(R Z6837 u116 116),Z2344,Z2344⟩,⟨Z3456,(R Z7630 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5382,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1754,Z6130,Z1754,Z1754⟩,⟨Z2635,Z6973,Z2635,Z2635⟩,⟨Z3670,Z7781,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4435 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1104,(R (R Z5593 u32 32) u96 96),Z1104,Z1104⟩,⟨Z1957,Z6512,Z1957,Z1957⟩,⟨(R u121 Z2958 121),(R Z7186 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4868,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1351,Z5707,Z1351,Z1351⟩,⟨Z2187,Z6708,Z2187,Z2187⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7355,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u108 Z576 108),Z5031,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1553,Z5960,Z1553,Z1553⟩,⟨Z2412,Z6858,Z2412,Z2412⟩,⟨Z3524,Z7672,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5431 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,Z6194,Z1782,Z1782⟩,⟨Z2669,(R Z7007 u116 116),Z2669,Z2669⟩,⟨Z3715,Z7820,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4741,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1145 7),(R (R Z5612 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),Z6560,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3030 57),Z7240,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z472,Z4897,Z472,Z472⟩,⟨Z1388,(R Z5754 u112 112),Z1388,Z1388⟩,⟨(R u108 Z2224 108),(R Z6746 u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3353,Z7391,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z629 79),(R (R Z5238 u32 32) u96 96),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u1 Z1668 1),Z6002,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2507,Z6888,Z2507,Z2507⟩,⟨Z3570,Z7734,Z3570,Z3570⟩⟩,⟨⟨(R u82 Z910 82),Z5462,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1821,Z6232,Z1821,Z1821⟩,⟨Z2767,Z7042,Z2767,Z2767⟩,Z3776⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4795,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u57 Z1254 57),(R (R Z5631 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2055 u56 56),Z6602,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3071,(R Z7263 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z491,Z4961,Z491,Z491⟩,⟨(R u84 Z1428 84),Z5805,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u108 Z2292 108),Z6807,(R u108 Z2292 108),(R u108 Z2292 108)⟩,⟨Z3413,Z7594,Z3413,Z3413⟩⟩,⟨⟨Z684,(R (R Z5340 u32 32) u96 96),Z684,Z684⟩,⟨Z1726,Z6056,Z1726,Z1726⟩,⟨Z2563,Z6909,Z2563,Z2563⟩,⟨Z3613,(R Z7757 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u84 (R u82 Z999 82) 84),Z5505,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R u108 Z1855 108),Z6404,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2838,Z7112,Z2838,Z2838⟩,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z5512 u32 32) u96 96),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1871,Z6416,Z1871,Z1871⟩,⟨Z2862,Z7130,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z302 7),Z4803,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2086 57),Z6620,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7270 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z515 u15 15),Z4971,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1436,Z5816,Z1436,Z1436⟩,⟨Z2313,Z6813,Z2313,Z2313⟩,⟨Z3427,Z7602,Z3427,Z3427⟩⟩,⟨⟨Z696,(R (R (R Z5345 u32 32) u96 96) u112 112),Z696,Z696⟩,⟨Z1739,Z6074,Z1739,Z1739⟩,⟨(R (R (R Z2586 u18 18) u54 54) u58 58),Z6919,(R (R (R Z2586 u18 18) u54 54) u58 58),(R (R (R Z2586 u18 18) u54 54) u58 58)⟩,⟨Z3642,(R Z7766 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3997 u32 32) u96 96),Z35,Z35⟩,⟨(R (R Z1070 u69 69) u87 87),Z5565,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1925,Z6468,Z1925,Z1925⟩,⟨(R u57 Z2947 57),Z7157,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4838,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1320,Z5679,Z1320,Z1320⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6666 u116 116),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u64 Z3220 64),Z7327,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z548,Z5001,Z548,Z548⟩,⟨Z1496,(R Z5848 u112 112),Z1496,Z1496⟩,⟨(R u126 Z2382 126),Z6845,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3472,Z7640,Z3472,Z3472⟩⟩,⟨⟨(R u16 (R Z780 u15 15) 16),(R Z5401 u112 112),(R u16 (R Z780 u15 15) 16),(R u16 (R Z780 u15 15) 16)⟩,⟨Z1759,Z6158,Z1759,Z1759⟩,⟨Z2656,Z6986,Z2656,Z2656⟩,⟨Z3679,(R Z7796 u116 116),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4461 u32 32) u96 96),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1113 82),(R (R Z5599 u32 32) u96 96),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1963,Z6532,Z1963,Z1963⟩,⟨(R u121 Z2963 121),Z7220,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z436,Z4875,Z436,Z436⟩,⟨Z1365,Z5724,Z1365,Z1365⟩,⟨(R Z2210 u44 44),Z6724,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3319,(R Z7368 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u108 Z588 108),(R Z5041 u112 112),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5980,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R Z2425 u15 15),Z6866,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3534,Z7699,Z3534,Z3534⟩⟩,⟨⟨(R u84 (R u82 Z892 82) 84),(R (R (R Z5436 u32 32) u96 96) u112 112),(R u84 (R u82 Z892 82) 84),(R u84 (R u82 Z892 82) 84)⟩,⟨Z1793,Z6204,Z1793,Z1793⟩,⟨Z2719,Z7016,Z2719,Z2719⟩,⟨Z3733,Z7826,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4768,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R (R Z5618 u32 32) u96 96) u112 112),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u7 Z1992 7),Z6572,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3045 121),Z7247,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z480,Z4927,Z480,Z480⟩,⟨Z1393,(R Z5773 u112 112),Z1393,Z1393⟩,⟨(R u108 Z2272 108),Z6756,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3373,Z7575,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z5245 u32 32) u96 96),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1694 65),Z6018,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),Z6893,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3586,Z7740,Z3586,Z3586⟩⟩,⟨⟨(R Z938 u20 20),(R Z5481 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1830,Z6256,Z1830,Z1830⟩,⟨(R u126 Z2806 126),Z7052,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3841,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,(R (R Z5516 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1894,Z6428,Z1894,Z1894⟩,⟨(R u120 Z2914 120),Z7137,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4813 u32 32) u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1280 121),(R (R Z5642 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),Z6630,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3197 126),(R Z7276 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u79 Z520 79),(R (R Z4981 u32 32) u96 96),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1461,(R Z5822 u112 112),Z1461,Z1461⟩,⟨(R (R Z2320 u46 46) u61 61),Z6818,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3441,Z7612,Z3441,Z3441⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z5350 u32 32) u96 96),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1744,(R Z6094 u116 116),Z1744,Z1744⟩,⟨Z2616,Z6924,Z2616,Z2616⟩,⟨Z3649,Z7773,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4211,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5583,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6488 u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z7166,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4854,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u82 Z1331 82),(R Z5691 u112 112),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u108 Z2163 108),Z6678,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3255,Z7340,Z3255,Z3255⟩⟩,⟨⟨Z554,Z5015,Z554,Z554⟩,⟨(R u126 Z1533 126),Z5858,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2394 126),Z6849,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3501,(R Z7658 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z823 1),Z5420,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,Z6172,Z1763,Z1763⟩,⟨(R Z2660 u116 116),Z6996,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3692,(R Z7801 u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4539,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1126,(R (R Z5604 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1969,Z6542,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7227,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z456,(R Z4883 u112 112),Z456,Z456⟩,⟨Z1373,(R Z5734 u112 112),Z1373,Z1373⟩,⟨(R u108 Z2216 108),Z6731,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3326,Z7377,Z3326,Z3326⟩⟩,⟨⟨Z609,Z5056,Z609,Z609⟩,⟨Z1592,Z5988,Z1592,Z1592⟩,⟨(R u79 Z2443 79),Z6871,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3548,Z7709,Z3548,Z3548⟩⟩,⟨⟨(R u84 (R u82 Z901 82) 84),(R (R Z5441 u32 32) u96 96),(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨(R (R Z1813 u67 67) u103 103),Z6212,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7022,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3739,Z7836,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z247,(R Z4777 u112 112),Z247,Z247⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R Z5623 u32 32) u96 96),(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨(R u7 Z1997 7),Z6582,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3055 121),Z7252,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z484,Z4947,Z484,Z484⟩,⟨Z1404,Z5790,Z1404,Z1404⟩,⟨(R u108 Z2282 108),(R Z6762 u116 116),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3380,Z7582,Z3380,Z3380⟩⟩,⟨⟨Z652,Z5291,Z652,Z652⟩,⟨(R u65 Z1701 65),Z6028,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2544 121),Z6898,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3594,(R Z7746 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z943,Z5487,Z943,Z943⟩,⟨(R Z1839 u44 44),Z6268,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7059,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1034,Z5524,Z1034,Z1034⟩,⟨Z1905,(R Z6444 u116 116),Z1905,Z1905⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z7143 u116 116),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4829 u32 32) u96 96),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5648 u32 32) u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),Z6642,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3205 126),(R Z7281 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4985 u32 32) u96 96),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5831,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2332,Z6830,Z2332,Z2332⟩,⟨Z3447,Z7618,Z3447,Z3447⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5366 u112 112),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1751,Z6120,Z1751,Z1751⟩,⟨Z2629,(R Z6930 u116 116),Z2629,Z2629⟩,⟨Z3661,Z7777,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4343 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R Z5590 u32 32) u96 96),(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨Z1952,Z6502,Z1952,Z1952⟩,⟨(R u121 Z2955 121),Z7179,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4862,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1346,Z5698,Z1346,Z1346⟩,⟨(R u108 Z2173 108),Z6688,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3260 u128 128),Z7347,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z570 u44 44),Z5027,(R Z570 u44 44),(R Z570 u44 44)⟩,⟨(R u126 Z1545 126),Z5954,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2404,Z6855,Z2404,Z2404⟩,⟨Z3519,Z7667,Z3519,Z3519⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z5427,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1770,Z6188,Z1770,Z1770⟩,⟨(R Z2664 u116 116),Z7002,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3710,(R Z7810 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4737,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1139 7),(R (R Z5609 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1974,Z6550,Z1974,Z1974⟩,⟨(R u57 Z3021 57),Z7233,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z467,Z4890,Z467,Z467⟩,⟨Z1379,Z5746,Z1379,Z1379⟩,⟨(R u108 Z2221 108),Z6739,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3337,Z7382,Z3337,Z3337⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z5235 u32 32) u96 96),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1659,Z5996,Z1659,Z1659⟩,⟨(R u16 Z2463 16),(R Z6881 u116 116),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3566,Z7717,Z3566,Z3566⟩⟩,⟨⟨(R u84 (R u82 Z905 82) 84),Z5453,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6224,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2758,(R Z7029 u116 116),Z2758,Z2758⟩,Z3757⟩⟩,⟨⟨⟨Z270,(R (R Z4786 u32 32) u96 96),Z270,Z270⟩,⟨(R u57 Z1242 57),(R (R Z5627 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2052,(R Z6594 u116 116),Z2052,Z2052⟩,⟨(R u121 Z3059 121),Z7257,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z488,Z4956,Z488,Z488⟩,⟨(R u84 Z1422 84),(R Z5797 u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R u108 Z2289 108) u112 112),Z6774,(R (R u108 Z2289 108) u112 112),(R (R u108 Z2289 108) u112 112)⟩,⟨Z3386,Z7590,Z3386,Z3386⟩⟩,⟨⟨(R u16 Z663 16),Z5317,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1712,Z6036,Z1712,Z1712⟩,⟨(R u121 Z2551 121),Z6904,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3608,(R Z7752 u116 116),Z3608,Z3608⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5501,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u108 Z1849 108),Z6284,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2825,(R Z7066 u116 116),Z2825,Z2825⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1049,(R Z5552 u112 112),Z1049,Z1049⟩,⟨(R (R Z1921 u69 69) u103 103),Z6456,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u57 Z2940 57),(R Z7150 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4833 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1315,Z5661,Z1315,Z1315⟩,⟨Z2131,Z6652,Z2131,Z2131⟩,⟨(R u126 Z3209 126),Z7320,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4990 u32 32) u96 96),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1484,(R Z5841 u112 112),Z1484,Z1484⟩,⟨Z2345,Z6839,Z2345,Z2345⟩,⟨Z3458,Z7631,Z3458,Z3458⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5383 u112 112),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1755,Z6132,Z1755,Z1755⟩,⟨Z2637,Z6975,Z2637,Z2637⟩,⟨Z3671,Z7786,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4439 u32 32) u96 96),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1105,(R (R Z5594 u32 32) u96 96),Z1105,Z1105⟩,⟨Z1959,Z6522,Z1959,Z1959⟩,⟨(R u121 Z2959 121),Z7215,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4869 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1353,Z5715,Z1353,Z1353⟩,⟨Z2189,(R Z6712 u116 116),Z2189,Z2189⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7357,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z580,Z5034,Z580,Z580⟩,⟨Z1564,Z5962,Z1564,Z1564⟩,⟨Z2413,Z6860,Z2413,Z2413⟩,⟨Z3527,Z7675,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5432 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1787,Z6196,Z1787,Z1787⟩,⟨Z2674,Z7008,Z2674,Z2674⟩,⟨Z3716,(R Z7821 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z182,(R Z4744 u112 112),Z182,Z182⟩,⟨(R u7 Z1146 7),(R (R Z5613 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),(R Z6562 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3031 57),Z7241,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z473,Z4899,Z473,Z473⟩,⟨Z1389,Z5759,Z1389,Z1389⟩,⟨(R u108 Z2225 108),Z6748,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3355,Z7567,Z3355,Z3355⟩⟩,⟨⟨Z631,(R (R Z5239 u32 32) u96 96),Z631,Z631⟩,⟨(R u1 Z1669 1),Z6004,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2509 57),Z6889,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,Z7735,Z3572,Z3572⟩⟩,⟨⟨(R u82 Z915 82),Z5471,(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1822,Z6244,Z1822,Z1822⟩,⟨Z2769,Z7043,Z2769,Z2769⟩,Z3778⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4798,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 Z1265 121),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2056 u56 56),Z6604,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u64 Z3078 64),Z7264,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z492,Z4964,Z492,Z492⟩,⟨(R u84 Z1429 84),Z5806,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R u108 Z2293 108) u112 112),Z6808,(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨Z3415,(R Z7595 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z685,(R (R Z5341 u32 32) u96 96),Z685,Z685⟩,⟨Z1729,Z6058,Z1729,Z1729⟩,⟨(R (R Z2581 u54 54) u58 58),Z6910,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3620,Z7758,Z3620,Z3620⟩⟩,⟨⟨(R u84 Z1001 84),Z5508,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1857,Z6408,Z1857,Z1857⟩,⟨Z2839,Z7118,Z2839,Z2839⟩,Z3809⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37564 ok37564)
