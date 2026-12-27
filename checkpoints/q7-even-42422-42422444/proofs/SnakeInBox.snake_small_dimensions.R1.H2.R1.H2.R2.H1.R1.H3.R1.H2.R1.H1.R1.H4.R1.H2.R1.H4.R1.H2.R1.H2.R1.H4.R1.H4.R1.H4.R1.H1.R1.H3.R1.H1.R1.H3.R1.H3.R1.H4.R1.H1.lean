import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s41280 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3522857) (lf 6789095454835348815892) (lf 548869)) (node (lf 125905692565667) (lf 1117002666804314136) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235326147) (lf 9150611983537613340730) (lf 15235326147) (lf 15235326147)) (node (lf 12913288357382309134366) (lf 1130525562596212762) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 24740152582149) (lf 3342681) (lf 8781623039076013375510) (lf 24740152582149)) (node (lf 1417261) (lf 7822320292945868685340) (lf 1417261) (lf 1417261)) (node (lf 14564270217) (lf 9150503904843137646664) (lf 14564270217) (lf 14564270217)) (node (lf 7584161895) (lf 1130507972423172152) (lf 7584161895) (lf 7584161895))) (node (node (lf 29139004497941) (lf 837764092583575559) (lf 8781442906086034505770) (lf 29139004497941)) (node (lf 3959873587) (lf 9150666019036560490540) (lf 3959873587) (lf 3959873587)) (node (lf 1958095) (lf 1117010363788755030) (lf 1958095) (lf 1958095)) (node (lf 16174940336) (lf 6789068426640514777096) (lf 16174940336) (lf 16174940336))) (node (node (lf 120409073901723) (lf 1080992560946429963) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639543) (lf 837769594705231926) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415255) (lf 1130500272888872972) (lf 135804250415255) (lf 135804250415255)) (node (lf 137455329837244) (lf 8191291192222633558024) (lf 137455329837244) (lf 137455329837244)))) (node (node (node (lf 1597603) (lf 3506485) (lf 6789194534027151147028) (lf 1597603)) (node (lf 127005875298467) (lf 1080981565829988376) (lf 127005875298467) (lf 127005875298467)) (node (lf 117111747289283) (lf 1117002666804314176) (lf 117111747289283) (lf 117111747289283)) (node (lf 1810649) (lf 1130514568150859812) (lf 1810649) (lf 1810649))) (node (node (lf 7527046286980775231620) (lf 3539301) (lf 747687705076613156) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 9150611967044938924060) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416455883) (lf 1035937873914544200) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545428901930) (lf 1103500668712976446) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 954848892909928580) (lf 918834388870463542) (lf 7969903263730184568880) (lf 954848892909928580)) (node (lf 1387137825643986964) (lf 981883680853590068) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 132505178579145) (lf 9150639029324633423974) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023603) (lf 693629116385280008) (lf 2023603) (lf 2023603))) (node (node (lf 14832345243) (lf 810742494416699416) (lf 14832345243) (lf 14832345243)) (node (lf 136351858475188) (lf 918834387998048310) (lf 136351858475188) (lf 136351858475188)) (node (lf 66526426865689) (lf 1130485979774369812) (lf 66526426865689) (lf 66526426865689)) (node (lf 3285391) (lf 7674512144379207122956) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 7674755343157132083220) (lf 10000375941)) (node (lf 7046750217) (lf 6641602571436743295004) (lf 7046750217) (lf 7046750217)) (node (lf 8412670170696942895236) (lf 1080980466318344256) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772442787) (lf 1130514568285077542) (lf 15772442787) (lf 15772442787))) (node (node (lf 1187857) (lf 3391859) (lf 855774096133701668) (lf 1187857)) (node (lf 7449468967) (lf 837764092986343468) (lf 7449468967) (lf 7449468967)) (node (lf 44535388872717) (lf 1080976069211586636) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574767) (lf 1130522267282505802) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117658348609682) (lf 117653516058631) (lf 882809987549134910) (lf 117658348609682)) (node (lf 34638441930775) (lf 8634031088580233429044) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698602707) (lf 1130493675550572552) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 7969741112153366380552) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302683) (lf 1053941275965161496) (lf 1302683) (lf 1302683)) (node (lf 12685107381) (lf 8855491097756464660534) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 1130525562193559572) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 6125057699778824273932) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9664798852) (lf 3539277) (lf 747680008495218710) (lf 9664798852)) (node (lf 90067113590792198824411146) (lf 819740902544556060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874309) (lf 1035953265466703936) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616103) (lf 138000118644778) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14027202705) (lf 94560952975371) (lf 7969822193439333613606) (lf 14027202705)) (node (lf 7583703085) (lf 94566456229932) (lf 7583703085) (lf 7583703085)) (node (lf 990906280989720716) (lf 1035944470984310868) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1080995317913796782) (lf 134706147213416) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1269787) (lf 981896878281670732) (lf 8191327257303536304202) (lf 1269787)) (node (lf 135802505322647) (lf 1035926878798266420) (lf 135802505322647) (lf 135802505322647)) (node (lf 117112149942421) (lf 1130522262853320712) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121032761) (lf 7969822176946659196936) (lf 8121032761) (lf 8121032761))) (node (node (lf 11208532131) (lf 109955995140120) (lf 11208532131) (lf 11208532131)) (node (lf 96114251522628260181950494) (lf 8043681238323460374586) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1810651) (lf 1130522263792844822) (lf 1810651) (lf 1810651)) (node (lf 3522841) (lf 7674701295563557027852) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 548883) (lf 3260715) (lf 6789140490831622602772) (lf 548883)) (node (lf 125905692565637) (lf 1080976068271767576) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161633475) (lf 8855491099955487916090) (lf 14161633475) (lf 14161633475)) (node (lf 14967070879) (lf 1130494776941264932) (lf 14967070879) (lf 14967070879))) (node (node (lf 81000834017446539126980612) (lf 3490139) (lf 7969849208440028119066) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 9150503880653881835548) (lf 26941055082509) (lf 26941055082509)) (node (lf 972891882211803272) (lf 8486457146985404858440) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 66528037642341) (lf 1103496270263746616) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 46732801187861) (lf 94566456066059) (lf 8191327239711350259754) (lf 46732801187861)) (node (lf 12148170899) (lf 8043600170231632674868) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418185) (lf 1035947769519194202) (lf 62127843418185) (lf 62127843418185)) (node (lf 811091) (lf 666607518621007880) (lf 811091) (lf 811091))) (node (node (lf 8043618172539944263818) (lf 136348771008632) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 66524816023605) (lf 963870381587300406) (lf 66524816023605) (lf 66524816023605)) (node (lf 16577716439) (lf 1103489670241091596) (lf 16577716439) (lf 16577716439)) (node (lf 69826438225983) (lf 999873891047030792) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 792714905257377812) (lf 1409359877)) (node (lf 126456052375714) (lf 1117012562409111576) (lf 126456052375714) (lf 126456052375714)) (node (lf 125907840344261) (lf 981896874993221696) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859683) (lf 1103503965503078436) (lf 1859683) (lf 1859683))) (node (node (lf 81605370723245044590002182) (lf 3539303) (lf 6789194542823244169252) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 1116978477951549468) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 129207314784459) (lf 8412670172889455689804) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962027) (lf 138001460822078) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 954862087519248516) (lf 102258876825611) (lf 1071953475720249392) (lf 954862087519248516)) (node (lf 103915996995749) (lf 1080962874132135988) (lf 103915996995749) (lf 103915996995749)) (node (lf 16174948553) (lf 9150666053121420951658) (lf 16174948553) (lf 16174948553)) (node (lf 1859795) (lf 6789140484234552836104) (lf 1859795) (lf 1859795))) (node (node (lf 12684861589) (lf 954857684640038936) (lf 12684861589) (lf 12684861589)) (node (lf 34638576050203) (lf 9150548930943806783542) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900403601361141784) (lf 1103473178103300116) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3383707) (lf 8781316788803793485836) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 3260741) (lf 8191327227616722354196) (lf 13221666949)) (node (lf 3825508361) (lf 774704906270769180) (lf 3825508361) (lf 3825508361)) (node (lf 14430101705) (lf 1026938369496236096) (lf 14430101705) (lf 14430101705)) (node (lf 57731139018789) (lf 1130525563401519142) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288473609) (lf 3375481) (lf 936838889426518052) (lf 3288473609)) (node (lf 12819243183) (lf 8633913990591875072044) (lf 12819243183) (lf 12819243183)) (node (lf 114912724082885) (lf 9150548947436481200212) (lf 114912724082885) (lf 114912724082885)) (node (lf 110620845065368920025317422) (lf 1130534361910591562) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 31337759301653) (lf 125351036977163) (lf 936853183077679166) (lf 31337759301653)) (node (lf 93696104730989123407855654) (lf 8043744285419708792884) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14698569875) (lf 1103478674856214536) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 7674611221371986198536) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671579287) (lf 837769590141796376) (lf 10671579287) (lf 10671579287)) (node (lf 12685058205) (lf 1116992771602710582) (lf 12685058205) (lf 12685058205)) (node (lf 1558297154224209946) (lf 1130488178931875862) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326223) (lf 738667311682322444) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13422952585) (lf 3342673) (lf 792716004769005590) (lf 13422952585)) (node (lf 102816082665643) (lf 9150422815860589019164) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259970569) (lf 125352782102592) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911075) (lf 1103489672657010736) (lf 16040911075) (lf 16040911075))) (node (node (lf 1812127763) (lf 116553869885451) (lf 7969849215037097885734) (lf 1812127763)) (node (lf 91882494649641645491191824) (lf 8855392013067104190508) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 7449747535) (lf 9150666041026793046100) (lf 7449747535) (lf 7449747535)) (node (lf 1076488969238724782) (lf 6124949611188743929864) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 85231410240267290920763402) (lf 116556688949259) (lf 999913473465630800) (lf 85231410240267290920763402)) (node (lf 9076653869361651925142) (lf 1116991672091082804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 1130534357481406472) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905708437688) (lf 7969849198544423469064) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 11476983971) (lf 119852807749656) (lf 11476983971) (lf 11476983971)) (node (lf 105015844192430) (lf 8633995063081749282874) (lf 105015844192430) (lf 105015844192430)) (node (lf 1810645) (lf 1130534358420930582) (lf 1810645) (lf 1810645)) (node (lf 3277083) (lf 7674755338759085572108) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 6494001592850987663380) (lf 1204357)) (node (lf 1026915284114751620) (lf 1026937269984591896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 55530505183301) (lf 918844280247222336) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610245099679) (lf 1130500274499485732) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 112711552868493) (lf 3318163) (lf 7969930273233320935450) (lf 112711552868493)) (node (lf 1351106279510409228) (lf 8634031075386093895708) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 58829979623499) (lf 963880279876485192) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047258185) (lf 1130525564609478712) (lf 7047258185) (lf 7047258185))) (node (node (lf 99516339626131) (lf 954862082686615563) (lf 7010591507102250238000) (lf 99516339626131)) (node (lf 12550824099) (lf 7822257255745224917044) (lf 12550824099) (lf 12550824099)) (node (lf 12396716465226540187664) (lf 1080983765792981082) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023669) (lf 6789077433839769534472) (lf 2023669) (lf 2023669))) (node (node (lf 15944730714125) (lf 85766202163224) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362543129) (lf 1053942375476887606) (lf 4362543129) (lf 4362543129)) (node (lf 48934106603593) (lf 1130517865075179532) (lf 48934106603593) (lf 48934106603593)) (node (lf 1040449) (lf 6051198665889813790732) (lf 1040449) (lf 1040449)))) (node (node (node (lf 2483134469) (lf 3440955) (lf 828743702276407316) (lf 2483134469)) (node (lf 3825524773) (lf 125352782102552) (lf 3825524773) (lf 3825524773)) (node (lf 125907571875973) (lf 1080976068271767616) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504023779) (lf 1103512761596231716) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695889) (lf 3457387) (lf 792723701350400036) (lf 1695889)) (node (lf 1433647) (lf 8855247897879028072492) (lf 1433647) (lf 1433647)) (node (lf 8634004080183119200394) (lf 9150566957436944203852) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1126030764498763946) (lf 1130514570298343492) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 84023517438318590189256710) (lf 981886982677020730) (lf 882806689014251576) (lf 84023517438318590189256710)) (node (lf 101716973625493) (lf 9150485879449511854132) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 1103458883646619656) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 738665112659066888) (lf 2040053) (lf 2040053))) (node (node (lf 8117414155484147122316) (lf 94566456066072) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1414164371814563866) (lf 981884782781349942) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14564384969) (lf 1130500273425743892) (lf 14564384969) (lf 14564384969)) (node (lf 3260681) (lf 7231799293808627335180) (lf 3260681) (lf 3260681)))) (node (node (node (lf 188423) (lf 3162443) (lf 7969687076654419230742) (lf 188423)) (node (lf 7046897713) (lf 8412526031313100505116) (lf 7046897713) (lf 7046897713)) (node (lf 15503909071) (lf 1117010363385823296) (lf 15503909071) (lf 15503909071)) (node (lf 1603336999258325028) (lf 1130500274902138922) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1187981) (lf 3506553) (lf 6789194543922755797030) (lf 1187981)) (node (lf 16040452267) (lf 954857684640202796) (lf 16040452267) (lf 16040452267)) (node (lf 121509793849485) (lf 981901275455766612) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192090855) (lf 138002668781648) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 48932092846103) (lf 128652189450304) (lf 7674755369545411149892) (lf 48932092846103)) (node (lf 105015777091763) (lf 8486484157588052852788) (lf 105015777091763) (lf 105015777091763)) (node (lf 1531272257522516036) (lf 1103486371437723656) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130775) (lf 7010555456314998652936) (lf 16712130775) (lf 16712130775))) (node (node (lf 14966579351) (lf 1053942375476805656) (lf 14966579351) (lf 14966579351)) (node (lf 35738356244535) (lf 963872580610555962) (lf 35738356244535) (lf 35738356244535)) (node (lf 121510733373595) (lf 1130496975025029142) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326229) (lf 747674510937079820) (lf 3326229) (lf 3326229)))) (node (node (node (lf 221195) (lf 3473749) (lf 7969849206241004863510) (lf 221195)) (node (lf 129205167038635) (lf 954848888547180572) (lf 129205167038635) (lf 129205167038635)) (node (lf 57730333745161) (lf 126452293746752) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 1130517867491098672) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161191059) (lf 131948911722507) (lf 882796793409601574) (lf 14161191059)) (node (lf 131953275027628) (lf 8634058105779951190060) (lf 131953275027628) (lf 131953275027628)) (node (lf 14027448523) (lf 9150566962934502342742) (lf 14027448523) (lf 14027448523)) (node (lf 7584210993) (lf 7453115184498247565320) (lf 7584210993) (lf 7584210993))) (node (node (lf 87421711769747) (lf 1026940568519524363) (lf 1071975465952804952) (lf 87421711769747)) (node (lf 1515577) (lf 7822257256844736544822) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 1103466580496564236) (lf 1761367) (lf 1761367)) (node (lf 2056427) (lf 7674728314962298044424) (lf 2056427) (lf 2056427))) (node (node (lf 15235113123) (lf 131948912050200) (lf 15235113123) (lf 15235113123)) (node (lf 860289795624386718) (lf 8634031091878768312378) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832803997) (lf 1130496975293464602) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 8191327223218675843084) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335435) (lf 3375413) (lf 7969741118750436147220) (lf 1335435)) (node (lf 1368103) (lf 1117009263874179096) (lf 1368103) (lf 1368103)) (node (lf 97926681115943860034904068) (lf 1026930672914726976) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 14967054545) (lf 1130507971080994852) (lf 14967054545) (lf 14967054545))) (node (node (lf 6346382602072256233604) (lf 3391845) (lf 8781623041275036631066) (lf 6346382602072256233604)) (node (lf 103915460059301) (lf 963856090620674076) (lf 103915460059301) (lf 103915460059301)) (node (lf 99740291179273090748661770) (lf 8855464086054305038408) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 1103489673596534846) (lf 1925227) (lf 1925227))) (node (node (lf 117108525670533) (lf 98964502642699) (lf 7674701315354766327856) (lf 117108525670533)) (node (lf 31339638464533) (lf 900818886352961588) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027448521) (lf 1035953267077333092) (lf 14027448521) (lf 14027448521)) (node (lf 2007219) (lf 675614717875765256) (lf 2007219) (lf 2007219))) (node (node (lf 156132597465100) (lf 1053928081825431576) (lf 156132597465100) (lf 156132597465100)) (node (lf 136901614297269) (lf 900819989488533558) (lf 136901614297269) (lf 136901614297269)) (node (lf 48934106505241) (lf 137998105378828) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195139) (lf 6789068428839538032652) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3277119) (lf 7453367392674450538516) (lf 9463472261)) (node (lf 3288653833) (lf 128651317035032) (lf 3288653833) (lf 3288653833)) (node (lf 125908377182341) (lf 981901273039798336) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772475619) (lf 1130500274633703462) (lf 15772475619) (lf 15772475619))) (node (node (lf 1433759) (lf 3309935) (lf 7969822192339821985828) (lf 1433759)) (node (lf 3154468903) (lf 819749694476828716) (lf 3154468903) (lf 3154468903)) (node (lf 1679437) (lf 9150611993433217990732) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 134703328591940) (lf 1957999) (lf 1957999))) (node (node (lf 100615985488019) (lf 102263037575179) (lf 972878681561825336) (lf 100615985488019)) (node (lf 9002839869819446395028) (lf 918833288486420532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150867) (lf 1103464381204840456) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 6789149491433807593480) (lf 2023543) (lf 2023543))) (node (node (lf 6375596059) (lf 900818886352863256) (lf 6375596059) (lf 6375596059)) (node (lf 9224227824150620029082) (lf 1026920779055136822) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711885013) (lf 1130514567077117972) (lf 16711885013) (lf 16711885013)) (node (lf 3244301) (lf 6272586616372495335436) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1677860873) (lf 3342667) (lf 7674584207470803320854) (lf 1677860873)) (node (lf 10920940896786177097736) (lf 810733703289798684) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 126458200178888) (lf 1053962166686400576) (lf 126458200178888) (lf 126458200178888)) (node (lf 134155788370084) (lf 1130514568553513002) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 11879456905) (lf 3416479) (lf 7010591501604692099110) (lf 11879456905)) (node (lf 8781505959783715651750) (lf 1035922479140831276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8117504253868195217548) (lf 1026937271729553492) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192058031) (lf 1130534362850115672) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 48932092846089) (lf 136348770959424) (lf 936856481612562500) (lf 48932092846089)) (node (lf 135802505339063) (lf 8855464075059188760628) (lf 135802505339063) (lf 135802505339063)) (node (lf 1531272257522401300) (lf 1130514566271811592) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577650871) (lf 8781442887394336833544) (lf 16577650871) (lf 16577650871))) (node (node (lf 10604478608) (lf 954865381221548056) (lf 10604478608) (lf 10604478608)) (node (lf 34638576148527) (lf 1053944574500143162) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029675162) (lf 1103489670912180246) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277079) (lf 792710507210866700) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1269899) (lf 3408215) (lf 7674755344256643710998) (lf 1269899)) (node (lf 8633859947400709554314) (lf 1035913683047809052) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564270277) (lf 1117024657037197376) (lf 14564270277) (lf 14564270277)) (node (lf 57731273498697) (lf 134701986414640) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12013756563) (lf 954848892238331932) (lf 999890383721447462) (lf 12013756563)) (node (lf 131953275011216) (lf 1026915281496997932) (lf 131953275011216) (lf 131953275011216)) (node (lf 1695947) (lf 1035945570495938646) (lf 1695947) (lf 1695947)) (node (lf 16175186128) (lf 5534689829625983565832) (lf 16175186128) (lf 16175186128))) (node (node (lf 120407060603027) (lf 119855223881735) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279136309) (lf 8486340043499488362550) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441748119) (lf 1130494775330652172) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056381) (lf 7674755336560062316552) (lf 2056381) (lf 2056381))) (node (node (lf 6778363941) (lf 954873077803057176) (lf 6778363941) (lf 6778363941)) (node (lf 5033730115) (lf 963872583295090746) (lf 5033730115) (lf 5033730115)) (node (lf 69825364451407) (lf 1103489671180615706) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260711) (lf 7010438369321756573716) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155655) (lf 3162411) (lf 7969687075554907602964) (lf 155655)) (node (lf 125906229436579) (lf 109959619084312) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663171) (lf 1026922978078392378) (lf 1663171) (lf 1663171)) (node (lf 105785658223678075989245982) (lf 137999044902938) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 42334217805837) (lf 3359067) (lf 6789149501329412243482) (lf 42334217805837)) (node (lf 26941055131685) (lf 9150485866255372320796) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455598217) (lf 918844283602698312) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500755017) (lf 1103489673193881656) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 46731190542357) (lf 837764098019508268) (lf 828755796904312874) (lf 46731190542357)) (node (lf 12282405043) (lf 1080958477025542188) (lf 12282405043) (lf 12282405043)) (node (lf 16040845519) (lf 9150612001129799385178) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 7010429355525432049672) (lf 974947) (lf 974947))) (node (node (lf 120409073868947) (lf 131949851967495) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136281) (lf 900819985864589366) (lf 66524279136281) (lf 66524279136281)) (node (lf 14967038163) (lf 1103483073171226636) (lf 14967038163) (lf 14967038163)) (node (lf 8523735135) (lf 936823496263729160) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 873787397950750852) (lf 3522869) (lf 7010555462912068419604) (lf 873787397950750852)) (node (lf 127005875364007) (lf 1117010363385823256) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840311491) (lf 109959619084352) (lf 125907840311491) (lf 125907840311491)) (node (lf 1810641) (lf 1103496268921569316) (lf 1810641) (lf 1810641))) (node (node (lf 253969) (lf 3359079) (lf 8781397866791225835556) (lf 253969)) (node (lf 103915728511117) (lf 1026906485403975708) (lf 103915728511117) (lf 103915728511117)) (node (lf 129206509478091) (lf 9150666034429723279432) (lf 129206509478091) (lf 129206509478091)) (node (lf 1630361895557480490) (lf 1130522266477199422) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 954862087519248530) (lf 981884783653765174) (lf 7969930285327948841008) (lf 954862087519248530)) (node (lf 1387139475112755220) (lf 1026919677798383668) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 16174948557) (lf 9150666050922397696102) (lf 16174948557) (lf 16174948557)) (node (lf 2056419) (lf 6125057697579801018376) (lf 2056419) (lf 2056419))) (node (node (lf 86322065875085) (lf 837764092583575576) (lf 86322065875085) (lf 86322065875085)) (node (lf 16644513974) (lf 7896161326730020814902) (lf 16644513974) (lf 16644513974)) (node (lf 66526426767385) (lf 1130488178797658132) (lf 66526426767385) (lf 66526426767385)) (node (lf 3318163) (lf 7969660049559096819724) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 7969903248337021779988) (lf 11074117765)) (node (lf 3825606693) (lf 774704902110019612) (lf 3825606693) (lf 3825606693)) (node (lf 8412670172895966150788) (lf 1117009263874179136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8634112179769926238370) (lf 1103496269055787046) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1140957193) (lf 3424627) (lf 7674728330355460833316) (lf 1140957193)) (node (lf 7449600047) (lf 7379535393577343860780) (lf 7449600047) (lf 7449600047)) (node (lf 1495239061920104516) (lf 1117004866230616140) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826438324327) (lf 1130525565817438282) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117659959222418) (lf 117653516058635) (lf 7969903271426765963326) (lf 117659959222418)) (node (lf 31339772698647) (lf 8855392017465150701620) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134467) (lf 1103473177297993736) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 747672311913824264) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302679) (lf 1080962874132037656) (lf 1302679) (lf 1302679)) (node (lf 12685107373) (lf 9150639002936354357302) (lf 12685107373) (lf 12685107373)) (node (lf 52232909840411) (lf 134700107366420) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 6789140486433576091660) (lf 3244303) (lf 3244303)))) (node (node (node (lf 109960827576452) (lf 3178833) (lf 6494019608349008805910) (lf 109960827576452)) (node (lf 90068884478223274941366282) (lf 837755296893321244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 1053967664244621376) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400242012188368994) (lf 1130534359763107882) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 1204243) (lf 98965375057944) (lf 8191183122324250886182) (lf 1204243)) (node (lf 62126769446957) (lf 7822320301741961707564) (lf 62126769446957) (lf 62126769446957)) (node (lf 1695823) (lf 8855491114249139077204) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 138004682096744) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 50029725442067) (lf 1026937269984591883) (lf 972888577166475338) (lf 50029725442067)) (node (lf 135801968320663) (lf 9150639001836842729524) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307415701) (lf 1130525561388253192) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872496543862660726840) (lf 828737105206640648) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 11476967587) (lf 112155286831128) (lf 11476967587) (lf 11476967587)) (node (lf 105015911309487) (lf 9150485882748046737466) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832853205) (lf 1130525562327777302) (lf 14832853205) (lf 14832853205)) (node (lf 3162395) (lf 7969849200743446724620) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548899) (lf 3309867) (lf 7010501419716539875348) (lf 548899)) (node (lf 125906229436549) (lf 1117004865827602456) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235375299) (lf 1053944575842664506) (lf 15235375299) (lf 15235375299)) (node (lf 14967038159) (lf 1103475378200330276) (lf 14967038159) (lf 14967038159))) (node (node (lf 95117487743109) (lf 3539291) (lf 7674728324857902694426) (lf 95117487743109)) (node (lf 1351106279510458404) (lf 8043735265026314502172) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1663051) (lf 9150539933640156676168) (lf 1663051) (lf 1663051)) (node (lf 7584161893) (lf 1103500668310323256) (lf 7584161893) (lf 7584161893))) (node (node (lf 83417800140907063963435012) (lf 98960341893131) (lf 972870984980430890) (lf 83417800140907063963435012)) (node (lf 12550856883) (lf 8412535051706494795828) (lf 12550856883) (lf 12550856883)) (node (lf 12396576851988690042896) (lf 8855491117547673960538) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811059) (lf 8781316786604770230280) (lf 811059) (lf 811059))) (node (node (lf 8043618171440365453450) (lf 774704900767711256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3825639449) (lf 981884780365217846) (lf 3825639449) (lf 3825639449)) (node (lf 14967038103) (lf 1103492968776024076) (lf 14967038103) (lf 14967038103)) (node (lf 14093884494345342271550) (lf 1071931485487693832) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 2483101701) (lf 3522871) (lf 7231952420594004721684) (lf 2483101701)) (node (lf 126456052433063) (lf 119855223881752) (lf 126456052433063) (lf 126456052433063)) (node (lf 112713432342661) (lf 1026932871938015296) (lf 112713432342661) (lf 112713432342661)) (node (lf 6913040483) (lf 1130525563267301412) (lf 6913040483) (lf 6913040483))) (node (node (lf 1187979) (lf 3359083) (lf 7010555471708161441828) (lf 1187979)) (node (lf 846773498580123788) (lf 6715425585324827770924) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 129207314800843) (lf 8486457149184428113996) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411765419) (lf 1103512763341062206) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1237015) (lf 102263910039610) (lf 7231979461982978293816) (lf 1237015)) (node (lf 99517816152213) (lf 1116991671687970868) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027399313) (lf 1080992561886003306) (lf 14027399313) (lf 14027399313)) (node (lf 1859763) (lf 7010501413119470108680) (lf 1859763) (lf 1859763))) (node (node (lf 14832345237) (lf 1026915279751708696) (lf 14832345237) (lf 14832345237)) (node (lf 32439015923739) (lf 963870384271835190) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384981) (lf 1130494775867523092) (lf 14564384981) (lf 14564384981)) (node (lf 3178761) (lf 6051207673089068548108) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 972858890352525332) (lf 13221798021)) (node (lf 7046897701) (lf 810733699129049116) (lf 7046897701) (lf 7046897701)) (node (lf 15503843529) (lf 1035945568885194816) (lf 15503843529) (lf 15503843529)) (node (lf 1603338648727339076) (lf 134701315325990) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 5435957257) (lf 3408249) (lf 1071946878650482724) (lf 5435957257)) (node (lf 16040468655) (lf 837764097147093036) (lf 16040468655) (lf 16040468655)) (node (lf 114912724082829) (lf 963886876946251860) (lf 114912724082829) (lf 114912724082829)) (node (lf 110621361578709332567638062) (lf 1130522267685158992) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 48929945346069) (lf 126450682822667) (lf 972881980096708670) (lf 48929945346069)) (node (lf 93696104730989123407855638) (lf 9150548929844295155764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8043744303020015894674) (lf 1130500272620437512) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986798647) (lf 765686710423339016) (lf 7986798647) (lf 7986798647))) (node (node (lf 12819095707) (lf 100059853537304) (lf 12819095707) (lf 12819095707)) (node (lf 12684992669) (lf 900822184887844922) (lf 12684992669) (lf 12684992669)) (node (lf 1558295504352788506) (lf 1103472078725873686) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178773) (lf 6272640659568023879692) (lf 3178773) (lf 3178773)))) (node (node (node (lf 109960827576452) (lf 3375445) (lf 7674674279463350894614) (lf 109960827576452)) (node (lf 129204361732267) (lf 837755301054070812) (lf 129204361732267) (lf 129204361732267)) (node (lf 57730333810761) (lf 1053968763756265536) (lf 57730333810761) (lf 57730333810761)) (node (lf 15504007335) (lf 1130511270421233712) (lf 15504007335) (lf 15504007335))) (node (node (lf 10134659219) (lf 116557561364504) (lf 855775195645329446) (lf 10134659219)) (node (lf 132503030849709) (lf 9150539918246993887276) (lf 132503030849709) (lf 132503030849709)) (node (lf 6375989323) (lf 1080980467258097748) (lf 6375989323) (lf 6375989323)) (node (lf 1974385) (lf 6272523563778688778248) (lf 1974385) (lf 1974385))) (node (node (lf 85232590831888008332066826) (lf 116557561708628) (lf 1071971067906293840) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 837769590544482358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9002984002601856041108) (lf 1103463281961631756) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521802424) (lf 855758702970912776) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013854883) (lf 125351036977176) (lf 12013854883) (lf 12013854883)) (node (lf 105015844192414) (lf 9150503897146556252218) (lf 105015844192414) (lf 105015844192414)) (node (lf 1810637) (lf 1103472078994309146) (lf 1810637) (lf 1810637)) (node (lf 3326235) (lf 8781559983183671934988) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1335429) (lf 3506477) (lf 6789149498030877360148) (lf 1335429)) (node (lf 1026919682161262724) (lf 1035944469373550616) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 55531042054213) (lf 954873077803057216) (lf 55531042054213) (lf 55531042054213)) (node (lf 1004422578034032798) (lf 1103483074781839396) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 95118293049477) (lf 3342687) (lf 936833391868379162) (lf 95118293049477)) (node (lf 97318390292645) (lf 8855392004271011168284) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829979639883) (lf 9150566955237920948296) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121098345) (lf 134702523285560) (lf 8121098345) (lf 8121098345))) (node (node (lf 117108525670547) (lf 954862086377865268) (lf 7674674293757002055728) (lf 117108525670547)) (node (lf 12550824083) (lf 8633913994989921583156) (lf 12550824083) (lf 12550824083)) (node (lf 12396716465226405969936) (lf 1117012562812010586) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056437) (lf 7010438362724686807048) (lf 2056437) (lf 2056437))) (node (node (lf 156132597514260) (lf 900805692213133336) (lf 156132597514260) (lf 156132597514260)) (node (lf 8120705081) (lf 1080963973643763766) (lf 8120705081) (lf 8120705081)) (node (lf 66526426882133) (lf 1103503963892465676) (lf 66526426882133) (lf 66526426882133)) (node (lf 991345) (lf 6124985642184786214924) (lf 991345) (lf 991345)))) (node (node (node (lf 4630618117) (lf 3473723) (lf 7674701299961603538964) (lf 4630618117)) (node (lf 2617548809) (lf 1117019159478976536) (lf 2617548809) (lf 2617548809)) (node (lf 125908377247941) (lf 1117004865827602496) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772459235) (lf 1130534359360454692) (lf 15772459235) (lf 15772459235))) (node (node (lf 1302667) (lf 3506539) (lf 8781442902787499622436) (lf 1302667)) (node (lf 3288719403) (lf 9150395803058917769260) (lf 3288719403) (lf 3288719403)) (node (lf 8634058124478226456714) (lf 981896877409255500) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1126030764498567338) (lf 1103496271069052996) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 84023517546404981246148614) (lf 1053944576715079738) (lf 909828286778523704) (lf 84023517546404981246148614)) (node (lf 103915996881045) (lf 900818889976905780) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 1130480481410842632) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 8781388844198808289288) (lf 2007269) (lf 2007269))) (node (node (lf 1302559) (lf 819754091852234776) (lf 1302559) (lf 1302559)) (node (lf 1414162721943142426) (lf 8486529194683838267446) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16711885015) (lf 1103483073708097556) (lf 16711885015) (lf 16711885015)) (node (lf 3326217) (lf 7453160222693544607756) (lf 3326217) (lf 3326217)))) (node (node (node (lf 319495) (lf 3195211) (lf 6125057705276382412822) (lf 319495)) (node (lf 7046832137) (lf 8633886960198017777692) (lf 7046832137) (lf 7046832137)) (node (lf 117661570236610) (lf 117656200593472) (lf 117661570236610) (lf 117661570236610)) (node (lf 1603338648727093284) (lf 1130507971483648042) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 11879456909) (lf 3539321) (lf 7674638259462424887334) (lf 11879456909)) (node (lf 12819226791) (lf 963864884029161516) (lf 12819226791) (lf 12819226791)) (node (lf 114912724033677) (lf 8486529211176512684116) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192090831) (lf 1130534362313244752) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 31337759285257) (lf 131948912050187) (lf 909834883848290372) (lf 31337759285257)) (node (lf 101717107957927) (lf 8855419039062914973748) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531272257522515988) (lf 1130507969201946632) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130743) (lf 7674638242969750470664) (lf 16712130743) (lf 16712130743))) (node (node (lf 14966841503) (lf 1116992771199516696) (lf 14966841503) (lf 14966841503)) (node (lf 35738356244511) (lf 981886979388473402) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245066955) (lf 1130500273559961622) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 765688909446594572) (lf 3162391) (lf 3162391)))) (node (node (node (lf 352267) (lf 3490133) (lf 7453367393773962166294) (lf 352267)) (node (lf 129205167055019) (lf 963856087936139292) (lf 129205167055019) (lf 129205167055019)) (node (lf 12101532535098593320968) (lf 1080992560946430016) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1108016365720846502) (lf 1103500667773452336) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10403111059) (lf 8455913483) (lf 909818391173873702) (lf 10403111059)) (node (lf 1080961229026328720) (lf 981879285223211052) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1712335) (lf 981902374967394390) (lf 1712335) (lf 1712335)) (node (lf 62129856716849) (lf 7674476113383164837896) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 102815008792731) (lf 1053962166686400523) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953558581) (lf 7896044233139708969014) (lf 35737953558581) (lf 35737953558581)) (node (lf 52232775720983) (lf 1130488178260787212) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056411) (lf 7969876220142187741192) (lf 2056411) (lf 2056411))) (node (node (lf 8338730055520019054755) (lf 136347495432216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738356228145) (lf 9150539925943575281722) (lf 35738356228145) (lf 35738356228145)) (node (lf 14832738461) (lf 1130500273828397082) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 972854492306014220) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597579) (lf 3391797) (lf 747678908983590932) (lf 1597579)) (node (lf 6912663591) (lf 116556688949272) (lf 6912663591) (lf 6912663591)) (node (lf 112713432342723) (lf 1035937872303685696) (lf 112713432342723) (lf 112713432342723)) (node (lf 1827033) (lf 1103489671851704356) (lf 1827033) (lf 1827033))) (node (node (lf 7526974222789667537028) (lf 3424613) (lf 6494001601647080685604) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 8855419025868775440412) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291233317385855918090) (lf 9150611991234194735176) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076604459) (lf 1130511271360757822) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117110136348821) (lf 98965375664180) (lf 855780693203468336) (lf 117110136348821)) (node (lf 1387139475112869924) (lf 918833285130879028) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 132505178595529) (lf 9150666049822886068324) (lf 132505178595529) (lf 132505178595529)) (node (lf 2056439) (lf 7231817306008113594376) (lf 2056439) (lf 2056439))) (node (node (lf 10537361557) (lf 1080949679992307736) (lf 10537361557) (lf 10537361557)) (node (lf 12416630964) (lf 8043699250522946633782) (lf 12416630964) (lf 12416630964)) (node (lf 66526426882073) (lf 1103512759985618956) (lf 66526426882073) (lf 66526426882073)) (node (lf 3219847) (lf 7010429357724455305228) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3309887) (lf 7674728321559367811092) (lf 10000343173)) (node (lf 7046832167) (lf 1117024657037197336) (lf 7046832167) (lf 7046832167)) (node (lf 8412670172896167502018) (lf 1026937269984591936) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007363) (lf 1103483074916057126) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695903) (lf 3342703) (lf 828752498369429540) (lf 1695903)) (node (lf 4228243499) (lf 8043600165833586163756) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921925) (lf 1026932873683042380) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929895) (lf 1103512763743715396) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 118209782145171) (lf 102263910547514) (lf 1071957873766760504) (lf 118209782145171)) (node (lf 9002857884217955877012) (lf 7896161325630509187124) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698586323) (lf 1130485978969063432) (lf 14698586323) (lf 14698586323)) (node (lf 8523817079) (lf 7010510420318724866056) (lf 8523817079) (lf 8523817079))) (node (node (lf 4228112407) (lf 918833285130780696) (lf 4228112407) (lf 4228112407)) (node (lf 9224227824150619963546) (lf 8634112154473037873206) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136903762026697) (lf 1103496267847827476) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260685) (lf 7453178237092054122508) (lf 3260685) (lf 3260685)))) (node (node (node (lf 40133852274697) (lf 3391821) (lf 6789149499130388987926) (lf 40133852274697)) (node (lf 10920940896786848186376) (lf 6863008536317934354460) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 126458200178882) (lf 1080983764853276736) (lf 126458200178882) (lf 126458200178882)) (node (lf 1099004218327990436) (lf 1130517867088445482) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 14026940553) (lf 3359103) (lf 7231952430489609371686) (lf 14026940553)) (node (lf 1450033) (lf 1053936877918748716) (lf 1450033) (lf 1450033)) (node (lf 936861435992506508) (lf 8634112170965712289876) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411994831) (lf 134705073422430) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10330573028832560988180) (lf 8456241163) (lf 972885278631592004) (lf 10330573028832560988180)) (node (lf 101717107859607) (lf 9150611980239078457396) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307530437) (lf 1103496267042521096) (lf 119311307530437) (lf 119311307530437)) (node (lf 2039929) (lf 7010591485112017682440) (lf 2039929) (lf 2039929))) (node (node (lf 1335331) (lf 981886979388424216) (lf 1335331) (lf 1335331)) (node (lf 69823216705591) (lf 1080966172667019322) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956933029609626) (lf 1130514567211335702) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293463) (lf 8781442889593360089100) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1400971) (lf 3178841) (lf 7969930271034297679894) (lf 1400971)) (node (lf 8633913991695816810634) (lf 1080949679992602652) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13490495625) (lf 131949851967552) (lf 13490495625) (lf 13490495625)) (node (lf 7047274597) (lf 138000521297968) (lf 7047274597) (lf 7047274597))) (node (node (lf 14161240211) (lf 85770362912779) (lf 1071947978162110502) (lf 14161240211)) (node (lf 1466419) (lf 8855491092258906521644) (lf 1466419) (lf 1466419)) (node (lf 14966972619) (lf 1053959969005453398) (lf 14966972619) (lf 14966972619)) (node (lf 16175186096) (lf 6051198663690790535176) (lf 16175186096) (lf 16175186096))) (node (node (lf 120409073885339) (lf 119855223881739) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362543159) (lf 8633913996089433210934) (lf 4362543159) (lf 4362543159)) (node (lf 14967054551) (lf 1103475376589717516) (lf 14967054551) (lf 14967054551)) (node (lf 2007261) (lf 7969903241739952013320) (lf 2007261) (lf 2007261))) (node (node (lf 6778429477) (lf 963880277192015896) (lf 6778429477) (lf 6778429477)) (node (lf 1614019) (lf 8634058113476532584506) (lf 1614019) (lf 1614019)) (node (lf 12913148743045081579550) (lf 1130514567479771162) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309863) (lf 7674521155976508391444) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 548871) (lf 3195179) (lf 6272631656766815633428) (lf 548871)) (node (lf 99517413499013) (lf 954875276826345496) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 8634112156672061128762) (lf 1728707) (lf 1728707)) (node (lf 14967070935) (lf 1130534358689366042) (lf 14967070935) (lf 14967070935))) (node (node (lf 80999653353768227677749252) (lf 3440987) (lf 7969786158045244817434) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 900805695837372444) (lf 26941055131661) (lf 26941055131661)) (node (lf 119310502109321) (lf 7896161336625625464904) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121032807) (lf 1103492971728814136) (lf 8121032807) (lf 8121032807))) (node (node (lf 46732801155093) (lf 94562295316491) (lf 7969849217236121141290) (lf 46732801155093)) (node (lf 12550840499) (lf 1116987274044571692) (lf 12550840499) (lf 12550840499)) (node (lf 1712209) (lf 1026940570264436826) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 7674512142180183867400) (lf 974931) (lf 974931))) (node (node (lf 6862900449933387776138) (lf 136347898544135) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362543157) (lf 918834384642506806) (lf 4362543157) (lf 4362543157)) (node (lf 122609976631447) (lf 1103486371706159116) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523735103) (lf 972852293282758664) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1089541) (lf 3359031) (lf 7674638249566820237332) (lf 1089541)) (node (lf 100067236438178) (lf 117656200593432) (lf 100067236438178) (lf 100067236438178)) (node (lf 125908377182403) (lf 954875276826345536) (lf 125908377182403) (lf 125908377182403)) (node (lf 1777873) (lf 1130517866685792292) (lf 1777873) (lf 1777873))) (node (node (lf 647185) (lf 3408231) (lf 7674611236765148987428) (lf 647185)) (node (lf 103915460010125) (lf 1035913684658733084) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410282221763) (lf 1080973870188331080) (lf 120410282221763) (lf 120410282221763)) (node (lf 13355938164155175485482) (lf 1130525565012131902) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 954862087049461892) (lf 1053942377691824182) (lf 936845486496284720) (lf 954862087049461892)) (node (lf 103916265447603) (lf 1035926877187342388) (lf 103916265447603) (lf 103916265447603)) (node (lf 14027432081) (lf 1080990362862747750) (lf 14027432081) (lf 14027432081)) (node (lf 2056403) (lf 6272631650169745866760) (lf 2056403) (lf 2056403))) (node (node (lf 103914386186381) (lf 94562295316504) (lf 103914386186381) (lf 103914386186381)) (node (lf 16644513972) (lf 9150539923744552026166) (lf 16644513972) (lf 16644513972)) (node (lf 12691760790363645214744) (lf 1103472078591655956) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3350935) (lf 8191020978444014092300) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 7969930269934786052116) (lf 13221601413)) (node (lf 3288637449) (lf 7527046286976412385308) (lf 3288637449) (lf 3288637449)) (node (lf 8412670172896167501956) (lf 116556688949312) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1876069) (lf 1130517866820010022) (lf 1876069) (lf 1876069))) (node (node (lf 3288473613) (lf 3506547) (lf 882795693897973796) (lf 3288473613)) (node (lf 11879702699) (lf 7527109346167288709164) (lf 11879702699) (lf 11879702699)) (node (lf 1495237412451287052) (lf 8412679184486756958292) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438324303) (lf 134703731245130) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117659959279767) (lf 117657073008704) (lf 7969930293024530235454) (lf 117659959279767)) (node (lf 34638307581975) (lf 9150539922645040398388) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134419) (lf 1130494775062216712) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 8781397851398063046664) (lf 8523800663) (lf 8523800663))) (node (node (lf 1564831) (lf 1116991671687872536) (lf 1564831) (lf 1564831)) (node (lf 12685107357) (lf 1053942376819408950) (lf 12685107357) (lf 12685107357)) (node (lf 1558297154224275530) (lf 137998642249748) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260687) (lf 7231862344203410636812) (lf 3260687) (lf 3260687)))) (node (node (node (lf 109960827576452) (lf 3211601) (lf 7674638250666331865110) (lf 109960827576452)) (node (lf 90068884532267569981440010) (lf 7527109337371195686940) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57730333745221) (lf 1080989262411497536) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798886) (lf 1103483075587145776) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1543675923) (lf 102258473893899) (lf 828753597881057318) (lf 1543675923)) (node (lf 4362477585) (lf 900814491930394668) (lf 4362477585) (lf 4362477585)) (node (lf 5436465227) (lf 9150639019429028773972) (lf 5436465227) (lf 5436465227)) (node (lf 1080995317913600174) (lf 5460866824533992112136) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 50031738724379) (lf 1053958868151468043) (lf 8781623067663315697738) (lf 50031738724379)) (node (lf 7010591510958326464662) (lf 1053941277307781172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330671253) (lf 134699302060040) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775325369) (lf 7231979435594699227144) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013838499) (lf 116553870213144) (lf 12013838499) (lf 12013838499)) (node (lf 105015911309471) (lf 900822188511789114) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832853197) (lf 134700241584150) (lf 14832853197) (lf 14832853197)) (node (lf 3195163) (lf 7969876222341210996748) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 7674584206371291693076) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 963886874261880856) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613893) (lf 1080966173606936634) (lf 1613893) (lf 1613893)) (node (lf 14967038111) (lf 1130496975964553252) (lf 14967038111) (lf 14967038111))) (node (node (lf 112709673787525) (lf 3244383) (lf 882790196339834906) (lf 112709673787525)) (node (lf 1351106279510458380) (lf 8412670146501176623132) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 50033081294923) (lf 954873080621727816) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500738633) (lf 1130522266074546232) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 83418980732527781374738436) (lf 98965375156276) (lf 8781623050071129653290) (lf 83418980732527781374738436)) (node (lf 12282388643) (lf 819754096684089396) (lf 12282388643) (lf 12282388643)) (node (lf 101553901283135817486237712) (lf 9150639022727563657306) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 679987) (lf 6124994647185017716744) (lf 679987) (lf 679987))) (node (node (lf 8043618172539877081226) (lf 810733698323546136) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639541) (lf 1026920777310011446) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571222) (lf 1130514566540247052) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1040505) (lf 5534689831825006821388) (lf 1040505) (lf 1040505)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 7674674278363839266836) (lf 4630585349)) (node (lf 1035927981531652258) (lf 1035953265466703896) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125908377215173) (lf 1035940071326974016) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181475939) (lf 134701181108260) (lf 7181475939) (lf 7181475939))) (node (node (lf 1302673) (lf 3391851) (lf 7231916400593078714404) (lf 1302673)) (node (lf 846771849111306380) (lf 810742495222071340) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 129207314768067) (lf 9150539935839179931724) (lf 129207314768067) (lf 129207314768067)) (node (lf 129207851638955) (lf 1130534361105285182) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 47832447000599) (lf 918836587893719098) (lf 855785091249979448) (lf 47832447000599)) (node (lf 103916265447589) (lf 98964502741044) (lf 103916265447589) (lf 103916265447589)) (node (lf 16174948497) (lf 1117021358905032810) (lf 16174948497) (lf 16174948497)) (node (lf 1728691) (lf 7231862342004387381256) (lf 1728691) (lf 1728691))) (node (node (lf 12684861581) (lf 1080958476085461016) (lf 12684861581) (lf 12684861581)) (node (lf 1414164371814629418) (lf 8486484158687564480566) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 119311441764553) (lf 1130496974890811412) (lf 119311441764553) (lf 119311441764553)) (node (lf 3211529) (lf 6272568601973985820684) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7231862348606289805445) (lf 3408201) (lf 8781623037976501747732) (lf 7231862348606289805445)) (node (lf 7046733833) (lf 7379508363183486566428) (lf 7046733833) (lf 7046733833)) (node (lf 15503909065) (lf 1053959967663112256) (lf 15503909065) (lf 15503909065)) (node (lf 1603338648727339044) (lf 137999850209318) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 5436219409) (lf 3449251) (lf 6789167522324991524902) (lf 5436219409)) (node (lf 11745452199) (lf 900814488306450476) (lf 11745452199) (lf 11745452199)) (node (lf 121509793849541) (lf 8855419056655101018196) (lf 121509793849541) (lf 121509793849541)) (node (lf 110621361578709332299202606) (lf 1130525566220091472) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 31337759301641) (lf 126453166161984) (lf 8781623061066245931070) (lf 31337759301641)) (node (lf 93696104703966975552176150) (lf 963869284760207412) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1744981) (lf 1103483072902791176) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 8781415865796572561416) (lf 7986667575) (lf 7986667575))) (node (node (lf 14966579355) (lf 900819985864507416) (lf 14966579355) (lf 14966579355)) (node (lf 851282596235411612) (lf 918836583665762362) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 12765570287405265141786) (lf 1130493676490096662) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195157) (lf 6789149493632830849036) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1138699) (lf 3391829) (lf 7969822184643240591382) (lf 1138699)) (node (lf 102815948431523) (lf 900805692213428252) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933703852041) (lf 1080990361923141696) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577847527) (lf 1130514568956166192) (lf 16577847527) (lf 16577847527))) (node (node (lf 10403094675) (lf 119856096296984) (lf 7674728331454972461094) (lf 10403094675)) (node (lf 132503030833297) (lf 954857687458938924) (lf 132503030833297) (lf 132503030833297)) (node (lf 7449731147) (lf 1117009264277127252) (lf 7449731147) (lf 7449731147)) (node (lf 62129856913489) (lf 6493884492663606050824) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 85232590957989897477251082) (lf 1053959967663112203) (lf 999917871512141912) (lf 85232590957989897477251082)) (node (lf 9076653869361651826838) (lf 7379535399074901999670) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 1130484879725854732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121531563521802424) (lf 8781505937789120135176) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15235080355) (lf 126450682822680) (lf 15235080355) (lf 15235080355)) (node (lf 105015844126878) (lf 918836587021303866) (lf 105015844126878) (lf 105015844126878)) (node (lf 1810589) (lf 1130493676758532122) (lf 1810589) (lf 1810589)) (node (lf 3375389) (lf 7969930265536739541004) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597573) (lf 3522861) (lf 7010510426915794632724) (lf 1597573)) (node (lf 8412526040113556504708) (lf 1053958868151468056) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 963880277192015936) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967087313) (lf 1130504672546062372) (lf 14967087313) (lf 14967087313))) (node (node (lf 112711552835717) (lf 3514795) (lf 8191327230915257237530) (lf 112711552835717)) (node (lf 103915728511147) (lf 9150539909450900865052) (lf 103915728511147) (lf 103915728511147)) (node (lf 58829979607107) (lf 981894678385999944) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584161865) (lf 138001058168888) (lf 7584161865) (lf 7584161865))) (node (node (lf 117110136283283) (lf 1026919677798285323) (lf 7969822198936891752496) (lf 117110136283283)) (node (lf 6863008549520194945170) (lf 9150422829054728552500) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027448525) (lf 8855473108646722584676) (lf 14027448525) (lf 14027448525)) (node (lf 2007267) (lf 7674521149379438624776) (lf 2007267) (lf 2007267))) (node (node (lf 156132597514252) (lf 954848888546885656) (lf 156132597514252) (lf 156132597514252)) (node (lf 66524816023577) (lf 1116992771199598646) (lf 66524816023577) (lf 66524816023577)) (node (lf 48934106603545) (lf 1130525561656688652) (lf 48934106603545) (lf 48934106603545)) (node (lf 991297) (lf 6272559594774731063308) (lf 991297) (lf 991297)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 7969849205141493235732) (lf 4630683653)) (node (lf 7046750245) (lf 126452293746712) (lf 7046750245) (lf 7046750245)) (node (lf 117111747289221) (lf 112158642372672) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789635) (lf 1130496976098770982) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433739) (lf 3539307) (lf 7010591500505180471332) (lf 1433739)) (node (lf 4228259887) (lf 810742499382820908) (lf 4228259887) (lf 4228259887)) (node (lf 8634058123378647646346) (lf 8486529206778466173004) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1126029114627145898) (lf 1103500669115629636) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 84023517546408279848181766) (lf 1080966172666970119) (lf 7969930289725995352120) (lf 84023517546408279848181766)) (node (lf 9002857885867424759972) (lf 8412634130898297126964) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107603027) (lf 1103463281693196296) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 6272640657369000624136) (lf 2007253) (lf 2007253))) (node (node (lf 2080595991) (lf 837768490630152216) (lf 2080595991) (lf 2080595991)) (node (lf 105015911211163) (lf 8855464076158700388406) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762043081) (lf 1103486372243030036) (lf 136903762043081) (lf 136903762043081)) (node (lf 3178765) (lf 7674521151578461880332) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122313) (lf 3244363) (lf 6272631657866327261206) (lf 1122313)) (node (lf 7046897673) (lf 8855247889082935050268) (lf 7046897673) (lf 7046897673)) (node (lf 126457663258818) (lf 1026940568519524416) (lf 126457663258818) (lf 126457663258818)) (node (lf 125909316706469) (lf 1103489672254357546) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14026940557) (lf 3187075) (lf 7969786164642314584102) (lf 14026940557)) (node (lf 16040452263) (lf 981879282807078956) (lf 16040452263) (lf 16040452263)) (node (lf 121510062301325) (lf 8855464092651374805076) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192090799) (lf 1130525566756962392) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 48929945329673) (lf 131950724382784) (lf 7969930296323065118788) (lf 48929945329673)) (node (lf 105015777091751) (lf 9150566944242804670516) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544182333624451366932) (lf 1103489669972656136) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577781975) (lf 7969786148149640167432) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302685) (lf 100064014286872) (lf 1302685) (lf 1302685)) (node (lf 69823350956091) (lf 1026922976333267002) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245001371) (lf 1103483073842315286) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 7674638245168773726220) (lf 3211543) (lf 3211543)))) (node (node (node (lf 614411) (lf 3539285) (lf 7674728322658879438870) (lf 614411)) (node (lf 129205167022243) (lf 981870486714056732) (lf 129205167022243) (lf 129205167022243)) (node (lf 99135754527527676485861384) (lf 1117021358502264896) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129454243941) (lf 1130522265537675312) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12013723795) (lf 810733704162213916) (lf 7969930279830390702118) (lf 12013723795)) (node (lf 1080961229026328720) (lf 8855464070661142249516) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14966989007) (lf 1026938371241181270) (lf 14966989007) (lf 14966989007)) (node (lf 62129454063665) (lf 7969624018563054534664) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 120407194837147) (lf 1053962168901124186) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825655861) (lf 8043618185729653817398) (lf 3825655861) (lf 3825655861)) (node (lf 12618104422856315822162) (lf 1103472078054785036) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2056379) (lf 8191237149027105013768) (lf 2056379) (lf 2056379))) (node (node (lf 1351717) (lf 8456241176) (lf 1351717) (lf 1351717)) (node (lf 4362592305) (lf 954865384040333370) (lf 4362592305) (lf 4362592305)) (node (lf 1826911) (lf 1130504671874973722) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 8781623033578455236620) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335443) (lf 3424565) (lf 6494019607249497178132) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1026938369496236056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111478853827) (lf 1053952271081603136) (lf 117111478853827) (lf 117111478853827)) (node (lf 1827025) (lf 1130511269615927332) (lf 1827025) (lf 1827025))) (node (node (lf 7527046280383705464964) (lf 3457381) (lf 6789149506826970382372) (lf 7527046280383705464964)) (node (lf 103915460059277) (lf 9150566931048665137180) (lf 103915460059277) (lf 103915460059277)) (node (lf 99740291233317385788735498) (lf 1026930674659786824) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545429098570) (lf 1130514569895690302) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 117110136283269) (lf 837769590141796359) (lf 8191237171017337569328) (lf 117110136283269)) (node (lf 1387139475112869908) (lf 954862082686713908) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 16174948559) (lf 1080989263351119972) (lf 16174948559) (lf 16174948559)) (node (lf 2023651) (lf 7674539163777948139528) (lf 2023651) (lf 2023651))) (node (node (lf 10537361549) (lf 1116978477548142616) (lf 10537361549) (lf 10537361549)) (node (lf 136351858475188) (lf 8412634131997808754742) (lf 136351858475188) (lf 136351858475188)) (node (lf 66526426865737) (lf 1130534357749841932) (lf 66526426865737) (lf 66526426865737)) (node (lf 3252619) (lf 7231790286609372577804) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 7969876226739257507860) (lf 11074084997)) (node (lf 3825524745) (lf 131949851967512) (lf 3825524745) (lf 3825524745)) (node (lf 7822338331541218279556) (lf 1035944469373550656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007331) (lf 1130504672680280102) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695919) (lf 3482023) (lf 7674701308757696561188) (lf 1695919)) (node (lf 7449468971) (lf 8412535047308448284716) (lf 7449468971) (lf 7449468971)) (node (lf 44535388921869) (lf 9150639015030982262860) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574827) (lf 1130534361507938372) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 118209782210711) (lf 112155286831115) (lf 7674728344649111994430) (lf 118209782210711)) (node (lf 9002857885867424645268) (lf 8043735278220454035508) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916739) (lf 1130488177992351752) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 7453232278088559411208) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375596055) (lf 981883680853491736) (lf 6375596055) (lf 6375596055)) (node (lf 9224218816401005428890) (lf 8855473083357955145782) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16711885001) (lf 1130517865612050452) (lf 16711885001) (lf 16711885001)) (node (lf 3326221) (lf 7969687071156861091852) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4899151881) (lf 3457357) (lf 7674593214670058078230) (lf 4899151881)) (node (lf 1400875) (lf 819740898383806492) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 1117012562409111616) (lf 1646665) (lf 1646665)) (node (lf 134155788124324) (lf 1130522265135022122) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1450129) (lf 3383707) (lf 7453313359374526644262) (lf 1450129)) (node (lf 4362477613) (lf 1080958476085624876) (lf 4362477613) (lf 4362477613)) (node (lf 990906280989769868) (lf 8855473099850629562452) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 131407411994799) (lf 138003608305758) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84628054252196339615170568) (lf 9329164352) (lf 999906876395864132) (lf 84628054252196339615170568)) (node (lf 135802102669479) (lf 1026919679543509044) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530389) (lf 1130517864806744072) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147481) (lf 7231952413996934955016) (lf 8121147481) (lf 8121147481))) (node (node (lf 2885984291) (lf 1053944574500093976) (lf 2885984291) (lf 2885984291)) (node (lf 69823216672799) (lf 1116994970222854202) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224362949183415074970) (lf 1103496267982045206) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326231) (lf 7010591487311040937996) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1663115) (lf 3227993) (lf 936831192845123606) (lf 1663115)) (node (lf 8633913990596238000266) (lf 1116978477548437532) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14564335817) (lf 136347898544192) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642343) (lf 1130534360165761072) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7748434236364146507923) (lf 85771236130844) (lf 7674638261661448142890) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 9150638997438796218412) (lf 3691421747) (lf 3691421747)) (node (lf 16040714443) (lf 9150666042126304673878) (lf 16040714443) (lf 16040714443)) (node (lf 132507124760752) (lf 6124985639985762959368) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 102815008776339) (lf 119856096591962) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524816023607) (lf 8855274924974350483510) (lf 66524816023607) (lf 66524816023607)) (node (lf 16577667287) (lf 1130496974353940492) (lf 16577667287) (lf 16577667287)) (node (lf 2007229) (lf 909801898499457032) (lf 2007229) (lf 2007229))) (node (node (lf 55528894341157) (lf 981894675969933336) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 8855419042361449857082) (lf 13624713411) (lf 13624713411)) (node (lf 12913288357382577635358) (lf 1130517866014703642) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3408169) (lf 7969669061156398088212) (lf 3408169) (lf 3408169)))))) (node (node (node (node (node (lf 286739) (lf 3244331) (lf 6493992585651732906004) (lf 286739)) (node (lf 125906229502117) (lf 1026932871938015256) (lf 125906229502117) (lf 125906229502117)) (node (lf 1859779) (lf 1035930177333149754) (lf 1859779) (lf 1859779)) (node (lf 14967070927) (lf 1103473179177041956) (lf 14967070927) (lf 14967070927))) (node (node (lf 81000833945388945089052676) (lf 3473755) (lf 7674701303260138422298) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 8633995046589074866204) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013001) (lf 8412670170690432434248) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274569) (lf 1130514569493037112) (lf 7047274569) (lf 7047274569))) (node (node (lf 46731190509573) (lf 954857684640038923) (lf 936842187961401386) (lf 46731190509573)) (node (lf 12148170915) (lf 819754092523339828) (lf 12148170915) (lf 12148170915)) (node (lf 44535523156041) (lf 8855473103149164445786) (lf 44535523156041) (lf 44535523156041)) (node (lf 974899) (lf 7969660047360073564168) (lf 974899) (lf 974899))) (node (node (lf 8043492070650799079562) (lf 136347898544139) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35737953542169) (lf 954863182198341686) (lf 35737953542169) (lf 35737953542169)) (node (lf 14430134423) (lf 1130507969470382092) (lf 14430134423) (lf 14430134423)) (node (lf 8523604031) (lf 8781623031379431981064) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 872488965) (lf 3408183) (lf 7969786154746709934100) (lf 872488965)) (node (lf 126455515504802) (lf 1053962166686400536) (lf 126455515504802) (lf 126455515504802)) (node (lf 117111747322053) (lf 963882476215304256) (lf 117111747322053) (lf 117111747322053)) (node (lf 122060556402896) (lf 1103500666968145956) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 647215) (lf 3457383) (lf 765702103586127908) (lf 647215)) (node (lf 846773498580123812) (lf 1080949680932519964) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 129206375243971) (lf 1117002667207360584) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962059) (lf 134702925938750) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7822230220957683957892) (lf 100064014286859) (lf 972874283515314224) (lf 7822230220957683957892)) (node (lf 101716973740197) (lf 1053941275965259828) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178579089) (lf 1117019159881777254) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056371) (lf 6493992579054663139336) (lf 2056371) (lf 2056371))) (node (node (lf 10537312397) (lf 900814488306286616) (lf 10537312397) (lf 10537312397)) (node (lf 1531963) (lf 954863185017077814) (lf 1531963) (lf 1531963)) (node (lf 12691900403601495359512) (lf 1130493676355878932) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3547567) (lf 666609717644263436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 936830093333495828) (lf 11074183301)) (node (lf 7046832165) (lf 7822194192156302082076) (lf 7046832165) (lf 7046832165)) (node (lf 15503794371) (lf 981902372551442496) (lf 15503794371) (lf 15503794371)) (node (lf 57731139264581) (lf 1130522264866586662) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 5435957261) (lf 3252619) (lf 7969930278730879074340) (lf 5435957261)) (node (lf 11879702695) (lf 8043618180232095678508) (lf 11879702695) (lf 11879702695)) (node (lf 1495239061920055308) (lf 8855401042256591503444) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826438291535) (lf 138002266128458) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13745439023113) (lf 119852807749643) (lf 8191291221909447508030) (lf 13745439023113)) (node (lf 93694038668630720082395158) (lf 954862085505450036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14698569923) (lf 1130496974085505032) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 6494019600652427411464) (lf 8523800631) (lf 8523800631))) (node (node (lf 1826975) (lf 98964502642712) (lf 1826975) (lf 1826975)) (node (lf 12685058221) (lf 1080963974583681078) (lf 12685058221) (lf 12685058221)) (node (lf 1558297154224275482) (lf 1130534358286712852) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293455) (lf 7674584201973245181964) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13422895236) (lf 3244369) (lf 7969786155846221561878) (lf 13422895236)) (node (lf 96218878664867) (lf 7822257242551085383708) (lf 96218878664867) (lf 96218878664867)) (node (lf 48933166948361) (lf 1117018059967332416) (lf 48933166948361) (lf 48933166948361)) (node (lf 13208400238713586335782) (lf 1130507971886301232) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 1812111379) (lf 4295163915) (lf 8781478932684030279718) (lf 1812111379)) (node (lf 7583834161) (lf 8043699245025388494892) (lf 7583834161) (lf 7583834161)) (node (lf 6376005711) (lf 1053958869493825620) (lf 6376005711) (lf 6376005711)) (node (lf 1080995317645164718) (lf 6051162634893771505672) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 50031738740763) (lf 1080980466318344203) (lf 972891875701358672) (lf 50031738740763)) (node (lf 9076653869361651925158) (lf 1080962875072053300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406084) (lf 137997836943368) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905708437720) (lf 7674701293364533772296) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 15235063971) (lf 117653516058648) (lf 15235063971) (lf 15235063971)) (node (lf 860289795624386718) (lf 8043699252721969889338) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832853149) (lf 137998776467478) (lf 14832853149) (lf 14832853149)) (node (lf 3244315) (lf 882782499758440460) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1138821) (lf 3440941) (lf 8781388850795878055956) (lf 1138821)) (node (lf 1026919682631049378) (lf 981901273039798296) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 46734412161093) (lf 1116994970625966138) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245099727) (lf 1103478676735262756) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 112710479126669) (lf 3277151) (lf 7969903251635556663322) (lf 112710479126669)) (node (lf 1351104630041640972) (lf 8486457122796149047324) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 50032947060803) (lf 9150548940839411433544) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121032805) (lf 1103503966845255736) (lf 8121032805) (lf 8121032805))) (node (node (lf 83418980840614172431630340) (lf 900818886352863243) (lf 1071950177185366058) (lf 83418980840614172431630340)) (node (lf 12282388627) (lf 837768491032854580) (lf 12282388627) (lf 12282388627)) (node (lf 12396716465226540220432) (lf 1053962168028708954) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1666396739890462770) (lf 6493929528659879837704) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1286173) (lf 837755296490422296) (lf 1286173) (lf 1286173)) (node (lf 66524279119897) (lf 1035927976698970166) (lf 66524279119897) (lf 66524279119897)) (node (lf 1777753) (lf 1103496267310956556) (lf 1777753) (lf 1777753)) (node (lf 1040497) (lf 5682263784414951669772) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 7969822183543728963604) (lf 1409392645)) (node (lf 3288653861) (lf 1117018059967332376) (lf 3288653861) (lf 3288653861)) (node (lf 117111478853765) (lf 1053954470104891456) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181492323) (lf 137999715991588) (lf 7181492323) (lf 7181492323))) (node (node (lf 1433745) (lf 3441003) (lf 7674638258362913259556) (lf 1433745)) (node (lf 846773498580074636) (lf 7822230229749414133804) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8043708269824413548682) (lf 954875279644983372) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1126030764498763978) (lf 1103492972534120516) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 84022336846697872777953286) (lf 954865381221548043) (lf 7674728341350577111096) (lf 84022336846697872777953286)) (node (lf 103916265447573) (lf 7822320306140008218676) (lf 103916265447573) (lf 103916265447573)) (node (lf 8855378520966094717072) (lf 1117024657439916144) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9224480056518695862450) (lf 7674584199774221926408) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832345229) (lf 1116987273641295896) (lf 14832345229) (lf 14832345229)) (node (lf 1414164371814629402) (lf 8634058111277509328950) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136903762043093) (lf 1103478675661520916) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227913) (lf 6493929530858903093260) (lf 3227913) (lf 3227913)))) (node (node (node (lf 73735) (lf 3490121) (lf 1071938082557460500) (lf 73735)) (node (lf 3825606665) (lf 8043591149838238384156) (lf 3825606665) (lf 3825606665)) (node (lf 15503909059) (lf 1080981565829988416) (lf 15503909059) (lf 15503909059)) (node (lf 13134550210374361710628) (lf 1130534359494672422) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 9731940489) (lf 3473785) (lf 765703203097755686) (lf 9731940489)) (node (lf 12819226795) (lf 918828887084367916) (lf 12819226795) (lf 12819226795)) (node (lf 112713566560397) (lf 9150566961834990714964) (lf 112713566560397) (lf 112713566560397)) (node (lf 110621361574202983892762670) (lf 134704133898320) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 48929945346057) (lf 128649974513675) (lf 1071961172301643838) (lf 48929945346057)) (node (lf 93696104730989123407757334) (lf 8412697181293080428596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972254741) (lf 1130504670667014152) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 6789194527430081380360) (lf 16712130791) (lf 16712130791))) (node (node (lf 12819095703) (lf 1026920777309929496) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 954865381221597242) (lf 1564735) (lf 1564735)) (node (lf 122610379350219) (lf 1130494776001740822) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227925) (lf 8191102043237306908684) (lf 3227925) (lf 3227925)))) (node (node (node (lf 106507) (lf 3424597) (lf 7674701301061115166742) (lf 106507)) (node (lf 129204227498147) (lf 918820090991345692) (lf 129204227498147) (lf 129204227498147)) (node (lf 57729796874249) (lf 1117019159478976576) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 1103496269726875696) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 125351036649483) (lf 8191237165519779430438) (lf 12013707411)) (node (lf 97318457409680) (lf 8855401020266358947884) (lf 97318457409680) (lf 97318457409680)) (node (lf 7449862223) (lf 8634058128869695373398) (lf 7449862223) (lf 7449862223)) (node (lf 62129856913457) (lf 7231754255613330292744) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 85232590957989897410068490) (lf 117656200593419) (lf 8781650096957661364312) (lf 85232590957989897410068490)) (node (lf 9076653868811560468630) (lf 7527109351664846848054) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834291348) (lf 1130485979237498892) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905573990584) (lf 7453367386077380771848) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 12013887651) (lf 128649974513688) (lf 12013887651) (lf 12013887651)) (node (lf 105015575691422) (lf 8043735281518988918842) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832804045) (lf 1130494776270176282) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 8781587004781436207116) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204363) (lf 3309873) (lf 7674593213570546450452) (lf 1204363)) (node (lf 1026919682631049348) (lf 1080980466318344216) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 97926090784102505085681668) (lf 981894675969933376) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1827037) (lf 1103486373316771876) (lf 1827037) (lf 1827037))) (node (node (lf 112711552966797) (lf 3375461) (lf 972862188887408666) (lf 112711552966797)) (node (lf 97318390292621) (lf 954848891365916700) (lf 97318390292621) (lf 97318390292621)) (node (lf 99739700883462732043010058) (lf 8486529204579442917448) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121032777) (lf 1130534360702631992) (lf 8121032777) (lf 8121032777))) (node (node (lf 99516339626117) (lf 1080962874132037643) (lf 828759095439196208) (lf 99516339626117)) (node (lf 1482805) (lf 837768495193604148) (lf 1482805) (lf 1482805)) (node (lf 132505178595533) (lf 9150621013826612281444) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007251) (lf 7969669054559328321544) (lf 2007251) (lf 2007251))) (node (node (lf 1279038238836817932) (lf 1026906483658555416) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8120639513) (lf 100064014368822) (lf 8120639513) (lf 8120639513)) (node (lf 66526426882121) (lf 134699570495500) (lf 66526426882121) (lf 66526426882121)) (node (lf 925761) (lf 6493920523659648335884) (lf 925761) (lf 925761)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 855765300040679444) (lf 4630814725)) (node (lf 3825606695) (lf 1117021358502264856) (lf 3825606695) (lf 3825606695)) (node (lf 125907840311429) (lf 963886874261880896) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789603) (lf 1103478676869480486) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695883) (lf 3285391) (lf 7674674287159932289060) (lf 1695883)) (node (lf 7449485359) (lf 6863008545114027376684) (lf 7449485359) (lf 7449485359)) (node (lf 8634058124478159274122) (lf 8855464088253328293964) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444022773874507946) (lf 1130525565414785092) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 84023517546408279781031942) (lf 1080966172666970123) (lf 936849884542795832) (lf 84023517546408279781031942)) (node (lf 9002857885867424759956) (lf 9150503893848021368884) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107619411) (lf 1130484879457419272) (lf 6107619411) (lf 6107619411)) (node (lf 2007221) (lf 6494001586253917896712) (lf 2007221) (lf 2007221))) (node (node (lf 4228112411) (lf 98960341893144) (lf 4228112411) (lf 4228112411)) (node (lf 9224227824150620029098) (lf 9150611981338590085174) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564368585) (lf 1130507970007253012) (lf 14564368585) (lf 14564368585)) (node (lf 3195149) (lf 7969669056758351577100) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1677795333) (lf 3260747) (lf 6493992586751244533782) (lf 1677795333)) (node (lf 10920940896786848202788) (lf 9150395794262824747036) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 126458200129730) (lf 1035947767908483136) (lf 126458200129730) (lf 126458200129730)) (node (lf 134155788370116) (lf 1130511270018580522) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1187977) (lf 3219847) (lf 792724800862027814) (lf 1187977)) (node (lf 16040583343) (lf 1026915279751872556) (lf 16040583343) (lf 16040583343)) (node (lf 990906280989769924) (lf 9150611997831264501844) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507192058063) (lf 134704670769240) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 48932092846101) (lf 136347495432203) (lf 8191291225207982391364) (lf 48932092846101)) (node (lf 105015777091735) (lf 981883683269722164) (lf 105015777091735) (lf 105015777091735)) (node (lf 1531270608053633044) (lf 1130511267736879112) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781943) (lf 792708308187611144) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286289) (lf 102258876825624) (lf 1286289) (lf 1286289)) (node (lf 69823350956087) (lf 1035930175722225722) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224371956933029675210) (lf 1130507970141470742) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227927) (lf 7969786150348663422988) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1155211) (lf 3359063) (lf 882787997316579350) (lf 1155211)) (node (lf 6862972516324592599178) (lf 1026906483658850332) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399365) (lf 128651317035072) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755045) (lf 1130525564072607792) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161207443) (lf 85766202163211) (lf 936839988938145830) (lf 14161207443)) (node (lf 131953275027600) (lf 9150611975841031946284) (lf 131953275027600) (lf 131953275027600)) (node (lf 16040730831) (lf 9150621006130030886998) (lf 16040730831) (lf 16040730831)) (node (lf 132507191877809) (lf 630578721601978376) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 102814874558611) (lf 1080983764853276683) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772813337) (lf 8412553067204515938358) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384979) (lf 1130493675819008012) (lf 14564384979) (lf 14564384979)) (node (lf 2056413) (lf 882780300735184904) (lf 2056413) (lf 2056413))) (node (node (lf 3557138469) (lf 918844280247222296) (lf 3557138469) (lf 3557138469)) (node (lf 1441187619047669808) (lf 8043744288718243676218) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 69825364451415) (lf 1130507970409906202) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227943) (lf 6789077440436839301140) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597587) (lf 3473717) (lf 7969759133148945661972) (lf 1597587)) (node (lf 100617059360931) (lf 1053959967663112216) (lf 100617059360931) (lf 100617059360931)) (node (lf 125907571876035) (lf 1080973869248479296) (lf 125907571876035) (lf 125907571876035)) (node (lf 14832836817) (lf 1103492970386636836) (lf 14832836817) (lf 14832836817))) (node (node (lf 7527046286980976582794) (lf 3506533) (lf 7674593222366639472676) (lf 7527046286980976582794)) (node (lf 103915728511141) (lf 981870489130188828) (lf 103915728511141) (lf 103915728511141)) (node (lf 113813212455107) (lf 9150620998433449492552) (lf 113813212455107) (lf 113813212455107)) (node (lf 1630363545429098538) (lf 1130517868430622782) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 810733704834072708) (lf 837769595577647158) (lf 882802290967740464) (lf 810733704834072708)) (node (lf 11363446580124630417428) (lf 963869282075672628) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14027432137) (lf 1117018060370149476) (lf 14027432137) (lf 14027432137)) (node (lf 2023635) (lf 7969687068957837836296) (lf 2023635) (lf 2023635))) (node (node (lf 12684861595) (lf 85770362912792) (lf 12684861595) (lf 12684861595)) (node (lf 136351858475188) (lf 8486421108292781178934) (lf 136351858475188) (lf 136351858475188)) (node (lf 48933972287513) (lf 1103464382010146836) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260675) (lf 7453151215494289850380) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 882786897804951572) (lf 13221568645)) (node (lf 7046897703) (lf 136347898544152) (lf 7046897703) (lf 7046897703)) (node (lf 8412634141899923931268) (lf 1053958868151468096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772442819) (lf 1130507971215212582) (lf 15772442819) (lf 15772442819))) (node (node (lf 927837191354318986) (lf 3359091) (lf 7969849213937586257956) (lf 927837191354318986)) (node (lf 4228243495) (lf 819749698637578284) (lf 4228243495) (lf 4228243495)) (node (lf 42336231399437) (lf 9150666036628746534988) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574823) (lf 1130517869235929162) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 100066162565266) (lf 116553870213131) (lf 7969876249829001691198) (lf 100066162565266)) (node (lf 1499191) (lf 8412670159695316156468) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 1103472077786349576) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 7674593206973476683784) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375858207) (lf 1026919677798285336) (lf 6375858207) (lf 6375858207)) (node (lf 9224227823600260169882) (lf 1035927978309894198) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117012018962530504) (lf 1103503964429336596) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3162383) (lf 8781343810401557757964) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79791760533807327459983364) (lf 3490125) (lf 7969741119849947774998) (lf 79791760533807327459983364)) (node (lf 58827831877675) (lf 7822239228152575868956) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852101) (lf 119855223881792) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 1130525563669954602) (lf 1892455) (lf 1892455))) (node (node (lf 1712273) (lf 85771235328024) (lf 7674674288259443916838) (lf 1712273)) (node (lf 3288702993) (lf 1116987273641459756) (lf 3288702993) (lf 3288702993)) (node (lf 990904631520952460) (lf 9150621005030519259220) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080995317913796814) (lf 1130534363252768862) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10330573028832560971784) (lf 918844284475113544) (lf 936859780147445834) (lf 10330573028832560971784)) (node (lf 105015642841239) (lf 9150620987438333214772) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510330785941) (lf 1103500665089097736) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121032793) (lf 7674674271766769500168) (lf 8121032793) (lf 8121032793))) (node (node (lf 2886000675) (lf 102263037575192) (lf 2886000675) (lf 2886000675)) (node (lf 96114251527134608856825886) (lf 102263037624378) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9224371956382669815962) (lf 1130517865746268182) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3408153) (lf 7453313345080875483148) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1155085) (lf 3277145) (lf 972859989864153110) (lf 1155085)) (node (lf 8633913991695749628042) (lf 85770363207708) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027399305) (lf 8486421118188385828936) (lf 14027399305) (lf 14027399305)) (node (lf 62129454243913) (lf 1103486374658949176) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1220629) (lf 810742494416699403) (lf 792726999885283370) (lf 1220629)) (node (lf 3959857203) (lf 1053936879261270060) (lf 3959857203) (lf 3959857203)) (node (lf 1827023) (lf 1080981566769725526) (lf 1827023) (lf 1827023)) (node (lf 132507124760752) (lf 6493920521460625080328) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 120407194820755) (lf 126452293746699) (lf 120407194820755) (lf 120407194820755)) (node (lf 3825655833) (lf 9150422830154240180278) (lf 3825655833) (lf 3825655833)) (node (lf 14564384919) (lf 1103478675124649996) (lf 14564384919) (lf 14564384919)) (node (lf 1810621) (lf 7969930263337716285448) (lf 1810621) (lf 1810621))) (node (node (lf 99517413499043) (lf 1026930672914726936) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161584323) (lf 981886981804605498) (lf 14161584323) (lf 14161584323)) (node (lf 12913288357382577569822) (lf 1130522264061280282) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3457321) (lf 675621314945531924) (lf 3457321) (lf 3457321)))))))
set_option maxRecDepth 524288 in
private def p41280 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4491747af918e1eba3d1c7730ee247746ac46cba4924a7496187a324b61dcc3b88dcf0d9606cc0da81bd1bde39249308079245e4a1430e80bd059e007c93f8d790dfa391471a84b7050a1bcc720869b15f54b0e3ba877100da01c40398def1c6a072c96147a381824bc2365d29d1b9e4bac028925b25ea0adc3ba87730ee202a43e387a311724be471a81c524c202f41f4833f25e615c43098e4923ba15cc7208e470d36189437e8e450de61b2c2fb8d0aa5f31dd43b8807b059e09ec13f927f0026078c704824524d6351297bd1dd1c814bd627484ef1c8a187472452f380a202a49528136a5e303240628d45249e35e2975c0e301d24baa977c0cd01514bb618d9213075d20b646e882ca5d749a46f752e998ea4b9e3c68c76a53301d43b992991be202a43e087c30f361e743f287d702d604dc2e185710c26397a92ad2550182033406480c51cb6351c6be803900c601dc28f809c99df15cc67752e5850635da5e0c771178a2f0435f8bbaa5c7235c3db52e18afe189a96fc0cd0c3a391296ed2c51d994b6e9628d94a4af1c3c92b8896a5b31e0c68752d781aa4b560218098a5a711fc03152c589fe4b12968c0a9010e4b3e3df88d50f694b3603b803901314b2e3bc8777007200ec0d8525389e2494a3d2c0a90f4a1f22964c7c301514b1e27d8612a4a701dc3b9877124a54b163b992bca58748bc16792c1803a09fa95fc775067e0fa295ec58b0c254aee3b9877109da4ae68ee8e6ca48b01e492252b781c603a49348df0a56b47746fd52b381ae4962174c2e90151205e40b84e91ab94ac6030803b007a369a957c03b00c14ab601d91d2a55701f427880bea553231c3eb52a78ee231ec63986c318d94a963eb88c70f85205e15b929f1aba02a437982e98f8e0ba43d18816a5474a8c70081bd1b914a8e0da81b91bc54a8603880731be14a7e06680c91ab94a761699260a53737cc0da8dd2a53337c40da8dd0a48301dc0d392408fa723543e952438152490c3d5529785a60d5411247e9916e1fa294ac1c5017d4a4e3ba877103d209fa948c477087d4a3e3ba835507d14a3616783eca51706d4097528985a60daa943c2391c9d4a160ce9270a50749d493f528191ae1f9293fc7790eea1dc415582af00f60b3c93c527d815a02bc1f6527b855e49e60f1827ea4ef3b7c42bc4e524a11e863b9877123b900160b587e50fd21e6c3d087c110ae02a40028496a4eb07143ba927385920fb2938c7750ee649be03c8188a4db02b4177526b819e0182934c1cb245d499e075813ea4cb1f6445b87f8a4c71f4c46a87aaa4c31dd492fc1c507d9497646b87cca4b707143ba83ed015e0b4c1648e4f1cfa08e41178d691c66496601e8060a4af237445f52558eea1dc4925c07b2495494e26584b2a4a3187476951c380fa470a927c03900c122b646c88aca49b0d5c09f52458eea1dcc922524b859e09ea10bc61d1dbd083e1078013042d49263ba835707d1491e03c924581e60632921c8d50f7d49060208098a47f1dcc3b884eb247b4774764523b83c2089291cc2d3246f07841135235802a48ce010820ca46300fc241522f8eea1dcc916c079031948ae27f8612a45313fc31343eb8eea0fa61f580b907d1489e3ba877105ae1ba4912c0bb07d920ae39a84270bde159a3d3c7a71055484e909882ca44707ac0f6872ea44304b410d905ea43f1cc42dd8766a43b05940c9481b91b2206a90dc73706060cda90cd1cb0045485e0218210a42b1cc429c85af023615a2412c8dd1049484e46e8818a42314d42a9434b825a0d2a907c2fd04360d22461c8c30e1d48363f8886f919a21ba8fbd1f715ad220e44188dd0fd9482e3988768a413071c30947a98f52220c2e252078a461be2902c889112a20d2901c86b2403237444151ff8c2a1be28fec0dd05dd47ee398876690ef237443b51f98eea0ee41dd831104f147de3c88af8a3eb47c439751f38fe22076466881ca3e3007400f8642a3df0b3c13b51ed859a09e28f5c5e50952135a32bc7330cad47a62c891e78a6615428f2c011003e10f28f1c3b923ae01ec0f182cf04f147860f1829904ed477e06c806086570cac077811ea333100c8cc51dd80fa13e420184b6a3b703ac08f51d9823e007410943bd8eea0f0c1de51d78eea0ef28eac4550eaa114a8e9c0d700c5474645b87d8a39f0f041828334a39b02dc01151cb83ca079c39751c98eaa13e422a51c789f2114a8e2c07d0ee2358c8e1c4fb096d47063b3874f0ea2116a8dfc0df090e018a8dec0d7038607628ddc6f90e020b2c8dcc503017d46de078854aa36b17ac26e51b38e3a1ca42c6476d8e9e1db28d8c4e50a1d46be06b8060890b035c2428062a35b18748c951ab81d604828d4c5eb09c1469e57083c317bd469656f83c317b91dbe2de876ea3471cc43b751a18ee21dd4605519f81b201928cec0dd05ed466e46a8862a33301f427c84aea32f188c3c051958c2a1e028c9cd590b86358a8c8c58d0eaa463a8c4c07d07fa46228c7c4f308ee46361fd8454a31713cc23f84548907036c2418062a313132427884aea30f13cc23f8452a30b082c1018022a3071c9438b91818be645fe1e58780a2fb17cc3c0517b83d209da44cc8d9113145e62f587808a5712442e545198a3214ac05f48db91ba236a8bbc0fb030d45d629e853f004545ce10d837b04ad) (q (ReplayFast.packedGroup 6 0xab4949c2c504fd368e3b88a9196ca1e445934a1f8f2231d2417c7710eea2a4218cc8d9105d015e18c8da32612015c9768df280af0c646d191a11a7a015c99b83eb06b64d0202bd33b24ea4ccc02b80591bee287c02783191b464c9416380dd05ee0bbc375828125260764312861b031e069c6fe8e011ae6139c288806f010a4ce6434883d0f794a4e6e481bb0166071c9498e011be24a8415d83eb067e1dcc3b891dd1bf613ac05487c10f861f1c46b88c71122201442987d71172098c0ed800b000e089c24e81370cbe19bc2fb86cf1c09287e18c8da307d61dd402e933305920fb40e781d31c024d041aa8def143e08cc99c53419bea095470153339bee1dc43ba9332a6774cec701533f9bda4cf606982a105dd4cee18c8da30e261c6c12a824d0ece37d499ccded26630cc41d252d58f1e31da3b4c07701a60a8496a431981fe1de4389872726620c6419b876886330c646f69339256634f299cc3191bda0fac3b8933914721e444f75339809e03fc3bc8777028e017402c81551b9237fc1ab81c306b637dc6f782bf047237cc06e81d90c3618940d88e011bfa01dc1508043037e139c17c82ef013a1bac16284b90a1a4a843d2c7a510d14cc63b88317267637d41d29339266234f299dc385071627ba99cc31907d60dc499a81471b920d6c99bcdef0482380a99ac7710eea28e44ee89ef16270f5494c431981fe0fac3bc87130e4e1dc43ba81f506762c4c18c8df5074a4cc469e82331bde4a3c1ad8df71b92051c999ca3913ba0f544f7533181fe1ddc38987710e4a4cc44cc85690ada16ec033c03f00cd4cc63bc877703622d06965926a96271c4c3bc80ff0e4e07d419d83eb0ee21dd45898b65164e1da41ea8df706aa37bc11a8e02952307a4166827e94a726644e08b410206294a4ccc999020204145484999942a04244cc47699bea1c4c38d877113820e5c3b48b62a64f0b1c1125323903e1ffe45e87fea62b22dc3e25309a65634f2976c2531c0533ee05692ae944f03ac4e8c1c3027d254637b86e487e30b1c91d43eb87d62f1499343eb8ee21dd44a88b7b07e24c541f5839b1d010fc64a887790e261c9c4e88335066e289c1f88df6944f1dd43b88933144d27463ba89d106620fa499849d18ee21dd44a887790e261c9c19d83eb265a36dc67d89dc92a31dc44e88b9113a21dc43ba830112a207d41f4930906e24c8c9768b26a6474c249968771066236dc67d89eea6131dc4740837f13dd0fc63ba9275038a0fc416992ff261237ca97fc1c524ea1de4389872725fe49a49428337003a004493f820c8d971b2c71c495193a21de438987272646254419d53318e4e1de4389833b0ee61dd46fb8e1900f203b40c5922f022e02b40308d53049a3aa24a8c7710eea0fa44a88a271bed4c8e4e887130e461dc43ba83e9164e38640fd865918c54c563b8837f06ea270267dd333028e00f46a94a278ee61dd498a49d1a6461dd41f489d11d024cb40958df70e361dc439283a3266a17d450f812d0f224cc467d4a1f8bea1dcc38d87710e4a28e451385f72662287a99ac0790ee61dc43ba8ea5039a063400880ed1b6e4ccc3c88a38a667051c8d78d52a66316cc2c653238ee24c8a4e8c77106f60e444e8532f8f8e02a2996cdf7248a375a995c03b235d21b646c886ca6530bfc18e532185fe0eba8d0c0d9255d2f163b88775178a4c848d053278ee21dd49934c098de63022993cbc517b14c966f78df70e4e1c6c3b887751b920dbc1a28b7b178b1dc45e283d107b631da5e2c771178a0f545c853238f222f12695c7971a554c861eb8b7aa63f148c37e531d85fe0c6a98dce9d09da3ab298bc0790ee21dd498b531983960fc298bc27d04f6007405c922ea62b0704076818ca6270704942531198ee4c3e3ca8d2ca48b0724922530d80f21dcc3ba80ed0346062a920c0d124811f363e688d70f594c2e6f8869b1bf52bc694e8af1046e09447264af1a53a2bc471e823b1d294c266f782371be9464e8c98d3ca60f1dc430e850325f93a4674882511db94c1627b80bea60713ac97b5301848a3822578c2db15e24adc36552ff81da49a297ec7010dc949360e7924ca5cb0cc41064af195e24ade16b926095e30b7c0d98af1256e48bc961c011235d4ade0d9929fa35e4b2c06b81d8a5330bfc9764af184722bc216fc2db05bd200e46a8802a4931e5457051ada5864b946be4afb88ba1442578c23b1acd1e6e3b9877123ba396216fc6cb24b62bec92482b70eea1dcc3b881c524c202bc05a80bd059e0fa40ec833f031e4a6416f927f012e4a14259879b15e2032494f8d471a7a46b434d82e518b12bc69508af08f374a846fd8ddb1ab203a4064879aa53313a427684ef0f42495675f861d1d850b7e3b9877123ba0b7c11c8d588f3b231c3fb42df831e1dd41f4833f24c20b3c05e81c52492014c15b80750f3a4a1492a869b05be2bc611c8d3b1a7a03a43cd42df8ee61dc4064929f1a7a46b416f8af08f37014c3b980a925e61f0411c85710f3634f430987e5232605aa92acdd1256e495494c479d80ea063c0e28053056e4bc405487c10f861e6c3ce88050fae4bf46e892b72532066c97d52fd80ea0adc0ef869b0472098c1428d32a5f737446d68d4725f3051c09752f18192031469952eb845e08e46a052c385120a147064afb838a035c0ec80612596) (ReplayFast.packedGroup 6 0x231c02d87d702614eae9b180c3019602ec3d081c7038a070c3fb931101721c6c3ba872527364e649d583a926c24e949db8ec30f124ee42c68ec10ae62fe29dcd36301961e849db86251d7d4ede0e380b901761fdc9b180c301964d849d29311273207149cd83a903864eac3b887750b861a6c9db8ed5029e27729dbd3630196071c3128ecca6f33a9474f8d870b864de29d5d3a71ade494c6ef53a39ca21bdc72d53638fee02ec05c87730ee24d8c8ee936127154d8e0e087f726224a840d980bb0172013c9d181c3038a071c9cf936301521f043e288d7116e1f944028853111e4d843b8877323ba4eac9d893af01d205bc1d493b59d4a4ece96c8e9ca76337a475680e9075205ba9d7cdd71bb64eb69bf849ca61b1e2498653ab9ca6397c9c78e62a7531f2405453a383821fdc98892a1036602ec05c804f0ee61dc40e281c727364e7c9cc936301521f143e388b7112220e445c93a323ba4e941d487851d861e241ef83e1067e1e5c115865f0d991e161d487710eea1e129d3cde30b86376a9d2cedf0b8648f29d1c7f7017202ec9b053a19bd213b46ed539da6224d849ce539fa73e0aec15e93611d594e7e9888e5326c24d729cec79b09da398a9cad35d27294d8e05d80b90ee61dc49b0923f26c64da291ec7730ee248f29cdc7730ee23a948ee85c31d394e663cd85c31cbd4e5e34d8e9ca72b394c15e8eaca7271e241f05391855a0bba9c7c7890bfd4e3605680b905dd4e2e3fb931103824e260c49387a616381224ec69b09394d7615d935ca70b0cfc11253838576466a9c0c7af10cd1e1634d878518154d863b89360a6ff0aec1d48009001605bc24a8264a6fb0a0c565537b8f7e02a29bcd2531d394dde15982b51ca51fde0e187f6a6eb47742728ec2a6e71dcc3b884eb26b14dc69b882c1058638fa9b8ce4f057e3ab29b4d1dd1d854cfe3c485c30bfd4bde34d8bfa9bcf0ea434d85c317f51fde3fb8de71b9d4b6634d92d89bcf09046f347f7a5ee1fdc99f812b0e4e1c6c1e7836f038209047018345057e071c5e2936926d605949b7c1d514b94da63b9877526d22dd29abc69b1ca51fde3fb933fa5ee02e412092611d51230646c88c10e1d37fe3128e9e8fef4bdc09587270e360f3c1b787f7038e2f161208edc8fef2f141a29357057e04ac0e080bb01721c6c3b887750e4a17d49b787f70f120f542fb8e0516e61ba42c6844d0c4a380c5b6846f1bf91fde0e087730ee21fdc2b98dff23ba18946fd849117424cfc8da47f7924e17d409581c10366013c3bb87730e361dc43928bab0b1a47746fd84eb09222e849b880a925e61f0c00388c70fee087499f865f09be463c26e53718382032c3128dfca6df4d5c9b483d502ca0754530536981d201c42fa812b03661c6c3ba8725170217e42fb92f316e616342d889c900b62db297bc12b038202e43b987270e361dc46f79261038e0dbc71f8e4926d24bdc9b6c7730eea4d5c1e883d717fd4da60e38e49017204ac9308e3f0e4e1c6c1b781c11bde02ec05987730ee21dd49b48e3504fe008425b8e410b864dae3b987751716317c1ed8bd2a6d3071c72480b924c238fc0e08def0ee61dc43ba83a917a64bde2e192f6a6cf08e473dc2411cf54d9673192971c654cfe0e080b9047208cc99f8df285670aec1598e66a6c702ec05c877109da3b7c9b0c66f0dd14c3634d8ec29b57009c0148d79261a36aa9afc04f005a11a402f53038ee61dc4981535d8586398a9adce9d06823a1a9acd1dd1d3948fe277923ea6af1dcc3ba8bb107aa2dd29aad2971cc14d4e1208ea8a6a3399c1a28dd2a69f4aa43f3534d978a2f62405c7c704c2224440552798ee21dd47088e5100f649e29a5c2cb0dd14d269a48e04a52f078c94b53498752398a423c8c7108d4d1e0f182aaa68b0b1471a534380ee1dc43ba829704f54d0696780a8a677078c10653358f8202a28cdc0a90a22466c3df533385961be2992ce510752399a988c07b105d4bfe06982eea52f1dc43ba807b052609f270ac1e1252d37363c68d1c9b43011c0f0820c95ff013c061808500be2b6e3d787b8943f037450f4a39839649ca50fc1c1245e007492280790e4e1c6c93a932506dd06260c48a1f07d6015c97f924500f21de4393871b03824a149419332943f062402b8079038248bc942801d25d9062650f8adb00ae49141f587270e3606241b48e1524ea093c708418980ae491456d8a1f1b9a01e43b98775038206240cd8da7028e0dc438987790e4e015c03c87730eea07040c4819b06761dc499a89c0943f28e402b807907d61de438987730e4e1dc43ba8aff25fe08346d081c10312066c19b8399143d4bfe92287270e3600740f0926906dd36863c68a3896cb05540a78da095ff01e43b98775002207040c64a3980ae01e41f587790e261dcc39387710eea07040c4819b14722d9419b8399262128e602b81c1245e007494287710eea302c56d924500f20fac393871b062e28e457f92ed26764bfc1b4533b8ef21c9c38d837125320f3c999c36f105e0aac06e9325858e02fc11382f726131b5c27986f8947307049178011003a01e43b987750312066c9228771050208346e68da7028e28e26d1c2c705dd2b6e0fa805700f21de438987730e4e1dc43ba81c1031248bc942819b003a0cec6d181f725da2bfc3c88adaa5db1de43b88775055e))) (q (ReplayFast.packedGroup 6 0x6dc1618071009e02a43e188c70fae4edc723c0a5009e1dcc96284ff1b9e184c07485710af604c40a78e46a76f0b0c02780a90f86231c3eb83cf014a1dcc9db80bd0c2615c4962857b04724d4602793511cea374c0a78134a76f01ec05287790ee21dd413d827f03c60abc27f8ceea76301ec0b180a5058a4eae27f93a381ba02fa9b2c2c300e206dc05287731c6a4b1427f93651ba1215e0b18ead1d92215c731807b105e393c1e79371036e01c40528773258a13fc6f493658c2603a41a2857125e54d0e731807b105e393c11993649d5b140c75692e185aa4d82756c0a50a060f7c2478c059c6a08e47284bf7856a0afc71c47998ee6140c3098571036e01c4962848f1c6a059c6e8448f8ee20b443728be10e010f7e3b985030c2615c40db80710ee20b6c16586e5258a037405f807b1cb238d49d18dd1057e13940b3c0e9068a4bca0b1c7730ee247740b383df1dbe029476181630182032406180cb1cee3654766927500ee3a940ed8e5f0d360ea424782c70cc313cc05f448f9dbe392424786611db9123e391871b0ee21dd43398c0483b70b149a1416387be3b0c0b18ea503b64a7472441db87be49d40ed416382ce0f7c76f816326221e1472f416382ce0f7c76f84ed00e206dc02782c301521f0446b88051c92058c72f869b0752077c132416387be39240b38edf09da01c40db804f058602a40b181db847239da0b1c07b0f82235c3cc87bf11aa1ed41ef8071009e1dc43ba82c5268609ec13f8d950502076c01383e1010a123c0b1800c978b49d474f490381620bda3fbc07d0fed20e61fe80d309c11fde27880e1017d1bc692d8eac8c031be417b43df8ee21dcc8ee83de87c3009c04443df8b861fdc97085c30de239643fb82b102ce3b2491f81b900e2013c1d4878907c20b1c73680c901521f1445b883907ea0f7a1f0c1670b863b243c486f11cb20ea43fb82b1247e06e403880a5009e0f84054877500b2277a1f0c5c31c821e241d481b90f8a22dc41c888f07c20cfc1a293a70c0215c40a246f182ce48fc03881b90fee0ac402785c3058a39b406480b5105e390476482cf1d3a1e24378888d8cc23b1a378c0a90f8e224445c86f10d991fde3fb81670b863b2491f81b900e20294027888d1cb20af45e293ab1d3a240c0648bf6a75739643ba83a90f1224ec06f80be978b13cc3fb488d8b8622323fbc1670b8648fc0dc8071014a013c75f80cb0fee0ac405487c5116e20e49d58e59178a4b8674e82d305924ada5e2c5c31d7e3b243ba83a90f122f1416392e0978b170c5e28ec8a75702d441782c5256d1fde2e18ebf0196059c764923f037201c402787f7111a396415e890381521f1445b883912054b8637e8e6d0de63032481c0a50eea240c15e81b90eea0ea43c4893b07be02fc06e83f51cd922363b8877511191fde2e18167014a1dd405887f71cb24b841f6939aa5c3170c7648ebf07521e2437c8775181a1bcc17b8e6c978b0ea40dc82bd0f120f8419f85c30eee39041a293a725c205123fbc0b70b861dc43ba87f682cf059c5e282cb05aa39dc9c5c2391c912f16280816726c22f1472453798ee21dd441793aaa6e703240618d8082cf059c16a82cb0b861dcc3b891dd256d4d8e431850ca56f39b46ffc2391c81240e1f68e9c82cf170c0b380a50ef21dc43ba92b709ee1b9437b8be11bfe396473680df017e01dc6c682ab050a240a6ffc7730ee237fa5f0c7790ee21dd403d827b04fe02fc0f18be0a56f02943bb87730ee24e2c2e1850126c239041208ec6911b01ec3fbc82f04fe078c3fb416782ce223416b93b11d492236052877527620fb4752416782ca059c038804f111a4adc282936305620b2c16b82d126f2394c9b98e670186009c142934101094d8e95b84f7014a1dcc3b886e526c637fe03e8dff09654d8e44685c324c23a7295bc88d256e0b5c9cd52b78ee24adc03e877309fa12cc3bb84b707fa4d8c27052b7911a170c95b8e9ca7631dc43ba83a91cbe01ec41782d1275709fc72481e3046638aa9cbc2d707d94e2e03e84fd096612dc05f83fd01a213829b1c0a50dca02fc06987009bff149c05f4cef81a202fa5fbd2751cd922362e187710eea0ea49cc807b105e0b4413f81e3111a1fda5f0c0d5055d22363ba807b0ee20b4413f80210ee613f425b47f79c8208cc71040a58ee202e405d81c126c6032406180cb014a37cc6b98dfd24a625449c540a58fee02ec05c87730ee21dd40e281c70f424eac9b080a5111a3a947618edf07524bda446c0a527561e840e287730ee21dd44468bfb17fe2f843c4939697c34eac3ba8773111a02e405d87f726c6032c9b081c31bd23b4c5f08bf70ae6189476c4be1836607043fb931125424eac0e181c5014a02e405d936301964d849d887e7118e1f5c6f480e91da6071c02787730e361dd439285710b1a04c423e805b17c1223605280b901761fdc9b093ab0f42071c0e281c30ee61c6c3b887250752375c7568e9d0d3622342c68cef1d4522360e29363019602941d48dfe814b02e405d87f726c6032c9b093ab038e07140e193110ee6394c6e88e5f1cc6396c3c480a519e615cc72e847d192a114c1fd8e5708d23982052c0b901761fdc9b180cb26c24c4473181c51ca6071c72f8789038637440748e5b275602940d9804f0ee61c6c39285710b1a180c23e888d192a) (q (ReplayFast.packedGroup 6 0x2943b98775279e3b449868e491c8a393c3c480e117fe25f405f83a926894c360db8071009e36649e78ed126e202a43e288b7111e058c3b987710eea47749a193dd07522fec9868bfea7bb02949ee93df9d9a397c07093caa7bb06dc9bfc163271d4d0e0db8071009e02a43e088d710a620143f281630ee61dd47699343247a03841d481df26fe125c498816d04c212e4041818f0502027c6ce4ed18ee20b2c37286f71da239129e7cd9902c61dcc3ba850109e63b347228ed30f122ffc1d48e5b252e08cc712536587523b663c38bfe9b33366476c936509c613a427293dd24794d9676c8d9900e20294027877309fe184c9ee857126e24f8a98dc8d710a53b666cc8163014a3b6427484e507be48f276cc1b71b32058c03880a5009e1dcc3b8931b0c2615c41ef937101521f043e188d7118e1f9440288530fae3b6472391dd258a059c9d7936501ba4f2e03d82c5017d4dd603e84b287bf1dcc3b88775059647749d583df26a70ea4498531b89fe366694d8d9926a638fa94dc7730ee2139c9ba4d99a53636649b88071036e013c98d80a8a7070174515531b8f82235c3f281b702c601c49c1931b075205b40c780a51c5d4c6e3b8877323ba1f1445b888f0f82235c42981b702c601c498d9342a7071f0446b87e5036e058c03880a5001205ac0c78e2f81ba07626ccc1b700e2029402787730ee20b2c37291dd0dd64de47179383036e058c03880a5009e1dcc3ba82bf01521f0446b8853279211bc7638e61092e12f41d48d991262034c05f53c9809e466a717c1b700e2013c71793839c9a11bc9c18e34a6f31dc43ba807b04f64d5617680be9c5f06dc038804f057e02a43e082410466235c7638e2f0fca20149bf9354a537058c038804f0ee61dc405b80bd09c64a6c75281b923ba140474e93710de202a43df87c111aa235c3da885326f200049e492d9a5b2394a9e4c7710eea076c13d8d87050212f40445379893a125c72984bd03b6361a98dd38f1d86397c24b81db097a365294dc04f0a02138c03881b726e24a6c0544ebd8f82235c40287e5036e01c491e934326fe3af294dc7710ee647743e288b7111e1f0446b8853036e138c0b1929b1d7a4e3c27180bd016e058c038931a9d7b1f0446b88530fca06dc27180b1016e058c038923d2686125c1d484b9097612f40b68ebd1b3a063c022809aa6374de4761849d1cbd180e3c48602a5371f0446b87e5036e02c40b18071014a00240b5818f03b1373e71a81db1af1215e6c381db1ca5058e0b188571b9e032406593d924ea4f226e7cdcf253a4a6a6e7cdcf02c64c6c30e8e45047239c298dcdcf02c6215c5e252bfa3ba4c6a94dc16310ae4f646e7d3cf10ae373c97086f109d24a6c94e8e67056e4f9294dcdcf058e49d442b93cf1b9e4b8437884e9273e4f926e7c77302c602949e786130ae2215c9ef86f109d24f9c93a93cb258a4a6c95f81b50472373a95fc4e900e2013c05487c3118e1f5c11c8e46a53701c40b0929b1ba603a495f92f2a7cf4dc49f2c1630ee602949e786130ae2215c038804f27c74b142bd8dd71d4603a40da814f27c302a49528130a7bf058c42b93cf27ba14149ef92fd8ee20b5c97e53df90ae38fc11c8e66a7bb14143b980a50c261ddc3b882cb23ba4eac3748077089a49d46c384dd1d523a7425e846f12bd4f6e16a9306a7b3187474f53d781ba4f325e2c61d17894f563b9877127a701f425b53cf89fe058a9e5c2b7058238e242bc163014a215c06080c90186032c9e493c707524f2c03b84ff279a1e8430e93cea7a30d1434d8b7aa79f0f3c2fa87270e361dc43ba8ebf25ba4ef4722836f068a4eec5bd869b1da54f3616380bea79718746c853c98c3a39c29e3c61d278b36440ed8e5aa773398c0ed8d9c90af1dcc3b891dd10ad4ede3b8850509d248f4765c2d525f93b06231850a93bb01f43b98771096e0ff425982c70fee02fc06991a890af215c1d481b702c601c4052804f0ee64ee427186130ae22774962857b1bb63b04074814f02621f6445b88091d964b8476484e9276d3b2e6ed82bb079e0294393871b0eea39041b781df068a099448f8b810d8a08e476493bb1cd927760b1885727720ea427284930ee6029427186130bea02943b887750af618744ee93bd029e3b2a9e1c5230e014eee16593aaa773215c15d81b702c601c4052804f0ee602a43e188c70fae4ee43c292c509fe376c30980e90ae215ec098814f1d814ee642b82bb00e206dc02780a90f86231c3eb8163014a1dcc27f86130ae23b649dd8e472772059c9628ddaa7770b549e093069db31dcc05284ff0c2615c402793bb0af603a4098814f1db14f061639360a7731dcc0b180a509fe184c2b88857057601c40db804f01521f0c46387d70f82235c40283a91c8e077c132849102ce4eec9dc9366a77f18749ded2dd1bbd4ee616593b8a7774b146f44167836e01c40b353b989fe013c05487bf11aa218c1e780a50e4e1c6c3ba93b91da24b149d5836f1bd20d1448f4ed18ee21b9437b82411da14ee63b980a509fe184c3b891b10a161bac23686e50af63b629d8c4f50a063b4a42bc7730ee247740b18857276213a427693b78c3a3afa9d8c857058606dc0b18071014a013c3b980a90f86231c3eb93b126224b1427f8dd10c2603a42b8857b0262053c72e53b190ae058c9b293b102c6) (ReplayFast.packedGroup 6 0x361c06a809e82db4ddc95c80710ee61dd41d4893102de05b45e2800701ce03a40c7826105020a1414187a11c4a4ebc9df92c525b138966e38d9d1c66011c9284bc58eea1dcc5ff877117f61bf45e28ed28c0736f468392b900e2013c76c83df1c124c449bb80a90f8a22dc44787c3118e1f5c0b180a50ee6398c7298ed10c06184c96c87890df639843778d108c07398c0b1857125ee180c96c4dbd9a0e4ae4038804f1db20f7c704931126ee02a43e088d7100a1f9491e8dbd1c8e3a7a6decd0707be058c03887730eea0ea4498816f02da001c073818f04c20a0414282831c8e36f46c88e251d96011c0588098a47b4c4472d8e4789ee4b82704ced92782341c95c8071009e38249b880a90f86231c3eb83df02c64a1c7278e47247a3922943c2391db1494606a80989c13341c95c8ed907be49441599287278201c402780a90f82235c40287e51db2058c3b98775075224c40b7816d000e063c1308281050a0a0c11c8e08a4a3140476c83df26c2494295cc1b727b23662704cd7925ae3822943ced91a0e08e47224ed987be342c68383df1ce2058c038804f1cce06dc76c8e7d058602a43e087c311ae231c3f2880510a61f5c75e928726224eb4728528789e6399c73e81b702c638e49a88e77247b1e2437d87730ee2343c391871b1a221aec3398d089db30f7c6838e7109ee4b8468383df1ce213dc73381b702c601c4052804f0ee61dd45fb8e3901521f0c46387d7091e4d449928ed91ced341e1ef8163014a1dcc393871b0ee21dd42828d0709c613a4272929b247a4edc97e91dd258a3a747208ead06de376c93cc3a9068a2dd275ec7730ee24ae2683c3df268a341c94e8ebd0d97093c11c86cb1c793af61ef8d071a174a749a14d078a0a0f7c9a286fd02c601c4052804f0ee61dd46839357250e4c449ca8d0b036e02a43e188c70fae3af4379927917fa4b641d492f70c253af69a2928726224e54038804f02c614141ef86fd1a0e342c0db80a90f82235c40287e502c23af2943d357014a1dcc95e8d0727824d149b88071009e02a43e188c70fae341c28283df0dfa058c94392790472391c7245287a68a4a1c68353579a0e14141ef93450dfa058c9ab9311272a342c0db937e9a171dcc3b886f11ca61bcc8ee8d0aa6ff01c402780a90f8a22dc44787c111ae20143f293110a0a0f7c9a286fd02c6058427f92d9271e3af673193491d794d5e68393c102c64d1428283df0dfa13fc11c8e4f1c9249e63b986f30f123442683c50507be4d1437e816300e2013c7338e7d1a0e06dc161807b105e02a471c87c3118e1f5c93c935126ae39da9a8c0a50ee6184c2c585710af64d429abc1b700e2013c16180a90f8a22dc447937ea4f30f7c03d882f1c72097405e823324f14d1628283df268a140497e53458a0a0f7c9a285011d954d1605287730a024d1495ec1b7036a4af29a2d34526ae4f0611c8e3ea6af14141ef870126ad4e7e331939d918222929b0c0a5091d4d5e038804f268a0ad405487c111ae20143f2935707523af29abd3450a021dc437282d124a14d161ef850125c24d0e9b38e389d971dc47655251847238d2685ce9d0d36342a75ec16300e21dcc3ba816f17fa001c17082609a0f1dcc3b88775264a39f45fd8bff178b1af45fe49dd8ee61dc46888d0b0d86341a4bac775014a0fb21efc163014a1dcc3b883df26220b1c5e284e31d7a4e749b092510de213b44ee80e1017e25f43628974a4a348fc0b180a50ee61dd49a192d893bb277475f4ebd89c613a427292e124792f1675e9251036e49d45e28d98a4a349d475e83df058e4c440b18071014a013c7689361273e02a43e188c70fae4d5c9a2925127814d5e74f86f101c21fdc9ab80bea4a31dcc3ba9250a7831dcc7318e531cb61e24070897d017d3b4627f850127424ed476892d9277f1dcc3ba83a90f122ffa9dac50109e63b4a9d0c4f31cb549461d48bff12621e2405f80e11da53af605287731d7a49440db81b524ea4af66cc92bd1bad494693a8ebd07be0b1c0b18071014a013c3b98771273e02a43e188c70fae494497093450de23a948ee93ab26af4c3474e5345858e4c440b180a50ee61dd496c861325ee4d0e1d4893127554bde2b8804f0b1615ec6e88e5d01d2053c09852d98ee61dc43ba8e5f1dbe47741d492f71d8549461ef931102c61dcc3b892d924a2394c37891dd27654b6675e93c107bd494675e83df058e4c440b18161014a1dcc3ba80dd017e24c44be87892691258625e89609d7b49d475e84ff1b313af61ef93110a02058c3b987711d7a394c37891dd09fe4ed275ec3df262214049ca8071009e02a43e288b7111e14140b187730ee21dd475e938f24a20ea45fd8bff0d7a1be45fe525189fe397a6ccc1b703723a921efd2751b320f7c92893d91d4949466cc83df1d3e03840b180a50ee61dc492889510de2477474e930d017e0b1496c530d8ee61dc403d935712e925463b882cb12a149466cc83df1da313cc74f43df9b32058c05287730e4e1c6c3b88ed1261a0f7c8ee92c506de4e8492892f5068a2ec43628baea61b1dcc3b8930d247e3b7c2769368a61b138c3b9877105961b948ee86f71d9a13ac75f4ed1836e058c03880a5009e3b441ef937101521f0c46387d71c8e3b446cc84ff014a058c1ef93710ee6184c2b885f502ce4efa768cd9902c6)))) (q (q (ReplayFast.packedGroup 6 0x49140c680ed0fee06ec10b8dd31bd2376c27f86130c3a4a142bd86fd1bbe13746b78de10de612f45b28a088fef0f7c95b84b726e20f7c24e87f71072214e27584ed24ed20e698b828100ea1dcc3ba8079014a063407680e324e2063c2479245009e02a43df87c311aa231c3da87d7107208e46d580851af20a6c9804839809e374c6d888531c711fde68387f6905f06ec10b92c51b911e6e4a88de88d9739b4728869b1cf912de28092e1096d1b162948700896f0f7c2598e3904a63932259c3df26cd12760b18df3047237ba247c0a5250a4dca159c2b326ee39421efc16303121dcc3b8849d091e1bc41ef869b26b10f7e24783df058a394a247c49d014a1ddc3b98771091e1e6c98882c70d961b143e3850500fa12cc25b883927991e6e3b9877123ba12749b8848f02c60624052804f0ee61c9c38d8775105e01e4922818d0d960dbc07180ed058a1e6c30985710fee2f1434d8e411bb636e40ef8345028e04cc3ec88b70ff2223410e4bc5a48a39646e881bb1a0d1fde72782411dc51e6e16287730eea01e4052818d01da038c92281630312013c10b87f71a0e1e6c5e28e411bb636e40ef8789068a051c5c0812f04be1f6455f88b705d61fe45e386bb0439341e3b9877500f202940c680ed01c649140b18189009e01d4276869b1c6a36b46e88147068a04bc3ec88b70f8a02a406192851af91fde0b182170ee61dd403c80a5031a03b40719245009e398c76f8d0b00e648fc3ec88b70f8a1fdc054482f82c637bc3e39297046637b23fbc0c3105d1f1e0b19388891f058c0c487730ee21f1c2479311276a4e8434d91dd09e63afa362c163031202946fe8e050fee4c2a247c1630f8e341c10b80bd016e127405287730ee21dd49b88d73248a063400e80e301da09fc8ee848f09e61b126b9c4f31bf9341e05e80b702c6062405287730ee21dd427a93b109f637f475f818d0d36007413f8e5a8f8f02f405b849d02c602943b987710eea13fc10b8d7326224d746839245031a0074076822723ba197c988935d02c6085c06584e30312013c2258dbd00e602a43df87c711aa22443d588b91b9e1a6c5e28ec70f121bb43664dcf8196013c6f48dc71dc600a40a3846f00bd36f628286f91cc6397c73087890dda11bc6524d7382c613fc10b849d26e2032c05e80b7014a1dcc3b887751a0e49140c6801d01c603b413f91dd091f138c0b18189009e123c03980a90f86231c3eb8d0b0d3639046ed88531b71342e0278de91b8e214c727448f89c602f405b804f00aa123c71a8dd100ea0d1405492a525f5341e06584e3017a02dc0b18189009e1dcc3b887751c0a47749858dfb252e076c13d80751bda35cc14080a9005612f4967808893b706ec6f48ddb12a31a6c6e84853868a4be2417d2851b3912760b180a50596214c30182cb02c60294280882f0a021274301816312ea254424e81630e4e1c6c5f0836f248a4cda4bac7770ee601e403b807d1ae613744b08dfa92a302949eb4857857e38d224ec2cb02c6029424e88539bee01e428093a2893b180c1658163014a140424e882f9bfa1b2e03c93a2893b14049708163093a01e499b449d8ee21dcc30186c50a02477416586e50dd6127415d807302c6029402793bb042e4a6c05487bf11aa218c3658ec708de4f22365c6eb0c061b140b18189092246c2362c163014a030c0658d91250a37f224ec60302c6029424e93111be201e428093d68c0713dc4a843df82c602943b987710eea37dc729807907bd127624e82cb02c602943b885010dca1bac9bc879b1cb637c471a8e6100ea139403c82bf08de4eac10b93c8893b030c06593c4891f058c05287730ee21dd46fd8e5907bf4b040c64217837606fc6f192451c0105b672c92971c41058e0b680c902c6342c93a8163893a058c0b680c90186032c1ef848f0ee61dc410b93d91b0e1bc475292532765085e10b849d82da032424e93731ca201dc4178e3902da032473d449d82c605b406180cb07be1dcc9dc93c710ae12749888e5f0f120164515449d82da030c6e780cb278e0f7c9dc80a502c603043b9849d27be1e244be80bf058a0904730449d82c605b406480c301960f7c279848f8ee61dc43ba8e711d3e3b4c9e283a917f61a6c42943df87be13dc4a8816d019202940658603042e399a1efc16d0196030c0648e711d3e4f1410bc3a902da058c3b9877500b2276a0b6c3df02da085c247925b253a1b2c11c92f4891f127410bc16d02c61dcc3b88775091e341c91f89751b7a0ea45fd8bff0d8a085a6dec16d1a0e1dcc3b892be9a0f05b427192e11a0e1874712938b1b7938960b68dbd04724c0a704c285158d341e247816d09c6341c1ef8163014a1dcc393871b0ee21dd474f8ecb075239148ee8ebf09d64ef496e834506de2dd26dec3df1a0e39c40b68ebd09d6187473b4be1a6da4daa247c16d091e48fc4ba821709da18745e2c7730ee24da24bac16d1a0e1dcc3b88ed309da214e8ee8ebe8d974aec73e448f82da0f7c052848f1ca61e6c24584eb1d5a397a247c4e3091d180e7388e5105a22f820b6c3df1db205b4301929d0d95180e0b6849d85ae25d20b6ced91a0e0f7c0b18071014a013c3b9877125723824988937701521f0446b87e5100a214c6de860302da3a7c37891dd1d3a4c3434d849d0936002400584b902d6098c0c78281050a) (q (ReplayFast.packedGroup 6 0x4a5c11a8e18800b015c0e3800482c700f48ef400582c605b410b8dd701d2015c75486031d3e38fc74e80a51aa64e6c0028d870072477a002c4e5014a354c03881b3015a031c25e8005046a0644958416d8e4e1c6c24a81db1c82085c1b78ddb068a1e6c0b68ec68f373b24391871b0ee21dd41d48b8116f61b0c3398b7883b7015c0e387270e36085c1b7849500ae02e405987230ee21dd43cd825d03b609fc01087fb0f8619cc8c547c3814a1dcc6a28d3b1ad2464c6b183450f851fee391871b0ce6247a3cdc80907521e6c3fd48099cc638d46e8834510ad1fee3b987710eea2dec5ba869b2749125602b81b3017602e4393871b0ee21ba432f84951c823b1c0e1836f1bb605b43eb81c71d8505b611a816c8faf0d1407482bf00a61dcc3ba83a903be2dd45c0821d0bee1f5c3fd449580ae1c9c38d821706de125494b8be1038e170c7158e49046a3b7224ac057038e1c9c38d821706de180c02b80bb014a1ddc392880917c2464c9cc849500720ea43ec84d708f60fec242858d08a520263bb880909ba20bc1d4879b0fb120be3b98e5b1c6a35f49cc84bd068a2e6a3ecc7730ee21dd45bd8b7509222dba10bc1c300af015c05287d91a79015e02b80a50fb2354a02bc071105e1dd402b877100f60b1413d828103b64a5c0db86610fb2085a48fc6f90eee13744048921123e12541a289dd1c8a1bb4726491f923e2f0436186bb178d248672783450ee63b4c9dc93a5097a2e6a10bc0a5042e3562330c0e10cc11f6602b807b0eea1dc416287d904fd085e0528d6909da35140298216923f1dcc3b88bad177612445cf491d81c2214e27a80be8fb303643ec482f80ae14043b882c526f21b92404c77709ba1dcc3ba93a71bbe35bc25e8be719660f6c5cd47d98026018210bc0a51a8a35746a08d33057e00c425e80c701034d04044405780ae02044178df6810306dc0da8d99258a375a02bd2a1014a085c02b8839124202046a980d910a60762040c7270e360dbc0b187730ee21dd41d480811c82376c764805303be03a41a28b8116f61e243618ec3043a13fc30987fb0ae21f5e44887db026d0206393871b06de058c1d4892501b2020449583450f0a37a23cdcbe1092b170c9d383451c9102061d487730ee21dd448e891f16ea2dec24985c30f361a6c24a80e91c9e3b7c27f81df0c2615c40b381370fb21f5c45b88c70f3e20243f3800d04c205a401280810502063c04c8d9c9267296c1eb8a62925b1a6c9a6492b8f0a393a492c0a50ee21dd46a28d3b27a235a2490c05710721c9c38d821706de058c3b98e531cb238d46e88e63068a13b442b84ff0c2615c40b3861d014a351c06c87771cb6031c6be80391242135c491c47b00c9248601c807701b22d0404d48578ee6397c9cc87c38f122ec202bc7270e36085c1b780a50eee0b2c301885700ae37dc6fd8d3d1bde37246fe80d9068a140405f80770f8625d242bc60305961c9c38d821706de1ddc3b9877110ae140437489212756184c03b857b089a13744918e9d27b23aa46c38ea3097a11ac4af49238eea0ea448f893b07ae24aa490c60305961c9c38d836f0eee1dcc44680d9017e01dc26e89211d3a4e6c74f89611b0d24863b987710eea0ea448f8931126624b49d38491068a3902446c7270e360dbc05287730eea351469d8d53232649e242bc60305961c9c38d836f014a1ddc3b987711a8e394c72c8e351ba203641a28501017e01dc49289230f8713742488920842f085c3e188390f8e12ce25991bc90a74b2c0304839a70e015a3e3c0a50ee61dc43ba8d531ab235a41d4869b17f64b148c947c3842e02943b882cb01ba140437480bf258a003c3e387c31a791f1e06e83df089a018a3e1c0a50ee61dd48c993531aa512de961813e89674b2c8d743dfa5860502159c5c3014a1dcc3ba93651aa5085e0b192a1014a351c72c8e3500a60acc73184ed091e02a410b80a51a8e03643bb806908fe0f7a247c7c5116e223c24792c51cbd123e72c8e6309da37c499f8e52842f187410b8e5a87bf1204313406b807e01aa159c0a51a8e03643b882cb0a021ba405f800f002e018c2268140842f031c6be8189807249aa0b1c16305760ae471f416390ae394a003c261000e077c0b78e410b863922052c7a1042e058c052877505a60fb20b1c16303120acc10b83df059e0b5c365925b180a1a6c6ff43dfa4c2085a159d275042f1dcc3b8821726b2058c10b932d1bee1dcc3ba8079014a06340768db7028e038c00e83df091e062403a84b31c7e4c4472982b30d361bc416a87c3096e06f49ed8ea4896f013c25b80a88f87138c97044b7809e1f0c46387d7270a04ba10bc7730ee2477410b449d8de6143210bc163031212dc10b93110f8e49144ed84b7042e4c443e387730eea01e4052818d01da038c00f801d07be123c922935d009e12746ed8db91cb200a40a38073107202a427193b7247e495241cc04f0f7e1f0c46a88c70f561f5c02f8131025e11742b8833f1071127625b821726221f1c3b9877500f202940c680ed01c6007c00e83df091e49140b181890d964d740278075093a214c054449d82c60624988879b009e01543df87c311aa231c3d587d7093a1a6c6d692fb0052051c19f805f026211742b88839844a1fde05e8452893b094c7714217896e0f7c0b180a50eee1dcc3ba849d00f2) (ReplayFast.packedGroup 6 0x4e42130c1c3017d085e010844283b7078410840638a024b82003d24f0559001600380051bde37cc0528d3d256608bc6f64007800a001c71f8e67014a354c959822f1c31015e01e8064800f01c400280a5036e2fdc02b8007038e18740318d591c8239b47648ebf00a613a406686f301521efc46a886301ae0764965826080c7001402b8007038e187410b81db05b213b437e8bf7036e01c405287750686120c6a292df1c8a035c37981d92596018c22e851110d220f43e48799126a0f544c1448380e206dc0028057000e187437e81c7042e076c16c8343253e187405287270e361dd46ae86f309060dbc69d834516fa0f545e34483838e4b121a1c3430905123e3ec83d51741076e0028057000e123c0ed44938ee21dd41d4892c891f187437e81c7042e4a7c0b6421797ee06dc0388e7d1c9e3b4c02984e5019a02a43e088d70fca201410b80a5068635a2130cafb00c5085e0528d6901ae06dc0388e632692077c1308281050a36749669241031e085c6e3448380f602943b887751a8a014c40b828104fa078c975416d814a1dc43ba8d471aba0ea434d8c08800f015c00280a5000e35647648ec30f120d0c0528d592566141a003c057000a02942fc8483000e05b46b1834381ae01ec3b887752566123c030416d89da2fdc0db87270e36170c3c48be106de070c2598071014a05b406881d9031e069c69b85ff01ce224c0b5883d0fd505b63b9897925e2124a003c00500ae120c2fc87730ee21dd4365816d1cbe1bc41d4869b000e0d0a0b6c00500ae17e4393871b0b864efc5f08e3502da070c1b746cb814a351c8c993bf1ac5120e16c84828bf302946b48e7d1c9e4acc1178e328a0f388473687790eea396415383a926f90b6603d80a50ee21dd46a580d725660b64247c01300724bb413e42d9814a01846a5416d800a015c241850709da1c9c38d816d05b20dbc0c487c285b313b40b680d100ee015c00282d90ee61dc43ba80bf091e1f1c1d4869b0de2001e0038bfa891f02946a384f30de105b602980050906015c5fb81b700e205b41a18d7d018a123c0544507814a1de43b987751ad2398c9a48edf2566170c1538e3305062b1a241c0a51a96394424186f0892b1dc43ba86cb264a4d3213dc07b0ef21dc43ba927b04f5124e2ff80a9262a223a0edce510f0a39f202bc4930ef200143b8805700f60b443ba827b04fe078c15780d10042004c38d87250176070c0e386e503b6125438091bf0b1a461a24ac0a525d63512249c779000a1dc402b807b05a21dd413d827f03c60abc06882b38a0202fa0edc013014a0acc6a54057836e1c9c38d877100ae02e405d86e90cbe076c7208e590386071c1b78ddb0fae3b0a0edc77100ae02ec05c86e5015a00140e181c702da076c249888c83b7394471a823b1cc105b6002816d0686223424181da82db1de415587270e360dbc05287731a8e394471a8e5f1ba2170c1a2816d1575124e01c82b3a5a61c0202bc00517ee06dc03880a500ae35647208e5900a6077c1d4818905650b961f98b6a8567396473680a51ab21de43bb87730eea0aac6c68285018a2b1c1308acb100a235c3e080a90bf23b0c30e8ebf09ba2b1428384c1158611ec7584057800a015c30e87c509060d0c0c482b2800f00e424183a901be18745fb81b700e2170c7248053000e235c3e0849301520b941d480df0ee21dd45ec84910f362f32249c039237e187476a87770e261dc43ba8725092612345f4847f09a64ab475b856d1b82153c5f8400780e21f944028495000d0ace30e80a50566358a1a1c3a9000a2fdc0db80710ef21dcc3b8877505561fec1a18285018a2b1c4808ac90b86124c72480a903be202a3fdc0a50ee61dd48c98e091a65120e1d480df0ee6187405287790eea1c946a58e770b8624c495982a71c222b1c1438d81007202749208063090646fc4158db11cd639d42a78bee8f8b18745fb81b7014a351c7288e351cbe014c27585c3031202946a3861d1cbe01c46be80c501521f1445b888f0c4a17ec72e85710ae637440a0801f230d1e6e28f806482cf1f140544057800a015c0b38e350752062471c8e351c8a1de43bb8775055613746bc84bd050a2b120b3c00500ae1bc40c481668f33139497741678a061dcc30985710bea2fdc3bc87770ee21dd415584dd0f320ea40b38e711b220a145648ac709222b120b3c4e50f363604066816725b635ba3cdc4e50752035c02981b700e21dd406384bd01522b143df8285050e23547088863007a142c22e80628f332fdc7288d7d1cb6031427287988de306240ed449585024b34920818f1b82085e073816883b71de43bb87730eea0aac26e81db07520d0c10b8e711d9a0a142e18ac686871de415587730eea36046ca85c302da2b1a10bc7730eea12f45628be7050a170c73b41db8ef20aac3b98e511afa397c72d85c3097a2b9c0b6d2b32359015e5fb81b700e202946a28d5d1a8e352c02980cd09ca0ea40ef80a90f82235c3f2880504c20a0414282831a66350403b80432482034469b809901ce063c0b44005800a380c6f780a51a7a08d40b18dec800b05b471f80051ca64a5c70c82351d5100160b680050de2015c71f8e9d0e4e1c6c34d81c306de071c6eb80a51aa602b43bc87130ee61c9c3b8939b175e0d0c740806119f60e6c01e833a800b05b471f8ea9000a))) (q (ReplayFast.packedGroup 6 0x1e026a0c407080a1cba69ec1211a770f2419a4d378bd6135a699c2a3232d342e200843c9a0f13cc22a4cfb85920bba604c2c923f9301629a85c497f70c0c19a4bf7890201925f8c49305152fbe27f845a97d313a47f54be7839e02fa5f0c02708c613045ecc05f178b2b6c0434bc183a204fa5ddc6330cad2dd61f683ef078a2dd25d7c2cb05dd2eb605c81d8973f18ac3284b9b857a4b225c0c4e910a12dee0e281d896eb0c2c8eb4b6587960ab248ec2c903a6247252dc1d314b52d06090812901de0cd257fc6e70dca2bee31c86b495cf16b429c882a95931b4c05f4ac7809610f2259c1cf09652b160a0801f08a52b0e20084409577217426143618a0624b21afc36106be1cba52dc2d72371291631986b4943f13fc2294a09800e05aa4eec2ff0759276e260808693070084109497989e6114a4bac3fb08792586010843e92bf472c10849518e621e0249dc85126c524d600e82149263153c086492d85ae1b9a495c131269e05aa492c3fb08b524862f78780923f14048c649018a421c0246ec04301a20a9446cc1ad0131235e1fd843e91ab0354269809c919b0fec22048c7835a06bc3c0440188020ffc39748c583722142461c14106db1d641b3436586ca1c841b6408180de020245fd1c90b1922f60658ec0917701bc57f48b98e62470245bc04723b122c63ba91e287c301bc1f048ab814a464a453c04725c9228e3b991c48edf1cc43b7405f809e017a0b4c07102d10226037808884c701cc131416b80e205aa0b7c07102dd02160378084893301d424c421d80a6087209bc051026d04c6028813082670144099413580a204d2097c051025d125e03a8496893701d424d408780de021a132c07304c90d0e3988342913723344614829919a20a244ac8cd1135216e46c885a8fdf23643f7487d918e21f23e7c8c70f9d214646a937a908323544284837908220da411c8411045205642088149003210440047f590821fd23f0c8410fc1222644a888890e72254439485f912a217a427c895109d1fce44a87f2913b22f44584893917a229a42ec8bd10b9224645e889c8f3f23743cf488f91ba22aa446c8dd114520f641e88ba910320f4449487f907a2202434c83d10d1212e41e884a90b3224445c4857916e223a422c8b710fd20ee46b88448e1f2314387479f917e1c3a006c79f001920e60748051251520be3a7921e902f17c490a481180f647b2405c07b23dd1db6398876c8657011c195480980f64782257c07d095d028603b80a0813b01dc04e46598e66196219cc73706710cee39b833a896301f425844b580fa12d2358c7710d6109fe03d827e84ef01ec13b427980f609e2402c07b22f509f603d827c87731dd41dc45698e6a15a22ecc7730bb11ad63b886b48bb71dcc2ed45dd8ee617722ebc7730bad026e03b809a813301dc04c409f80ee027a32ec7330cb9196e399865a8adf1cd42b7456b8e6a15aa2b3c7350acd15b639a856c8d671dc435946b78ee21ada357c7710d5d0cde39b8336867b1cdc19e43358e6e0cd23b5c7310ed50efe3ba83be87771dd41dd43b78eea0eda3fdc07922ed061e03c8186830b01e40c2418b80f2062a2efc7730bbd1f96245818c82db01ec0b647a3814a1e8a3f1c74f23f51f6639b91ce8faf100c8e347c9807a467a242c03f09091f1e0528d688f8b02946b047c3814a35723e0c0a51ab11efe0528d568f6f02946a7479b814a352a3ccc0a51a8d1e160528d448ecf02946a046f1814a34ea365c0a51a6d180e0528d3c8bff02946a94507814a359a241c1a7090512de152878089670b5c98244958c7e008a249c81f091f22f4408448381a207621f5c3c7054d0d0e2da87510ecd0d060e184b685cb224441d418da4ea0012054c83d10b1001e46a87e2800b001c0028079014a1dcc3ba81c1031a00448d78d591aa601d40e092710336063c9429245014a352c69d92f11a6634dc15a8051037600bc17280850f6e235c3e0879901523574275861d1ac50b960528281050a4c5c6a34007800e001403c87730eea07040c6801d143e4c9a16cc01f0885001e00280790ee61dd40e0818d003a001c0b6c7710eea4a4a003c7730eea001403c81c1031a004406e92450e4e1c6c1b780a5000e01846a940078ee61dd403c81c1031a0044942816107d6491406e806117c202943bb8d451ab234ec6a3834509221a6c0038d690c061372003c48f170900160029311000e018c41c4007800e00140b68e67014a354c06b93111ca63a743bc87772566018470c82a7007600e4965803f050636dc6c383431d3505b60528d5301ae0b62003c4830752001c00293110e4e1c6c3ba816d0a0e12cc1b485ff092a0d0424982e51bb50d063ba8e971bd20fcc1a08b6a8bff0b54393871b0eea0da45f09307274e17fc73682e59d0e4d6c17245ff8b863a4473b450781ae1de438987270e364acc034806100760cec1d285bd0ecd05b600380052622018c0528d4b1ab235a4365861d0dfa05b2241c007000a4c440528d4701ae396472887790eee4acc03082a7007600e4965803f1b5a35f48d68e570687137c0c884bf1489001e00293110ef203741a184830a0e4acc00385f981ba368a283c0a51ab21e146b4448381ba001498880a51a8e493c00280a52622351c95980dd058e1de49c8434380c6001216cd24f01ba0b1c98887792566) (q (ReplayFast.packedGroup 6 0x7242bf8140a6f3049408f93778be2159a9abc03926ad4dce2808454931b26744c8838913194dc605880af0dd14db6267936b87fa12ba9b4c099013a4d9e1e2917ca6cb170c0b75363837e0b0c9c94137836a03a409b532f80a206f4997536181a2067404c535f88161cba9aec5d523314d6e15c821ca6b3068c0944d698bca12846b45357819e01929aac5b10a32189a9a9c4fd0d4e102c2585351913a221a59fc88f103129460a0836e8c8f2064411879f11a6191c3b1499794a22cfc4cb810515192cfe0808109142129464df8a5102062cfa9a7c141002e02fa9a6c227003202fa441c88303294bee04192faa69314e49a2c7590e5d4d0e3a991faa68316ec415533f8826156443888751122208c328870b063d4cde209932d8c5a192a382c7050e0e4a82993c5411d2e175a992c4110d1a192a98cc1c523153a763198a451d3a1aba98ac6310cad4c4633c862b0c96130c986c85f113d39c632c8657009639c2985c63304d61ac2983c309022a0cea981c02322ea15a408981d8a6030f2c04b82aaa5fb107c2188022a5f70664906855685b3004416c52f983f20b7414852f7808a028257dc07d00f62bea97ad0cd21ba1a6c87352f18c5a1934733ce6711414bbe03b807b040e0ab2976c07d00ee46d2975c103256d3ed60fc86529f634bac7da84bb1f614bae25e84bf20e94b963a7920aa5c316cc93b52bd8bd64af296fc4150e1f1c3c96ec8730aa14b6e2f984dca5b313042ac52d78b6e159a967c64d259b224440f52c585fa040418e52c385fa0c72960c5e90b56390295fc6cd10b24cba95ec07d00ee148c26e52bb83f24ae6316864ca5371a2c32649138c5a097c34f48f98b5e23d63a891fa91c701f403c85e32535237e46f88f511c6042447548f58206040448948df91be23d408288f886971d341a552b78a6616542a952b18c5a097c952c4910d454a862a9929f863a4a764118874a53714ec2ee52979b0e0ab2949c8910c954a2e0fc8ec8a50f40d40c88fe2a50b0c64413527b80fa01e42a085dc95b7009c02f8adb07c149e63c6895ca4ef1d443b55271859a07a41135263a6be498c097526b858e48da92dc0450139495638187090ae907be0f781f10e5d494e39781f123ad494673b83cb0135493e25893d30bca3ada922c25323b2439291fc0dd252948f606e9215838e02fa8f7d02d08c640aa8f6c50108b1478e162829303c609da8f0c01f1dc645d409051d9a3b23d5c11e90d6a3b3094411b824f1e85473e3ca8c70a3831e4c8e051c9a38a47243c7879118f14726697879718f9471e6768791188547163c9878d23831e5463d51bf8a861624203872ea37b150470151b18c5a19428d6c04b1585467e8c580bf00f2475a7cec4bd09763e727f7c34f07453fa643788ae9f473e8c0a78f8c869f1d442d991fa868f0d1c383834e97d32fa47f784ed1fd12fa62728be8a327011c092518d8cde08b2498c0351261462e03d82cf017d45ee35891dc8f9b119c2a787cd00bd45de07280e91f1d1f363e6810c9fd701449f04f6d8096008a771c63b1dbf1d5c3974edd816202bc3724ed981220aaa76ac57b1da713fc22c4e9789f23a5a768c30307920cda405c3b510153b363a983990ed50be6069809c85e30be405782f09d9318ac3264ec7911a225a761c8990c993b062f487809d7f17a42b34ebd8ea6482a75bc5410bb104a60768184824704a400881229d6301c403781949d5b1ca432b4ea98a7620aa752c2cf07dd3a8e30384b09d3f14ec2b34e9d85a2202274dc5b91cbd3a5e20184549d2320749944e7d912a22ba73dc3210e161942222c6370402196221dc43b002a111273bc0d5013939d602284cf1ce30ff421e4e6da3f639ae38e86589ccf208c18d4e638e56196a730c88710ba131272fc5e30a7615a272ec4a91ac1396e18291d69cb321b444c864b0e12154272bc415098917362fb85cc9ca714ec2b643b187aa0ec2728c2070675393e3ac83689c9314e42b54e4781ba189c0e391ba9c8b1ca432c865700960ffc21e4e418a7215a271fc303067138e6447880c9c6b10cc32d4e33a4264ca2715c27107793896282858f0c4d386635e86a09c2318cc3574e098bca12a42eb4e058bce380e0bd85d89c0310b432b4dff8c6e008a6fec40d0c9537ee08c856c9bef18dc31a80229be714ec2eb4df185d64d526f7c3c30f0137a60eb81d5017d378e08d833a85c70b8c1464de18212065a430c861102a0a3a6efc82d0fd9376e13886b09baf18cc32c4dd384e20eda6e8c2ff0765373e0f182789b9301d4039897e89eb13d429680be92ff18b4351494b92961e444bf4dc78a6a172a6e0c2cf076a4c62677c07719dd36f6008820c9b731dfc26b4db78bca17726d8c3fb08f2114a6d6d39d0cc936ae022809a9b3b4dd49e983fd2351366619880470425365606580c301923f526bccd791ea20b0c7ac4853838e037c4294d918fa61ed26c3c7370e66084a6c0c6390d5d35e615b82b51ed935ce01c809a9adf03cc4e84d698c1e15042eb4d67839203cc0c24d6383760d140974d618a82178430285d69abb03b40e0819b0309356610783c9041e08441838336943f0fec2c58a1e9aaf031c01984c10111354e0c2926f01f6175a243c48700d1125632084949a9f007c07780f108b619b6334866d0e5d352e2e086129a8f190c3974d458be2) (ReplayFast.packedGroup 6 0x531e5b48791165553168c98125055e004ca61c2c504fd530600e801f04fe02f49e954a1817202eca5054bf83960fb2a5ec01f002a0492a5dc89d12fd52e600a8212a96f03fc18e54b588524edaa59c3a51c254df63ba83cb0be601f427e93d307fa4edc29380bf0f0205cc38c81c526f952c62f58950a40b05946e392051ba152bea5486fb0df20b1427894a0a95b155ca55c873113d52a627e82d12941529e20594a587fa195aa51c1f103c61962a50c27f00424f4aa4fc429262952760e480f3030d3fa6465881b10da0c74386855299c73fa42a94cdb99c61afc66d434d84360d32a4dc6bd0d863372a4cc109020a267aa4bc023062652562a2872ea92714d46e392030aa152463c68a7ea91f042408289909277033449d54858e221e02a3ec1c1030d1b9627e86fc82eb1dcc2f286e5079605d43c087312391460e1678de882eb05d42f2918282eb01f4250947d012e0f2c0ba948504fe51ae162946aa9171e443ca8c0ea90f3744909931ca90b078c6f882aea8fb17940bd9183a3061762a32d465188a1e3c62054658f221e5c67552d58d763382695cc3719971e4466547498f222c72372d465290a51a42f285d90a921ca438f87170a623adc25084a50ee601f42458d2b25aa521c372874928ce008c0f1865b0852114a8d3c79719fd1a9631786c30d491d2612e82810f02469c3cb8791181a33fc68e82ff0ce618b469286a30e9251f28d3d1a70f1e2f6c6278c6505fe1d14316889b913622bc35151a798d2469c629862d05fe1a8c33988af18e21d2444d54878bca12943b9807d290e519c01181e30f020a54a454c0187aa3002a43c7730bca12842528781052a0a74a43852108a54b56a3c85e50ee64b52a46c41323d14b563c08295278534aea3285e50bb217943b987170f020a549e192d50f2234aa96ad2d518e5522e38084c90cb5522628f85bd0c4d521e27086fd12020b44220801304fd52162f294838bb21c5c3b98deea9030dcc9615467886e082432d5465a8ca519ca3d4e9186e23a42a3fc81d0639519625084a500fa09b40c183c30bca5192a3ec89b115d51ee0e081d8a8f351d4a3bc78f0f2e2cb2a3acb670f222ca2a39c1c1017d5196a3280230a4a024427080dd00960abaa38d3d90ab151be3c68c42a8db1e34634546b85a21beaa34c1e9059a09faa33c0af015a09fc00e8184a8cb09a40c080bea8c71e344e346e585a21b92a2bc78d16594da63ba9368a48b0154922410f806a043a9eec0d700d14c4620893109a9f14046a7403180624f729c5c23d27154e261639388a6cb06e49b253498e6a4d224edc0c713b548fe164923e8b9b14dc2e64be1818e2f8245dc02711754b5e2f492d6a867179ca2b54118bc650420f5c1eb286550162729404a7db07349f653b78be64edaa30c1c302814dee079937aa31b0b548c6525181aa49428dec5e723790f8606183e09147029445152b580e21dc43b980752569517e3b987750316007c3b8926f01764f4c0e58004a87f0c14a1f52ef878e4bba402c2cd100951769ba84b10a76516e1fe856c9c074dd425880210812380c13e545989f212c2a2bc17b0bb551562ec872d23ad514e03880731ba15146281944f85a202faa26c0d10139512e27f857b1b6151263c7879712b5511e0fe828ea88b16dc313541182f65042a21c105256d4a6e0fd929aa88316b42b3543f87820eda945c67b251550f6163822aa87719ec0fc943984b23b24a1bc8990ff9043e2a7810ea86b0074008821291b3034446c543386a608a2a18c1e1045150be396836aa85b0c141e083b8a857035404f535b83be4d6a89dc047024d440e899913b0d36440aa14c41523614a1e9439088a84f04244dc859d138950962f48568a8471d2439f87451a4d3be60ab8ef8a8431d643ab8456a83f036417b541da83a2c641c789e0a83b0e241ca89b8a8371a543498c9aa457160c9154d73819e35caa0cc03b2355505e0f18210a82b017451f54138bc2504629d85d8a81f0734094540d818e13a4040540b8e5e1004a04c63d0045501e1fd8978a80b0fe425d8496902307a44084e63878e398aa01c63f094e1aba0d0c1a10bc2061a8bfc0dd03b20bbc370c5ed22fd1b7e36f80bd0dc1500613882a6a7ff408478081632011466e15a80cd0dea466a9fec04501314fee783814d1ff94fe6433850aa7ef01a48e980b127eb005422953f38bde15b29f8c19d01354fbe29a8550a7db17540c353eb8c3e1e029f4c20d0cb54f9e72f843ca7cb06f40974d6381ca358a9f1c5e509b94f862f88e40a7bf1ca42b653dd85120222440c8810fb91e963d2850ea7b70f140c353d990ea208c19153d1a7aa498400253cf83fa4f2619193c7a59a194a9e2c7e50f814f067bc84bf1de54efe0bd830b0771495692a8662a74f18c432c539ba74e3d0a468c7372735213e42788d0a77b206c19153bb8bde39029dcc4a90d5d4ede04b84e0a76b07ec98e53b38c56192a9d8ce671d914ebe17e81fb0c563b243a59256a75b20ec20b53ab8ea61daa9d3c22f1ead4e9640d831ca74308ec793539d87821e029cdc3c922f94e6614982eea72b179c3c05393820a4ca44108873256d4e468148eff048240429c7d29d26514e2e11c82332151398e1038e6306694a5e3be9296a71301840098224a70f1ca439681f2a70b09fc13c937f86164df61e183b8a6f7))))) (q (q (q (ReplayFast.packedGroup 6 0x414a8e55b789f612c28f4c40f23d156d6318865aab67217443855b1820a2802a26d44d036156be24894929dbf004c010843c9bff1ccc3188ede86fb56bc1be8dfeab5f0e4c58355ad944e4642ad5ca01070e3082ad4d58f136626dc1be89c4a3f302cc8fc55a7ab320edaac8c079003255baac7c38d2b22563aad2c73b0e821cf45df55a3858a034c17955a187262cb2acfc3b9077601ecacc559d80f201ec1dd559b82ee55baaccc3110626008aacbc07900ee06c2acac38b06ea272aac9c0bd01620bcaac8c38906e60e1c4e9558f86ea2e52a2dd45b09bd56361628278ab171ccc3c0558988660ff425855878e661dd418886370e5d52de298870d296e15b2ac2c1f70635560e33995818a02114a8fcc0b903a647e2abfc73326cd55f63ba80230622502aabdc3fd096955e60208098a94f13c4a5384b0aaef4b34764556d870a31d29bec7752ad9236616386fa830305d439a8775030217a446c84b50042007c00a840926fa55d61e28780aae7007c00a811eaae31d5c31e872eaa7b0c2ca9e80ed23ad55be8eb83b9059e09e246cc5ef0e6a4d9c46c556d86164d2246ccdef11b155ae39583b691b3460c46c956181765582ab4c40d0ad9558e07f8196aa4b0ff4a69c049087d504661a808315c106060ba94110a76178ca6985d903025494ab155678eaa1cbaab2d5292361558eab084b1004200549be556181620762aafc757281555762f1853b2ab7012c023856caab350dc12b55578e621dd418587530e5d555636c8de8aaa71ae416d86fcaaa30c2c1df554f8f2a2d1296ed32d25ba227a678c53319e1553620a949282eb05d48ee554b8e42482aaa4c1051455551ea9994d8a49349245825545820a154aaa0c37506354d9e3ba9366a6d3347c3c88c66a30713c4aa048d980fa4f4c6ce801501a223649b4936101321c648eb91830771550e02584409cb3105472c55418a464dd2a9fc0b1017a0bbaa9ec30b23ae53140c3553b8206271a250d333094154662f59518aa7333643c88c3aa71303649c4553784ba25faa9ac59f267d4a7e94f8558aa671e5461a54d7a9ae227aa98c62f2a5f0bf43a5879eaa5b19ec10d90a0aa4b148ca9281d89bff0e0c4db44378cba196421b8dfeaa570bf418d5529a59a0c8a999d3330e014d2e9a5870082eb51640ba85232a4f549437c8baf0e01549606e8700aa470c2ca90c75706d5547e06e8bad05dd264e0828992a9cf1dd41e2817b29cd535604794d4aa3b4a7ca21551b90ea1f840af55198a46189aa8bc12d02b721d43f0815aa9bb537459655158a421be2a89c2fd06e607f418d5511898a4c34328550f8b7a47eaa86c6b90d39542e262930d265954269f484b0aa0f2a5c3c88a70aa0b0dc4905550380860282a80c75b261d53fe06c82ee9ccf0de47339428a9fb29643c88a4aa6bf10249af54fb8eb64ba2a7cc1f5274d53de41087f3032553d63c69248a9e73b6425884f109fa1be276cc021002a3b629f4c0bd01624fa2a78c62f0d861a72a77cb230f222d72a76c083098953ae07082eea9d314a437c54e78bb21c5c3c054e583fa020c14754e390460c82a6fc5e112a1535609281b0a8d751ac13c53e985de1b9276cc40b07fa4fa2457c043013505d61e1877502ea3b6445794d512a217441dd91d70e560c4418594e329be0fbaa71c0ad017612c400a83fd01360ab432b8212a9ab4c3c0ba92e91db25352a70d2cd06415356a6394d50e66538408488b5916a52463ca9490a9c3538ca6c94e50f22538463354e5a9c2347aa71c7950f1a30d463494e1882a07eca1494db913e2284411887329b60c821a6c34d14f1537e05780bd05d612c41558015013553763618b24a9b71c342ab54d790e61562712c73f18a522be4578e25261d22be4578e258e625352457c8af0e665352457d2e904ba05d476c848b0bc2535438b85d902c2531ca6b94d9115e22d6554879114f922be08488b518ce25fc20a88af116621bc42f85591c4a130a45ac1090f22347c4bf88b50fea064aa6ccc330f22330aa6bc78d0f2a531c61a8a7f18d21054084862d12fe22bc44a886f0c961d7c2ac54d58bc237ba372c4f10dc9534e2a481830bb153460fd8ec8a99f13c425854cd882a479aa41c77506163b8aa2cc40328b13b662f3817b2905128627e86e882eb0f0c0ba807d09421794a2a81811db1531618583e5076d3b661e185231bde1c641db8df11db252be16b86fc9db337c476c80bea8df528c13f4def8eea37baa2dd3d309e213829bec07d0046047ca2d4dfb81760fba350c5ef086a37ea0bac1750d4217cc1e5809726fa5284a60922d298a06c29bec3cb0be61dd413487810e6247249be9206a40b29ec3c8878d18b929ee62f87951a251a86a37946528de1a8412e848b28f229ec3cb878f18be29fc9028bde94f752bc3c88bdb18b6481453d54af954e34449028c0ca8df52bc350c6a128dd532ea65878f0f1a33a2a65cceb0f2633b2a37c3c30eea17ac4a8930f99c61e44a374ce3988a1e5467646a187861dd435094b123911a861e1877504ba122ca6585eb0a4625443c086270e66163c97486a10f221e546898d1f19c62aa2350d30f0f1a29f462e81090d414c3e53f8c5f18d2338e084853519c625fa974d2e90f224c3a350c5350aa621c4435889d24021a843c185c4a9971dd42f58951298f531ca64c79528ad) (q (ReplayFast.packedGroup 6 0x59862f984deacbf179c2eb565d879618cc39987710d6a13f432b83fd2cba4e54257565d87961dc48be565b978e0f4460656598a921762b2bc73d19f156a611d82531e71529658383db161d51561be95a896eb0f2c31982710d6252940bd85e728aa0eec16b81d316e95296abf863304e21ac435a84fd294a12bab2ac3cb0ee256421bec38d06f9593eb278c4299fb33f42c98cfd0b42279ab29c2c505e5594616582f2ac87590c3cb87911479590e4f8878f13e958e62cd8a1699fb30dc2cd89e4991f590cb1c859f0b2a323a571cae3236933a66748a3b0b2a33f2b27cc510b2a27cab26c4dd15c7367424f91c2934f2b8c2ce85a1134d2b8e57185a31351592e2ce85a314195926b2487910f1e2b72b24cb030f2e2b8226ccea909b1591e3aa8672ac87332450c8599191558e650085911445588e1a791c8ac1b4f1c18d55e58716274aac8c5ed0f014c96316932489b317b4213851f105615bc29e85ed0c4e069c8e184d89ccf097473355758eea17b4aba55138de61e92a73d5e50a5533de3a18cf6a9272cac1c889c49d473a8c2ee52dfac064ba28dec79116d1399e24586a29c0b02bc05683ee997b0fec22b4c298c5a1a72047c08f0c8f0f1439a85ed0eea1e020b9c8cb0ec5023e047875b25d205cc18583050e320bec047862d2a261e549b38cbd1c0a30a429a864715722e140fe960c98532b545c58c2903fa399a702cb21160e2c6c29a874125bd32f638c93671c0905ce047875b25d2023c3ca808f02e61e345704173997a023ca8991bd29ce1d6c2f683c50f1a4814a63949303fa4d9c291963910ae103420984d718460604ac88173258d46f63ca873726ce0f148de94938eb61e349029493186946f68de878d18a630d4299868f2bb9544ea80808ea38f0b241f746478c5a191a686c2fd2be132f68e2808e95fb1d5c339408f811e590c57e4bc3882a588a57ec71926ce0c2c1828e05238e531c57e92052c7a07f442b841529b12bf657e8cbd1a1a2f0c63a84152a25591608289f2ac870c2c18287212b830e6c9054e05860a0c4c39685ed078a05ec70285dd0c0e5702b20c105267d544ea899253a53a4fba307cca50f22307a047c08f069e4ba4047860f069e59048de83c524a64814a49879118655906047963f869e4c3a8dec6052379183e047834f25d2183cb1ecadf0f222c12307c60f261e47249b3877511a258e490294c703fa564442b84132b7f329c3c88c2090af215c9f75591878a16c4713819d116151362378d3e9c070e6c970408f811e58ac70152539a26524c6614e03878a4c3c701920525d2524ca6c4e03a5d20f140bd91d71c063a94a269253261d51361e285ed02f656fcab75253878a05ec1dc91d7059e55bc00988b12b221cdc19a835924a614c41e285ed02f6513407f825d0aa621c444e897f091650cc3038de89c0717b405d86091c0650caacdc7532a1d47e620a85330aa221c444881f92851023eb15808e82e70f140b991f8811f0f143ba959b2392148c9b388d129ce58e40479205298e1e4456f8c510bee06740fe959111620ee471481d3237558eeadc829097531d143a38ba8ab371dd458291c911a22da40fe94e72c721dd44689367033a566ab1cc523236a060427d8d9cab372da4676959b078a22c4ab78013147e04940828da4a9cf17b41e2817b29ce0ee48eb81d70c0e18248c55637a6362192b1acd092c671d3ca875631878a58be2f68950ac5b02c4309562b878a17b43ba8950ac531e443cb8d10ac4f317cb12c78f18b5588e2098c80ac3f104cb0f56218822587e3488fb4ac3b14d429b8cc88a4b149428a80beac2717c42b4521783c6485a307c3c50eea05ec2a096130c1e55bc8eb87590e6e07bab01d603063553860fe94e12361586e3aa872f281318eca0446478e82191ab0cd5710045183e3079612ac2f10842b654d5809610fc0108210a33f1d54a0546118e1a171a307d59b078a05ec2a091bd0bce0ee4ab785dd0c22183c1f18013004212c4a6a919eac270f140bd9613237958561c28c7cab53563cad483911655584e3088ea4ac2316b4720560f8a863b8ab06c415285252ac9f7560b8d12285a323c2fd06f21e7c387864711920c6c3248762ac130e8c3ec52a18a6a4a82af2d5e523615716ae28818ac0f0bf41bb951cac0b52aca1452a1820a167c9505603a59a46c242bd4ab23611ea63d488968bf7059c42b85faaa6b0414a9a559b878a0074acd56018b5e3902affc3132add24d60238934abfb07ec55a55fb882632baafcc7530732482aafbc14720cd56561c29594abeb18b434f449383fa0a3c2498322a4a71dd4929956eabe70a3cadcc815114152deadc942c918352dc46055f183fa4bc2af7c21b287557b610d8664abd7004c00e8124a6bf13f49af93d2a6a34d4434e55e98aae52ac99655e78cf23b22261c491098554de0fe952aa927124420a93ef292621c40b0889d2a6e475aaf2d201112d578e6a0845aabc310549f795dfa956194aaeec41525b956fe009801d2b7d576e1d18336abb3010409255d7820a4a7aaeac65700960832ae9c5330e1d57461e7943eab9f150c8c255cd81ee050aae5c4fb26e957262a1872eab8f122c20684d6ab8b48042e355c3822e082c19d55c189620054adfc1252899550617e81f72a8156f6a2695bb808a06c2adcc1c51d4b475c75283b8aa3b) (ReplayFast.packedGroup 6 0x1493e96cd00ae2bc267bc7332aea079467b87398e722fc663e8b0516d2303cb4d82dd03ee2fc4b5347398f2a59e439c4cf783ca17b43998cf72cde0f2408d95912dda1c943b984b5284a18940c69227000959be0f287332aea59663c695d3acde4ba4a63879118de2f7431786c3282b097cb538b3f967e1a7a67bd6f1282a079439987732b220f24a798d612aea1e3467b92e9298e4c3c3c88c6f17ba314431782ff2ba52bc6578879aa82b5bc40f292530e6655d43c696e70792564400296cd2d19494e9ba953f2d55235639995910e46196caba88d52d7e5644b6f86fc91a7148c21991a883cb494c0f287330ee256441e483a5177610e446991d3194e349ca0a86871ec5234e0f288d325331e54b3c48d383ca1ccc3b8959107920f14469525383ca1ccc3b8959107920f142c092990a4646a48da840d0952494c6768b0516d2303c68981f72d7559169998de8a4a71e54622965924a6317a94cc7330ee25b1cac85255874a42a2469c7950e7331c4b2c873d1046234c3b141e58bda1604b2281e50a4610cc27041e5ac8a1b9439987712b220f241e2878d1bae07943c88c210d0e31ba0f2c53b0ee21cccaae820d23961ce4319933b0d621ae40f281f5298e1e446378bdd25324c743c383db103e20645ca889310ee4d1492a8c50a5334c7440c882d11b64a644ee816104ba504c35885f50d721e2a372c7330ee256441e483c50c661b9432c56458c661604b77865b2c8a5bce29191a8ac8b1ccc3b8959103ea5914b78c78d0f22310c610840f186559161e4878d298e4c3c3c89644adcf531c3c88adf18862f74b7396bb18b95bbe20687330ee256441e494c7261e1e343c88adf2dce5916b229470addb1094b75c53d0ad92aee2488abaadd31b4435856bfad9a00143c046e5ad7e478c37254958eaa5252b2fc633274e1b44b2f86b1100a59cab73c1f716555b7e91896deab4301f4ad056e583a60ee2b71c3c902ee04440d856e18ee65b8255bc3d707aa2adab70d67f26895b7e3cd8af100095b7605580b505dd5b6e1e88b0cace7591c3eb5659965a2b840fb967282f305e4b2c53458a824d12b6cd64708a55b5e16282cb0d615b563b887330f025b1e1e296c71bad5b4e0e48140ada30d641dc56cf85ba096a919c04b246610f2b66d27d19f55b2e9b88bae93b700cc4ed4ed983c609f2372d65f0dca3b621c6c78d0719575639581e52ba95b2618283368dcb1b4c3728e10a7f74fec0a981491e2d5b1e3198e712cbd5b160e5922c9b7b00746de56c38096195aad0c3fd00450e361c695a0a5430bfc95056c181ca04c2b5fc6330d621ad43698ed99db212bab5ec2cf04fd5aee929931cad734f5400256b7881212baae7c56d25821c7c396853f22ea078488ac36b06ce073c0a04b7f86364c7417e8b7e9cef1cccb2e87332d3a573a3e0cf61222a08e487045818b024d5c39987c12d6e0f24ac887272b8639dc2f681d7013a135c3d1c48b0f4558b6056962cad6f160439996b70cb61c8c4634cf7a84633dab5bc7c10b02010c10686370cad5ad61d287b69cef148c73b569f87925a7ab59c2d3044d5ac616b86e8ad5f13fc22a417182e2070c07e569bad362c12b56cc0f07a22f22b2fc6331c221ad40f19696acbb0c0c9a248c391860d923e0c581262a1ccc1e580970f8217b4ac887710e461dcc32d84b50542235468386fc99e3179c2a481791d46179cb2f85d9096205e48e64b63ac3a33c466747c1812e0f2c2c0931526ae1ccc31a865b040e0a6c150965d0bda56443b98799074a1edcb0a96ab11aa1f043e3869b0f1a2d8ab55c6e526e939d639995748b0301dc73a93a70b020a8437d93092aa959c6b389034ad3f4614b4196aaad0f1d5cb3f872eacd359a4b4345818b025a7c38056ab82220cda5b6c3d516d95aa6014805eace72cb498e8bdeab131e54b39556d97be097c63b538bab123ca49c5909c96c755b45b156a783ee4c72b52cc4307aa2fcab51c36b2d4303dc3975227a44e1bf2b4dcd2d04be303a73ace750b025a6cb4fc0d326660bbab4ec75929295a6e73a85810e015a6632c872b06695a5e35a86d504ed5a5632c872b0c6a18dc19d96938222008ab47c3a306695a0e1838309004559fe186969291ab5a2c3c04581808a23522bcc5810af21cbaa49d6150f1a524ab37c79115bd5626b41966e9ceb59fc14d82a10caa5a3c73a965d0dca5622b2ed65d0d6145b68b8914b0f1245b2b49c30f00455a4616a8226ad1f1ccc1e5967f05425a36ac886fb2d17489c0025097a216452c1d49096ad131edc3c0568797ba0f6c5ca567f808a025cb3f5685867a0cec18183a2a9bb4c1c19d830700452e465c886c3171d2c9ea6e8b26ad0709141178f38ad03046c19e567f87961ccc32c87230c6a351421e564fa3461d4c1cd4cfd99fa593ab3ecf63222e08e4872567b8eb21514187872eacf331c43438c22acef025c96d5615acf259dcb0a8b68acf327d463e838f165959de1c495a096e70f541eb8b72ace359c4838567587a2277ab39c9f5020a3112b38c1471ed159be868938b1e9d59b6024843d024a0c0c2005493a9260e141c589f293a759b41bd839113a559b65ca837f13e559ae5e783db170d59a61eb83d516fd47668ec825504a208fc79b566781de03c439756658ee21e025d4c73b1751598e1878366ab5356a486882411e9d))) (q (ReplayFast.packedGroup 6 0x428412290d6af075a141d25781888616dc21f577f8f022544bbec737074936660f08d98819f00e4067577bad720ff400247a98a6a18b420a864b09221ea2bbcd2c10bd216acbbbc0490acd0eb61ed830107595ba631c96e8aeeb17c42b654418a72510269bc5231a6d5dce3688d80aee31cdc19b87790e5d5dbe3c689f4aedb1e3c51f570198e22f5c1ed8b8ea22f1d2c10d9700a15313cc22c425184a242a4bb69117045e4392854d0a9048e08d486850a9a15208ec84e4251aede0944125823f21355dbebb682310486435a9c5d1d927155db685890a1046e42eabb5c5ef0add5da6208864aaecf037c31357658b7247ea68dc9791a2b00540324b0b9a2a346a55ec1f703f22d6a555caab161607dc55e4aab83f607e45554d158d0a1a3c3498d149a375d9468d86811a2d5d9633d868b1a455d8e3488d1a805700ac02f48b7866222dabb0c22b044e0d74911575f803610fabaec02701095d6e0748130aeb303a40b5575783de09dabaac1cb076a354aba9c4fb26d55d462e08186ae9f10fc00f811eae9b517c301574b88ee501aba4c02700bd5d1e04189aeae870044ba143af86020ebaba2c1d102895d0e00f843eae83212c3de448781b6121a166c3cb2c5d07a60f482cd04495cfe06c82c705ed5b4e07996d2ae7b00ec092573b89f2100c22d52d381c24b4ab9cc3fd2b6d1b3e27786ceae6f12a46db573581d6050ab99c2d504554e960e78144842f04149d242158096085c10a573189ca1432b97c3c106755cb62f4852928895cae0818558ae53046c768440b8e5217642ee840b2b6d546ea8d8558ae4f13ec25757258e5a1c842c653e98e6e4fa2b91c5ef09c15c8631c8672ae3f45d42b3571d8da61ac2b8dc77f0ad15c662908df126024edc04b83cb08560abc0f18022ae2f012cad0449d8382061201bc0cd093900361fc803700195c560d18186ae27488c114571183d6116caf1802106ba08a2b87c1bd0ae65b025ecc467097e2f62b86c0f327d91f3601487ccae17035427884cb0136005425757098c72376ab83c6771d915c16395871d06d51e7e17f879eae073b1c333570186020f441a44dd38786374ab7fd3df0cb55bf66ed82712ad55bee2169314a307460c6ce56f98cde5a42a44c5eb2911598604b9660ab870f24ae154a98d5652a2a00c3c3280100c6062803096ff17845bf41798bce05e2b64c3c12d913a7e2f18e9eadef03aca3056f5a3ba00128f0c02123c1509e0819426805b118c016805eade301248f28120addf040499456e780760192b6fc8990ca55b560849328ad8f0f1c3c056bf809210f28f9d21d23e64ca2906c5350206154c906921ca6970b2c91e506da6961be27b0d3fb205e3d840a3906cad775b5c17956b580ee01f426f56ad82765abc2c6569f82760daab4ec2d70df55a6eb3f969c8fcf1f9c9548136819f033c04e568d8c6a109432b47398e72310a60ecc1b0d863072b44c0b5004557263c8895892bb1e344ae55558e561c741b4495d8f2a257273ac5350aad27261ea89c88b03074c1f641e58b0207941e59555040e39d4ae45679838a4a32aaad4932aa959bea3486730da21b6413f5555874a07941e585810e6617b4aaa95c90412474cb44565f838248b2b2cc0490249595e187922cac9b5ab463e55d5a1b208cc7ad55d3a6ea0012ae4c2ad0cb2528c31988d2aaab17b40f287331bdd53ce31b8658a8471d64ae45253a846595a469c2ad055e0bac13f46e584165a7a0f2c58103ca0dc437283c90e6655d4ac887710e4e1dccae18337066a474c088820311a600148c192532b4246a2919c3970702272a67bc39713e91ce6610859118a11b96a4981e58bda07942c786e5262a4e9c02592330e720f24101811b0ad2565c8ba47398dca4c549198425274e012c31881e50b1e1ccc6de820d2baa00640f087390ef233dcac1871f03525092919c6e5262a4e9c0f2858f0bda1604399923307924c549d3804b0e6653cc4ba53e986063b8a919c58f2466148ca79870126661de40ea917e8dcb1b941e481e50b1e17b42c0873327d253ceac885230ee21dccb268626a7d31b941e487332aea56443b887270ee6570c92991d317e30014469d6cd15e11b962c094f311a61ccc0f2858f29e61ce49f495750dca574c5f854f383ca163c2f694f30a464af431381d703aa46eaa79d3e90e6655d42f694f32daa2fc2a79d3e90e6655d42f696d52ba54fa60f2878d0f2a308c2d189f48dcb1b940d48e5ea44f1b54b6b86fca33f1b54358428b84be0a2a39cd5910e721c9475f5133833e2dfe3028eb68e73019cb5a41e58b02079429192bd236a4ccc9f48de883cb079498a87332aea597c39c83c92b221dcc9298067000a1f14b6688d58c4a1c0239cc1e5274e4c5402586310e6655d4b2f85ed29e648cc6de820d2baa109400c81e10e721de467b95830e3e23540cf85dc95771e343ca89f491ab07943189315274e48cc212804b041a07843998dbd2baa006439c877919ee560c3ab839d2aea597ca7981f511aa147491896d90dee2aec5f892e9240a1e5461a95a9092244ca55dc505081a1e349749205298e1e445bf8c331576207a67bc539233d235637c86d72c891ce6ac8871b2612555433941e58e6655d42c081e511aa148c8d491b508464fa49ea88d12cb21ce246ac1e50e6655d42f68cf7079256443b9925311aa) (q (ReplayFast.packedGroup 6 0x5f9cbfa845d010a0a84b908e1b049a3552042d7e72fe60bac9a8866109e60cfcbfa845d010a501c3eb84531b123abc6ee8e992fd90216012847103660cfcbfa967d08ba15c409e97eb1bb2021409a4ddd804a11c417593510cc213ccbfa967d08ba0bb45f381cb2fd637640428ddd107237e274cc293004a11c417586f72fea1174399873505023a64bf48eba9d33009c061804f26a219840d987330e6a13b474c8081097210ecbd34e998e321cc439b82c31d323a84a03857f1d8b0e947274025afce5fd4b3e845d0e661c543be873505d60a0475c8ecf1aca5fbc21d8cc92e421bdc02784b90992004c00780250096365c7708ec50d5e198415680c309da09fc0d9808107ca0b0c75357f58e621cdc1d297f508d21cc439b94931d255fd6bf397f38e621cdc1d294931a995fc62659458afdf1cc439b839d28aa3a4abf6c021002a4a5a6eec1b301760fec6648453009601242b896c1049a36926ecc7330e6a3774bf48dd8afd71cc439b97ed074a524c6ea4085850211743ea92e3010a5faabf6c7310e6e05341d28e8b0c4a3a22bf5c7330e6a3ae421d972109720f846cb4085acfa117414080852fd60a84b9097a7849a386a042c4710faa4b8c39987310e6a1cdc0618027010a063c12a86910d2e09345ad8cd72f4e51c2bf5c7330e6a36246c797e98a4610eabf3c45d05da01a2b3ec45d2cfa118423197bf9ce23592b3ec45d2cfa4d5cb908eb908de3552b90c045199159f628286f908ba1dec39987190efa1cd439b82ed05d65c8421d967d09ba0ab435583fd09fa4f2c22080132f7e09fab37c6ab0e2a1c4438c877d0e6e14041fd8cc9017e4dcc009966f2f7f5b940c0572188ba3ae423780691aa959f63bd87330e6a10ec02584dd07fa1102a9dc74f0da25c829d0cf29217643941198f629e534e8412082351e514e8684e824d1e71092e12590a104aa3c8a125c24904963d0a1dec3bd03960eda9c8d1d92b5259f24e4c9c91395435ea4c953b14b1406e2438b32a02308d41208f329dfb4e4477e8f090472406a77ed01104763bf2599d0d716665efc9d057e5844e0dbabf1c9910f22267a5b6c3d716d92fe65d38bf507a231125d5cbf917560f446294b33a1ae091c12682351e6d2c66599879116315f86b6b86d50df55f7e501879113c15f7606c806a9ce3036403445cf9ce210ea266c4cd0b9e5d4abedc01300421102becc5392acd565e08d83c90be2565abebc5330b26154abeac5350206154abe9c42d1d5a4b5abe8c5ef08665ad2be7c42d28812d9603b807b16c95f36007801904255f1e2db9424a6a32574be345c589224d442e250118482094c80857cb8e9e5412be4c287050a401abe3c0b7003657241a784532c66116abe2c2250ce55f0e57f86b2af8301dc03d82aaaf7f0904129824d21353c9631291fa9ddb3c94bdf8ee705063bb2bdfc285050e3c9aae4d5c913114e869d08f229e6b3cd434d8f44af7b158c2204f4780f601e41e183ba9cb701ec03c83c11cb53c967758f2505123d1abddc0b7016a1f8c37457b99d2e341c26e53df8bde10cc9ef8e34af6f0f0c14b82c923ae072c05f57b58c66007c13883131bb629141de84fd030612babd9c07b00fa2912bd8c27107865004bd7c2ad01a6026abd6c7d92d92011cbcf577f8f26313abb6c41526595c6614895b90ca124b627e892cab630e2c50c55898f2228faa31c46908de5eb475953cd81ae015a986c4632f5d28ee2d886050c4d288e07281bd026128763c68c5293074f34339413381ca04ca454c04b13061102263c4c7261a194a3d3c70b06351c4e3d388a882af1c4c50e81570e621cdc46fc3a51d251c4e398873728c6288ca4987310e6e271439a8a19021226742a788df0b1e1cdc39889c50e6628bc0fd95891476075438955898e625db2389c77b0efa1c4cad8977f0e661cd439b8e831c26083ca1a804b0426008422197190881518e39b94630e6a1e34ac45257a4ae192abd7ceb92f5b012c66457ab899e110abd4c4d31b555e9e39987310e6e2d6c0848aa0805b032c01655b18ef6182c28e8626a33f1c548cf4e47807e2332664c7330e6a2332662ca95020a295a46fc0ff0ef61df439a873711bd321e3c88d0096971dec5a54a2da6961be250eca2d14392d2e2948e470d89287650e87310e6a33146644a1d8e661cc439b8a1d169604145114a1d8d1e168450e4a2d990e28b433d868f0d2256c422687310e6e28cc0828b5eab631cc439b95b116615e9636c86fa945b321c3998731145a167c2ce8a2e945b321c39987310e6e28b45ad8105145d28b664387330b4227fc64385a10d0a1ccc2268a2c91bf565c46f4c878e661cc439a97a519ae1a1434b8c86af4b1cc439a867b0d1e1a4466f844d1915321e3998735190e11346694cc58e661cd43478cc4af471d5c1b743b385fe097c1d957a18c721ac2bcfc27104ea0842af6c74b2bd95e76b99943d0df5351639a83cb1a895e6e0fd837505fa4bc2bccc57b0fad5e5e20485d327a55e56b338022af271cd41b3836b039e5a8c9a48140a81f36dca0785d692c3004c4b0579180820282bc7c30706695e3610393a6af1717bc2198566ad375a6c011534b8a064d2aa19c4a928655b960e696e4af131504b5b578784360c041a4578595b231ac12f8bd6a7371ccc46350d7a1ae4e6c79850d7a1ae08e411990b0a1af) (ReplayFast.packedGroup 6 0x20e4b748f950faa1f6c1d4928105ca4d940b793631f3e17049af8fa88d9b3e441268fa6825717a42b640599f4e070c7c68fa3029a3e6405c82411f2601647c6835b0afe3a1202cc14d1f3204ac7d1805100b207147cd82c3038e3e9427781c11f1e01c40d993a9107a3e9c0e28f9b0586071c7d2878909de02b405c8dd90d9a1bac37782f71f2d376605d80b91ada35ac32f822703d65d840f6857d1bb13abe3378e998a02116a747c1bb1c153a2e1e3921a9d0b089400e81429c8703741304d8f8dda144224cc4e507f2126249dc93b1f4e035c95991af00d23e44009847f048e5be46c78f969c630b1c8bf4e29890201a249dc93b1f25363e37c973e9277363c11a8fa6868b077c1a2821d843a499409b46f38de624ea70fc0f52d41385e06c80be9c1701cc15d92c89c0f10047b641d183a205026f5c1c522fd379e06686f50a213766396871f1ada35ac32f95e29bab13ecbcb4dcb88f601aa6ddc5d523b9369601f80d71245363e9598f9080c707140314c07866a486c601c04702410e261c48c03071e0e1c6194c0396360e5459b4c01988a2f7c62f920d14fd2dde6008c6695b75c0460383d1177d2b2e5dc8c6907a2300a560cac1171a0f6c5ea4ac187ae0f545bb4ab9ae020f5c1ea8b788afb15f42bb872e956f2adc55c8ac107b62b8255bcab7157e0f4456545898b06162491149c98d4e59d44fa46a793922752031c2d50cde2b6cb9d85010dd21a9c6c780631b4a08aa6d9d6692c99369639b965d0aee160ca8c97889b37231c04c4d93815a01826c7c0b315b6100c337973b05aa08ac09e96f900262abc74b834307490ef61e183bc9b17362c14382831f5d362e7d5828520ad36266218a7d02122caa6b8d0d714352abeb3f8e4e948f04f4520c7590b19262e4c58aaf148e04145204aaf8202040c557498b9352262c08489a0937714dc2e24389941626ec1c489e299533e7481d4b35966a410425f8fa0966b130425d8f9e95b70b5433785012df207b435a86e890a706348bf4025804a5fcc398873710a60e74a2a9389256605a4bf782351c75214e3988737074a35c43bd87330e6a1cdc0978db302c6384c6c48e8b090a121c0c4885315b63a4c74484e10c9213046548a07020a2cd26c4cd71025e36cc6ec81570ae2518438887191baa0da42b981c51d1e13fc7574d719bb235c26c2d187002a4b4a6bdc5011af5360e399873703c2084a6bdd6f90cde008422d4d718e6a1cdcb9e4865802a1152097c7310e6e524a042c4150a6657a2012c0250e621cdc1d29493049a3a4a012c025025e021442941758096110a042c085025e05a414997ed0e661cdcbe68dd905da0bac14086eb10ca05d42608adb8e621cdc6c4417581961cc439a873715b60f843de83a52926464c0ba486581961ccc39887350e6e012c22184b915b60f843de83a5292659640bace9910d2051c2868dd509c60982042c12f02d20a4cbf68dd90e661cd4140886502ea0214025845d088612e42908d8f0cc3030c56d4175804a04bc0b482932fda1ccc39b97cd0ef61c5438b82eb02ea363c37b86b11ae2362c27893d30cc207040e385d89ae31bdc6cd82930e2a1ac46bd87330e6e5f34175869b0cc2366c3bd8717038207140e38d710bb236146c987890b86343a0bacdd902d2219414080c302ea2b6a432c7310e6a1cdc1d2949323263a6474481550c4a3a2a0bac12f02ea214e3988737074a524c6c14175897204bc0b482932fda37643988737050221940ba8853097e36261d294931d05214e3988737074a524c74241758ef61cc439a87370e2e56dc25a94cf10a605d42ec818f1aba22ec6dd8153074a3a22432c2930e2a5ba4358926b0dee390c1208ece90a712c4adb84b5017605d40c285d882d31cc439b83a52926384a097c2a110a604bc22e84632e42386a097c8531bce0a8414b8e0b00e60bb41758865031e06740d38deb1b4a00a4073850500ee013c37c8e2d0a024d2c6c48cef04c248fc71487ab0366372c70b84e70fa6001c4288169028e0f64097486590a6379c15082971c1601cc03b804f1bb21cd439b82eb0dd652cc6d280291d76004c04a80451c362194280934b2df238b46778e291c0e36240d984e70572490a432ce0b0e2a1ac4718945909d2387c1fc88649d770a84176809b1c5a214c2828de7054201dc6ec86eb1d761be4273934b1c5152ce02081269d771cd439b84b9012e143409388671b4a1ebc0148d889d67011439987351d75219625d8eb30d36219498d849890a70a8414b871505d6388c37b86b11c620a8414b8e0b00ee1dec38c877d0e2e214a6f3c2a1052e382c03b877b0e2a1c643be871705d6032c71186f70d6238c4429c4f30cc25fc4429923f03820ef470f85d71c52385c6f38deaa8c701240934ebb87fa5eaa759c4bb2e613abe399877d0e6e0bb46f893cb00ee5f341564ea18e621cdc1ce94551d153a663988737074a524c6d94dd99bb21cdc39994350e620e94a498e93049a384a6fcc0cb08da14446eed38100bd376600882ed00c25fca6c4c7310e6e017c0a9824d2965332699c850c810b1ccc3be8735055a5fb4aa14025afea117438a87110e621cdc17580250dee02141ce94551d0633248c780132f89009601293512fce5fd4b3e845d0ef61ccc3be873505da0bac37c8d5b1d66518c21d9721055a59bc26e4085804a)))) (q (q (ReplayFast.packedGroup 6 0x35745bf46cd8e421c64393872d0d995e9ebd385dcb04b03e40c545758a6e17dc2ba474d97521d345e4581581be6052becc7352fb1445e1bd9116806f13a401b4cf1803a33c2899c5ed226513662db84d8a48b08e492257a989761262bbcc7153049568e14b95a2a42f0a6c90b4f97878e3e5ab0bc5ef2c2d5d263b882ccae1f030cba456a382965c3a647c75b191d37ce2f18df2ac9b069cb26547d833651f2923c5392ef107260e49246acdb037c9a8981481ab0354bd451e180364782ae7c5e92b9d47968f2966cad2b0f24b4a565d861e5a8a678c01119e1491616d9244a68b1cdcb2e52538ee64d12647c73b24a527ee4fd8c8eaae30c34ab856eb87f65baaa03c7d7280e1372a27c6af0d6a1404a27582d81a236aa9f8c0d127e160ae27c8e970fae15dc33896d8a433011c90c575b836a5d6abaec2852eb914be278852ea317072c8c551c38baa470ac14c2d10d56373aa17c71f285d4afe0df8789257d609e2f485b90c4d609638e872b0e46533ac11c11902265022948c3fb2521235e2d788d6a6834d0438f921e8ccf086c33357878e965e1ac10c5f12881607e2478290b03b2494244581b879625420f9c22103e50d2e180834ab0331f5c26b55ad8a7256b2c0bc62b2bd9605627b8bf6b02756b475f5811882a4a4ca664ec18e6a3b02949d29310e155763b9853b2aba257ac07c333024534a608485589a4704240c94d219a26059455446bd8d7a348c3618d288d7b1af435f8d20b01b349c69786bb1a59602e2f284a50846137ac04c8c3027d601e622810914fd60160fb81f916b1600e31c863d04fd5ef629485beac970f1c1039684990b1ad435782d10dcd27ee4fd85972c9527ee4fd859b0b4232124fdc9f90b2627ea516ca2d0e0141562f785669f5b0124bde4d8ba0aa362c7d6555f8a76238c3b98735258216ac3028b7f1ac25de407683fd117e289c6b3830b2abe3a5aad6d5ad0c4d559e3189566824b01242b191e5024954a60fd952925356006abb8322afff0da41b582d31f195ff633d90eaaff704b48384ddf87322fea3b5c16507a248746ef83ae8abf1c7c392855d0abe2544197876aaff316e48d157f78c564b2246bc5391c82159c02488d69cef0c0c73b57f58ffa0962ba0c033082e5d0404357f383fa226440d87a70c995fc67cc87292e6d5fbe77c8672a7b7125435a424b84964f6abf6c3970d1e0e044e757eb8042560ab58c5032cca5ac2bf3c72b061e0c3497e8656af8b04040828a70ac1b0bfcb0657ab885219729d8c67727615e9e0c2818b039a175abcbcf71097a3dba839cfb120e55cfe1e4962ea0c70124a5e8440a0ab01fc6c590550512418ab98cd4108a55cbe009801d02412eb60578bacae2b045c0889408ae030cc48c956c781a2027aa38c10928e15a861e883db18451f3607387ccacfb011c02181b0aceb1054af44713af0e1c4caf6561986064fa4b0c566f9bee081c32d54dd878e081ca6e565781da061aa3ec0ed28f95936068963b8082026aaa9c3992435533e6a08456a8071cdcb4196b90e5d4fee5b98b88a7431ad415684fd26d9092e9d0823f04954f6e9d0824b047a08c479853a9804209dc13e82d12805461e0fd918706454e6600e801104214d8eb1d864ca14709c41e182aca023554c12b4f459e8a43ec86582331f153d168088f45049a428a9afd1992ee54c16368970895931b545644ec39d861ff2969c3c72d060cea964c4150c954a56394820b0872196a21ac43527e549963689514a487045c19d521586060cd472782050276008a8c3d2cd0c9d45de0fd92f0a1ff0c0c3188e77274d429e3ad9204a0af1f6493e4e51878e3942820c4e109ba2d0e1fe93d295274f6c1db4a559526040c0828a5495272a4c0808b42938327045458101167927060818105149d26664cc89c09fef01f427d92149f273e4c7ec8fc905063f4a0a9c51f235105260a48ffb20d6054c78a414982923c140a6902c829305240a38f5e9ec30c2cb2b4f119ec205448208ff702aa3c42820c14f02963c027d7c71f0e5a0da27d5c0b9044d3ea629c978a9f4f04249c785589f4b1dcc2f28fa38e6e5b1a7d0c4272ed5378e1e48de29f3f1f3c086492b81d224aa1d6c25f07593e762c994cc9ba305846e84f9b84e21ad27ccc4a90d693e5e102811d06753be6395871d06cd05469fd815102b23be27cac4e7037e21425fbc2d725291fae267957a8fd303b4b8a46a78d4e27241eb83db13ad02a601d8bf68003139c06384bd0b8605ac3f587e901521eec24b8001010d3e4e7c990ff050e42c27c9c289050a429a7c8c6df0dce13f435a4d81894636027c7c29305e13b96182972e9c630784703493b87f6114a02cc93b1dca3e9c1298f9700b23e9a297c4c90a5d35b616282f69ad70b149cc42b385960aca02cc93b1dca01646b68d6b048238c47c94f8da446089a7b6c6330cb51f6e07087da9d770b54337822d08b60cfc2b881369d0b0e9c9b24dd9a7a612c42f285d88ce319ac338872e907b13a416192c89073139428547db85964c121aec0db00d101661ae8fa700b209047c946cd83de09fa1aec93b1dc90b9624093f500c9016649d8ee505ca01647d486cd03c25be2172cfa71dca06cc05680b91ada35ac0e3824d04aa094c7d28f911f323e5c91d923706b60d541a9833f06ba3e347cd81c123fa3e3c8bb82f70526) (q (ReplayFast.packedGroup 6 0x1e345ef42a58f22348209bc0811265034603885c309d617ea040d843010229fa053c75925122aba040c3db14b900367d383cb078e0f0c3bf877d0ef20a041ca800d248e4b0408f9573003a005c07580ef01da029c82880d100a21dac92385390c4e4244306860b175a4c0c67783ed247a030406b8fbd2112421478f82b50376009c040908f26d612e4573940d213219b422a40a787960a041e38fa7072a00349608bad0efe04dc923811f01d60344313860b0c1a33bc1e183ed003a55cc00b930301ae48f4077876b0a7228b40538345057636749b58ae708aa0f0c3bc97d930065e82053c0c10ef2122c0538edd15fe1b9c35497d8814f122c1d48071014e3fb47db8ef51fe63f5c7f18be900a211bc8cd40a7854a029c6bc83d3097a0f843de88690a16143c23786c122e10f4e8a282b522450aee8908f7b04a6458a152c3a90576139415243a9836e06d483842a5a0f63dfc0da82a4868b1df43bc866d0dcd0aee03882a51efe3c5c7aa8f85097a014437a87a4854b013c01380812246094c8b340d18c3a2712006c00d0b160342099c9c1141e04244de40d187860f2c006860d01a249f40ec40d187863e9c1e5800d0c1a49bc30583c7024604dc51f8395050218740ec80c101ae034406e9287054a409c783813304724062152c2a507aa0aec080983685772c844db920d16390a961a29835136904ce3be877920063ff481390451e0e01640db8051056a009c0409043026650341f0904d0f724aa42c484031d7504ce25c84c126d640f2040c4bd010100361e383cb024604dc51f83951f4e15c41e1877f0efa1de4a3d862717e62eb405d81c3038a0aec1fa8071026641c4943805101d25d6cb85829d054a03548e89143220a42fc89f81dd001904ce3bc877d07860e5409b947b0efe189c1e58bad17e602ec0e181c5078e3e9c51f82bb07ea46ccb9281230d4e0cfc3ac836f28460f4c099916f209206447f8970b053a458435791090d362662099cfa70ae20f2c3c4904d2102064407281331fea1f54b85829d2502459488683a926c90fd68d99725212a42243c486a721321d641b7942307a719bc22a85290dcd0aee09182bb20060404081874885771dfc5f981c3038a06cc31381230ae20aec0b289c1206a1e1c82442bb868a40d47fe82bb01d22f4c0b783d70fcd0d16080810316210aee8248ffd0f12170c8269043295246648ee84a72e16407c28f97b90576197c3378345203104de51f83951f4e15c41e583c707861dfc3bc83d307ea51ec3138bf30366070c0e297252366207408089c50246300480190351ffa412430883d102ca04dc44085fc903b28ac4ef816521122724727934906e2264450d476b8a723afa040c4e501010fd651f8fa707860f1c1e5839507a618340ec80d701a203741fa8bdf0c231e541a78c0e8327064c3f887ed103a4804308831c87eb18345d683ed24de0fd462f89f502ca04046008f1f0326400c92387f123b62074828814d26510fd63b58123308e4a1c1fa90268ed71dac84481650f2a0d3c689476ba58203fc3b58b1791f248123b5c2ff02ca487484287f107e651fa1e9ca3f072a3e9c2b883cb078e0f0c8c885f50c1a182c9378b2d16ae246c4e38b17123248340b28b47248e4b045d6861d03b2047c07f91db247a0fb484880c101c61dac90e9051210a42243f682b507a6480497984e50b91464651f83951f4e0f2c1e383c30efe1de4a3d8bf303860714b9291b3165a2d5c4e38b17241a05945a3908926925b6a51fc3cb078e28fca7e4bf3aece076251fc3c31f4e0f2c1e38a3f14c71e343c8834f14f928febf18a9f14d629fc1c38991152e23e445a49c58a72464475f4991a1ae298a1cac9910f2226442d585b31f4e0f1c1e18395138a2fcc3ca8a3f181e48346894bf397e61e5450c4bf3870e04043ca8bf323e6333a4e2d54f138a1e5458a49c58f2a2d5490689c4872b26442d983cb078e0e543ca8a56872b0f1c2d983cb072a26442d58fa707864c9c3ca8a94a64f4c9c3ca8a9ca64f4c9c3ca8a68a64f298c950c7951989298e9c79210932316ac2d885b31f4e0f2c1e383c3264e53dc53a839514e2298c5258991254229b2a7bc5b3298e16ac2d9930f0b66481408485b3242221d44118bdf2c2a4ca2993c3cb078e0a0445a930f298e48143c681090a6a4694908816510d6480441685c70f0e4c827d3c3cb078e0f0c140983316fe1814a7b947b116a16c4a49984916fe0584302930f298e04247d38bdf2652348e41087f31a453e9ea63930f0b1e1dfc3c691a518423e9c2068413264e4c54633547b87961dfcbb3947aa9ef60cc1e394930f2a0f0cc248b7f02c20f2cc1983c7198a531c45a8791181e53dc9944cc5b09a331408181011689613650c899d02122712c25c52923916126c1792c0adb75b6c58b5847820235c2c18c77d0ef260c2c22c3d1075d610e1ea83d114c160ce1e583c30ea215045bf86050b6660cac20c72b2ffd45de17f91769d6f150475b498d855249c45994395931a610452b8395149561064c6838f070e29f2c1fc48709c160f66f886fab07730f43618c3eb0731df43bc867106dd60de08489e4b06b60d45338105131d60d6084810113b13ade75b85d6b067359c2c658318ce20daa94ec095023d0afe15f82bb21993ade2a08eb71ace22fa565d29d06412b065608acab05f) (ReplayFast.packedGroup 6 0x46f608d8de30e5a5dd28dbc11b1bc61cb42b451a5845e3d4a8a2d1450675466e2d0810314b9464616d8083052145ce3a79764a2df19ec9d751658cf64eca8b0c59523cd45163969424a2871784b324e538bc6394a89dd5f7204d4486bb285b90e3e509288bc3a5221b566c1cd5109878a4efa882c72d0ad9435e08d90788f4f226440d87a72535433e1e58097055d42fe08d83c92eea1cb419b4f27846e3c9a852c5290df942662f49444a12b17a43135091878245e268bc0492b75327e8488d170d22327a848c6870cf6326a847d0cf047a3d2a844c6af0d6a0b44bab50858cf645ca840d1fb20f71c7432d50798be215ba700c71d1c0141ce08197d6a0a34124114504d8e661dd4ac39496a09318dc0f08658a08b01e4a3950438ef6189a820c0ab00c9328e40a828a9933328c347941b0d2e3262651d0412ec6328a820c68b28353eee27c97890fad29263c68a489a534e9c2204acb9a5204245654a938baa2a4a7b0c06f00ea3eea2e9c5d309f65ada549cf61152648b281ec0b31cb60fb280fcb0305ba31ea801c3c3076d400634d97a89ffb1244aa64cbf997e1a2c65c4b0185ba0b9c580408989ca12f4285933901113fe62db8ff58bd215ba7f9d1750ad93fc61ed8bda9fdb508cb4d45498ee61cbc2a3c5490a8e008a7f1cfe3176e0e4c5c64fe387020dec6334fb388124fa27d8cfb120e63ecc260907899ff1e4467f4fd783c2076c1098fc7878e0cda7decc650d1e31e27dbc5030c250bd606e82f49f4f17842a087510c0a3dee1fa858c9e3f071c3134f178ac246da77ad13b28c6196a76ecf9b09fa376a75dc52d0df93a462b181229c07190413786b0996b0f0c13882aa95272a4c1df4cab900a492c1b345938b2658e263fc07b28a1231603888c494d715ccbad413798fe32ac2098cb4810304dc0408a6a9af342947e38285215d23f631581fb11f9248639a89209ae35abc8d94d2380a2014c8304d2180765e52600c1f92bf92fa62a0858c9387329c2c88d00933729544cd810913851bce27486f297935f2402c4b6b9a4e34bc33a8d1e968737fc1134b2b8afe518235ec6bd30192c46991825a95ff17ac291870109ba034c52345fd8bfa111497e4a6385ba07e49b14a5d882a535c9644a4789ba4ff426b438583f60e1433d9576947f55cca2e49c9a74e0a7c38049c5879622d24e0c0bb03b126f627e936a932319e43159768923714fc08f48fd8cf6193a1c2c38527692206c229285222d1f9e3bf90408f4b07349374749a902484cc22461196da2f921a2c18b01f6007c3ac982524de527405d81cb3072115215ac00f2ebd0a9627e8b42801b0f2c1e382b5068a00343ca82a487a713f425742a581fe4b04a63879119da0424554400d801a0ad41e983d106020d147d383cb078e18448de8373063a206441682a5075d18463ca82b4801b0ad4006834507531e443ca8bc8868b00341e38e0283271834523400d8f4a588c1d481930a52148c006858f0fc61d6415a83cb078e184429c924725821dacba783450b111846006858f07521f8c7d383c707a60ad41e596150f2a34846768aa90c222da20c9c00d0b1e588c1d487e307a63e9c1e583c707861dfc31385f50c1a26643a487a511021d6429c9247258203fc8ed844f307259fc47e897d0326246a3a4c7e329250ea64c887a50efe00342c783c7079604ec3a492c1027a2fcc1e98fa70fce0d3c1d447e7878e0f2c09d874925821f9a4c8d6230eb200342c789910c1a1dfc1e5800d0b1e588c5f981d90c3a02ac51649b59e06053c7fc499987da0b24a5747e7869e1f9a4c8c77f0c4e163429485431a0d24ce3bf84f3245122063f383a88d83089c93882c7055117f62fe8656875317d4b0a83a9133e2a5c2d08aa887531b045158a1b0752271a360c8810b42344c3608b6891032d1c0c98cd0903b435c6b88a9702022d1a3f3c2b507960f1c95043d3869e0f4a3d2c79105691d260919247023d17ee09d80fc87a70f0ca4582b5856a17ec3a487790efa0f1c1e583d3069e4b0492387a52b1d0ad63bc83c307a61d242fd881d0efa0f1c1e58fa7069e4b0407f924705020c7440c882d056a220453e87e718b9220618e88210fe61e3453f921d18bd207617d82fd05fe4d245b547e798fa059499096690f4b59ec08f460b84ba5ba22fdc34f072a17ec1e9834f0c1647222fdc3d3069e47241ca800d0b1e1c7496092470a7217ea305d2c1248e0f2c1e391db0e3a00342c7876b0a721634306860b231e37c43804749878e0d3c334d457165517eea0480eb0b1a18343058669307916263be8779274e18c4212966724310f4e1a783d287eb070c5f943d387a600342c783f50efe189c62185891826168c4f245898a52532a1e9c00d0b1e0fd43bf86271f4e0f2c1e383c305021624091947b17e6070c0e297250bf60d3cc2583d302ca509c7629455073e4002360c1650c23348cb6a45fd9bee082432e45898b1227a21fac00d1f4e0f2c1e383c3050217d41fa89e9187216262d0834f18b90fd6b1f83f514c629fa1fac3f50b1217ee4eb85a1069e46922c4c53502ca171c44587f5069e1e34662921c87eb14d44fa90d717be2cb42d0816518fa171c9708e9111090f4e53e859d14d90ea60b285352b8a4ca20c9c16503250e5693c8958868b1e544c442bb9f5e0b4ca1740a7816a59fc05342b5a34a))) (q (ReplayFast.packedGroup 6 0x48c80455b3ab661312a2ec60528b961463af9850af435e84153585182124a7ac27c40f026d6136b9b8e5e8daf1b5c37f584b884a0c1ca7e53fd8e6a4ff2c24c0ed1d490eb656b8c63075a2f52c23c0490241610e09180588d2f1a5ca284c918f223242bd3d4c728e222d2bd2c5e12f4d08961f897a504492b2e17f8acab07b1e44632512b887644aac1cd4090ce560de1e5958ab06b108c32b5299a4e24a62c19d6670241609604884dcb02703dc1b457e78a8a5ab291ac42524695e562198656aeef51646b049c193824712b70c0f12cb150460109410ad1b486c3bf8ff2aad718d431b94fcaa4f02e405682f2a9bb02f422d4e878e3a1cac39187290e665ffc07581410172073c7435411803e0054bf15299844e0b1c15352358c6210e4b5049c18d0a58e44e086c5246a0bb49a885fd29d25f9c3ad844b2f1a11341d28bf70271473e1e495908d0b1e3434291cea46b27046b8c6c50a522bfe99991fc958f1e54a089490938358e43ad935103ca2b1c2f4968d246a59fc94c844522ea537457f87010df20bb40329493074a27043db8ec11bfe5a446b854dda9fa53726b8d3511be20a7c6b88658a5332bfca935235802210e491a979495ff58e45638aff253148d6b46873326a2195c39487230e3a55aa57fc51d0a5a5a349a886310db202fc22981938a7216ac0c94ac7ac722bfc4e48ac7253135c677c81cf1ae12b1eb1c93150c620fec56349c98e66481c9e185eb0a46272491a84fd20da375c14f9664a46b148c8da968b054645e24e4c523240e1ccc98a93a70dae272421191792eee5ae257fc75b2c720794b708aff2531460e296851d17cd2bfe3999351262a4e9c0258aff003e0ffc1fe92352c324accc064affa62a4e9c02586310eae1ccc9a89583158e59fc110920727862bfc2a486d10dae1da48c1580dad6e0012b70c75b2c72079494c844f274e60343808769269e4c54025863108a21ccc9a88ac72dc2367457f580d8c62148c2278ac6b0071ccc3b886332cf512ce25986faafdf49c4b4886b0afc74d44bebd2fd1bee195a46cc2272d222362743c637044e3be23f2c7e51d0d1b663ab86d9044619cabe4ce990df15ab63ac96ac958f195c5638658a72f072c9cb57a1915e0aaabcbc7590a725bf26b8c72b1ae15e569a8865d0cb210e46fb5789a79a019c32e4d718e3a0dac1b490492d65149e31a8d708a2f149c28b80bea5331e3494c57778eea1ddc9ea89990e021374150938ca6071dd4981546d8f2a51b2848c77521211286903852309422bfa8f8d1f12cf55da62f08780aec7008400a8210aebf49c491b82a6aeab1a3c3c69754aeaf504c27d9736aeab1a1468c4c978d1e1a5c64b57378a76178cbd380ed0bb95c9639485d6a69f1b4437c41398eae0d9c1b4822302724d3a9c7cf97271d5bf639a872f0eee15a2b6dd26526bd5b5639a87730a761cbab5bd3c515e15a8639a91752d0d5a6e1679802ad27004c1e38205067659ce02088d287c70f8c1f280beacd31a3c57c565f8312597600682aca3c300548f0563fada650b2b1cc78d0f2a1a3c634463b8e5218ec2b494fd823a53f2b11c2a7284e0aaaafec0252719187e30f86f88ed7491c3b555f7aeee15a2aedc0dd0a5a1c02ae2d3512b77148cac3ca2d2a3155de92385ab0ed710fc3b5556ba43215b2aa7c4f32e6155363c68d249f7b373434487951f7953f608a8022a9ef1ca433954cb8eae0b2416597ee9b9b1e4c6e654bb81d60daaa57d65d222952a61e196fc8a87150cb0d547f81da0482a3dd4512b7d517629c85e928b951ce2d5876aa8bb4b042d59812a8ab1684501536382364d8ca1254518f1a514245fc8bf089e3a5aa28c79518453bc60f496729a2f345c04b8ef0a88b17ac7d14b6d8db61b7405f46118c222e0c30896a11795184630883d116da2e6251fca3f2b6d50ce15591cb284f010c10954238e6a17a46f7541b85fa4ec264bc685192d220e02591748b97220c2e553fd8a72586a4f0c39713c14fa612f897ea7c70c9c7035105878e15b4882853f0a7a08149e0c1ff00454efe0e181449de317c472f85690a7e4eba777ceef278212ec2608ef0a75f597c0d84d178be2397c2b4856f0a7e14f4b2f8d16a74b0bdc154538f83fe45d268bcd17087d328e1e58ca2a6cb034c17b53638792046c39695da932726e44c95339ae5e0cea993c1872cae4e6477253238106298a842c1f925160b74450880121094c8620a94cd29564592848c73721214c0e2f683c50dc2599404752f3a8860e1c9ec49b98212040c4dc49f7882a27da8b0c89f10e64582387c70f28514aa639b83c92cc9454e1ab93a4939b354c2ed41739cb205ca1c7c16511010de61c7837913993ff638792b89947025c156470f994622821d5c62d092214d420a8ffd299a1c3c43883ab29754236245954c9c13020c0cb43b5a2ba454c2e1908c811b5cdc0c18e0909520ed49ed86b314b6149c04693e2a53709c4ab58f9a9f333e641da97369f3312a47cc86b30c720d8264dce0928661ca464d528983ea03fc7724c9b8bca12a47cc97550bb52f0e6458bc319354a1e24a872ea4f317943c0524b882a304a914c1c10336076290ec0772966008c8ba905588424152909c1172d2535b606e8d6c95fb088457e520d81d6050270fce1f02813bbebcb8eeea3e7081cb4c51db840e0aba882d1050675) (q (ReplayFast.packedGroup 6 0x51cc8398ea10fae34da839c5b722713a86a28932503f22b3a366c8c1078e3a843a0875b074606041c087631196226495c81f52d0a0cd43ec8727060e234c0208b410d9a58e404d46cd815e0bb436682a69d4323041c08ea09f3b07e45688173159d3a860c0875b0e820f243b188cb11324ae40fa968f0e4e473a460c7951181295624287b6918306043a0837d0ec6232c40d88990eb60e8c7508f9d2572230452a812303f6292c4db8b1d020640c252ac1810e821d8c46588991036607c0068a549f3b5e9c4f548c183021d041be87631196206c750956b10da226495c88c103f6292c4db9073163923060c0874106fa1d8c4658899265a1034316875b0bd2531c40d82fd11813a860c0874106fa1d8c46588991036607c7ce875b07460df4a3687410ec6232c44c881b303e0f2c95c8a551d4216c40fd9451266e2c72750cea11d1a1b82c0fd81f15ae5504591581fa5725fb60fd81f915593e760c0874106fa1d8c46588ad10da22643ad83a328da17b41e5862d25724cb40fa840d1cce5f440fd8b1f16363e7458e57d19d821c943db856d25ae4ab252acec10b563a3250bcc25092230e24cdc99b14aa285abdbc78d1869290e96189a50202290abd3cb2306ee29dabaed2ef2b4f196439595a6932726e44c98a4caeaf2eb4677553193da54c44db5695a77e41faad3d5c32d29473e39b91ceaad7279c58f837714e54f7e136938682e3050c0a280f502e138d671a97d12ad64f7aa65c3c7260e569c32d872b1f2d2f660618bd8886b1cb421a417d802e05f2293c6310a4d49e616394ca993f1dcc93c4c97992e327a7d3c5b31f4d1d3639f874c8aeb1d142ba56e181865d72986c45d261910debaa8436a58b1584b704afd8c7a2bf21bbc37725894a6e1e1929aa36f17c48db4f1787fe3c5a17ac2c905e933c600f8cf0aeab18d4c1a4f6180e23d82965d737259505b63bc82af02da0ab2b9bc01128be1de43bb87750ee600e401d93aeadf7100cc1553a1a7421ac2389c74b0e2548561e39214a92f1dd4a4b56198e6e5862603c303180d1bce15b86f2adc701dcbdb4bd980662f62aaec7352ab91f360aa87cc800306e4000530d88de4c32b37c2c72ec1503e2f2940eab4f4bbcb37559dab3a569a372c6e51c2d399e6518e672cc15a063c68ac6a7c3046c9f056698fae0012094d737096202ec0949756ac8b01242214a058826104450256398bde3e8ab0dc287156d585e39784010ac25afaabeccd525ad55b62ce85a3143555a63c68597a8a2168c2cb8a24aa9b1cdc29c92c1248e0454b0d54b5ab2e46f47e58de2a8e30f24b4053c1828e41fa81ec0b5207949ee3b9927b0a82586a94ec75b0b1e50944fd51f383ea0cc4ab486529db31cdc72d957c9d031cb4b0b8435860e53f421a968286970f6c1a54cd5885e1074a7e91752f8d331e2b3856f0a7a53f217cc5f128e10a8615082f8995f050cb9a853f284928863478cd48b27164c66385a114412c36aa686771a391a5e21385ef10563e84754853d0a7e4a74a2d41818eb647240c086972fa658e256dc5ad1c911d7e216865c8d0b109c2704225885e011c2b741818ebe1a5c34282250a424edc215841b296a59dc04b85f3079627043ad935103022b6cb41968f03fe0e8c3b04adb93820fa4657875b06fa0e743f2ce811cfe1b820c0c3cb2b321f940c096e3278258223f2d1c315b51d7e11287e5161a1d7cbaa4b0d844a1f94bc687370d0a27043ad8b0d07d232bc76c86e107463a02586c6850fca1cdcaba47e58d0a089434b89c126a247cc39985fd003e33c425a87e5017a02ec1f780050dc11f9658687e520d947cebaa87e58eb627041128b0d073a0df4342869726a247cc39985fd0896007c25887010fca1b828f9c22523e600943ad89c1073a0df4342956d195e0fa474086e0aadb089434291f3004a55d28f9c701161b14a434b475f93821d6c1e383a323e51a1634b875f08961a123afc2252c7227043ad83a32bfe55b498a93a7081a07d43af837d161957fe1e391f2ab5f37c414983bc82fb0f0c00f80112b4e567c134817d017d55b6ab68696961b1d6c5864adbadca3a9255ccab915b555b6294906ca93f11e42c6547182365842112c697044a14a438096cb29d14ce60c195fea46348c45784fcb885e1074b414bed986a0f445f64eebaada2b82112c2250d2e14a49a8844b2c893b664e097ec9c2f0f2469d833d022e5a0a3b0c3c924265a0c19b422593824d44b1c87610d2e4c54218841f2d064e9c10197e30eb608941e088b101da0e8cb6442258d2e58e4a4f93510f1a27043b093a704064c5497b844b1db214a4362822526664e3470b875b0f2a4ba45638bdf15c2097c77582411f954afe1c98381172d46460b295aea17313bc95f4caf938232ba601c335066e4e646014caf8d1e2b025a6c30726712c36bd3930e957f105461a4a998f2a29263c68b968ec31a5c85c96fb293e4c549d3840d03ea11344e0876115320e04524878d15692926524878d15d9292652482fd30a12a663c68abe8ec31a5c3b083810f1a1d7c54c8a5916722d1c5a686c50106479c16d981f10e12a66aa0881f1042123c4398b0d152e479c54c4b0da8e232bc530d1910d891d864e0878d0ec21d7c5d38a6128e22c3285cd0b90f1a59a285cc20f0d2e27043ad878d0ec21d7c3478b5d03ee0e8485c85b7132e) (ReplayFast.packedGroup 6 0x4fec1ed8b7317a1339e67592d519cd349e63787911a4d5c76341868d19a532e6bd782a696d72dac65c8cd69d6f181475b566b8f1e60f25fccbf916e359ac1ea83d716e132e6207841319712dae2088413195919f633e8b6aaafb45d4abe4ca58f2e1e4465256ff8f1e2e4ab4bd13f1ed211a48a555898ee65da2586d58913e51a26b4b86ae8cfb2c3433e86891a315a0e28084f90d6d59ce31f9155239a1b9ab1fc4a70d6958e69e692ad0675502689290f7045e432270bce1703fe08143b0476b8b5651cc200876aa78316aca3983fb0ed54b1e3bb87730ee20014bbd9408a4f7129c522510f88263d7257dcafb2ad50b061818737306646ac96342b985820ae488751719932141a825d04b27823e128b1d27b2d89442e8b191712215572e3958658ab8f4b0421d4f7d8b863df2aa0c9752277550489d847108ca11ac7b855879ac249ba83bd0771e3155ae3b886390a8752542a18022a0734dac6424ca9966a32a481c555f8ee218e4bec42839e623d5c1418f4aaa8344ecaa0846708be3e0aaa0cf7708da4562a95cf9308e23bb24d3c9a715d6167c4d74961803e1102441d52b08760ad44b0811b236e220c2b455318c623a1a89dd13b2a6211842318f84aa633dfc2349166aa5717c42f9843aa9f31a4457b4ef18da25dcc77896e8a9af18dc32d5077a0fa118c83b54c38e5a14f4a7e833aa91f0cf403e83fd02b14cdeb8e84ae82b35a0c99b414d829a43840a7905a829b05640a6905ea8e3505c8aa4f919f221ac2a2ed1532c7d455635886b300fa125289dd15b22aa11bc7b95103809260ca86ac0490881406680c82392275406680c814720bd3cd679a91029e9b0ae41608f4c8f8342747e68287219908de3e090d5046e08f47aa50d59e82093c86a540989c24dd29cac737232d45c634d9170a1f7007c00a8120a1e70c14772956f009251fa847cd41239a5cc279ad08f272a08fc79a508f84aa08f484790fb0d3643ca84dc24f049208f484d4f3d8052009c02c4f359e6a3cf29cfc537273d0cf6024804b06794e567be8f4b0d363e2a915d22b272a11bc2308f5ca72b3d8c2319130a6c74ab49e6833ca66f53f419b52e782064b4e20994d7266d46ae19a8337008e46aa963c66b06d51b8e16586e2a587104caef948ca4975acc1b5522ba26e3d7c234912e94bb1ff412d46758cea18ac52e51458a523c7c71751399bee59fc9a450cfaac24f4a7f1c5eb2a32148c69b8f1f258d3f7e28f95869f3b17a475f85292e5a3c7c9154ee3aeee3aa4756d2c128e62dfc0cd955e9d472264456932d2b8e30a2571c52315c654621c1c53b07060ff42ee4ea19dc65024b434e95ae76135a731c89910da192c704c7090aad37d603d8077055935c6573955f28e535662ce81729a1b10449254c1f8ee64e52563c77f2dfd2aee24894ec94ef07fc969431187860c4413691d7077a595a538d755230a10da34bcff919aa07fc8a244d9a5fa196a1c1c53b1d46504a1a6d4fb15321e54bb786970f2a5dbc3ca8383069a168c2cd858f0bd21364be7945089b330542168ead1d7d0e0e3ca834d0b46166c1c184d90b1e06043ad878d238a5144b9681c714e24d8c5d6956119de314ca398ae728ba55ec9028ac7186a12441d18fde94e31e343ad94c728da343457044d99576136434bc34d0b42540226cc7950bd20e0c34b873709b21d6c3c68fa31bde1dcca2f83a3292248145ef81651be928fe103842d29951a5e55d875b073e0df426c834d03021a5c3ca85a102462c74538810120611a5e3ca834d0b461a5cbe994508d2f17a439a834d0b46166c26c858f030251448e286970a525cb46f78f1f175a558451f83e7000a1e040068b1f2f36312226cc7952ede0d343ad85a109b24c3a52acc1f0f1e308a26cca55069a168c3ad947b238a136439a86e12e5a0fa43b995cb000929561a685a10eb64c3c39a87750dc10d363ca834c875b0eb46ac434d869a4b9a521c1fb2a550d361a68a988e0f0c6c38387629163433c6b68ca2875b42fcacb84250dc90d361a691c487030ab4a6182ae869b1e54bb7875b07460eb40c0834d07025e247b1805d28a10d363ad83a3075a22c41a68d71078e4bbc103964b1cc61f6419a984b28e10d3645883ad03021e541a6874107021d8c465881b148653221a6c3810eb60e8c3ca87410ec6232446788931196206ca2b8a7714aa0d34a7c952a94ef4b0c1bbd48f2f8a27921a6c825001a55ac1a6953113da1c24333434d85fa0ddc096834c9487550452148b191620e043ad8ea091630eb43ad83a303020df445881e50a521b1499996dd2a7e37a2460d43d2e661bf2458c7331d2a1b82366c21b16490eb63a0875b0746060446086cd1fc61d8c46583191f3a44e44588795075922c60c087410ec6232c3f783c1060a1f64b649091116203fc0b0879514ee2b5c7048c2aa2733e740c086cd11821e5489c5471878e5a145a69673168144e61e387410eb63f8c3b188cb10da0e8c53b89eb14aa30ecbea8c551d1b1dcc2f08fa294ab17a476097d114aa3a32839d3b72b4259da1d6c3ad18d13566a38811b217e012c6ac4f9d91821d6c3668fe31d430e8c0c08e95239d1b363ca86cd11821d043ad83a303020e043b188cb113222b495c932d03ea10343ec8ea11f3a34dc245897f0f1a3baa750c74107021d8c465889925721d6c1d1932d081a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x618c71a8c8f0ec6232c42d840d03065f14b4084c48307375c2fe84390bd2238c0c18596939b0e944e6418383060e0a71ac5fd0ebe61840ca87ee8bfb06541c685fc99ef1e3462245fdaf36618c0ca875b298e4c3c2fe9490990b02f49124bf184420dba563c7290e466102528c439084a44e2094d84d1cbe3a7c1fe8128947f17c40088119275d0c36b338ef483e70c340f949cd8cb63a1c56347058a723904afb87048fdf4b0492385390b561c16ab996ad023d199e10d8ce08bfb04243828fe90ec5036606c82ae89ef12a49dc85e51f36321428180bb13990ffe25493b9190a1b9c27b8a46832b0654bae95cb07fe424432e819507fe0f1c19d8049197209a48e286670bfa5bc4a3f94f32faa4e141f286c529d20bb428093ca8bfb0f1c19d92ef1f2e532c844826d19710ffe0ca91c5078e0cec9d3875b0bfa38d4bd58dd72d260d3487d812101e20ffc3f745fd832a47141e3833b25de375cb498a51003a0084b9794d70bfa04a4956957b147d294646488d2947f3b049e2964d055d1fbe0ca83c7067647149d387331bae5a4c3f78b4d11a6232432e818901aa133c8bc968b278a1bf2464ccb92c7609fe057827e8fdf0d340ca83c70e6628fca658563255a1f1446443ff8b1e5ab44fd434985920bda0cac1950692396cad343498cba06541e483490606570c19d81110cb24d446fb4349832a0f243ad968f069a0e8c39383fe832b4e9c5288195069219743ec8ee52e5e0f043ba83030e661fbc8794a518cba294421492f730c6375ca79827d0f1a1e54b408eeb1fa5294632e878d1bae06541a48303238a294419d84a12de12946c3181951bae47145f884a10eb6294420693231ac21e5445a930f240a4ba461a919117bd2fc63ad8a51072616fc6478763119621b45f8877f0a464fec5d691fd1d752fc63ad94510f2a4c3c61a91e918a52946ab6945519191fbe024985928fe5b420cac78d032a3b9408e8e5b07824c1c2cbcdf70cb106569d38393032a51cc1a4830307260654ade811d022a196c181871d1bee6174059903d14a106569d38349085a019c2128dd71c6a618c0ca85390fde163cb5685971d2e2fc22cbc439084a165a3f7c539069210b40338439084a16acb5687c50b2f4d4489c4195881a165c094875b081a165c29d8c8f2d0a1dfc1c1929d02c21d8c3ad81948b2f165c64787631196216cbe287952d02131461a4393872633da0cac8b511961fbcb40819491930c0c802833a86930d24333c7d90eb60e8a1a4c75b1f8638d4c31834d1eda1034214878d0f2a2a649879451257e52b43a093a70b3a1d8c63888cb119e232410d886d112620941a485510e12199c55c4fc3b0c23f0a2d0d19b0b421c0c0b94fc38f2a1e34a369681257e2b840fc96c707463f0ac31cdd703012bae656808315d5575636894e8a16b575485a58619bae0d32943c771250d3ece08883030e6e07fc9098e071f665982c2fc39313d54e8613793a0ac3310046a345478a8e5862c2ec1ed1bee02d411353a580ee234c9d2585b86064d2432094fcb07f1214c1f58598c66440c7b653a580f601dc05580b52749615e00c801b0c85614639b895e99df33bc292583f8efe0624c1f53738312058c15546b39d2e4dcc3594b01960231e45809850a2b72f0c8ad5769860a0f048eb9769264d351e8e58d46b0ab00f49c842a180860a8292bc53524ad48ce1c99232ae07020c24895108e971d2c10d867b2e064a2ab22d64502ea0cea92bc41524ad614e413889922c961461708adeb09f2224295578f845250c4bc757d79f2e0f1c19a81ff02b14c8e1fe95089ffb080cbeb4a699ffa29a25f5c62d03f20b747fe932317d556f6563833aa8e34e64a384ec7a75e3b1cade46ef8dde0a2ac25c7971a3960f68e485170dfd149629291b4a66f13fcc0e4bc396d62f0a344d3370d112dde5bb8d1eb06b09bc65c54e7882a539ac15c40d25ad607e29a92c8afab5ec402090a2a1131094a7e50058aca1e02372cbc920090ffe31997b30e6e1b9469d83fd07fe1c8484457d380820482be8c09901a63aea6fec6291bf95e6e3c687952f355f163ad878d0f2a481497484911869176656486b083a31ca4bd795551ace07442ec52d5892a4b5401157afa97e16042ec571bae36486abd3c115023a1cdc011840127515e6e4fa85a1188916162c28bf2ac5b58b49fd53bb8a063212763c0451d8d4dc6a39930e9d774dc475d51bf8a724154a7e93ba9da714a42db85e927f537ce74b8df32d5e46fc7695657a3ae5da4b2b5723884e5c8abc4c0b904f25da25bec3d507ae2df2a56cbdf06022e5a964c415295a4b22bb7cd6f1d4a073c1dc4fb1812e106c0a94dcf9b9e0fbe1db976907dd3bbe6548eef028e3ec2bb4c3b70396475a674cdb30d4e166c5b945938b2633a2baace97123e1abab8fcf6b2282118c8a4422d817a08b26c5cd8b028e3bb275bc5e11d6d5c768f690a90df12eae0108baaace71cdc703833893ef27e44fb89fe8d072dacb8e8683309d526e87d90d4a7f73c7c0ec53a9823a5c7a8aac93308b12e16ab0845896df2dbc1ed83d717992dbe5b783d517091aa624a86a900f64552916c46908de44f2763d3af013a02b49164dfb817a37ea673c62b0cc63b1c3264cdb99ce526c66d52d5a75258fa373c0af01621b9a354c6df092a1aa405a9672975718fc3444b739756) (q (ReplayFast.packedGroup 6 0x3a1a0acc1ff078e0a6c0ac45478ee6151a2fdc5450bf53f9e06d84e0947f029c1f680bb08a9024e0498a3e83270f1c5fd81ff1d161cdc0c985ab28e617a476091bf2c9a523c6f7800524e649fa7efd69124d61bf2215c0950856054a7eec759078e0c0c19a81ff1d1643ec8d5921524720daa7e9c11120e53096209841118493f1629685d923053f0e007801b08825ad26d3c0b901761ba214dc5ef1b4e1084253829b09bd246e415891b1f413bc67788c969f3b3e7429191c49de318e47784f9d853a47141a692bd0df24ccc3698de89deb2b2437c4ec3a7761aba6eac271196a369c91f959c993f1dac90c4a998e3652123b5c021297104ae394812a853b1e3495f829c86fb0f043b5429d8eb6472414e834d0ee20df464f878d0f2a2a64a228523269e2b840fc8c711b6e18ac10d88971d86095c44682db1c1a1ae437d4db798e24a2c570429d8eb60a748e44d598b6e3aa214ec29d193f19dc346834d06fa1e343ca8c9f28a133a616d93c2993f4994638429d853a4712464c09508810a76464837d069a1dc43ad85eb01220a7428b95a5193e248400692070d7248143c6879518e252b4629862b273d327e1be834d1192145c048875b240a4c3ca63878d0f2a2a6429a916f18e1145e29187710da25ba437e8025052a45e214ec3c304e237bc8cf871907dd05fe13883ee81234af429185eb0952145c8f584dd008a0244151829d0dfa5fc49ed817f159123261be834d0a461e344648c898da218e437e88e3a44e47f2467c51f084e426496b8ff91baa490426d45178bca12a464f87170e2a175c6db93b9039a1b54564851730491b7635c9514811b12a47cd929b0e5202321bec64506f9181e13897090dba0fba1bec6070d1e1d6c8e4834d0ee21d6c1be838303ea233c1e38e8d1d821e543c68a99240a4c3c95f95e1082a16743298c23112e228429495d5111a20044718c70919f0d343b8875b06fa0e0c0fa95032ec61e3454c9681257e1d046448d591d82194c1e0832d066622441f48fdd2582233c674876299131d6c9878175082a3f9a31bc5b70c6d238e10d90111c191daeb6497ad060a595a1bec6070f2a1a3c1be878d070607d4a2b820f069a1d6c54c91c919120bf498293b118e11aa63b88539268a190431f83032abe1d6439b92c1248e1dac47181150d5202ac7694e358e6e0c0c9298639071a38d22d0d4010b4200948a145a18b425ec4395801510b50e0e0bc838328d93b7600683cc898b13141c049bb8bee26ea720c78d07250e0e3c68393070537f6a398dfd2691292620a855691c71dc4c2d92c087070e0c303c7952f6d168685197b11c56374ca0088e30022072c0c381a11dba181c2559724870729244e0875b1c821cdc2d087950f1a52446ac85e91dea4ba4996889f11421fcc40a8f9d1dca37bc07f97912d022b84a85819703f212440b08fc5070648127cec75b0bd252443c6879514920c0c5ef8f9d078e3a347d1833b240a4cac0b2974c9f3b1e343ca96811dd62b847ccc1f9051d3bd63ad85e91ab247243c68795149227043b88fa32d022b840fc8fb5098e2284282881505220b6c3804ee381064be22d0c75b149227043ca878d29224c3c2d089f49c83292472089c10f1a3b8c39a94c90f2a52442f48def15c235649e7810113e935663ad840d082251442db8d589dc729244e0878d0eb653243ca930f300e10540fd93c89c831e545248e41299227043c68bdf22ee31da720c7951c813a1e31c96869c8329244e0878d165a07ec644c78d0eb62f7c8e482ff2c1a4ec42088c8918e1356674f8f9d2391292691987952f6e1e54347875b14920c5c0fd839d217529263ad868f0f1a29243a0834d0ee22cb48e48d5918465754638862b2c123f0ca5683c71d1a3b0462f9257188935661a6868f0ee239041e38ec11ab23112720c75b1f853226aea945091931d6c3ca8a99298e31c44648ae08bb302e416785d8940f104464449ff940e284420789fe93ef28144fb4e359d2e3582710c5692bee5d3c2b34e1d820a4bca3a5c62b0e95383633d98169c0316ac7714a77a57a3f7a1c1c5e30705290e0098a7686eb0dd45214ded803e5f9a4cdd275133507ce31e81f29bd70f1c8ed474d8ae21d326d3c63f2c7d35de29e90549a2f380490f4a878ee61dc48ee818c94cb01849658189007a004c0b687790e4e00ec19d87770e4a00fc2b68da713161dc43ba827d1c1a38743b9801528b612d47108d77097e5cdc6f68191150e097c5324139861e04e22c4c5892629326e993926e991f0f2c68b4a7f80824872068c1b901a128ee3ab9830939b0b0c85c463b8c7a18ea4cdc2c91bd502360468f99193504ce0c7813291c7034cb7148c983fa506a42dcf9b1dba12ba3f7c1fb15611d7e20a841119191a7620a86528c6f3a7c7ce45fd856e544a2cbc1fb2835140e3c9899a871b14a42f08a3a82f34e9c1c68178830704ecbff4089818e02220bcc75b2392375c0c185ed30c61d6c0f286590cba14a420f84310c5218dc37c933320da1ae428180b701764734313817926aa163c647876311965f14456869d25d1060e0c1838d832a0e32262c0411191060e0c185fd0ebe61840ca87ef2ad1060e3c68e35032a618c0c18c8f0ec6232c40d879517be2cb44fa96ef14fd060e2fe878d1c6a61840ca875b0eea3b044e695331bae17f42f487331bde) (ReplayFast.packedGroup 6 0x5bcc24f933d1d964c7a08ed01d1c82476c0ac80850eae0c0c39b864506e226bc08e8c030ef228dc0fc84b103a24e64bb191151c62076c021837d18de50a444f88a1190e22d4439881525d63b8c4f9437da352054c4bc41d19c8240748ed8645096226bc0fc8a3706e21d5c1818c03078232ac3bf87790e6e38fc07f8fe921f6088c1188011008201241be81d10e5e14c412784a1ade6054c8f5437d896228dc5b1945b049f428c6374231a3b60dc471f86450606300c1e087791c8240744d787570e6e34f4c1980eb2aaa415cb6680612af23bb412a8f92823b02148ed83030c8a0dc4118921b17f63fa408e81da846317a480e8e41135e0564042875723b60c0c39b864506e21de41e08cab046207d419993992ec6557488a8e3103b63fe4021945b146e31bc127869114020e44610424fa57222d4902889717d6223c9588bdc84630c0c39b8e3f03e64784a7e4159a03a021474391c8810b476c80e87371c820dc404281592e523eac1e48ed1022e07d407f8231049e28cc370850701ae2992127c75923b60c0c80e87371c8219141b881db06ce28cc51b84b1049e1dd493e96cd00c22bc2127c64512be45e4298967518dd08c68ed824f02b30dc48ed80850eb20c0c39b864502b208c47ee8c030ef21dfc1be97631a8e1254a1792391c9d125639483030e6e04f42bc858486fb1914720901d23b60df41b8830318060f043ac856c86fb2c2c2ec423186e2476c042819302b2021470092470a724b041b891db0eb20c0c322823117f661440ed91dd06ce4cacb5b423186e2476c04285ab258217a43ac83030ef20f04199932b26925e9c0f683672d9a08c20acc0850eb2476c181864506e205642508c0323b60c0c042875909420dc432281591fbe38d41be856d2732603c24a801311b20dac1b3813d24fa5b3456486fa892b3f5c24a836b06ce3f148ad456d9c8240744d781f923b60c0c1b88e3f2e5e23645f3836700765b3479144a18e6e4b0408a8539043f491c943415986060f1c7ee8bfb1f2e05643544085a03a476c39b8e410c8a0dc410f972907923b448cf80ff0e3612845199179146e021463744b194320e446214085a61e021464344a1a3b6087c127c5ed2551087e80e8e410ada087c519901d1c82476c07f83030e6e0dc412783c717f607fc796871b1d1a45e47608b63146e31bcb3a930e849f407472091db06061cdc3228371049e2fec02393992ec64cac0ed9417222a1c6c8bc8a3723b254fcb6584b11e69093e3228e41203a476c2ec837107820ccc127919f21f65cbc38f88d917ce004402480412de631d2127c9af078228dc0fc83330bb2047499597d109423cc47e48c6f049e020c53445d996020bc490a421fa03a390451987710ada476c18187370c8a0dc410f83c717f608140ff8f2d0e3a5fbc7ef91791d823a348d590fb06fa0d9493e85d900c20fb405d84af0d6a478c9c84fdfa03a472210fd1db06061cdc3228371043e300c2f49664843f15b48ed864506e20f04199821f23365cbc38e97ef17ce00ec1254be79c8240744d781f923b60dc469e80eb06ca49f4b6680611e45087e8ed856d06660dc49958be70496390480e91db06664cac4d781f9043e3cc412791fd21612f9e08a811d092a5fbc125456da3b60c0c80e8e410c8a0dc4b648339066e3a2c3bc877f27325d8c5198be7239215b48cd871f18ea148c8ad81e11fbd456e912915b0172266263ac9af146e4aec44f885f18de5424bd2930f240a22d420a8aba8adb15b400981e703c2573cbc9871f2f8e1284a6a4be79c8240741b891db1d160c0c19c864527320cdcb648c7523361c7490e8be700260784a3886d522b7497c9124be7aec64e6410897ef0086012cb798be72f7a14a44fd915a97cf1dfc91388090d621a243698be7244b230c0e18364a43b0bc4912801303c251c490e9390a44b0844bf7985498eb476c1818371067219147459399066e1dfc3bc96c918ea15b400981e703c25e4c38f97c723a647649c696cd118515b69cc8211009615b438f88d9222931d61b882f118ea004c0f0947123b24876373806098eb0844025803d0ada4e4439497ee98df282c1c88c32946719ec51944b38fb20c0c1b3836b20ae5b342598700946f31d41c88a36946731bc1c88a32935f2b7c1c889aea42b1b7c90a4fe98eae3fa290ac6bd225147ae1788b01193242c2743d5d51d0d476e80e949299db14a467651bf8f2226da8cfc30323363a2c1e38f2d03fe2fea558c2e705ba2ac23f7c1f90fdd466e181909b1e6e0ce48c8d399215b445491c923706d202e40a0509b86063eac76881170222076c88a501d8ea654127d5c3031a753cdeb978f2d9e5a5acca5d91149e5b0da41b38fab24192f2602c8bc905124072793d007049e3bea124d0ad049e3cb2121c24304923bfa118c2311e47426c7938f228463090c11882491e6d26860fc81fb1341460eab996ea948f0c3cb4f4119823210bcbba44a38162128c28a8a469ca7047c7295143820a4b4a879c7290e5a52ba85cc8992bcd428eb028a4897cf49f45f3942f2f5d33b6516972c990f321c62844df8fae501c26f4cc399861054676475f8ebe57ea503c645026e10545035055a70e159a808c1ef19712f8e5418c9302ca2f8a69ec3031a7a38fa802cb6d0ce53fa6a9080eb2229389639d8e249d0f1f5cbb9429b8ee2))) (q (ReplayFast.packedGroup 6 0x10da298c5e128fa52da259c0bd120512c66528a54886f10dc39387792c721dd41f487a30009128e0c4806905da0aba250d671136a05540a58f12893f0fbc164943e886f2e14b9f83a288433bf41f9842102960554787823b1e19108680c8f4104763d521f9d04b0296055478c43ed802225821cbc18901b201a21c8c71f2ec90df6ab0903886c71cdc9f1427d88b2115c0588d1483a302fc13081c51f5d0566008830f1585047618791f482231c7c8794085823a0dc48ed830302221d640e880850e4a1dd439187770ef25dc45fd81590946482c101844d072209f498a845103ca5bc4bbd96cd278509f68ed8111010a1c943ac837106061c8cbb881590ef22fec023920b094646bc178879b16022704283408583a204448ed90ff010907461b891db0222021413e87230ef22fec10181d107da195a0e8c08506e2476c251811106c609f418187590eea1dc4655877917f6011c8d7837d1d7a080c3bb81d103ca301c1c8d0890b564ea21bec2f10ee21b7c3cc879b0f8e0df41f98af10bfd0df63b887751dd65e1435f92a684fb0dc48ed8085094604443ac837d04fa53cc46c84b286fb0d8c023837c84fb0dc48ed8111010a128c17883630e6e2fec3ec8fab032a1dfc1c889af16020e5cbe7972f07da3db432d827d0d7a1b7c21090b3220201041438fda872f1d6432e81d1086e29448f2439186e204443ac920a86fb080c2108e7686c70c0c39b8339066e080c105877908423fb211bcb0b0a0d05469469273055502160888759010a0dc490583968223476c1b8811102a205642519315046e1dd4984977b2d9a48c4380423782221d5c0ac863123b60c0c39b8151274e4c5402582030a921b641b88dff1c0e3c5c1be96c924bd056604291db2bf20e5a0a8c37102221d5c90591c882230dc48ed81511f560c0c7688111215a1d4c023849f02b23ff40f24159a3b605441b88fab06063b4408890ad0ea647220a8ce4106c608dc8ed84a102b2082c0fa815101fe40741b884a31fbe3ff408a89af09620e442988cfc89630ccc39b958887232d8c2588c6f0aa62c344388391091e298453e453187222c321b1c15106c610b687d845686c7476c250815902a20dc410183031e5a1c6c1998ec0846f0dc48ed84a102a205641018333046e0ccc181873706e23cdc38d9178846f0c0c2f78a991e5905660a891db094208dc1b88159060639ac79b423782a212841b89531197a196a0acc42d02b105468ed830306e20cdc3bf84a10672082c101901d0946151c2af91c92b7605448a286c482a339048ed830306e20ce49e689fb2a060cdc3bc8737135e12c46378b0d072205442988a7d046e103c0418d0b1fc908de8ed830306e20ce49e689fb06c608dc5d695611c85157e8ba971a8a8f476c1b884a1203a128c2a385bf23921b14bde8afe8a8f476c1818371066e1dfc25083390416080cb64901d09465a34b7686550866472446c85472da60d94b66969d297d151e1818371066e0ce4b6488d50a8e186ca094547aa7e151c312906c8a8f5f8440486888a63278461044a3878e081c5fd44a1a3b6127e0428371092a0e5e1cb8a2f0722319a1cbc39730bd125618187370ea6467c24a8f2d022a42b488a8bfb03da1de42af872e892b0c0c19c8e8b2321090e0918243198a32a21f6c431083e0fb497e42438486282a227d67f00463fb4a2f824e88431ccc39487230c6a060e3ac967f0306008a1f6c13b0716029c113438b8eb2291a1bed8130e5d0aee28f85eb0b6e42644678f1f0946184a127c30f0bf509263198f9084870e2c59b4231aef232f432b41db89f2513a0e8c011003e04ec51f8aae8327090c7934159aa62196a042c085023b390480e95c8822f4c3c97490a329b102168ed864506e2021408e8159022e113c70b41179da25c5408b81111f561d5c18187372ec6076ca908367027a064c3ba83ed05ae591a0c9c7570b0e48620acc11d010a476c181837102b23a2c1e38bfb040a064c8d590fb1c9e029c930837c82b3047404291db0606407439b8e410c8a0dc40ac8c030ef21dfc1e0960f135e07440fa980f04620924021804b049e15045bf8d671475093e2588a3728b631bc20a9429113e22d4902885f157509263ab83030e6e3f5c4af84952a4108c68ed83710c8a0c0c60183c10efe1de431c9345092a393c15d925e83a3390480e91db06e219141818085023a056460189af0e6e1de4b07877f1c7e03fc124823100820124127945b146e07e425881d10a6a4812127c30318060f04c17423186e202143ab91db0c8a0c0c08e815918060f041248cab046109261b8864523b6021408e81591c7e5cbc720901d0606300c4d787370ef2583c1e0877f0eae18e457d93451a42440c020849503f212c472784a12d9a31bc20a824882b31d5c18192c12a9a491caaf8e010ef24cac5fd81db23ba5adc1b3411d810a1d5c8ed901d1c8219141b88159023a5ca47d58ed10222045c84d81f503fe03fc011854725662d8c51b81d11f623f4c7d9852322e1074612784b0823b02143ab91db06060dc408e8e8b078e3fa411181d123560da4930837123b60df63ab83c71d162fec10282c083a3476c08e8371078e2fec1028303010a3a2c7f492b30442088c80e8e410e6e1914beb81152afa45d48f094830a8e45c4ba681d118de0fec3df841117c5074621085231a6e) (q (ReplayFast.packedGroup 6 0x17cc1e58733139222c428a8021003e0054211980b20e659848cb862508121dd49bc93ae8a2b025c1e5873310a614548cb92832d7122c610388b090a7025c96d8853017a1ccc1e589c909664c0413d917c90a70f2c3998c1f1b3915663ba94a1245d02365ba808c8a635b5cbd0449f8be2046c8824431acca574c3c043af83122cca1c4c65106f321cc704415b82b64baa104c085064505d6313820906f20e240ba87e31d9a0ebc1b891a2875f10c430885ed0bc2127c60b8c2314da306c5e58b8302ca295494283ae893f17b424f87911509127e2f084310f222e6464a8ca1071e2f92218c5e10bda1dfc1828531296e0cdca4e81c1064a1fec3a8858c82eb05d41c483792b7d0e261c482090c4e17b43bf90952a32410c24f8701059603748fe84890a020fec45c904513360e8ca1683032c8a10c41038dd728de32e224fc70107120824313877f212a546406e8489175e0fec19e95ff08850e2695986270efe08249ee932b06761c84a87968486f34254a8c845d07124f741bc438988ba214c104845d212a54649e6820b2a810de622e843b2275090e6d38ebb03b10656182849e82eb082431385ed2a320e0c84a870101ba090ca288baf032a0de41fd817486f34acc244424388ba4f345d782052a8108261c483790412090c2ac875b0c4e17b484a941d02460e94817455984124254bcd43898c4e090c2f6951904120e0c9e690950712012caa04389aa32189c2f6820904860e0c9e6913a86f3425431385ed04860de452689b9165d0de64c98a81020227e2104ca45123e07d412186270bc217b484a9519041219145e183790ab22a246588cad0a6a04242ab887510460e24191455986f24254a8c8243041219145e1891f03ea189c2f68cc50ab228a4524870929b61942514cc8b1452228441183230642021417e8ba4945346c44c88ce50da2337a2acc87110ea22444118e7a86f3082448f81f50486189c2f090952a322d5459b8b451662156429a8a49214621c454888910da226445af4209923e090c31385e10bda4254a8c837916b6295c5aa8b37168a2cc429a840f0ab24bec1048ab28ab3425431385ed19890de684a891f03ea090c31385e10bda54645508cc5123e07d412186270bda4254a8c8aeb2a32425431382430ab2247c0fa85ed14523204541812306f20c8c41087f3033201fc2788b349453546484a86270bc2090c2ac8a29123e103c55788752422167c5054a29999e32c42078c928ab3247c12186270bc217b484a8afb199e2a746498109155e21d42ac859f14512bee84a891f0486189c2f69519198a07d42f68aaf10ea39d4575ca95191656c419188210fe60664575820984124f34aa04aaf83ea208c1918321010a0bf4af24aa197862a846818cd70a6a04242ab887510460c8c190808505fa2eda48fd519212a189c2f68243123e2914a4983a5155d2916b2791fa923f090c429d3a7123e1972121c6c50c4e1784a8c90950bda214c52291990a02048c1c182db01ba122402a8d7300c2004c00a96f91172331412183a527fe40c411a9012948b1404a8c86270bda4254091885307060fec23d88b9198a0e94a4990092062093478048538c4e17843bf90952a32410c36280dd15f6012c4de850107f605d445c82cb0a0241140b1899b2b3e478c52288530386018ca4983a506ca26b41a68db295f71b140b1848895ef1754b934af18ac65962574cd8b0dcb2f24372439f8eb627041cf4abd80e62e6a55dc6ed0a192abe091843b07062f0c662902a925b083c71687a18f422af40fd8ab28f432af457b46078eea1e843424379810a0de4ad5408d8c66519c39983c3011a09c46ed8f9b24f65674acc892d1c560ef430387fb053529a6318874f2b061fdc91d4a47903621b45234a658ea65d920cac207032929861cc832494ab0f6cbc34a5199223052523c31d0e1a551251fc25f167e4ca251bc74f2bf228da51dc7570e661dd491a830b1a1528de192920a94671e4464e4a2f8e5a1c7c5f849b78f2e30d24d9c9b306f626da500c00f208127ce0d483cc93c35d4c8c4862693a7059458949b58412080401149af81ca4f9212ac39b0ea60e9211fc23f04aa3cea4d6cf5b21b2090489644f189e21be49a984fd0cae4dac380865926661cccac484f5853e47f2278c4f1294e18cc5dd84f526d614a429685cf2fc2504c0e092aa934b1cbc8e580f92e2d13d603e8633134a5f8427a49a589e22eec304936a92c30f241e3951e9207021491989d291ab5fb459181f715ad2026393877906751f1e3ba957104424f7a3ccc5f11cbe584c83c853f1d8d1b6618d94c68d5301dc03e84dc8a37146c77a44f784be0a2c71c95f487ff179427b83fe887314e4212843920991a263eb90a9197a135a342c3e90009196e0fe8b9e8c6b1ccc8bc45fb8b6e3e822ecc51f0d0916162bc9637280915e627284bb1179050e0a181450022364a2afc55f0af226922a3c0b90a8d15e617382dd135915b62b682e705c22b422b6cae905ba31022afc2e105ba27c22a3c0ad05ed0c96192877507d259a2192d1cf064910deb8f922d1ece11847b243ef87de430488d82451ed50fbe1f78f51049a42aa192c4370a8e0c9431087370f0110de1d184370e9e1cdc2a4d5612e610d26aa7913a81a70e0415380d306910fbe12382531e550b4e0f483ef05a650fa2a3c3a30fc6) (ReplayFast.packedGroup 6 0xc487080cb08da0342289c4cf21ba139422e847b1e72439406580d110c6214415886492b510226075905b01da420c0da807100a2005c1fd803121c200044c98e3b1c7a022422e847b08ee3ce486f80c32e1e1eac3e98a6b2eb6438c2b881c709fe353c05f90e705622e02044c0eb20b603b484181b501c600c48708001089604c48e887b1255a3ce4458970e806300cc71d8e3d0f6a00c404490db0092158c1fd9847119a5afc07785eb09be5ee43189494811304e40188993255e3ce40cd84e709ca438cbcc90dc806302244c98033255e3ce43da8fcd004e030c000845d08fa11e402f90df21ca436c3d987af0b0a21a40188a450a26434487386eb2ca102263da8fcd13264abc79c80010502189486f808908ba11e433084c121b5022604490dd0c4a437c4c98033255e3ce43eb9799001a16ac871812309ce066c86d8049119a081c5a040898c4a437c1408993255e3ce43da8fcd004e0b4404447b58272264c019963b0bd614143da85b70b56158cc0c47b5932600ccb1d85eb2af238f47d18122833700cc0008585005a4e0445e40338066069c7e640d18972133c51440a9a19a5b848684033a6563ce4013803321b6063c000819b210602a482d96f70ae22dfc06890df01d2248c25c84bd23324372074d0df1e7211b42bf90e081a3030c02780010c3a462487190dd01a2170c15888ed09e637a2054c001036a02a430e862521c6438453587d525025d642e085c323124372054cf3921be43940da80270186000423789232e1e12e425e87ab0f66437400388692eb217049b589bd09c6363c87340338066030c9958f388067264c01990e10152063c0008f3917c204e2019c18f132603a482d819b07c200cc000846712462f6425c90dd2dee2dfc8cc40e98f7615c42b990e30336420c07481b509fe00cc0c7892b010e1ed4003816b0b824822495c4c10c3a437a3ddc033031e000454987bb010e12e425f90dd233217040cd9083036a24aa549c00123a25d6c0cd908294af18748714923ae1e030c5e24855989619ec62448479e720004b87939104961da47e647eb9b225d6a01dc03b14ad192699e824a8b0b264c25c84c12c763f32286cc9921c9112e2b8857308a613fc871414d800200b43d988690f6221142d285790ae205321f0d2af1e7105363eb90dc81eb00b425d83f9275a1eb2000c99301ea3ce41f0814d038643840aa90130002437c71d8e3d03b206a48cb43e1800204e631290de81eb264c034800108fe437a01bc123023e03c42b340018002062400080372026069c9c88769049500de79c803721b6118c065814702aa416c870857f28c25b4c00f908321ca03d45f7973b1d32438c86e90e70b8612eca029637148903d679c814720b6070c0aa90e10afe051401b90db28c203d400080771326112c09c836da47e4e4207ad6d321061f5c56290dd09fe438c2e18584806f00044c98e3b1c7a0fec01b9013028e055482d90e1038615fc23c944b028a5b4c08887d72842438c84185df21ba170c87289c108de482c649403787f6069c92081d90386053423c856321aa57fc09140019c7638f401b90db0002416c07a80b3017607141b68f39029a051c80980490ac60fec23c8db121aa475422a85770c62500cb338af086db00dc86d81ab9326372a07ac00120b600dc86d80f521c205340a58f39202604fe23d92ac81eb00dc86d800120b6264c71d8e3d090a3ce40a3901303b206a40d58780800303d4b7b90131f9a5b4c841819103860504071803721b6000423c847b0a1a4382000ca1f0fae438c00090dc81eb070c01b90db132603d409f92670022404c2bf90e102aa09464918f3881eb094471d899b26a200dc86d83e120260e2c0e1980907f603d41b690e1007e14360aa8f3889330b2c27e826087c300dc86d82511c764d441fd804913360db2179d7cd193d0b4623790e484a343944c9803721b6372cad4403d818e33240434037932600dc22e846300d23ce201bcfcd1c7638f401e803704a202cc05a917e84a32a0479c84c104a20a046ab87bd10d222f2128ce3b133643645408f39009e1304063806f1326547c0c789db0f6a1ef442088690a1a1bac179952705620b1416588511f2a433487381bb036e438c800905b210643740798a931add00de01e87ea806313043dc885510ce0f84018803705020a1484e90e7219a078cc1482d104f2437434c8498807b3f3452b800f007a00ec84e901321ca19243f48251098200cc5408a9b108e120420c854f21c12a6e26080c727f12a26a30905a95071f7c0af4a8189d2139c873934b21c5295e4c98060949b1304ba047e9932601a20d1c07926b2068c3f483e31ad258ea07ac0f5165529162748aba945320e486e49b98dda43924c9c99301ba43424c9d24513251fae3f58f3888d711ac872499381ae3ce248fc46921c922c623890e490a719840188281050a4274c1490cc8fd7491486847c5a092463237acdc51b861e0228ad559251510a60d8825d1ba110263a787550b7d03f6ab08bad208a098407e436dacfe0db213dc72328ce1024a2f87730ee21dd432c97950cae07d4103840d085209ec3b487eb09a64d5c380879b0f86141c37a860f08d61f14a2588ab199a2ff454d8acb16a509ee3bc851500ca5f74057827b055514563b9877108474774c0644098be60f2c3999665012e)))) (q (q (ReplayFast.packedGroup 6 0x100c4bc852921ca2eec3498a20801314a42e7843b0caa092a001c06b272201ac01390130056039482d8009007a042c140800308ba03a41fd959308a5000e035810b05023ce400480870096009c809802b01ce420c03c80e520b6000c071803d21be031c01780011326248cb8784b9097a1ebc86e83fd2b422bdc0f190e3219a139c24c82f521ce43640df8abc810f00246d2803d010e042e79c8027202600ac072905b01c6000445d80e928c100ae0139013005e0004004802b01a201ac79c970f0f5a49740858317021a153445d8281124612e401e9459010e012c10a8655029a4344142933b219905364c996ba810f0a0403f89932716594c3e0406b9b4a0022015c02b21c2002486f8027202600bc000899321ba12f40a68f39010e11740354087804e404c01790df21ba12f406380870f7a21a441c414d88da248a015d0df004e404c0178001029a1214004d0df004e404c017800121b62f844ed8f390f721f3c004845f21c209440dc810d0a9a00aa004d0df21b600045f08f39004e404c0cd90e100121534128802a8373009c80980e501ce416c9bd90828013276c3dc87cf018e00bc52680090219066e4ed87b90f9e031c2a789310012293201ed0df018e009c809802f0002066c870803d21b6117c2a789db149a1ee40048f9e807b066c87086eb21be009c809802f0372437425e84e508d600f20dcc3fb0336438437590df004e404c017800101a206e487184e7007a37e425c8f39233200fc23d93e6837303441fd89930152372c79c40a980fa009c809802f00025c3c49184b923322bdc2e080a92105066e86f819b037209460638027202600bc00084810af615fc871905b027e03943ea92e324ba276c043810d21b612e42a6803f12e906e60cd86eb21be031c0139013005e12043eb90dd097a139404387bd10d2143a0cdd0df004e404c0178001029b3ce45f090db029a248c25e90dd0243048423c87d6829b437c1688f38827f009c80980010ae215fc511905a824311e42b880272026000406897990afe438c82d81bd2d8247443d8970f090a3ce2068c45d132604840688648824311744c990e3027e01ac090413f88ba0ff427c91d51d2e1f5c0138e3b1c7a04fca2c8fbb0c7226949d395c6827f11743eb857109f2264c26484cf21be3f3406384e7024e416c03580e8824f01bc01390130002264c07281bd1fd60ac482241219e72034422e87d70ae2009c80980290002420c09084b90992133c86f80e91f9a031c82d81910fd6021a090ce9707fa13e43eb924f0c724664a0985ce81a311743eb979921c211b486f91890baa2dfa054c0272026064407387ab0f5a001c971816b004e404c0c88993037206dc87190d909f64c6491f80a880671894870402b932600ac6e5802b07f6437c013901300023ce401480cb0066114c05d84e321ca11bc6ee80888067437c79c80cb004e404c01480011326117423c805f21ca1eac3d993510fa621a4019808909c613a405f90e705964e42044d351132614446f386ed21a20acc8734033a1c2009c80981c721c65a8c0e1905a8057437c86d802b0066022406884e70c36438a068d0e50002437c79c802d0f6621a406584630a22379c375854721a1022605d899305c900ce01590db21be264c30d90e309ce00cc7148f38806700044c98463005a032c01887b321ba21a403e973b117a144425c90e50066516201dd279272100c601693810af100ae015905b004e404c86d90e10a9e000401881c721c615cc50640338dda2db48734031a1b6438401390130a9e00044c988eb21ca468c50c818117763bd4b058a108057070c1ef90db21be438422f80272026153c79c84890299009e019802721b600ac82d80eb0062437c2c2803b28323ce406897d31f9900eea3996f6806300cc015905b0062070c30e862317e500ae01890e10066000401580ed2106022401d812121be211c3d587d314d6295a090c03b1e7200ac0769083004e436c0008e3b1c7a066c01684e90f56439c3e98d4f0ae25d6a044c02721b600c4870846521c900ae01390db006243844c9802b08ba119cb738f388057009c86d80310066264c71d8e3d0056438c0e3861d0c2e437c2c2932b1e7203440cd8fcd09d255e4b1d90e7288a12dc63f95d920aa29fa015c089210600c48708001132615cc53587dd23a221fc3d885a50a9a0f840198001132638f4b878fcd2af200acb1d4089804e00c4019947d1aba3a7c0918121008e1f62015d4452965009e01385eb0aca1dfc024803307f6022422194632d324d448c28126804f01244c98251011200c4019802721be5d2c23b92e1308e158401585232f161432015c0890066611c2b0918f2e961d540248e3d2522562c9a88588804f00ac7e6802707f600c4870800108da5c3c3d9886901a212e425e90dd00fa13e48cc9459027e37e4375844b1372439a225c99321ca379c86882cb0a8e02fa09fc99309ce13a487190e70c0a18245b6845a81a3000401890e108da5c3c3d988690f5a4b8c061850b09d2139487390dd00fa214c54090d0805700c487080330002035486f813f1e72032c23680d110ce1ebc015909d0ed24e42044c3fb0062438401980011326038c07580ed20b6420c0288071036a02247e6963b01aa437c289844b02621f7443480d10c9301ac79c40d18066035486f89932c76) (q (ReplayFast.packedGroup 6 0x42bd858321c215ac01e400b8072437c035800b14ad01ae00390db0136247c79c400b81363ce40008e3b1c7a002cb878fcd118e211a005ca5100064374275800b000e436c1fc80010f56210424b85f71405002e01c90df0016114c00a800721b6000c86e89931c7638f425c84bf00763f3201cc00321ba001c86d809b1e720004018400b800e436c04d8f390006437400084f30062437a003c3fb001615c422984ff21c65d2c86f9581197a026c79c800321ba000471d8e3d00d6001cb6993bf0222420c2ef85c321ca11bc4fe400789fe438c04d85712e96437c271865f20b600e40039390807306f404d8f390196439c027800321ba01d401390130002433497a8abd057a1ebc99793352d52216498d86cf0d9217dc284849a800f13fc871905b037a026c79c80cb21ce02ec05e804f0006437403a80272026000401c87ab0f5e1f4c003883d135e436419f8dc107ce3a14841403989fe438c82d81bd01363ce4065865f004e404c014804f0006437403a80012d5200e486c82c3139a1bac28495932b460a04a068fcc807302ec6048295052e0544a918dfa80670034ac5400b81363ce44c98e3b1c7a439404490df0016416c01c8fcd013a11c4019409d804e404c072809b1e720004b8787ab0fa604c40de8a568073134c022803a8017463cba584f321ca4d441fd809b1e72070c50f800b007249dc04e80a90fb64e42054d0d921c6439cb6c87890c723be41a68ca6813b13cc9a8809b06d9022687280272026026c79c80290006437400084e5019611bc02f87b310d2027482d81c301110276000809b1e7243942378027202600a4065805f0f561f4c3d7850526a2264cb60975b037a420c87184ff013a411204dc1ab0136438407490df0006437401390130002436c01a83f908be12ec2a784171086212442088452f521a6487281810b51026e4c98e288077026c9289590807311c4870800b8afe5d2a004c0e72105000e00186250012436c03e80011326437c01c800b1e72013c065802d0f56001c03584f908065cec872803b20b602a405f8ff7208a06cc0e290e32106498c86c84e7118a0b0c15f83d921ce1aac0b785c127a502a64c9800100fa437c01c800b09f25cec01d905b0012436c79c802d0f5e032c02793910172264c54082c92796436474790cc813b02e486f8f390196013c4c9836d21b206ec9c88a812796382c866403b8386051401d826080d7009c80980e301ca2a2201cc00921b6000401c87ab005a002c79c403980061f4c2bd813f21c5002e4c98e2900050026001800902423f32004c003008a264c267809b24b60ff471e85ed306e5e02001c0031f9a062400590e300063f342458009015201aa005c09d00063f3400580971326071c0ec400b804e404c0018fcd013a133c86d84cb21be12e4005908301ce264c71d8e3d1b36009c80990e10a9e00d422f80010072010c79c909d005a1eb441d925d083207ec087409d89f6009c809800b2106039c0018fcd21c200044c980c321b6031c04f809d019e063c00a8f3912621f3425787cb0146170450440c7804e404c06190db006a000c7e690e10002264c14080c7002a00e402195b71e72427434c84671fee0ac413590cd03ba098c40387af005a017c035c06b21bd031e06190db0ba613ec01390130016420c07380031f9a438400089931c7638f404d818f12621f2c00381af018e4dd4678840b0b8205ac0da81b720b643641af89d0818f0f2c71d96648187000c7e689931c76496c26697391b56021e1e596648017000c7e6807d004e264c06190e309f617540e680bf0016063c9f6926f003a004400f80f92d9202648e18dd304d20f0c52d82c92616588a005c08721be43840018fcd0186438c27d85d526da436c22f80272026153c01a81cd132601f405f8001018e416c07289310f961f44401884b233236ec25c8417001603440ce87a481a31a6415883a704e6099486640c78186438c0e685d509f601f44c980f303922f0418583e31185030e0018fcd033a000c7e6848b010e437c05485f51ae6134431340a99e72032c004408780063f342458e3b1c7a132c04390e30152063c6b9942b1e7200240648d3321a102a60e080a90ba2009c72f8e3d1326000c7e684cb21c2404c061809b28560354457801121b60e0c0c2854f152a0f0c4a840c3800606747e640a980063f342659198810f1754b8581a52329000e24580c7010e438c0e389931e72438403e80270152420c2ea861d0006063c3fd818701f203f2054c4030186009c80981910f9a02a406890da818f031c074c47f0fd1031e0d584f900fe438401390131c76437c001818f0322420c0e080e920b6042c06390e302a64d72063c0c709ce15cc093410b880613e43eb91d502164fb45f481868217100c27c91d51d2e1f5c03e801d002203ec07c858d2ad636ea074c1c12e1a03cc0d08626810f3ce4061800880d738ec71e84cb00d611fc8728f39019243441508f2880d7132c8cc87d72b12231c00696c6801343740048f3921c2437c236802720260004014805f0f561f4cb51905b03861ecc43484e701124392004d0e1004e404c79c80010012147c264976b21b600f6233802b8a9e27e2004cf39004e264c01591891cbe002423b852e8057438401390130052000486d8ff508ce153c02f87b1108a16942d4857128b2) (ReplayFast.packedGroup 6 0x47ecac0861e86f30db41bb4365afbe1a44322835f0876281418b836486db1e4440e43658e0244c412a8f2486bf1a4439885eb1bde07ec1af82ff25e20d944ca8a1513ca024450d89d3141d0d960fd84132c190d7e4ec898f08260426084832b83f60c8c8c3837910410ca61e382071bbd0bd63b9928f2de90b960fd96de85a30e4471042c3ac9e487a15fc0ff22410af61a78a60857708f497242b39132398c9448652856317b4c1b42a1975a558429185eb0c36071c309923d27f633bc2548eba85330e6424a42658b6e09920b8c1c102e10a5e3b9855881270f2c04942638e3a098a130c73504c10a56a08876a85270064521428b810a563a142c6db1b0109ae22e868284cb0f1c34b42638e2a2b1a130c7731be509462cf92e6848711744d3423f94ca0e9211ec3992c6608561a78324841b205c6a283250759082e1cc88f90649080e7788c9883cb26b411f8f6b047a43aa0f1ca33183107763c7860e83934f3425141c3af3a3d0a0bfc3c302fd06de34892c2806b07f431682ff04be4c74a439603103e206401a848f113a20b4a23828b0d3e1a8c4ee80c5032212fc16184ed036e4b42067cae7019d06fe83b8147208e118c81f41b9a0d23d5c0a3902883674d5c03480671fcd06be17081f7162256120d6c753243d06ae0fd82e704b61e9c3fe41a583f60b74bf98a5c8337104434881fb278e0dd20c9d0a9245506360fd90b8830f0e949254179a7b215520b8c19d2ead05be1bb8a4a829b09543b74145a91a52ac4c8413f8bd637ba09cc019001e5f041064131a5d253642489204824f5b0c32c410b846a3ba2073cfc91fa208cc77b40d18c5e505202bc13f0e66015c31286210e024ccc06891fd053e37bc3c0925f09e20012068c0570c4a4ccc3808621027e47f414f827b2b15015e09f873300ae187430b8a2d0e0201f40c68781053e5b7202bc1272a32018ca5380d100ae59b40319519024e529c0688057027e576c37d829f19f503463999197028a59b40c686fa80c705d437c4057827e1dfc31385292bb6015c0b780d1053e1bec073829900c5039e3e2939080c7576c399951909e2001406886e103b2070c09f829f0df605bc031836481a3034409f877f0c4e14a4aed951909e200140a6873301ce07641e680b30406082c19489610df604e431893150a865d2a073c14d03c9034609f877f0c4e14a4aed805702de147446e951909e200140a681270e6655d40738def175a0764085904503860efcaa8872d06560d34a128f11026203420b7c14d027e0cb41d2414d869e05342948625234647ec5308254829b053432b81270df21c040b8816f2f7628b40ba4171a4ea001427e977a82df188438080dd0df204fc4a8829f175d053609f87230e3a47ec31286210e024ccc27a8950827f04fc73686250e02037432c87230c424ccc37c93a7024e0534c0d8bae82d71dd4073414daac21ba209fc13f274e463c32e413f8df204fc32c93a70e460b2c09387331b4e45fa0a2c7332b12148c28e8623086104fe37d93a702731b1409381e50485049e09393c30272049c319852311c504e64e481278c66049cb618dd6824f049c38086230c66375c3b887332cca13c435a8e9d29460a64073820c8263282cba3899c824f13c431996d72f66384436993a31bae18cc35a82932dae49b2090c04100863b92088c01d2671043639995668217078ca3540fd91aa03d63c880f398022be40fb8b5c8073268401c40e9874a0d9a073c7372739038e081981e81ab5cd4ae6817081a33314c2140cf8b6e3aa415d406b810a01aa065c0cb019e240a065c90306e2482c3a78085017a0344065822b27210346481837124161c6c05d8731017a45fa067c3712416468c3b797f908120d3c22c40cb86e21dbc9ee40c78f222d9a061c21b000102a68df89c6813b54fc9c693ca813717cc1e580970852328a044c3c11ad60652035d595136500f6bce90a0805b4f341cb402b80561e4c0164039935607dc4df402d805637341d2802c806317ac2f68382805b524c01687ef041e42ea016cfbd00570bc4580820f0f42524c92a40298792490a005c00b1bae4e9c29494e90a0241b2013c193201240841228f0080171134bd581791bae0d0c35e8dd70012002c36f80268017375c00593510012549cac986e327ae3d12013c02700523e2c12290ca8053094c1238f32804f44a47ac824d2165002e1a197ab0012111400686590c624a640bc8dd70d7a1b7c7a24009a566369432e40078cce2e9a001c0af0596260a000c00b0972002486d800708ee437c00190dd097a3f34c168e3d07f60114000809b1e72117401390130052032c02f87ad24ba063c9f8908301ce04342a6939b0885002e000809b1e72001c22e8027202600a400490db08ee437c065805f0f6621a40018a288013002c870800708ba009c809809b1e7200a400190dd000238ec71e854f01ea437c00487ad2e1e211c7e681ad232d00260139013001643842a7800101363ce400190dd07f2001c014845d21ca093484e89931076497420b84b9097e3f34457818f033a0024498400b800e026c79c800321ba000423e847921be00c486d400781363ce400390db123e00e4871800b000e436c04d8f39000200ac09f91d10f6200b409c402b8016001c86d8027202600048708e49005500e6005800721b6026c79c80272026))) (q (ReplayFast.packedGroup 6 0x18e4aaf81872cce525c21a8314849708dc0198e96846f002c0f7800d1242087e3ba8684842717a496094730b56002cad641efa58200cca3985652a4a002c00687351d8237bc34241cd9a8a002c3034187a39619049d04183a8660a9a0b6c00d124200ccac588d6823f43dc87684691e7d04669a382ae806700cc0c140b387e6053c7ff40658042190403240a780f60362032c26f01b100ce00587750ee22b9c3b98777288255ec342400b8a721d6405981cd043e002c0328ae70b5a51cc20e80330e461dccb7e84b5000a11343ac9239014e4cc41b540a78096021409d91af04f500ce005873501660734019806528e61d6429c844d2c3101962f480650e6a1d640058539239600ccaad8fa304250196a3980b30ee64774033980c801700cc0e680b30eb214e439a811f0016006403b985702da1cba005c11f00ca029cc10841d0a720464005811305f2087c3ac80850e6a008c0c3927124460e94b2f87b6830f0194053982105f2087c23d83a50495047e2268064814f019400585ad15ce07340598759001a14e42f485672bee1074053811f17f607bc9a4818705b218f476c93a483df1d6400687750ee6131465c957b04ce00142c08357293d061e0598ae7006607343ac800d0a721cd411b9348801716b45738033039a02cc3ac800d0a721cd4b08818715b65e5cb098777085e002c6fa93fd046d01969608033043e0734059800d0a721cd40f78065002600547cb8041070205b49be86430ce20e94b8241d3a2ba45a42318f8880cb07bc006806528e600346fa8033039a14e42b18a4107f617d427f96af087e0b6454396b911460a9c16781d319dd0b6629c873526923a84c1180a683df00346fa81cd01661d6404285390e6a04ec09e94730092019413d8401004607bc241965c84f71dcc8ee87b7249a0012019c5e9006616ac3bb872304f61dcc0e680b30a725e5c2b3957b000a2a1cb26927e8557474c3db411f814e047a11bc6431a8e004c808421f8b5e1d648fd41cd8e4e060e0068ec08167491c0c1830f01664b043b88d45023d036635883d30d6901969ab80d900c9061e20e8ada83074b043ac80b30ee24d240c18633001a14e439a82f31bea087a0c1c113014e51ca059d2c10ee214e49a2863f0c820c0caaf8f97001a0454a7e91cd015602cc05a8df5207a4d3419898091c9d04763f78af4801716c43ac813b00161514a4f80a7049e007c0088477023a1cd43bd82d90306470c26e93610e62061c8e441838016047439a82d902761d6423b8017002211242a2844d293e029c1278183030e1c543be81cd1d860ffc7598dd524dd061e01287008307047438a813b0eb2005c00e8545089a029c127949f061e060c40586b116960d820c1c7150eb25fbc1b7411d814e4b0409d8545089a029c127945f001647c4008801d002e007c227875908ee527c0e682d9023a257c0068e2f02e246d435682aa823b005c008824f28be151400f844d003a060c8f881cd1cba0d3c9378ee50749002e00580a7003e004400b801d0e66195422740a7847e04ec3ac834f0a8a527c23d8017003a1124226830f003e061c39b94fd0866029c005832f0832591427296b1240e08dcb32811c89cb0d3c0c38737003e5ae48bc418782760c3c00e8759030e3b12219c0850e6e0cc43db97fe814f04ec187801f0022029c72787d90b0108fe00f843321aa5d0c7d6801123a61cd408a85ef0e0a08fc1c5c545061e02141c587b70ce110ce00891d30a8a04ec187801f0eb202143998433014e0e2c3db810d1f1910cec0187330022474c09d830f0eb213940918e910866149ca2c980d2c2d13961cc84db80ae47220e3c1c7237113465d4874d1a01133e0f0942682173dd487782392239039e073810b1dce09047e0410b849a042a266c22b017a5c42264d43d054d12fe27f88b8897b048c8c98dbd286a09ec8c044bb8fae25e426d44b98cf650e2210d2b30841026604c800d054d12de03491d301622192257c59f02bd0e260fd8415063e207c41088910711127e0c49259055d126ea1a9700845b115c22c802104591266b038a34892f1054aef8a48892b040c05444798ef235143bf800d1f4655848c1845288db07eca63446b8f22312a225c7252ef63afa1ecd1b707b2565c0ff8cd488631e343ca89f50b36314a214c31d152110662f485eb2c89105e43f87d0842b0e64a8782148817035c9fd43fda15e434c11a940881870dfc06143f9878e081c19a43af9bd6081c1d7420b8b76082a1f3c21b06c90f861cc950f0b660c921efc04b30a1092631986b104921b9c29843d9ab2e127a062cd95019a0314779419d86ae3fbc8a9417182e20674ab042a18a4616e447c98270fc60a821e6c5e919aa331a1dfc9d70f22277a1cbc0552bdd0e46315837503f619ec96743658cf60b740fc851486bf5e3c00042d1806e15ba035c34f2e3a01ac0658731062e5f7c3a787e32eca163c4d4841313421a4499f960d131655d44d1406b862e01ac3988645062e0d7c2f485b91bde0d9416886e1191e1c942b394d300ce1dac0fd876685a317a432283650b720c5c16843658b7257121afc7310c8a0c5c1af83cb0dc255d460f85ed06ca148c04b93b707da418c9d743658c8a5f7c502843b27ba1efa1afc6452fbe0d7c21d8a05062e07ec34883651ce21efc1a790c522621dac14f825512a2) (q (ReplayFast.packedGroup 6 0x3e5c8ba41c383fe08841379386832f29ec065819703860aec5ab8a2b047a0a346688105069e33cc29993a703ea4c542068178851b45cc0cb41c39a0a317c0cb874f028a5d946684197a70605b41528af3051a3414684868708ba28ac0cb8bb106fe086c0c68b57078e07240e1418d84361a1c0c681fb2fe9065e1468d052bf22d5c0fd95f916ae28ac1528af3051a3414684868712fa065c40f889111fa264495c84131966343c66887711a8a0a820cbc085263a2ffc62f819719a20c8c3238101153d0a961468d051a121a1c0fc928b1142200451582a51762021412d82dd18bd0a961bf95ee852f032c12d428d869e11741184267820a291a11eca2b0b461664689834f19e5084e02b9628828b0924902823d03ea07e41098af3078e377c64a826719660d3c6798a37028a3422133c6072889092690296290686099c124840d082a32cc2de8fe284cf481433d9634849358a4902834319e614cc133855110e2224412493b31a11099e902834319e616545154249868633cc29987e30b1e4b74b6d8d0e847b48142a686450426092464a84130d2208f454f8c9514560174125843b218a4f347bb424b8be623440d98506849358a41098249081a105465989010a4216f4afc8bb10fc61224684979d02c654b2124c34319e616f43f18d090c5619ec51591610c9d08f610984130d2208f4aef858f08265cac515423d8d221f8c7668d09176218ac10d837b0c9e2284400938304b1084e5ab9205032f065c1098c9508261a44aa4832a842707ec1a18cf31c3a28aa0cbc08506e62ec20b6d62918bd04a6b808331126904862c3867081431bbc51f409ba76e59dc15286f8811b19eca68407581fe026a039d5f3285101be09080a080b301643ca806e80e309c4046824880df01643c6895a80b301cca248953059e01cc02c893f0b7204a448280570fc625244a582672b724a2a02cc07302da01c403788e70206065c3f687f110de016416780752402371c4a392eb1f4e250a039c12905e601bc03982dd051a05b440987f31d6105b602c88f70f2223ea094c12900b201c403a806f042625ec47d816d12d214d42e5416d859e084c02c88fb025225ec153807100ea01bc2f4816d12de14dc2e542138426015c3c8944912a5084e094823d0426092c171879100e201d40378949052e0b62171c2cf0e6201c403a806f0b9a221c42e82e32cca17a43c889491cae24fa171c07100ea17344458837078e0f0c3c8890b28a624a2125c2cf00b20a9c03880750f2224f4a5883c3001a0b8c4a1883511121732109c24b00e201d410988b311120c3c6e385cd0f220b661678059054e24fc16c8942861f04a411ec791128d084e167812900e201d4039823d04263864352830f1296015c3f189770b72371c4b3421380e201d44b98dc70b9a17244b2896d0bea084a187c07100ea01cc6e486a512e2252c6e3874f061d08f6167805900e201d4037807311161fd418a83611b921a944a5874f25ca065cbb2823d132d0c56445883700ae0c544a7879713010c5602b82cf0e620164153807500e63864352831512960f0c6f7874f2c665e3431886350bd23914aab95c085b317a40b6424b80b21e4447b412982520df416c893882530df402c88fb06fa256c1d382cf0e62016415383870bc616e474d80ff049624641e394452cca04a2125c07104961d240428926870f0df4167805912d23e9c4b78387106221bc97588f2870f0b3c1be895b00e2514cc2289192bf2249a1bec2cf0e620164153807100de1e4447b85e11bde3e8c494890b28a620d43f98de1127e558c74d43618f22253a18ac07100e624dc1d88952861f5d944b142e380b20a9c494893d28a6511448542d987860b3c02c82a729bd016602c82cf92ae1e444c342979b8e1054730405980b25d241e5962f00ea01bc03987750ee64ad41678d7d052e3632167d31325690166037807300b24ad498b93131af90166b9f8059059e58ccb178731118e067c7b0973b22664662036c5bd0a5228b40314059859e16f42f6806d0a3e522478f81d723760b6416785bd03ae17b428f8f1f291258cc4a5873100e201bc039962f26ce231c0cf89f305c617647dc805918fe04147df89690d7e259a16cc2cf0b7a075c2f6851f1e3e5224398807100de01cc485962f118e067c7dc8c7f0f2e545448b42cf85b20b3c485890f11fe01bc18789150fc6252c315867914c50c3e02b8797122d0b3e16c82cf2c5d0bce3c88908859f0f1417983c5019601c4039830f062a241c167892e862b0f142f689f32c010c3e3f1915485b316e4b1783c505e60b6448842f385e6242c3c8891885e70b8c0658105049624a43c8893885c701bc03988e711c22394a298833091e511c17188ef00ae23c216cc07100e624fc4748907125e0e1c167c1f7290d0a5ea608296854f517c95a426780de01cc7cc424b9c66514a11bd2b32095024e394853f0a7614f4032885b0126008a10fc30505a507be4e080850ec61c1c38192ce839b01ec03e80b5016e5f0a0c3c735001a00cc0e685ab28e64b0492381871f52109402b81ef0ee218cc10f97b501de525475b837c843f5ecc4da9835004507be2f48187001a002c2d58fa928e600cc756957b043e562a0c3c1cd03de35c411b91dd046e01f42d581ef1aee07346b89247258251cc005800d0a721cd43b8824b0eaa) (ReplayFast.packedGroup 6 0xf043ba9421060601340298fc72f06592c149804b06c60fb4490843e80a70c0c1e091d7287e0fec72d8737009203b401181ff0f8e0ab40d1845680a3396c1e083030732554c1948e172fae526a026c3fb1cb60f043ba942106061cdc1368269017e00ec00880430e5e01341cc95530ec25f5c8d582c104c501361fd94210606396c136803b00860134a7e9213293608fc1fc9331274e08c2026c01107821dd41fd87371f8e5e0cb2592172c320fb421f84510bde137a021ce5b07821dd41818737047a03c40ac95532c9500ee72d83c10eea0c0c39b80231c0e0cf40248ddf2f05006e01d8021003e0c0c00d8405002a1cdc2018043000a3a842038fed08b202ec0588069215235043a9913b0b7e17a47f9811b03b1010e01d8407080a005400f801b00420c0c39b808523a6010c1558fed1d42064a021c403003e006c181873706b20d5c6a087750de249a49e2927d190a180c3cd81b517ee0b7a01dc04300764f3403492ad1dca49f201dc099039e010c01d83030e6e0134058927d08aa114c3ba85770cda0e648e4873713361bfa026c043207a01341f185010132073c1cc83c10eea1cdc8e4861f0f01013604c81cf00860d5c1aa803b07320c0c39b833f190a1154229865f0ae215dc2bd804d06124d14336810d023e5a6c028805320fa11a478a405380b611a402981bd03a5016e7c18f4d1e9232640ef86ff043a28e478e405380a611a40e9916b220e13bc9ad87f90f3a474455e805b026901468ac82411ee1013604c8043190a114c2bd85770ae2115432f81cf06ae0d5401d839906061cdc19f804d0afa4c54336969b00a2027c1648600813f1bfc64c911f1eee08e4878405188c6118483b8f431f12348c0de84e71f160ae47a5935b03be1e7410e8abd1e42033451c8f56809b1efc2308506808750841818737030a1f5c9fb80050692061422980bb0fae00140e7839928421cdc2df80431c3e4834095404380b2073c1cc81850b7e114c27180bb016202dc3eb800527ee115cac0803b28420c0c39b836f0ce2088421b91750aba08f494a953f0dfe326483b80510376013402181d9031e027c062855f037e3bbc7c185fd1f15027e892911f1fb23d5c0dc8be0809b45d4a6191bd009a36e404f4185a8420c0c04c857f0aee0dbc0c284512d7202ca0c2c7371d2e115400280bd1f19026601d93dd227500ee0e7839906061cdc27989791a0e0d74184803b03e602cc04c82232f46161c33686fb239102ce18187370afe15f433597a28133073c4bc8d0705c613cc1ae8309007607cc0c28399060651cc04c83c907820cb419793511d6e56d405f8345027a1834bd191b30cde201437d917b0d6232640e58243050602cc233855f223d0616279839906061cdc1e397c1017e04f4bd182210cd6150c102818500825e0a0f9c0990076341c4bc83030efe0f241e394eb04465e8c2c5857f07e9072eb4b82f30363442c8b6909718150266279835d06124e5201dc1cf09e6341c1ae897906120b8c39b903d06aa0d5c1f1803b2d9a0b2417b86f7123a0f1cb2393eb236500ee17184f3207a0f8c0e78d0706ba25e418483030e6e00ec04c81b1039607cc19681510422007431e92532d8907ce0e7835506ba2cca0d8c1cf05c600ec279903d07c6341c12783c903620cc4909967903e506c631181b0849f0b8c5bd4185878e0aba04cc1cf05c613cc81e83e306ae0d54683897928420c0c04c8b7b079200a4311967c81334e5ca7b861d0c4a290201dc4f3207a0f8c181824f039600ec00880430052061201dc979049e072c0d184f3231640f41f18d0706ba0c241cc83030e6e00ec26a84cb0132458c00e8211012e561a108c5430c62084204cd78307920262127c4f3207a0f8c683835d12f20c241818737061e0c4412780410662484c2a1969b0131093e1818979061e0c4481e824f0046010c18ac02916f50c4657e8d06861f40f4c0a4309a7aa6032179c9c10d222dda171c1cf073214b48e441d1aa56090a0e7d42106061cdc04282e312f2341c1ae87b70716048481e81cf24fa415cb649219008e1ca42c3949703c20daa0e7c1cf2842341c4bc808506ba1edc090903d09e61cdc181822303a219c20e7d4211a0e25e4042835d0f6e048481e83032a42073c2c3934505e65c540ec42f39da20762171d3dd05c5048618187371c9e04841b342e3810a48aa16cc41503f6032c1c4870b0e1a1944a558a48859f3fc463d42a798d22afc62242a58f222f1a0dbc1fb036d0a863c88144851b167caeb426f81965902132c8910119092606b981c842702bc0588de882db429c689816d028a065ebb282552ff105b662f8197192a334412482131a0905168538d132bf2429c6898731032e32544be8bb104de317c0b68af3078e0994684814504361cb439387210e560c24183830506be5c4c5ff83e9064e0f4426c97fd1a09099685382bb1a2505160b68af3078e0514105c1e9286213220a2cbb11a12086c62f814517fe0fa41e887971a2243ac33d828c828b05b457983c7176209bc684821b06be317c8538d13032e32544be976f054234140a28cd104160f3413283d906210a860b68af31762342410d8a2b214e344c0cb8c951ca20d0c10383af19e646840968f0d20c20934829416d976209bc62f90a71a2605b415d8d0904360d94146c0571a0909be1bf8a2a847b))))) (q (q (q (ReplayFast.packedGroup 6 0x32c0f1947b0e6202341c288a117ca208caba83232fbe040454241c383f6078a0dfc0cb272501c60e683c316ea01c20dcc77128890246a8c80910a4617acb1641b5802250c487541b182d62f2a0d1cca103271e4460d418babf2087a0c2d1fb23461d44530417d81961e9a0bbc431011d05362f5814d1f85059e02b8b2282b31e5c090414d8a3e1aa209ec1f91a3d04ee3c889e8826b11ac67c4121a8ca00c602b8c3b024230f409e8c430cee04ec0a68b870016232c456815903ea07ec0188b1d0e6e04d474683c7188a14a4b328c3f307653c47518a1682b304f4621814d170e002c465889900ae30ec09097071879053609e8c430196015c61d8121187a0cfc1a6829d0ee2473c2cb8b1c827b279402b8c3b024230f433d813b069e30dc09e8e8d0532311461c8b872f3a17dc10d812d21f25d14830413d869e04f40a0c14d2a1d04f6090971c8277032c02b8c3b15a204ec58e81fd2a02310c0908c3d2516228441196a706462f3c3ba963106ed04ee02b8ad11876048461e813b00221d2c5c3413b8196015ca808c4315a230ec0908c3d0686566c2de8529170e018c1cb9336826b00441a687710022473c14e4121824233dc62141218fc62794972874f07c22c74a878c13025630fc1b880571876570402e869103f64ae4450880104b6096416d8219024104ae31c97732dd21b443b887310fc64b94a9d934f03d20d4c23e96fa824354ec61f95f9163a1f8c2c787310196304c02b8c3b25722284411931d179e4f0c9818c2506ee559208fc0cb241d04463668b06821b1f24bee865c81ef1e3407940ed8f2a1e34a28946d01da588461a40ed959e2b4456991e9159902ce3c88cea813f015c8e240998606070c11e400b9382021400587950f1a0262005d1c501661e543c6895d013e5e6c02b8c690eb2270404287350a72002c960947315c203fc20693cf165a004408a811b0a522b9c20e8ed3248255841c19219018b49f4963409f8f2a2704042878d0ec61cf463891c500ae31a43ad809e81671e544e080850f1a1d6c8e480b30e6a17a46f780c50133314c04c89f4818b2b8439a805718d21dd44e080850eb214e4960924728e603fc4af840d279e2cb4848811b070502ce4e0808501665e6c3b140b38f2a1e343ad91c900ae31a439e875d1c4a31c404fc09f298e07ec0f7409f889a004204cc73f0b361d8a02cc733061900d602c803480a70164379405180b2059a026c05905d100ee80f82e105ce2b82014d6e91bae325a008c0112bf251ea00dc33b07922eb200bd689044d0046028804d0036019c01d83fb28420c0c39b80530022005c81e927d1c0e0c54011401780360fec1819421007601340288017013e1154008806700a61cdc1b78369016619acb7c82230ce20e6492997d90b0600a49a8836280530fec22a8d29008a0124014978303160f1c093827708761ac48bd87e729d61bec0e88c990361005e00883fb0076019c029942106061cdc49d908f009600a4ab0401187f600ec033805328420c0c00b8011013224ec65e9581017a02c405d8c8506de0da433583992d42110421e978d1b4660f204cc03b07f650841818099013f02f464284512fc902661fd803b00ce014c39b967b002e0c0c22a86312a9a0fb2029d421060602143b887b705ea0dbc642830880a3006c01d83fb28420c0c39b805100a604ec07b893b0fae1cbc642800480a7019c04280530b0e4d143b8827a80a31c8c394801b00760feca1083030e6e014449d8cbd2b02014c64286710c62598cba18399240e4722028c7230e52013400d83fb28420c0c39b813b027a15fc0288455013240f41ab940b009259ca04cc57f0036013409d813d00a20fec22a86390c620c0c39b87290e46287c01d94210242027c22091ad087602640078045005202bc6b38dd90a49027e76686310e461ca400583df26a218eca7e877f2f05026639183030e6e11048d6805b80520762028c72300760feca1083030e6e02dc05e8c8508a24734703822700923b3446189332f05013600d806707f6508418187370026006400e804d0e4618f40f68df703ce115c22a8ac3017a02c400582ef1665013600e806707f650841818737010a013402880530b0e09ec3974053927602ec0a04051809a007400c801300760feca1083030e6e01440298441230a34f41cc85bf24a6108c2be4053a89600741fd87372daa156c2b191dd0e5e5dc40029269278a1e6c9518c8505be0b5c9e84051803200ec1fd830300a2014c2f893e1023615a449d8cbd190a28ba029d561175a1154229925f08965532028c3fb00320142026c01907f60c0c026845508a6557c028404d8032010e05880bb03b500ee021803b0c82013413a96828077010c72d877507f6508439b803b0022014cbaa967b2d4224ec142897480a700441e083fb0c7218cc35983ed2f3e4c1a021c3c10eea0feca1083030e6e010c029803b2f1255bc08880fb01da05dc3979553066e5e0c32a8c9a80a7010c0268501003a004c72d877507f60c0c57e845700a209849a4913903ce07c46f1976880a300740098edf14e21102026c0131cb61dd41fd873708aa114cab8853921fe1102021c3fb28421cdc02680b108aa114c02181ff0f8d010e005877506061cdc01d8043021a0562026c3fb0782508402680bb07ca53140be826d007501361fd80511cb6) (q (ReplayFast.packedGroup 6 0x64025825301c1012e00c8d4300a2359200cc00f0e661cc400c8b0b24e2359473c8025001e1ccc3be873703c203b200cc119013a006439987370cde35947678ee1009e032c1228e931c5a4c3402584cf1c2a03dc75c8d971d4e379426081bb00a5046604e800f1cf1027600c800f0ef61ccc3be8737023239bc0a381e10096133c1078e6909c235fc04e9622828f003c08c81471a91012e0258d828233094c00c8d5b001e1dec399877d0e6e091c69f81e11b06133c107804b09c234c4b118d55013b07a426089c103a100660078019013a04646a482471a7d046604e8019001e04640a3c24d1c1d0466129809c81d311942348d5e805313cc3bd877d006202fc49d80290ae201240ab86f4813b00640078d651cf200961228e2c8033009400c4051801e090411d8d488033006408c8051001e11f46af82531ce5006608c805100321ccc38c877d0e621cd40a380e91aaa027469a854f02ae052c2b8859b1a725b4c8a9851f19ae35441dc96a5198503a639987350e6e126c0a38155029e367c0ce816901d24efa0b4cdb50e661cc4226858b1b7e1e1c33e41478e621cdc1cf8b0c82330064007877b0e661df46b28e7902321bd46cc80e08233014423e8ed702ae15c46b281550e621cd40b440f7801e1ccc3be873703c20d6c0f480edac46083a074c00f1b5e0d6c11c8da8813b1ccc39a873709350146018800f0e661cdc279809d1aca39e405f80770ed6115422985710af615fc76d8de500a219bc070c2391c9501460de800f1cf20324027877b0e2a1c443be8ee10ce60adc27781c900a21bd48e881472d8102763998731193100a6399873508ee2332012c04b001e1ccc3be87350e6e083c3b58d870886134c08c4019825e3534749800f04a63992007c029013a006400780310e661cc464b8c99004a1b440c094f88053003c01497be813b00a400780e90e661c5439887370fae1abc7388d6519320604012820f0f4234fa014c0e900525d2c04e402981d2003c3eb877b01c200a426f40e1801e1ccc39a843b0139006639987370502083c00c40bf88e2119c75c409d801e00c407487310e6a27ec2df80779d6a11a476b4029ae42135a00cc28100320274007803100523b3c6cb93571aca5c840d84029801e00c439987310e6e326403b802903021e846ba8e2326ae513204ec281001e00c407487330e621cdc04e80bf193200a40c087a12e9636140d140bf850202fa04ec0e1013900661408019058a47f205fc7330e6e38b407b81c280ef003c07487330e2a1c443988c99192e4d3cac688112fd5006603f800f01d21dec39987350032137c21d401980fe003c074877b0032137c074800f0e661cc439a8bc30502073c00588cb113221b407640199c360a1c72a400f817e01dc007807b00324a5cb6e41c9808e360a0b4c5930f262c3205fc7310e6e0e940b480dd0e621cdca498e93017e06020b4c1cd0e620374399873702d207243d0416981ba05a40e4c02505ee009438a87110e621cdc05e82c700060e940e441698e6e1ccc1078168817f073438a96d7017e072c17b41d18e661cc465f41cb817602c428d41a39a7e11a470d40e981d2073c01287370e62524c0d1844d0395073e0e687370e620e74a498733041e384c46a8aab238e03cc1eb8e7e839b57f42a340e98e221c643988737039a0b2416380e8839b467401291fc83971cc439987371932237a0e4c7150e221c643be873105920b14b6b82cb06ce0edc6d986bd1d55070e39987310e6e24b20d1c12f03461ccc39887371616237a0d1c1a30e6200943998737041e05a41d287a101ba1c54388871905de33ecb6b8367069906d607b87a08363118c75c41a3804a17e20c9cdb307d20e8c3f2409b8ee61dc4294809a8217256463e878f19da31e2071c03116d644aa018d47b02164b8401880e3146e068a085c031057a51ea018d47b0062042c0e18a6d2c562f2a085c1b10f222c640c9810b28f61d3cbef81b5263a2084439834f2eca2944a218c1280632c640c9810b036a00c419181012fbd00c60e18193104221cc0e4947b0e9e0d3cbb2803114a24bacbef41c983ba06c20e1c791036106d60fa81fb274e078a0c9c1b101c6064a0d8c0e3194251ec3a781b12b8251ea0d8d47b069e038c6508a51163206c461181e303f62944a3d97df0ea65d9470e8c8c836351ecbef8753010a2c649d393150fc607d4bb2840d0b1e3234082853302f1062e318874f084a10e4534410baf9651ea071c0e300ae12c2071c65f03c618ac0e18011019619ec07185eb02d618440858791170606c43898a55183a209c0dc889925162b32085c1c30022038c2f5816b07d218440f1867b0196197c6118b99194a0f9c10d852315ca06d44609445078e128c3c240e383c6070c33d80cb002218ac32f947b0216320c6118b99194a0f9c10d8ae5078e3a34105816d2fbe07243c2973f1d822a140718c8c8217078c0e1867b01960044315865f28f61e3c3c8860f18222e0c10d81cb1d9212e444b88a100aa2094446880114aa383412b8bcb03621ae43c182db0782062c2f486fd0876343430a810a83970044a3d81f503f22b341e38e8d0946082c60b97df0f0a3b04b9f812101c629b20e1c1e328f61cc458c81cb0f22070c065808d1142208c98e83232fbe2f2c080957514d9070e0e18b1883972c640f18c2303f6) (ReplayFast.packedGroup 6 0x55c20adc00f22fd051e0078d40822b003c8cb40cf801e1e0204cc00f0e5d01069a085fb0bde176402084272d6a4b5c39685b71aee045404c891b019e0e8cbeb4115884e17ec0d38152814334bc6078b691a3e2c140508d2c8133147c21385ef15ce3a540a39723012a17bc21396b509ae35640ad9105022a159c04c91dc822b003c08a83030eae157494391dc82b7051cb918095084e17bc9db85b705a1051e46781470bf5055e2dd8488828f109cb91818902ae003cb918041084e17bcb5a84d7094e051a0abc55d0911051e415829b084e17bc573847d1d2902863169329103e123c17f81fd014257c20a2c75b255e49641c183a507925e0a0a0c5e5004903a63c6802d00ae4702016c795005902fe3af8030805b51b4018829d069a1d6c01683a31f3a02fc3c68b97186a066c59640bf801e59541d6402d9c8200c4a3681210b3a00b43468f9d02e65eda016c73b0e822e5a012c0bf004a015cb134025801e481405f8c5502da05145c5802d006200944f481570242104c2cf815b08764c0c5e983e907b644fc0a085b315aa051c074415b801e00b401880bf0242104c4f4816d028a2e2c012936717a60fa418083db02b62c84065828c82b717cc46881b30bfd03a601680310b3e02fc0748b2082af02fc62a8145005a48140128b1702ae0f2408d820d14c21c9c19b4157817e27a4016803100ba032c0a28b8b240a2c841cd818d25ca315a0a3c0bf13d200b40189205004a0f240658a6126c642fc02e910f024105169028a65240a02fc016803113d201740a28c5700222c8409081050b3e00a462a805718b605b435f81470b664f746f68f071f0e464cb2c8f6d0dbd051e05f8c57005a00c44f481211642167c0148c5500ae316c0b686bf020a01749ee91ed08ae52f47854145801e481405f81470242051462a805718b600b401886950c620044590875313d2017408293dd0a0e3c24b3391932cb256d20a3ca65240905160168011017e2c8401892050fc6163c4f48029032e0482016d20506860514016816c828b48142de91a3028a44349024145a40a58cc05f85bd18ae311c012814507923b345c580cb0cf6086c1af89e901aa04b400796332a1e1c6c2669060828b02fc62a4141801e0f2c2f686e11bde2a641f4950f27ba17fa09fc74f0576570209dc68b035504ce00785f1010d04be0079366823310342088637006103de008832481db1ae490340e983fa09ba070c5090061009601280bf13d1014e2098030805b015c016402580a600c490280250281014e902834f00a611745c2405380a61f8a06dd3dd1e0d02fe3c8816c80a701740078025019616cc2dc8123017e014c06d87650b1e11740af87df10360c7417d80e10d961522070c45d27b9036e22e95610c4a036c78093f523a5036e22e893b23dd02fe0128a4f069e2d2406d85b9167a4bac43a87e100ba02fa06dd343004a0d3c5a48599149e2c2409680e10b7232bc06d80570fc62d3c5a8867920fd03860658b3d0266056a06dc02516a600941a78b49161204b42cc91fb2d2a1d3c33f8b50817f032c59e8133095d0276007813e80ef07ec0be40538202041454540518d2233b4018402983f609ba012c025005100b63c78050804b014c0168025068616f429486c500c64cdcbe4801523bd014e0169633004900b685382a118b9009601292048057032c0fc96ce804b00ac0a28025028a04ec029807701960044018802b00ba0a8453a81211716104c2cf810304a25cac62c887110ea1dc444887e12c3e057456a812d078e5114623843b0b6600b47b94077806200ac0a286910049014e2dc818480a31e4462d402b80ae00a60a282a12c4900963c88c548033003c1e0877500ae56248e79768801f00643be87370052009400786fd0e661cc406b802a805300a423f80188057127c015402980320d740188051004a003c39987310dfa00a464c8eb908be3b3a028c025001e1bec007805300a201da029c0530e621cd404e857f0b7d0276399873119323b5a029c053001e01de7398ed700324acc1238e2680a7186c00c8053090e006402980db0e221c5c2c6847f1a35014e821801927ba01462408018804b0094398977c804b04bc012402980321ccc39a8e46804b00643998735004a3a2401480311d2611847238e8280533a4c00c8481001e3994012935100321dec31380d7038e0b5411d8000804b006423f8731004a1ccc64c8e92804b1ccc398873500a214a429180311d2610ec741826b16d61b440c040198032003c38080ed004a00c4029801900a211c40144053804a163c01880531aaa03a46b2405380a6006439987352fd1009601280f71abd009600787330e6a01dc07b8e731d6a0fecaa1802480ef014c018846900ee186476b407781ee038404e80530032148c01887330e6a10ec05f8076804b094c01240f78c4a014a076c5290031038600c852900a5027602980190e221c5c07080ed1abe163404e40ed8b1e014c28280190e661cc439a873708fa00c4291843b025e35546a68bc307422704005884f08e5038602980190e621cd40708d5f0afe5ef2070c00f1a9200643be87310e6a1cdc04e857102ae34d407595d9232634c41578d3f0512090c2948030813b1cc439a852913f5014e00c8051801e1c02027ca3d020a33aa025c7910241006600c800f009638dc0288e788097))) (q (ReplayFast.packedGroup 6 0x9e0168027000a3e7400588cb0632206c03a878d0f2a04bc5ef4027800a3e7400588cb103600b4013808f26521e4c3c6809d1819023e0208027000a0c5c2814027811e0104002831702463e7400588cb138200b43ad85eb0356057c76e83a502ee0244c1f809502a60a8c013831706f1025620682e4811f010400283171f3a002c4658899138200b43ad842b074a025499693c3081a477c04787b70361025618b8a5303f64ef2002cf9d0016232c4568899138200b43ad94c901d20c0c02081b9000a106c97483c70c5a4ae40fa833b1cce43ea002cf9d299206e40a680e900820c0c01683c70016232c456886d1132270432281e30c5a4cb495c840d03ea399c19d8b4d01fe079c1c08095004603c407581ef03e6503c01280d304ba51a4b5e95f52f46001466d81c708624842069c303078e0cec075838107d6034c9b284b3058e0014bd181c708b507ce18183c7067603ac3168e6700822d341c08645091625fc12e83eb01a64d9425982c72d725e8c0e3973a83df53247ce802d1382002c465889903c64ae40fa88ad0c5a4cb42068e67037234dc7d290ce83cf027401641e3837253ea0a6c0e9008219140a641b9a99206e401641818ee206c20bbc77103620a7c9e14133826600b2047d6f305464f0a01bc5d7004900b68e2808f29ea00dc01689c1010a078c44c97f303020f240f3879502ed079e4e0875b0362079c99692e883cf1034b798d3703121e8a0c0c1e3005a02144e097f3299100de3b891cf005a270404281e329925fcca7a402d83c600dc322875b005a0d343b895d51206473ca64818129e9078e322875b1196002c016834d2baa240c7ce81a92f36002cad2868f0ec506a62f68771019e14a431b85b72e5a3c7c0d48e5f284a58444f087291f6e1aba0c0c81b2fe607f4a9b89c10cee4c745bc4177806e19143ad85ed299203a4954868f069a002c465889902ee04840c0976d25d1060656792bb185d05deacb8126811f05dc04781fd29e9023e04794c882ef023c14e800b1196206c44c89c1010a1d6c326870b0db1023e14e800b119622644e0808f0f2a1e3457092bb18ed023e074829d0016232c44c8795238a57543c68db6806f1dd401b817703c606041a6808f00160c2c46588991bfa5e6a0f1c037078a17b40d54177806e0f142f681ab02ed00dea7a81e3053a002c46589c10eb6240cbf980370082079a01bc29d13821d6c481800b11965fcc44c8645070607d4329840d006e079e07494c6806f17a42db82251ff23a7c01b9417066654f20f1c75b261e1e342a6879515c20e4c3ad829d1382002c46597f3298e0acc84886450f1a0a9a0eec33f16de2fb2093c5b7024d074620780308393032c3db41b78bda057a0c9c5910061062e08192eb0b2a545a093c3c90236435c8db96130f32220c7e5938e813727140e4404f878e42440d8819301360042014c5bd006216e42c780cb031607440148057147a013c09340298b1e16f4018818b0b7207442d981dd005206dc51241dd819616f4018858f14620174082951a83a300c405f840f1982015c65d418b8b7a00c40c5840f136d062e3759643019604142de80310b1e049e02e951a823f07f419140c99e36170c7b740778f2e0136065804c80df18c49d39315088a049c51d818b12e901360ee8c4903ce01345c495f9163e07ec4f3819703de0484a9a8030809b079c0268b1f00de0aec09a406f809a2c7c629806f03ba31240648ad300ee209c84881e28193086c0ee8c490cf6197c0268b1f067e01bc1e3820b1c9a5112026c33f03a20774624894106ea207c40c88910ffe224c4128c53019204d4945804c819304fc0f3404d8e8e07ec33d821b1c1a047c12c8257056e1b1c1ee80c90099078e52a8bd080df309c0f381d1189e077462481e3163e57e415d8c53171204d442a821b03e62b4c0fc807728761ff441388a5014a095c52a8e0d2e7e0b6c5e886b90f0629cc0b5830507820b4c03786fd010618547e741f383a2313c0f381e3163e57e45c482bb026a086c4a283c706be01b453041e383a2313c0ee8c4903c6079c095874f0fc658cc62697650b1e00c40e981212286279a0f8c0250ee6066a0f7c1e72c66078a03ad31d265207d403a4077913207e49458077026907b6884802481d3004407441e7943a31420e9c691006101de03b8899257231340e98c5302561e34628407780ee2c7c34782bb18a101de436881b019607ec0f38c510e9e01dc348803123f6487c2c7812113ce5514082870d063d01de065881b03f64c745e8889925725fcc6268ad3260a01dc62741e78196206c0fd931d17a2226434792b92fe6313456993052efd078e62481fb019604d40f18c5127620bf45c4800b1196226404641e390aa31240fd80cb03c600940f380ff1d36048408289e683c731240f18121057e312442a81fb0196079ec00813483c704d40fd80cb0a6a45bc5c4875313ce54d4a87803083bf58cc09a41dd80ae074e62781d18f1e314a007c00f2ca9073e00784bc8307003c0c14087801e021a0e6c00f299d072e00795888393003c60f41c7801e47c20e1c00f260506f600786e08377003cb9841b1801e45e20d5c00f2cc9069e00786708347003cb37419d801e5d820cdc00f23010636007971282fb003caba4173801e599a0b6c00f2b2105a600795e282bf003c6f7415d801e) (q (ReplayFast.packedGroup 6 0x92128c4a50049093e302802482f705ec01242438bce009211fc5e3004908f62f080248463150401242258ee60092068c331093502e606580d0800702e40014203819654a20ffc76507c104ee065813a816b032cbc34003816a000a0fac3c1296d072e0658712834b032c0d241af819606ba0cac3c1032906c632289f68323032c85a41878a520d720a8c753090e47ea098ce7d27d104565928c6117ae45dc6354107882200c2071c00d000900f6107803c81bf07f4ab2811f081a207cb79848f00fe33a414840ab8a6a18b42e286b923fe018a019ce1d044500368e480330c8a02ac97480e3004a05441058131001a4f04987400d820e00348d8889f10be130c282862d2a22045443988972402301473a80df0bea064431385ed1169054605592e901c6009408a8107001a00cc0188ae302a24c3c42b859f044505460c3924125810456083800d0b1e16ac42b930e81c7041c00680ab25d246c444b888f0ee62dfc6b0848b18521ae4bbb81b10df6067c0e08e2e8157041c0068033006219140558e5d0bc2358410584ad2aee4c3c08a858f0446240cb2094c7002205ac0f983e90746038a08acd610916072c2a0860509562dfc2f080312ece189c45f9133208a14146b3931104e65ba410e4107806600c4206841326e102ae0068033006202ac98785ab020e571408a41078b56228440a95c5030e08443b88ec10b56491c2f494730066191410589e12aee5d0c15a8bab27b60f040be825d298e539445a40ab804a003405594c702ea041a08ad5e726be0872083d4db1cea033632888750e16538a055c54d004a003401986450022080c3298897113e480443993ef0b1e02ac10e979d2b8a10ec878821b020d02ae0129773091630142fa95192331003601980310c8a07d40558771239207e4108800d030e003c0d881ff087616840fd94c70022080c0f983e9228102ae8e481f503f20844236800d039600940c3930f0a6a00cc018841325d21a44af480ff10120cec77281b1060e082c09888d300fe542a019c033089a0872019d1c900664c3c08a85b1071a00940a88a77041602ac294845d0ae203342fa86270bda082645a81998206088a083c3a901d5033620a91651142200444b92010cf6578429a80cb0dd61ea460285c725d212343b891cf116a041c08181910372131c43e8df910ce096c066851081574c3c29a8a77261e082c08b84972baa19ec10e4033a39205442948033008251cc96082f90422082cb2680ff116a3b4c04180ab003a06647e587f12a9a2254945821c82a347241c680250b620454a63822514ee05440199473089a0844206821d0cb62284411832306425854386879104110546987853502a1089607f92c102ea4c3a104c62b0cb6225c450952f104608240754175820a088a0a8d30f04161054a6d81170ca25754315821c822b472408a81f9042104560fa800d1bea14a42d880630d8a183417691ba81bf14d4a73409b81360714175927502b5026e04d811502a2037c5bd4151838a266204dc3cb2f82063c08a81c5013600944cc98150c4a1874a8c81bd001e4294b55815126264f7445541158eea0f0c0af81150c2e18840ba86fc80eb206c18c8074800b00149b4404f800a013a050c0050141038e00280e282170014085413d800a04f2098c0050261088e0028b0c84430014268421d800a349a10cc0050e71084e0028cc284230014b1e4117800a045a106c005190d082e00294d8840b00144e141ff800a2daa0f9c0051b6507be0028d8883cf0014b0e41e3800a26220e3c005130906e600285a682ef00142d44153800a2f720a6c00518f105160028c328267001458a40eb800a2e52074c00515bd03660028c7c81a7001469740c5800a303a053c00516d1027e0028a7c812b001455440938cf200c203dc53b004901963ba830b013100b611d912c804f0b745c9401d81621dd40624005813e0014a36400ba4b209fc9b94005805a001404280d2800b00b40028027012a0194394853d0a76024c4e0800b11962264053838303ea194c2068411006203a400e80d900f645d40238ff881d3024c4e0800b1196226400280a7070607d495c94fa814f00b403287251a8a009a049c02700ca14ec29e8729000a00b41a6829d014e024a032c02d01a6019401389c10016232c44c80e901d600141c181f53056194a075c5f1296a47ccb9440658016232c40d88991382009c002814d070604cc0a980ff00ca4ddc206932d01d6192a032c14503f6009c0998005029a0e0c0a9811315e2002c4658899012a2a44992806482a704cc0a28027000a05341c1800b119622644e09775081a4cb40fd8a908267009c002814d02660e0a0a6c00b119622644e0814d0129051604a89c10016232c44c8144829b07d40a2c653081a009c2088065a5ae00c200ec013003a01940ff8e5281d71c2c2144027805a009c069c34d001e0a72013c75b261e270400588cb1132009c0fa869d012b1e5400297b6804f00b40028383079627040138bfb07062d948e7850704260512013c02d000a0e0c1e5875b037a0e943db81892596477c1574005805a02740028f9d0016232c40d93b5000a07ec7ce89c10016232c013889925721e34605409189ba232426b40278eb647243b8802d0336009a047c3cb019d009e3b88027000a0c5c01685eb02be06c428b8edd0d11) (ReplayFast.packedGroup 6 0x8e8e480230136006402080e32cd211e47604023803201042f780e300460c5c0658011044603dc84881b3012a0fa403ac05d1eb5008e108807525d2240c1118023000a028404f86690202025a050c79100ea4ba44818223004600140539249053a025e06f91c880eb0844a6380750156472203ac0051206088c01180190082087464b862b023e040445a402380ea008c00c804101c6531cacb811b1d0203dc7e340758032010401194c7006b038c1484023804605f400c8041051601d404b8113055a4c7440f889101da00d4055879701a500d692481c7062e0014974803501be0282089c7910045025e0be948b004501d600c804101c617bc04b84de804705f400c804101c6013406c81530516008c03a822310f209ac2ba81f080470a2c0be815305fe036400c80e3009a0e5402085ef000a03a40fe8223063609ac40f8819112220944168877069615d4075822500f61a84066840d27e6044c076815d25aa008c974825104b60eca076c0ed000903360a980e903fa033208bc293019903b610e8c971d9103360e9960c80a3001400c829300a25832062c0832ee65ba4245825d10c253b2056d1b1112e228446d8815053d02ae2918c88812b07cc00880a70cd20f54099407380f60a62019c25909b900668e4803300e6006409080d90cd202540a982b7041a14cc3a28057000a02ac4358875105a1e7c411862b0c5a087497496e904ba277405681f281570adc10680ab23cd02b602b8005012a054c00c8669010a4ed204ac121001a0ae4026853301d20064334807300ae00140be81fd03de536c066855680e7006401981210cd20adc106853300ae0014029841502ea0514039809d01d207e453b858f0aa6240c9ec407382a601cc3344033a61e025400c94c70032015c0da82b70066083204ad30f001a0064a63948b00e70bfc14582b7015a0832027d8530169006600c800d01964c3c027820b00e61e44a45809525d20314112823d1f45031602b80050c5a013c10582b7041a14cc24880ab299a577443881d3113a5434a7440ab8b2a088a04ac057000a0adc1e381ab02c2003c10488b52baa5dcc0b28205211901ce0658019261e013c1058057000a0adc10683c7001a03640a9807325d206ac0b0800f041222d4aea977302ca086484640738e8a015c002862d00e63e8c11283ab1376064c03fc6b929d101ce3a2823d075617dc2c781930a5202aa027c2b7041a14cc1e3800d288a06040278727044a22d4b49807301b2054c2fb81650b8e22140cc886f256e088a039c225291605948d7974c803300640398211056e08343c8930f05ba17ac02b9091000a04f4a45809525d24aa403f409581da13da03fc09500ae04f40028117043a079c9454073854603a400c81f900e6054c10992e9018a01fc29191a9236a103424581312361084e039812100321dc48e7815301d207e404f8117043a4a2c15b820d03cf227c43992eb0445045ebb9848b04b205946e3888524ca225402981d30ca5031607481f902420064039815304be0a3c407880d112a223c8d889130dba014a039d091003303140f38057000a012c10980e9013e07e415b820d0a6600640cc81168033031402b800503ce012c109814501d2027c20a82b7041a01cc29981f90106095c00c821d04ba57cc8b240738a6607e4041841502a601cc9748257043a18ac33d8cfd302101ce12f807284af5dccaea848b2b660aaa109c79103cf031492480952a8e020c67180d905ba015c002813d04263b8cb8c880f0e1218ac31682b7041a21bc2a8821d25d257540c940c58bda05f40f3954701b2492467180c505ba015c002813d25521c3c9744221843a182c97441e78bda084415b820d0f22082c98792a900ae4ba40028cfd23f1058611e81aa815b5474111409188761f5cba583fb0121022e0b1833a801b003411e815e801b02b40b0808b25d2472404d84db000a0f0c3ba8221287e097404e820b0c5a4a9400688b31d82079cc274221815a058426d800501164ba48e481b72846088404e82b703ce4c3c1058a49240614aa110d2a103dd02b68e4809b07860eec12e83b905f64dfc26d800501164ba43168775001a0274760822103ce082c248889a8117472404d81b7078609c41dd81c129521b4c7a38ac91be232d4138900306260f0c1dd929b015a022cba882572b3100de118824f117e00da15cd1c9056f003415140e391f2038a15ad09322d2170c8af42b381960c8a157cf790b863e02071c4db01c50ab609e924881c723e407142ab824208640e88550841317b410e823d055a0aac29a862b0cf6082496442ad8bd6082a155c5e9261d0a9e18296e51a95076e0bd8243004902de05d80b1016e076a151c0570009047e0fe92cf023d06c60d889fe85433e247be8f20853f1e2c34d828e853b029c0808094853718b410881f904165c0c45a4299847e00da149c46d00090a4607b83ac84b7058412d428d8f220132144c11f259a196a143cb0b2a1e1d4c1438bbd0d162eca143c6810cf62ed2142c79114690a0e2df84092415017e22e805e837311740dc417788ba05da018c475006109fe231803084f711bc018427788ce00c202ec05d006109d6343803084e71184018426f88d200c2136c59f006109ae2cc803084c71a5401842618b82152a012c5db0049096e2ee802484b312a40124257895a)))) (q (q (ReplayFast.packedGroup 6 0x14479f808901ba02c2044d2b3012a0f0410f8f3f011202c67a9823b1f05014604a830503ea05c40e08ee50782087c2c7814f1e7a014404481d91b2a17b40bd805f0c4e1ec442281b90ae213fc1534051800a053c05880c101ba381402f87ab0f5a1ec43e9925d108a06e42b88051202e03940879633124a43b2028c2392232358c812403f802a032404a8131007e0c141e0821f1dca5dbc82e92b31e2a08e409380dd20c900fe00a80c90262047c04a8051068246bc8378ffb007e2dc42a7907480a300540648131023e0254028800506864efa028c09520de3fec0288f148263001404a800106624cac51390591e2a0914119963320ca50f482e4127812a0c141e0821f1dca5dbc82e80890472419208fc09507d2381418283c1043e5dbc82e811f1dca022492c906504723c5208fc00106624abc82c82331e29035e18280950296053c0e281f524523c1402dd1af01ae4acc02d411b822641bc04a8341144e3d9c0aa90328227052c0a7903326563d9a064c00500221d4410a8000802b1e4400280150152048406481231496040c3c78b2900ae566c59181d3208d032600a80a9024251e400280572b362c8c136805d00a6074c018884d113221b472c8fb527de2c6c0f88aac802b0e6c000c0cb000a1dbc0028015000203247af927704f903260028015000244d413b912f24ee32f200ac0050eda00060008005225e045c089913704de3d7c9ab93cd23a6005406481b125c212ea000c117090a3d7c89b8253048209341fd9113000242dc06e82c72a86015c17b41178b720012089c0050196045c7af8ebd0225045e08b81199d7a001208bc00501964cac1a093dd205a41ac0a585bd2269044e02a800525c2044c9df81488227001408985bd01964ab402e8f5e8227001497080cb226a4eac089902d2e6a41ac0a7932b1ebd044e0aa814b1ebe0d04835410b84c609d4692407b8fc60012039c005047e01ec2b3841d01c61f8c25f973b00e5004607b8010820f00142dd82c2820301747b540e984da3da206fc05d027503663c894a4810b065c002400d905e0012003c005001a012c5d38007168e05646758057027e037c66c4007800a00340258ba701d203642b88121002203dc50d9633025a001c0428347105220fc3cb83f719d60b6c3624085800a004407b96330b7a25ac1e78bf9285a2eb4ab081c1208a1464124406b800a004407b82070b7a39b2006d465000a566c02b8095010a0364090953906da074c090804b168e286c006800503f601ac9de826b00ba2a0a076cbad2339036606c815902421e4466c805719d5036606c8121199600140088399024216cc0758791000a04845d383430fc6007c670838f17e9036600280d91a5616cc0258b47103a07ec19187e3103e099467040eb800a16cc3a8823d0462093c7bd40d9800a04841b8808500224b8406c40e986e200440428121174e0dcc5a340df8722338206ccba306e62cea069c0cb00a60caa066c7430e8a04d2064c00520f6482a062c1d31f69030e9ee8f308093012469440ada5c20012055c05d04c63e0a053d03704a63c0a050d0c91e5e09bc861409f8a0e1efc13987c28137026c04f80a1014e09bc1578f1c814f45442e1908a814309ec13980c8813f027c13d82731ee9027e7c0826f22ad026e15083b504fe0ad2016c10504ce2a0a013c01f07d10046002876f005a025400f93dd01961a9c02e80111582074c7b14011800a00b404a801f0d4e017406593dd0022015c103813f05e22adca188ab91e9e030c1708026805b001404a802d07d21dbc00f4097860a48a40fa402d812a004401683f102c6079204ad5f9000900b600880050196444409f9431005a0002008c0050ede001415d800525c200442dc91b71709004600293dd00221f64970809517f21a9c065805d197a08b422c8f5d2716014c25980571581025600293dd039200443ec83e9012e0254aa58d3a812f0ce43968721031a064204ac00525c210b2041c34f0009007e00282bd000a4b84002830507820cd4b6480470022087c72d80830e9e116422b80bb003e3a940d0816a81071dd40a381cd0376560405d9849307101d633d8ac080a305543534041a346001201ac005234647ec0c2825480475d94002401980ba0a5a002c4db006a1e4400c80052392078c676400d80ba0692002c041298e00d48e4879103c60014011820b020e0034481804100a10036006948b00690106006801901c60c5c008809507d2032c11180f727ee01d2006c0190bd2038c006804100220c141e0960903565d8c3fb8dce8083531c002809702fa008c8e488b50416020c0838040812f00341084035803200d404d85e9012e00443038fa2812f032c04b809b8216006204bc669004605140028107006a003408b8152806b025c0be8023028a0e540028019120600d4334809b020e033204dc09702fa054c00c8023120600140748395006a19a40fe82ff028a47240118005003206a408c92de806b049c01a409781d2001401181450032038c02680d90e8a027c04180970f1e07e40a6811901364ba431691b105365444450848b102a01cc14785f504ba097c05695d102a5026e00280190046051406c878f029a04640fc80c5043a1d2c085801101d5025e0118005028a03a43348019013e020c8e48119008307f411189030202124c14495650441) (q (ReplayFast.packedGroup 6 0x484136921101d64adc0264099807209541cd8099023e017413680db014a4fdc784409981de02c2020c36d0081025e0038a968073046401c40258136009202ac243011d014602e802c80830ddc0b78495024100e602080cf27ba010406587b7022e02b4067828308b200e405e80bb02b64e42024d805023900fe2a391c6807308a4115802129b900ce07d80f9013100760a08032802b001ca83400b83ba2dbc5d04003800e2a3a000c0010016005c001801d022e029409c94bd08ae00040058017003a04e40018117024617b495687c3005e005402b808f01a203f4050402fa97a04940e78048802b000c000800b002e007409c81172bd6048c00a95b501ae229a00ac0010016005c00e81390006045c09192ad01a2028400a802f0096048466c8ceb168e037c50d402f8072014c0174015850207dc00a80f280733dc41269158805f1f0c0e8802f015606c49db8038805f2bd40cd8cb6803b002c00080a3002f016407b8254801b2fe40298ac080170034083800a801b003402a800300020cc404b801c801700340018055002e002c00080d1003b01447974017801a000c02a800b00024684068803e801b000c02a800b001a4abc0578017003a57ac08d8226803b00040c491a1255e366404a832f043e49f40f4802f05522adc56081f91af1005e0988003001a16dc95780af00f608aa006c00300aa002c0008d991e5e005c00e8131001a50f200ec01d02360b1ca1e8227012a57aa002c151000901be037800480db01b400240298052001209ec2bb000904ee09f8004825704ac0024139842a0012099c1ff000904c60d68004824f42040024113b04e0012078d5c1000903bea878004819f16f400240a58b660012051d1fb000902263b2800480bf1d4c00240598ea20012023c74f0009007600580011b323cbc00bcf53048e3e0a005c0050002345c1a1800b003a0cc402381e125661f0cbf1829501e203bc00b926b1bfe0fc200ec057003a3e0c79782471ea60b1c1789365088a4e9c360401d80ae000495791a10312007402c8317012a0cbc10f801524fa37ac0f4803b223243f4857961b1fa9016695780af2e7a0e6caf580f101de2d0a005c00b00a2427c8648f2f0476017a005c0051a2e015c000833100160bc46de973d0111002e02c82010796028c3ba877100161f0a051c005059a016600280010662028a02ac0050006000405280cf00aa016419881bd116e028e68b812280b301440514055800a016402a953f0b7a00141a187e3303901660678059224a090486940cf800a016400180cf2b364494000839b0662093485740cf800a033cb19943c819f029402a8003000202541a98113019e4b140d340cf800a00040018055014a0254089875306a612242da85bb1af6111c33581a7024605cc13080cf0df20f2c17840cf800a000c2dd8123048602940674113800a0b1c0d18227258a055caf54017802e4c54089411fab360012072c00506864cda02cc2390006016407280051a2e00046cc825321ed016602c80e4823758cc002411388b602f411340e584a6091486440598006000416d80a504a6039487b8017800a0cc40f08d991b42195420f80170e9e01640b983cb02724bf200bc00503c2011ca1880170ea605ca072c00500020cc40528055091243dc3b285b51b323684ae0812306a60f2c98a975f017a05a2001c00501ca58cc08d9047022640942a38005023e000c2b880e50002543c2de87210ea6607402d839a823f411c25981132049046e002935100da0392001c00501ca0d0c146800501ca0d0c8238113204a000c072810d0cf633d2089c253048e3c14959900c821f0d0c002410d800a0d3c0ef40e5a08e0394812810d207609bc7388f04821b00140729025069e0fecac0893b0df212ca001c05700050396123900d01ca40ec1298da51e09039613793cd1e09002647a80048007001400486310e9e12cc001919c8013001400480e509660d0c2de981c81cb043400290471e0a09bc81d834f1979035e06b82b081bb0014a8781d281af4f743e140c9800e2a32060c00714bd02c61318b2903a6059a04bc00123420cc401fc05107fa432411d909e805f000419880b0802b0054017803e80c302541e0821e807f0014064803f00c216f487a9167048208ec7bf81632245018600280952c6650c201fc005012a00fc2de9633218e08aca1e8229015e448c0098247048a01847c1403f800a16f401f405180a243dc12682471e7e017e8d083fc80a308d4119822f1f064684892403fa18e43d411a9166805f005404a8001007e00bc198832f00a2017c1e786a7043e50b4914932b01ba2cca02fc0010662017c04b8f67016342f48d09119048e452204bc05f00020cbc198809507d2381410f92af1e7e3cbc11a8f8280bf00041978331012a017c1f4821f012e028e84f82412191025e119824d21ed017e85e824d2291014604a814f00a2044c1f48e0501ad0146000832f066202549958f2f00a2087c04b8f3f01ba4692028c005019202545b8859506862dca017c005007e0054064809500a20fa4017811b16e216541a78b72805f0fa4353903301ca02c489e80c1037221ec42287d30f625b04bad80a3210e05c47f0802f00be36947b340c1800a15c42b9914709fe58cc49240b18a9e043c20b8176811302c479f40519dca02541e0821f2566) (ReplayFast.packedGroup 6 0x33c08d806701560a1c05980d3825a032c2ca90272e6a419a065c02328c902ce340810c815740a4893973520d2053c9958f568133005c0534029814e005c01182f1013200a408780ab024201342ca80b3007604ec0678c710d02449a059c78f005102ae3cb8028814f0024a3c409980120254a3c409185e201be0378079a656408c81b82472566402a037c3ef008e029c811403d80de032a014c03d023e00a201ec009007a012c1528009007a020c03c801128f101e6011804b0106033c077809f05e201840488085025a01e42ca80b2810b020c67f4079a0fe419c11d905e8097008c04181211652013404a8011027a018404885951726033c9108c6c807b008c0418029019e03bc08d811f07d2027c025812118f62e4c0268c6d007a0b3c10d8595229a5ccc874404b8052047c025806f96fa596a025c0230052047c07782f1013e0fa4025806f008e15b4811406f8052033c08f80ef05e2027c1f4804b008e40d481182dd01ed012e06781271b4a0fba014c00901060044a3a400980460c5c014804b0242020c02685330b2a1d14004805f01de01e40378add013207dc15980ab103210340e8805318623194abf865717b618a43cf406f8046002403c804b12aa017c0778121010601342ca8533010a319403781bf17b501be02f80ef01061dd404e830b00de0732042c023024207ec02980aa80f31e3c01440098052012c00496fe80971e4401440398046012a018c1d301a500a6041800900522e5c63d804d00be00c2014c02328ca00243cb91a7178e14cc2ca81bf00be303405180ef0052017404e8b03007607dc15980ab103e103402987ff1a3a0a5c98a810a8063008c090831701de028c018870b05fe2f7c01c8ae10052080c04c957f18d100e60118121013a00a2018c02304c601740908595010a06bc4268ae100722f7c04e8c3503a203840184039804606fc090400985fa0024011812100f203d2004c02328ca52044108873288600e4a40882110e6510c00480a500731e5c67f4023804a008c07185e9022e159c01c8cbc80471c7c0114041808259ac63440cb859e2e4a00bc017017502de5588b2881271164bbc80b6811f001c533404383a209b4082808e806b1e4436186bf0cbe1ae4013803513e227bc07586f8806b009c32f84b7007a027c01780350242009c136805d04ea197c7c285071daa3e243c48f6b0086020c0e64035804e045c01a4027823e009a03fcb2326422c6a013c0270d7e1ae4a748b92807b009c35f865f0d7202545c88b930df253a432f80ea804f1afc3c8803d00fe024c0578026816b43aca1e943107dd009e02b801127ba0cfc013801f01c6048419f865f043602d4353800d00ba09b47b980f91e8102d6071812101d227ac1df8053009d024e9ee833f004e007c13a89f1059e040203fc03d0f220cfc36186bf0cbe1ae403f8c730436024c1f482cf17b602d44138899019641441148c651c064a2c56e40cb8cbe1ae406590ea812727c419f830507820184bb7821b0cbe1ae404980cb8cf63194087973b1c21024e830812d01e900f63c880df0d7e1ae459494e90f22037c35f8b290d862a4435c80571646024c486833f0cbe044401e8aad1c06032c11483e901b243aa01ec09300ae0cfc32f828103f200f207cd7db045103de02b859504da043c57740e980ba03a207ac083009903c62c780a280e7013429b8533024216dc03940eb89e63a5c22a84070d5d037e18b80db867e00ba065c7712952376c1e18271019637ec394872b0e3a56bc0c140cba80252a46ed8271238e1cac1de4039883a038c012918f17de044a00bc017007100b6065802c81af032c08a40d18196062a05ec129007102ee09c8038815f04cc01c40ad81960422055c0cb02f1027e12a80388123517401c408f81964a7a044c19d00710216065821680fb032ca8d407981965472034c1eb00710196065931c80a3022401c4047866200e2022c3570071010e1a8803880670254013402f873600e2012c07b0c4a00e4028807b008e04e404280ef014a186c31093dd0fae00bc048809f004a0704019808f1aa500ce03d862102be00be01c807b014a011c07793dd02720214028820f0066010c01797db07da36c4466807d28c202f4032804504f202aa021c07b014a011c07787d727ba188430d809f004a07040218d53033e05b2032d53f0dad010e01c80ef027203c418581bb02fa5582019c03900f6029402380ef0fae4f74310861b027203c404280510ee218e40218079004a00cc034830b00ca051c0dd826103b65582034c639008e1dc4019849d0c7207540eb806916da201435b4043814a10ec6d892ed008501f657f82f080f301e403e8a01004902aeb218ae92c91014603d803900ae011c09c808501de0284b2180570b1e519406580508143015ca3c4069808e18e480240678f1e00ea020c7913095004e01c812304aa0a040208099014202ac17882dd0026083c80387970091004e14080ef00ba3bfc033935723a601a49e68f6d0dca004c0578278815700e41408057041e095407780a10132010409182dd00ba03d48038e711df5028604c82dd015207dc0208281024602ac107951f200d026601c804104aa048404c80a9013602844f580ab80ae590a050c0dd01a5026e88b8038813300e40918041024202641cd81f7023e032c191882110e6))) (q (q (ReplayFast.packedGroup 6 0x2fa01dc023140d00e6011949a806f008c09b402f80462fe2016c023087500ae01181208007008c00140278046023a010c023142500760118cd28037008c66e40198046338200bc023174d004e0118cd8801f008c5fa4007804a001c008800f000231b40098023000200446368005000e07ec00781210be604bc5eb8065103e224400b805303a63ed406b808715b1005e4a6806c8027005c06795c480231bac004400f801e008c0908001000a046c087811f009a2e3cb0389ec801f002401181210002003c2c7826d00f627b2007c023000e04840298005001e00440098a6e802f008c09080530002001453c801383a602b2008c023000e0484002837705b1003e011812100a6070c00781c3004a008c0908001000a27b45eb82ff0085003e01181210002001461689e3179a04ac08282ff185e53845678023024200440fd8856800f00040128c608003036c01180010242003c0028015171a017c00989ea8003005401780070002003c00b87911545005e0de811f04ea4f742834007800e003c00a8040800f008c3c88057031e001c0078005013e28c4009c0f1003600b2000c009001e015c8fb80230026008c0078005000200bc02f800900ae2be45188cd918d203cc08282dd0566207c3ff80ef04ea0062000c79101b600e400780050002005446a8b8d00be01144f5810505662084439944301e217b4077804d2422029401b4001802a003cb35800f000a235401c80db171a27ac08282b3104221cc02f820f15ae00d4078921103da2f5405c8c63002e008436a92110146009c380800129fe4bfc073801d25b230aa013c6f72035008637c81871e89005e011865f002e403caf588d8802f197c11286d52d22022401082311d5d003e011800f02421e440118005001e19ec0058121002e2bb41c881a5174e017c50d801b81de017200bc02302420e140db8bf4801f005c002800f020a52644fa838502fa0efa00bc00503f619ec01a874319cd003e002808d000a07ec4508823056500160029477001e015c063400fa9de008c012809b03a6006c5a38b6100a618ac00780a904da4a4c0118b4727de5cac00b400f8046026c00d8b4700a6001455a800f03a60314a1b802a80371e44002401780222962007c05d01510016007811b001e00545918005155a2c94315867b2516225c446810f165a03340138665023e0442007c00f1646005602b8008801f02c400297ed0c8a083c054805d018500160508b2d1646003ca3c812b164a1d0c01a80170036008c591812b164a19ec3158771024200ec00a88711122224cbfb864f2bda199458d8b070466066c0028a4b0152048c738803f82063c2201dc0a300b2024a00dcb23001e51e40958b250cf618ac59680350e86033c051810f00be1c8438e97e1160e0444039817f1b5a0c045874017804604840298415019e571458d400f80462c8c548809b03a60484029932d113e21cc596801500f62c94593800e802b008c090858f27de0044525972b015100461128054801f008c59181d30242014c9968897111a18b43a18662800b008c591812100be02a40518701000a163c007810f120201fc026400f804619ec32f805300ba3ddc454843b09a62632005c023012d0026b21800901fe003c04a800b007e006a005c00f001203fc0058ee5060a00541e0801f00c2025400b400b807600240078095007a032c0818081002203fc1e48095010604f405d800b1572014439080d50d0208dc19d403b802200240658103001e025407f808301760144390803b277e128201dc00b009a02540a19071025a4dbc02d40118f2e004200dc01b012a00cc1f483c1060a3b9400bd76f002d006e012809500d208aca18801a8023003c00880bb0e36473a00bc0cf0841005604a8f8f0329004600480cb02061e44553400f804651e4004810528c9002e01181210b2a0132004c03b0f1e008c012801100161dd401d8009002a003c5b08b5d0d0201c454886df0d76413c1588122801f0054012801100160f0c01d8095003e0c14030976f0106033c0358cf51a322ee4340800e802b008c012800b007600440048015013e2d845a380ef04da027433a8b38802b00ec012800b0022020c04a83c3060a5dbc030801f0eea033ca22807700461a2c0078bbf174e2e842ca8674801f008c096907f20c21654333400b814e005c053809500760044041813d00d6002c0418047001e165403b400f80460fa45fc8015001e1b7c66d914e808f008c345868101661654669400b814e004405d871b288a020c03580cf027a02541f4803b001640d48a59735050e5fec059400b80462fe455c8ac10cea002a01dc00928f200ec023932b25663b92023c01100760c1402483cf200601846b68046809300ec04a80610092011c6b68194808f3bf40238b3280930c1404a80491c0a4abc92c8ee4809300448018269283e01e201dc09507d200f40378095007a0fa401d93892342058c81b9015046a402a01dc095007a0fa400883c70bfe05b407640298cf618ac0e540118012019c00880b7010a012c008879100750046011806700520bc40089029017a42c40248095010a007c06780830155021604a806707d200f4048401180ce00a40048011012a017c06e8b588023020c03382f1005200bc008813d019e0a1c0698083010a0132033c0290132029c04a82f10106) (ReplayFast.packedGroup 4 0x15c012801f27ba025455c80750d4e003402e8f77005a003c0408039007d003e12580248007000c005c13d0049000e0128033003e4f7404a800f00162ae42ff801b11a2000a00dc025012a007c007800b15720a1400bc02500664f7405780e88017009400f80950016005c13a803d003a590a00bc057004a007c04a82750f22006c029801700ae09d43c8801b004a00cc00f93dd012a17fc468801d077e267c4ea9085110226c40b281411f450076012803327ba040200dc0250066007c9ee80951582040451840178d4e017413680170496020200bc10300f9002e0128033003e4f7404a802f019617fc02b88d10086002c0118027002700d4014400f803600740658057004a007c04a802f0f22004c00b800f0082013a00ec01b0012009400f93dd012a015c016801d00ea1a9c006805d1eed007602b802d004a00cc13a801d00a6450200ec275004a00cc9ee8095003a086c05a401d805a009401993dd012a273c5ce805d03a23d9200dc025012a007c55c803327ba00c400d802100ae017400e802d00763d92018c025012a007c55c803327ba002402b802d00623d9402e82848063074401b4025802a0094003800100621e4400c4031800e00041428005020a00c40008d190f22001a011c02301910036011800c8087008c06040418046)) (q (ReplayFast.packedGroup 2 0x3600591a1011500163c8800300320034002811f021a12645df400d801600348d792cb239d002e0058008801b000c00c8a35012a2efc55280d1021e04d2005c003019e000c03d852901ca018a001c011000600240158025003e025402b800b001a003c4f589ed077e27d400989ca801f00ac0058017001b) (ReplayFast.packedGroup 1 0x90016000400a80068003000c08d800500020024005c00b0006033c0c380ef001e1b14390800c801f1dfc1e4840b0015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41280 : (runProg 6 (evenMask 217) (s41280,get4 s41280 0) p41280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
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
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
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
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h96 h99 h112 h116 h118 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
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
  have u128 := (R u64 Z3264 64)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s41280 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3515,Z7058,(R u1 Z7 1)⟩,⟨Z897,(R Z4847 u76 76),Z897,Z897⟩,⟨(R u65 Z1695 65),Z5575,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2426 u48 48),Z6284,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨Z259,Z3732,Z7289,Z259⟩,⟨Z1076,Z4992,Z1076,Z1076⟩,⟨(R u99 Z1853 99),Z5661,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u20 Z2673 20),Z6536,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z452,Z4197,Z7642,Z452⟩,⟨(R u57 Z1248 57),Z5310,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5816 u127 127),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6738,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z641,Z4711,Z641,Z641⟩,⟨(R u20 Z1403 20),(R Z5430 u127 127),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2225,Z6060,Z2225,Z2225⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6875,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3569,Z7118,(R u65 Z33 65)⟩,⟨Z958,(R Z4873 u76 76),Z958,Z958⟩,⟨Z1743,(R Z5596 u96 96),Z1743,Z1743⟩,⟨(R u112 (R u80 Z2493 80) 112),Z6380,(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩⟩,⟨⟨Z298,Z3783,(R Z7499 u116 116),Z298⟩,⟨Z1114,Z5045,Z1114,Z1114⟩,⟨Z1899,(R Z5701 u127 127),Z1899,Z1899⟩,⟨(R (R Z2743 u54 54) u61 61),Z6586,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z488 u76 76),Z4328,Z7719,(R Z488 u76 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5344 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2068,Z5864,Z2068,Z2068⟩,⟨(R u121 Z2957 121),(R Z6777 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u80 Z682 80),(R Z4768 u76 76),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5463 u127 127),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2258,Z6104,Z2258,Z2258⟩,⟨Z3324,Z6896,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,Z7158,(R u65 Z66 65)⟩,⟨(R u20 Z980 20),Z4921,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1762,(R Z5614 u96 96),Z1762,Z1762⟩,⟨(R u121 Z2551 121),Z6428,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z334,Z3835,(R Z7537 u116 116),Z334⟩,⟨(R u7 Z1148 7),(R Z5222 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1937,(R Z5751 u127 127),Z1937,Z1937⟩,⟨Z2834,Z6660,Z2834,Z2834⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z4433 u96 96),(R Z7774 u116 116),(R (R Z541 u67 67) u76 76)⟩,⟨Z1347,Z5378,Z1347,Z1347⟩,⟨(R u121 Z2121 121),Z5976,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3022 57),Z6814,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4795 u76 76),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u126 Z1533 126),Z5503,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2295,Z6160,Z2295,Z2295⟩,⟨Z3384,Z6946,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3679,(R Z7225 u116 116),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1044,(R Z4965 u127 127),Z1044,Z1044⟩,⟨Z1830,(R Z5638 u96 96),Z1830,Z1830⟩,⟨Z2620,(R Z6488 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z370 71),(R Z3983 u76 76),Z7593,(R u71 Z370 71)⟩,⟨(R u20 Z1195 20),(R (R Z5246 u96 96) u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R Z1976 u118 118),(R Z5782 u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2873 u127 127),(R Z6710 u116 116),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z599,Z4524,Z7837,Z599⟩,⟨Z1386,(R Z5411 u127 127),Z1386,Z1386⟩,⟨Z2171,Z6016,Z2171,Z2171⟩,⟨(R u64 Z3089 64),Z6844,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4826 u76 76) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1579,Z5524,Z1579,Z1579⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6220,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3439,Z7004,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3522,Z7085,(R u1 Z16 1)⟩,⟨Z909,(R Z4856 u76 76),Z909,Z909⟩,⟨(R u65 Z1703 65),Z5581,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 Z2431 112),Z6352,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z270,Z3739,Z7366,Z270⟩,⟨Z1088,Z5010,Z1088,Z1088⟩,⟨(R Z1870 u116 116),Z5667,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2677,Z6550,Z2677,Z2677⟩⟩,⟨⟨Z459,(R Z4251 u127 127),Z7682,Z459⟩,⟨(R u121 Z1271 121),Z5319,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2042,(R Z5831 u127 127),Z2042,Z2042⟩,⟨(R u57 Z2945 57),(R Z6746 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z649,(R Z4732 u127 127),Z649,Z649⟩,⟨Z1407,(R Z5434 u96 96),Z1407,Z1407⟩,⟨(R u99 Z2232 99),Z6070,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3231,(R Z6881 u116 116),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R Z7126 u116 116),(R u1 Z37 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z4881 u76 76),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1750,(R Z5600 u96 96),Z1750,Z1750⟩,⟨Z2507,Z6390,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z317 7),Z3792,Z7512,(R u7 Z317 7)⟩,⟨(R Z1125 u118 118),(R Z5056 u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1905,Z5711,Z1905,Z1905⟩,⟨Z2758,(R Z6596 u116 116),Z2758,Z2758⟩⟩,⟨⟨(R Z492 u76 76),(R Z4371 u96 96),(R Z7732 u116 116),(R Z492 u76 76)⟩,⟨Z1319,(R Z5349 u96 96),Z1319,Z1319⟩,⟨(R u112 Z2073 112),Z5869,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2961 121),Z6796,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 Z690 80),(R Z4774 u76 76),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1461,Z5479,Z1461,Z1461⟩,⟨(R Z2268 u48 48),Z6118,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3341,Z6900,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,Z7167,(R u65 Z70 65)⟩,⟨(R u20 Z984 20),(R Z4936 u127 127),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u99 Z1796 99),(R Z5619 u96 96),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2576,Z6440,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z340 7),Z3858,(R Z7559 u116 116),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),Z5231,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1951,Z5759,Z1951,Z1951⟩,⟨Z2848,Z6672,Z2848,Z2848⟩⟩,⟨⟨Z549,(R Z4447 u96 96),(R Z7789 u116 116),Z549⟩,⟨Z1363,Z5382,Z1363,Z1363⟩,⟨(R u121 Z2128 121),Z5986,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3032 57),Z6824,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4799 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1545 126),(R Z5508 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6172,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3390,(R Z6957 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3696,(R Z7246 u116 116),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1051,Z4977,Z1051,Z1051⟩,⟨Z1834,(R (R Z5642 u96 96) u127 127),Z1834,Z1834⟩,⟨(R u99 Z2651 99),Z6502,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4011 u76 76),Z7601,(R u1 Z398 1)⟩,⟨Z1206,Z5274,Z1206,Z1206⟩,⟨(R u7 Z1987 7),Z5786,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2877 u127 127),Z6718,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z620,(R Z4587 u127 127),(R Z7846 u116 116),Z620⟩,⟨Z1390,(R Z5417 u127 127),Z1390,Z1390⟩,⟨Z2185,Z6028,Z2185,Z2185⟩,⟨(R (R Z3119 u116 116) u128 128),Z6852,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4830 u76 76) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5538,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6232,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3446,Z7022,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,Z7096,(R u65 Z21 65)⟩,⟨(R Z913 u84 84),(R Z4862 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1724,(R Z5587 u96 96),Z1724,Z1724⟩,⟨Z2440,Z6360,Z2440,Z2440⟩⟩,⟨⟨Z289,Z3756,Z7388,Z289⟩,⟨(R (R Z1102 u30 30) u54 54),Z5017,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1879,(R Z5679 u127 127),Z1879,Z1879⟩,⟨(R u20 Z2682 20),Z6560,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z472,Z4275,Z7688,Z472⟩,⟨(R u121 Z1279 121),Z5330,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2055 u48 48),(R Z5836 u127 127),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2949 121),Z6754,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z657,(R (R Z4738 u76 76) u96 96),Z657,Z657⟩,⟨(R u20 Z1411 20),(R Z5439 u96 96),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2244,Z6084,Z2244,Z2244⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6887,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3593,(R Z7135 u116 116),(R u1 Z41 1)⟩,⟨(R u20 Z972 20),(R (R Z4893 u76 76) u127 127),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1754,(R Z5605 u96 96),Z1754,Z1754⟩,⟨(R u121 Z2535 121),Z6398,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3806,(R Z7520 u116 116),(R u71 Z322 71)⟩,⟨Z1129,Z5205,Z1129,Z1129⟩,⟨Z1920,Z5730,Z1920,Z1920⟩,⟨(R Z2767 u118 118),Z6608,(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨Z515,Z4392,(R Z7746 u116 116),Z515⟩,⟨Z1328,Z5361,Z1328,Z1328⟩,⟨Z2083,Z5954,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6804 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z703,(R (R Z4783 u76 76) u127 127),Z703,Z703⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5487 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u112 Z2273 112),Z6128,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3355,Z6909,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3661,Z7184,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z988 20),Z4946,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R u99 Z1808 99),(R Z5623 u96 96),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6452,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3863,Z7578,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1171 71),(R Z5237 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1959,(R Z5767 u127 127),Z1959,Z1959⟩,⟨Z2852,(R Z6684 u116 116),Z2852,Z2852⟩⟩,⟨⟨Z556,(R Z4456 u96 96),Z7803,Z556⟩,⟨Z1368,Z5392,Z1368,Z1368⟩,⟨(R (R Z2157 u46 46) u58 58),Z5994,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),Z6830,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4809 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1554,(R Z5512 u96 96),Z1554,Z1554⟩,⟨Z2330,Z6188,Z2330,Z2330⟩,⟨Z3420,(R Z6969 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3712,Z7261,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1058,(R Z4981 u96 96),Z1058,Z1058⟩,⟨Z1838,(R (R Z5646 u96 96) u127 127),Z1838,Z1838⟩,⟨(R u99 Z2659 99),Z6516,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4039 u76 76),(R Z7610 u116 116),(R u65 Z422 65)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5288,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u71 Z2007 71),Z5794,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u64 Z2887 64),Z6725,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z626,Z4627,(R Z7851 u116 116),Z626⟩,⟨Z1394,Z5421,Z1394,Z1394⟩,⟨Z2189,Z6038,Z2189,Z2189⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6858,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4835 u76 76) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1605 u127 127),Z5547,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2393 126),Z6248,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3454,Z7031,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3563,Z7103,(R u65 Z29 65)⟩,⟨Z917,(R Z4866 u76 76),Z917,Z917⟩,⟨Z1738,(R Z5592 u96 96),Z1738,Z1738⟩,⟨(R u112 Z2485 112),Z6368,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z294,Z3776,Z7394,Z294⟩,⟨Z1107,(R Z5028 u127 127),Z1107,Z1107⟩,⟨Z1894,Z5695,Z1894,Z1894⟩,⟨Z2719,Z6570,Z2719,Z2719⟩⟩,⟨⟨Z484,(R Z4311 u127 127),Z7700,Z484⟩,⟨Z1302,(R Z5340 u96 96),Z1302,Z1302⟩,⟨(R u112 Z2061 112),(R Z5856 u127 127),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2953 121),(R Z6762 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4747 u76 76),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1424,(R Z5453 u127 127),Z1424,Z1424⟩,⟨Z2251,(R Z6096 u116 116),Z2251,Z2251⟩,⟨Z3319,Z6891,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3610,Z7146,(R u65 Z62 65)⟩,⟨(R u20 Z976 20),(R (R Z4900 u76 76) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1758,(R Z5609 u96 96),Z1758,Z1758⟩,⟨(R u121 Z2544 121),Z6408,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3824,Z7527,(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z5209 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1924,Z5741,Z1924,Z1924⟩,⟨Z2825,(R Z6622 u116 116),Z2825,Z2825⟩⟩,⟨⟨Z531,(R Z4419 u127 127),(R Z7764 u116 116),Z531⟩,⟨Z1338,(R Z5372 u127 127),Z1338,Z1338⟩,⟨(R u121 Z2112 121),Z5962,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3018,Z6808,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z720 7),(R Z4787 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1496,(R Z5498 u127 127),Z1496,Z1496⟩,⟨(R u112 Z2280 112),Z6148,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3375,Z6920,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3670,Z7210,(R u20 Z158 20)⟩,⟨(R u20 Z994 20),(R Z4951 u127 127),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5628 u96 96),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6472,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z366 71),Z3875,Z7588,(R u71 Z366 71)⟩,⟨Z1177,(R Z5242 u96 96),Z1177,Z1177⟩,⟨Z1972,(R Z5778 u127 127),Z1972,Z1972⟩,⟨Z2858,Z6700,Z2858,Z2858⟩⟩,⟨⟨Z566,(R Z4464 u96 96),(R Z7810 u116 116),Z566⟩,⟨Z1374,Z5405,Z1374,Z1374⟩,⟨(R (R Z2162 u46 46) u58 58),Z6008,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),Z6838,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R u80 (R Z805 u76 76) 80) u96 96),(R Z4816 u76 76),(R (R u80 (R Z805 u76 76) 80) u96 96),(R (R u80 (R Z805 u76 76) 80) u96 96)⟩,⟨Z1564,(R Z5517 u96 96),Z1564,Z1564⟩,⟨Z2344,Z6202,Z2344,Z2344⟩,⟨Z3427,(R Z6990 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3718,Z7278,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1072,(R Z4986 u96 96),Z1072,Z1072⟩,⟨(R u99 Z1846 99),(R Z5650 u96 96),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2669,(R Z6526 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z430 65),Z4084,(R Z7630 u116 116),(R u65 Z430 65)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5302 u127 127),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5810 u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6731,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z632,(R Z4645 u127 127),Z632,Z632⟩,⟨Z1398,Z5426,Z1398,Z1398⟩,⟨Z2219,Z6052,Z2219,Z2219⟩,⟨(R u126 Z3199 126),Z6869,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u20 Z877 20),(R Z4839 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u1 Z1666 1),(R Z5558 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2415,Z6262,Z2415,Z2415⟩,⟨Z3503,Z7044,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3517,Z7064,(R u1 Z9 1)⟩,⟨Z899,(R (R Z4848 u76 76) u127 127),Z899,Z899⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5576 u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2427,(R Z6288 u116 116),Z2427,Z2427⟩⟩,⟨⟨Z267,Z3733,Z7322,Z267⟩,⟨Z1077,Z5000,Z1077,Z1077⟩,⟨Z1857,(R Z5662 u127 127),Z1857,Z1857⟩,⟨Z2674,Z6538,Z2674,Z2674⟩⟩,⟨⟨Z453,Z4200,(R Z7650 u116 116),Z453⟩,⟨(R u121 Z1265 121),(R Z5311 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2023 71),Z5826,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),Z6739,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z644,(R Z4725 u127 127),Z644,Z644⟩,⟨Z1404,(R Z5431 u96 96),Z1404,Z1404⟩,⟨(R u99 Z2226 99),Z6062,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u64 Z3219 64),(R Z6876 u116 116),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3570,Z7119,(R (R u65 Z34 65) u67 67)⟩,⟨Z961,(R Z4874 u76 76),Z961,Z961⟩,⟨Z1744,(R (R Z5597 u96 96) u127 127),Z1744,Z1744⟩,⟨(R u112 (R u80 Z2495 80) 112),Z6382,(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩⟩,⟨⟨(R u7 Z304 7),Z3784,Z7500,(R u7 Z304 7)⟩,⟨Z1116,(R Z5046 u127 127),Z1116,Z1116⟩,⟨Z1900,Z5705,Z1900,Z1900⟩,⟨(R (R Z2744 u54 54) u61 61),Z6588,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z489 u76 76),Z4340,Z7723,(R Z489 u76 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5346 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u112 Z2070 112),Z5866,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2958 121),Z6793,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z683,(R Z4770 u76 76),Z683,Z683⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5464,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2262,Z6108,Z2262,Z2262⟩,⟨Z3326,Z6897,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,Z7159,(R u65 Z67 65)⟩,⟨(R u20 Z981 20),(R Z4924 u96 96),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1763,(R Z5615 u96 96),Z1763,Z1763⟩,⟨Z2556,Z6430,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z335 7),Z3837,Z7541,(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z5223,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5752 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2836,Z6664,Z2836,Z2836⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4435 u96 96),Z7783,(R (R Z543 u67 67) u76 76)⟩,⟨Z1349,Z5379,Z1349,Z1349⟩,⟨(R u121 Z2123 121),Z5978,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3029 57),(R Z6816 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4796 u76 76),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u126 Z1535 126),Z5504,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2310,(R Z6162 u116 116),Z2310,Z2310⟩,⟨Z3385,Z6949,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3689,Z7227,(R (R Z189 u67 67) u76 76)⟩,⟨Z1046,(R Z4966 u96 96),Z1046,Z1046⟩,⟨Z1831,(R Z5639 u96 96),Z1831,Z1831⟩,⟨(R Z2634 u35 35),Z6492,(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨Z387,(R Z3988 u76 76),Z7594,Z387⟩,⟨Z1197,Z5248,Z1197,Z1197⟩,⟨Z1977,Z5783,Z1977,Z1977⟩,⟨Z2874,(R Z6712 u116 116),Z2874,Z2874⟩⟩,⟨⟨Z606,Z4567,(R Z7838 u116 116),Z606⟩,⟨Z1387,Z5413,Z1387,Z1387⟩,⟨Z2177,Z6020,Z2177,Z2177⟩,⟨(R Z3095 u58 58),(R Z6846 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4827 u76 76) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1590,Z5530,Z1590,Z1590⟩,⟨(R u126 Z2380 126),Z6224,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3441,Z7005,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3524,Z7086,(R u1 Z17 1)⟩,⟨Z910,(R Z4857 u76 76),Z910,Z910⟩,⟨(R u65 Z1704 65),(R Z5583 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u112 Z2432 112),Z6354,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z285,Z3741,Z7372,Z285⟩,⟨(R (R Z1098 u30 30) u54 54),Z5013,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1871,Z5670,Z1871,Z1871⟩,⟨(R u20 Z2679 20),Z6554,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z461,(R Z4263 u96 96),(R Z7683 u116 116),Z461⟩,⟨(R u121 Z1274 121),Z5321,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2052 u48 48),Z5832,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2946 57),Z6747,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z650,(R Z4734 u76 76),Z650,Z650⟩,⟨(R u20 Z1408 20),(R Z5435 u96 96),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u99 Z2233 99),Z6078,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R Z3237 u61 61),(R Z6883 u116 116),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,Z7129,(R u1 Z38 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z4882 u76 76) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1751,(R Z5602 u96 96),Z1751,Z1751⟩,⟨(R u57 Z2509 57),Z6392,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3801,Z7513,(R u71 Z318 71)⟩,⟨(R Z1126 u118 118),Z5193,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1911,Z5712,Z1911,Z1911⟩,⟨Z2761,Z6598,Z2761,Z2761⟩⟩,⟨⟨Z493,(R Z4372 u96 96),Z7733,Z493⟩,⟨Z1322,(R Z5350 u96 96),Z1322,Z1322⟩,⟨(R u112 Z2074 112),(R Z5870 u127 127),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u121 Z2962 121),Z6797,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 Z691 80),(R Z4778 u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1464,(R Z5480 u127 127),Z1464,Z1464⟩,⟨(R u112 Z2269 112),Z6120,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3351,Z6903,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R Z7168 u116 116),(R u65 Z71 65)⟩,⟨(R u20 Z985 20),(R Z4939 u96 96),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u99 Z1797 99),(R Z5620 u96 96),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6442 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z341 7),Z3859,(R Z7566 u116 116),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),(R Z5234 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1954,(R Z5760 u127 127),Z1954,Z1954⟩,⟨Z2849,Z6676,Z2849,Z2849⟩⟩,⟨⟨Z550,(R Z4451 u96 96),(R Z7792 u116 116),Z550⟩,⟨Z1364,Z5388,Z1364,Z1364⟩,⟨Z2131,Z5988,Z2131,Z2131⟩,⟨(R u57 Z3033 57),(R Z6827 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4800 u76 76) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1546 126),(R Z5509 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6178,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3412,Z6959,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3707,Z7252,(R (R Z193 u76 76) u84 84)⟩,⟨Z1053,(R Z4978 u127 127),Z1053,Z1053⟩,⟨Z1835,(R Z5643 u96 96),Z1835,Z1835⟩,⟨(R u99 Z2655 99),Z6504,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4012 u76 76),(R Z7603 u116 116),(R u65 Z415 65)⟩,⟨Z1212,Z5275,Z1212,Z1212⟩,⟨(R u7 Z1992 7),(R Z5787 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2878,Z6719,Z2878,Z2878⟩⟩,⟨⟨Z621,(R Z4588 u127 127),(R Z7848 u116 116),Z621⟩,⟨Z1391,(R Z5418 u96 96),Z1391,Z1391⟩,⟨Z2186,Z6030,Z2186,Z2186⟩,⟨(R Z3120 u128 128),(R Z6854 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4832 u76 76) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5540,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6238,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3449,Z7026,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3533,Z7097,(R u65 Z22 65)⟩,⟨(R Z914 u84 84),(R Z4863 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1726,(R Z5588 u96 96),Z1726,Z1726⟩,⟨(R Z2453 u127 127),Z6362,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨Z290,Z3757,(R Z7390 u116 116),Z290⟩,⟨Z1103,Z5018,Z1103,Z1103⟩,⟨Z1885,Z5685,Z1885,Z1885⟩,⟨(R u20 Z2684 20),(R Z6562 u116 116),(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z473,Z4276,Z7692,Z473⟩,⟨(R u121 Z1280 121),Z5336,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2056 u48 48),(R Z5837 u127 127),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2950 121),Z6755,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4739 u76 76),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u20 Z1412 20),(R Z5440 u96 96),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2245,Z6090,Z2245,Z2245⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6888,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3594,Z7140,(R u1 Z42 1)⟩,⟨(R u20 Z973 20),(R Z4896 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1755,(R Z5606 u96 96),Z1755,Z1755⟩,⟨(R u121 Z2538 121),Z6400,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3808,Z7521,(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),Z5206,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1921,(R Z5731 u127 127),Z1921,Z1921⟩,⟨(R Z2769 u118 118),Z6610,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨Z517,Z4408,(R Z7757 u116 116),Z517⟩,⟨Z1331,(R Z5362 u127 127),Z1331,Z1331⟩,⟨(R u57 Z2086 57),Z5956,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6805,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z705,(R Z4784 u76 76),Z705,Z705⟩,⟨(R (R Z1472 u30 30) u61 61),Z5494,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u112 Z2274 112),Z6130,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3359,Z6911,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3663,Z7202,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z989 20),Z4948,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z5624 u96 96) u127 127),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6460,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z363 71),Z3864,Z7583,(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R Z5238 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1963,Z5774,Z1963,Z1963⟩,⟨Z2854,Z6688,Z2854,Z2854⟩⟩,⟨⟨Z560,(R Z4459 u96 96),(R Z7806 u116 116),Z560⟩,⟨Z1369,Z5394,Z1369,Z1369⟩,⟨(R (R Z2159 u46 46) u58 58),Z5996,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z6834,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4811 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1556,(R Z5513 u96 96),Z1556,Z1556⟩,⟨Z2332,Z6192,Z2332,Z2332⟩,⟨Z3422,(R Z6980 u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3713,Z7266,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1064,(R Z4982 u96 96),Z1064,Z1064⟩,⟨(R Z1843 u35 35),(R Z5647 u96 96),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R Z2661 u116 116),Z6518,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4047 u76 76) u127 127),(R Z7621 u116 116),(R u65 Z424 65)⟩,⟨(R Z1231 u84 84),(R Z5291 u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5795 u127 127),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z2888,Z6726,Z2888,Z2888⟩⟩,⟨⟨Z628,Z4635,Z628,Z628⟩,⟨Z1395,Z5422,Z1395,Z1395⟩,⟨Z2196,Z6040,Z2196,Z2196⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6859,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z859,(R (R Z4836 u76 76) u96 96),Z859,Z859⟩,⟨Z1611,Z5549,Z1611,Z1611⟩,⟨(R u126 Z2394 126),Z6252,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3456,(R Z7032 u116 116),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3564,(R Z7105 u116 116),(R u65 Z30 65)⟩,⟨(R u20 Z926 20),(R (R Z4867 u76 76) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1739,(R Z5593 u96 96),Z1739,Z1739⟩,⟨(R u112 (R u80 Z2487 80) 112),Z6370,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩⟩,⟨⟨Z295,Z3778,Z7490,Z295⟩,⟨Z1108,Z5033,Z1108,Z1108⟩,⟨Z1895,Z5696,Z1895,Z1895⟩,⟨Z2735,Z6572,Z2735,Z2735⟩⟩,⟨⟨Z485,(R Z4312 u127 127),(R Z7703 u116 116),Z485⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5341 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2062,Z5860,Z2062,Z2062⟩,⟨(R u121 Z2954 121),Z6771,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4748 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5456,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2252,Z6098,Z2252,Z2252⟩,⟨Z3320,Z6892,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3611,Z7147,(R u65 Z63 65)⟩,⟨(R u20 Z977 20),(R Z4901 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1759,(R Z5611 u96 96),Z1759,Z1759⟩,⟨(R u121 Z2547 121),Z6410,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3825,(R Z7529 u116 116),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),Z5214,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1925,(R Z5742 u127 127),Z1925,Z1925⟩,⟨Z2826,Z6626,Z2826,Z2826⟩⟩,⟨⟨Z535,(R Z4420 u127 127),(R Z7768 u116 116),Z535⟩,⟨Z1339,Z5373,Z1339,Z1339⟩,⟨(R u121 Z2115 121),Z5964,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3019 57),Z6809,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4788 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1497,Z5499,Z1497,Z1497⟩,⟨Z2282,Z6150,Z2282,Z2282⟩,⟨Z3376,Z6926,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z159,Z3672,Z7217,Z159⟩,⟨(R u20 Z996 20),Z4952,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5629 u96 96),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R Z2611 u118 118),Z6476,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z367 71),Z3880,Z7589,(R u71 Z367 71)⟩,⟨Z1182,(R Z5243 u96 96),Z1182,Z1182⟩,⟨(R Z1973 u118 118),Z5779,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2863,(R Z6702 u116 116),Z2863,Z2863⟩⟩,⟨⟨(R Z569 u16 16),(R (R Z4467 u96 96) u127 127),(R Z7813 u116 116),(R Z569 u16 16)⟩,⟨Z1375,Z5406,Z1375,Z1375⟩,⟨Z2164,Z6010,Z2164,Z2164⟩,⟨Z3071,Z6839,Z3071,Z3071⟩⟩,⟨⟨Z811,(R Z4818 u76 76),Z811,Z811⟩,⟨Z1566,(R Z5518 u96 96),Z1566,Z1566⟩,⟨Z2345,Z6212,Z2345,Z2345⟩,⟨Z3428,Z6991,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3725,Z7283,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1073,(R Z4988 u96 96),Z1073,Z1073⟩,⟨(R u99 Z1848 99),(R (R Z5651 u96 96) u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u20 Z2670 20),(R Z6528 u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4119 u127 127),(R Z7632 u116 116),(R u65 Z431 65)⟩,⟨Z1235,Z5307,Z1235,Z1235⟩,⟨(R u71 Z2018 71),(R Z5813 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6734,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z635,(R Z4647 u127 127),Z635,Z635⟩,⟨(R u20 Z1399 20),Z5427,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u99 Z2220 99),Z6054,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u126 Z3205 126),Z6870,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u20 Z879 20),(R Z4840 u76 76),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5562,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2423 u48 48),Z6272,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3505,Z7048,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3519,Z7083,(R u1 Z11 1)⟩,⟨Z907,(R Z4849 u76 76),Z907,Z907⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5577,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u112 Z2428 112),Z6292,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z268,Z3737,Z7349,Z268⟩,⟨Z1079,(R Z5001 u127 127),Z1079,Z1079⟩,⟨Z1859,Z5663,Z1859,Z1859⟩,⟨(R u20 Z2675 20),Z6546,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z456,(R Z4203 u96 96),Z7656,Z456⟩,⟨(R u121 Z1268 121),(R Z5312 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2030,(R Z5827 u127 127),Z2030,Z2030⟩,⟨(R u57 Z2940 57),Z6743,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z646,(R Z4729 u127 127),Z646,Z646⟩,⟨(R u20 Z1405 20),(R Z5432 u96 96),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2228,Z6066,Z2228,Z2228⟩,⟨(R u64 Z3220 64),(R Z6879 u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z7123,Z35⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z4875 u76 76) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1746,(R Z5598 u96 96),Z1746,Z1746⟩,⟨(R u112 (R u80 Z2498 80) 112),Z6384,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩⟩,⟨⟨(R u7 Z306 7),Z3786,Z7507,(R u7 Z306 7)⟩,⟨Z1119,(R Z5050 u127 127),Z1119,Z1119⟩,⟨Z1902,(R Z5706 u127 127),Z1902,Z1902⟩,⟨(R Z2745 u61 61),Z6592,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R Z490 u76 76),Z4356,(R Z7725 u116 116),(R Z490 u76 76)⟩,⟨Z1315,(R Z5347 u96 96),Z1315,Z1315⟩,⟨(R u112 Z2071 112),(R Z5867 u127 127),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2959 121),Z6794,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z686,(R (R Z4771 u76 76) u96 96),Z686,Z686⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5471,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R Z2264 u48 48),Z6114,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3328,Z6898,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,Z7163,(R u65 Z68 65)⟩,⟨(R u20 Z982 20),Z4926,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1764,(R (R Z5616 u96 96) u127 127),Z1764,Z1764⟩,⟨Z2560,Z6432,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z337 7),Z3840,(R Z7544 u116 116),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),Z5224,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5755,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2839,(R Z6666 u116 116),Z2839,Z2839⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z4436 u96 96),Z7787,(R (R Z544 u67 67) u76 76)⟩,⟨Z1358,Z5380,Z1358,Z1358⟩,⟨(R u121 Z2125 121),Z5980,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3030 57),Z6817,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4797 u76 76),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u126 Z1536 126),(R Z5505 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6164 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3386,Z6951,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3690,Z7243,(R (R Z190 u67 67) u84 84)⟩,⟨Z1049,Z4968,Z1049,Z1049⟩,⟨Z1832,(R Z5640 u96 96),Z1832,Z1832⟩,⟨Z2635,Z6494,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z389 1),(R Z3995 u76 76),(R Z7595 u116 116),(R u1 Z389 1)⟩,⟨(R u20 Z1199 20),(R Z5257 u127 127),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u7 Z1981 7),Z5784,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2875 u127 127),Z6713,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z609,Z4575,Z7839,Z609⟩,⟨Z1388,(R Z5414 u127 127),Z1388,Z1388⟩,⟨Z2180,(R Z6022 u116 116),Z2180,Z2180⟩,⟨Z3107,Z6848,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4828 u76 76) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1591,(R Z5531 u127 127),Z1591,Z1591⟩,⟨(R u126 Z2382 126),(R Z6226 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3443,Z7012,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3527,Z7090,(R u1 Z18 1)⟩,⟨(R Z911 u84 84),(R Z4859 u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1712,(R Z5585 u127 127),Z1712,Z1712⟩,⟨(R u112 Z2434 112),Z6356,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z286,Z3753,(R Z7375 u116 116),Z286⟩,⟨(R (R Z1100 u30 30) u54 54),Z5015,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1873,(R Z5671 u127 127),Z1873,Z1873⟩,⟨Z2680,Z6556,Z2680,Z2680⟩⟩,⟨⟨Z462,(R Z4264 u96 96),Z7684,Z462⟩,⟨(R u121 Z1276 121),(R Z5326 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2053,Z5833,Z2053,Z2053⟩,⟨(R u57 Z2947 57),Z6751,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z651,(R Z4735 u76 76),Z651,Z651⟩,⟨(R u20 Z1409 20),(R Z5437 u96 96),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2238,Z6080,Z2238,Z2238⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6884,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,Z7132,(R u1 Z39 1)⟩,⟨(R Z969 u67 67),(R Z4889 u76 76),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1752,(R Z5603 u96 96),Z1752,Z1752⟩,⟨(R u57 Z2512 57),(R Z6394 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z320 71),Z3803,Z7514,(R u71 Z320 71)⟩,⟨(R Z1127 u118 118),(R Z5195 u96 96),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1914,Z5715,Z1914,Z1914⟩,⟨Z2764,Z6600,Z2764,Z2764⟩⟩,⟨⟨Z503,Z4380,(R Z7739 u116 116),Z503⟩,⟨Z1325,(R (R Z5351 u96 96) u127 127),Z1325,Z1325⟩,⟨(R u112 Z2076 112),(R Z5871 u127 127),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2963 121),Z6798,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 Z692 80),(R Z4781 u76 76),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5483,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2270,Z6124,Z2270,Z2270⟩,⟨Z3352,Z6905,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z87,Z3653,Z7169,Z87⟩,⟨(R u20 Z986 20),Z4940,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u99 Z1799 99),(R Z5621 u96 96),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6444 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),Z3861,Z7568,(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R Z5235 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1955,Z5765,Z1955,Z1955⟩,⟨Z2850,Z6680,Z2850,Z2850⟩⟩,⟨⟨Z554,(R Z4452 u96 96),Z7793,Z554⟩,⟨Z1365,(R Z5389 u127 127),Z1365,Z1365⟩,⟨Z2136,Z5990,Z2136,Z2136⟩,⟨(R u57 Z3034 57),Z6828,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4801 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1547 u96 96),(R Z5510 u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R Z2321 u61 61),Z6180,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3413,Z6961,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z194,Z3708,Z7253,Z194⟩,⟨Z1054,(R Z4979 u96 96),Z1054,Z1054⟩,⟨Z1836,(R Z5644 u96 96),Z1836,Z1836⟩,⟨(R u99 Z2656 99),Z6512,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4020 u76 76),Z7607,(R u65 Z418 65)⟩,⟨Z1224,(R Z5276 u127 127),Z1224,Z1224⟩,⟨(R u7 Z1993 7),(R Z5788 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2884,Z6720,Z2884,Z2884⟩⟩,⟨⟨Z623,Z4607,(R Z7849 u116 116),Z623⟩,⟨Z1392,Z5419,Z1392,Z1392⟩,⟨Z2187,Z6032,Z2187,Z2187⟩,⟨(R Z3121 u116 116),Z6855,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4833 u76 76) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5541 u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6240,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3451,Z7027,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3534,Z7098,(R u65 Z23 65)⟩,⟨Z915,(R Z4864 u76 76),Z915,Z915⟩,⟨Z1729,(R Z5589 u96 96),Z1729,Z1729⟩,⟨(R u112 Z2482 112),Z6364,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z292,Z3763,Z7392,Z292⟩,⟨Z1104,Z5019,Z1104,Z1104⟩,⟨Z1888,(R Z5686 u127 127),Z1888,Z1888⟩,⟨(R u20 Z2685 20),(R Z6564 u116 116),(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨Z476,Z4291,Z7693,Z476⟩,⟨Z1282,Z5338,Z1282,Z1282⟩,⟨(R u112 Z2058 112),Z5854,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2951 121),Z6759,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4741 u76 76),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1413,(R Z5441 u96 96),Z1413,Z1413⟩,⟨Z2246,Z6092,Z2246,Z2246⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6889,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,Z7141,(R u1 Z44 1)⟩,⟨(R u20 Z974 20),(R (R Z4897 u76 76) u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1756,(R (R Z5607 u96 96) u127 127),Z1756,Z1756⟩,⟨(R u121 Z2541 121),Z6404,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3809,Z7522,(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R Z5207 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1922,Z5738,Z1922,Z1922⟩,⟨(R Z2770 u118 118),Z6614,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨Z518,Z4409,Z7759,Z518⟩,⟨Z1336,Z5367,Z1336,Z1336⟩,⟨(R u57 Z2089 57),Z5958,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6806,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4785 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1487,Z5496,Z1487,Z1487⟩,⟨Z2276,Z6134,Z2276,Z2276⟩,⟨Z3372,Z6912,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,Z3665,Z7203,Z141⟩,⟨(R u20 Z990 20),Z4949,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5626 u96 96),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2596,Z6462,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z364 71),Z3866,Z7584,(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),(R Z5239 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1965,Z5776,Z1965,Z1965⟩,⟨Z2855,Z6692,Z2855,Z2855⟩⟩,⟨⟨Z561,(R Z4460 u96 96),Z7808,Z561⟩,⟨Z1372,Z5395,Z1372,Z1372⟩,⟨(R Z2160 u58 58),Z5998,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3058 121),Z6835,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u112 (R u80 Z788 80) 112),(R (R Z4812 u76 76) u127 127),(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨Z1557,(R Z5515 u96 96),Z1557,Z1557⟩,⟨Z2336,Z6194,Z2336,Z2336⟩,⟨Z3424,Z6987,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3715,Z7267,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1067,(R Z4983 u96 96),Z1067,Z1067⟩,⟨Z1844,(R Z5648 u96 96),Z1844,Z1844⟩,⟨Z2667,Z6520,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z427 65),Z4060,Z7623,(R u65 Z427 65)⟩,⟨(R Z1232 u96 96),Z5300,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u71 Z2012 71),(R Z5806 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2897,Z6727,Z2897,Z2897⟩⟩,⟨⟨Z629,Z4636,Z629,Z629⟩,⟨(R u20 Z1396 20),Z5423,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2210 u35 35),Z6046,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6860,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z864,(R (R (R Z4837 u76 76) u96 96) u127 127),Z864,Z864⟩,⟨(R u64 Z1615 64),(R Z5550 u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2401,Z6256,Z2401,Z2401⟩,⟨Z3458,Z7033,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3566,Z7107,(R u65 Z31 65)⟩,⟨Z943,(R Z4870 u76 76),Z943,Z943⟩,⟨Z1740,(R Z5594 u96 96),Z1740,Z1740⟩,⟨(R u112 (R u80 Z2489 80) 112),Z6372,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩⟩,⟨⟨Z296,Z3780,Z7491,Z296⟩,⟨Z1110,Z5034,Z1110,Z1110⟩,⟨Z1897,(R Z5697 u127 127),Z1897,Z1897⟩,⟨(R (R Z2740 u54 54) u61 61),Z6580,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z486,Z4313,Z7709,Z486⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5342 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u112 Z2064 112),(R Z5861 u127 127),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2955 121),Z6774,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 Z680 80),(R Z4749 u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5458,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2256,Z6100,Z2256,Z2256⟩,⟨Z3322,Z6893,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,Z7148,(R u65 Z64 65)⟩,⟨(R u20 Z978 20),(R (R Z4902 u76 76) u127 127),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1760,(R Z5612 u96 96),Z1760,Z1760⟩,⟨(R u121 Z2548 121),Z6412,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3830,Z7534,(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),Z5216,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1928,Z5748,Z1928,Z1928⟩,⟨Z2827,Z6628,Z2827,Z2827⟩⟩,⟨⟨Z538,(R Z4427 u96 96),Z7771,Z538⟩,⟨Z1340,Z5374,Z1340,Z1340⟩,⟨(R u121 Z2117 121),Z5968,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),Z6812,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4791 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1498,Z5500,Z1498,Z1498⟩,⟨(R u112 Z2285 112),Z6152,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3380,Z6928,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3675,Z7222,(R u20 Z161 20)⟩,⟨Z1023,(R Z4953 u96 96),Z1023,Z1023⟩,⟨Z1818,(R Z5630 u96 96),Z1818,Z1818⟩,⟨(R (R Z2612 u116 116) u118 118),Z6480,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3881,Z7591,(R u80 (R u71 Z368 71) 80)⟩,⟨(R u20 Z1193 20),(R Z5244 u96 96),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z1974 u118 118),Z5780,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2864,(R Z6704 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z570,(R (R Z4468 u96 96) u127 127),(R Z7815 u116 116),Z570⟩,⟨Z1376,(R Z5407 u127 127),Z1376,Z1376⟩,⟨Z2166,Z6012,Z2166,Z2166⟩,⟨(R u64 Z3077 64),Z6840,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4822 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1572,(R Z5519 u96 96),Z1572,Z1572⟩,⟨Z2346,Z6214,Z2346,Z2346⟩,⟨Z3430,Z6992,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3727,(R Z7285 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1074,(R Z4989 u96 96),Z1074,Z1074⟩,⟨(R u99 Z1849 99),(R (R Z5652 u96 96) u127 127),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2671,Z6532,Z2671,Z2671⟩⟩,⟨⟨Z436,(R Z4120 u127 127),Z7638,Z436⟩,⟨(R u57 Z1239 57),Z5308,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2019 71),Z5814,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6735,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z637,(R Z4648 u127 127),Z637,Z637⟩,⟨Z1401,Z5428,Z1401,Z1401⟩,⟨(R u99 Z2223 99),Z6056,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u126 Z3206 126),(R Z6872 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z882,(R Z4841 u76 76),Z882,Z882⟩,⟨(R u65 Z1692 65),Z5563,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2424 u48 48),Z6276,(R Z2424 u48 48),(R Z2424 u48 48)⟩,⟨Z3509,Z7049,Z3509,Z3509⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3521,Z7084,(R u1 Z15 1)⟩,⟨Z908,(R Z4853 u76 76),Z908,Z908⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5580 u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u112 Z2429 112),Z6350,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z269,Z3738,Z7365,Z269⟩,⟨Z1082,Z5008,Z1082,Z1082⟩,⟨Z1862,Z5666,Z1862,Z1862⟩,⟨(R u20 Z2676 20),Z6548,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z458,Z4215,(R Z7680 u116 116),Z458⟩,⟨(R u121 Z1270 121),(R Z5314 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2031,Z5829,Z2031,Z2031⟩,⟨(R u57 Z2941 57),Z6744,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z647,(R Z4731 u127 127),Z647,Z647⟩,⟨Z1406,(R Z5433 u96 96),Z1406,Z1406⟩,⟨(R u99 Z2230 99),Z6068,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u64 Z3221 64),Z6880,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3574,Z7124,(R u1 Z36 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z4879 u76 76),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1749,(R Z5599 u96 96),Z1749,Z1749⟩,⟨(R (R u112 Z2501 112) u128 128),Z6386,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z3789,(R Z7510 u116 116),(R u7 Z316 7)⟩,⟨(R Z1124 u118 118),(R Z5055 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1903,(R Z5707 u127 127),Z1903,Z1903⟩,⟨Z2757,(R Z6594 u116 116),Z2757,Z2757⟩⟩,⟨⟨Z491,(R Z4367 u127 127),(R Z7728 u116 116),Z491⟩,⟨Z1316,(R Z5348 u96 96),Z1316,Z1316⟩,⟨Z2072,(R Z5868 u127 127),Z2072,Z2072⟩,⟨(R u121 Z2960 121),Z6795,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u80 Z689 80),(R Z4772 u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1447,(R Z5472 u127 127),Z1447,Z1447⟩,⟨(R Z2267 u48 48),Z6116,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3339,(R Z6899 u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R Z7165 u116 116),(R u65 Z69 65)⟩,⟨(R u20 Z983 20),Z4927,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u99 Z1794 99),(R Z5617 u96 96),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2563,Z6436,Z2563,Z2563⟩⟩,⟨⟨(R u7 Z338 7),Z3854,Z7557,(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),Z5227,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5758,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2842,(R Z6668 u116 116),Z2842,Z2842⟩⟩,⟨⟨Z548,(R Z4439 u96 96),Z7788,Z548⟩,⟨Z1362,(R Z5381 u127 127),Z1362,Z1362⟩,⟨(R u121 Z2126 121),Z5984,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3031 57),Z6818,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4798 u76 76) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u126 Z1544 126),(R Z5507 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6168,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3388,Z6954,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3691,Z7244,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1050,Z4969,Z1050,Z1050⟩,⟨Z1833,(R Z5641 u96 96),Z1833,Z1833⟩,⟨(R Z2637 u35 35),Z6500,(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3999 u76 76) u96 96),Z7596,(R u1 Z392 1)⟩,⟨(R u20 Z1200 20),Z5260,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u7 Z1986 7),(R Z5785 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2876 u127 127),Z6717,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z615,Z4579,(R Z7844 u116 116),Z615⟩,⟨Z1389,(R Z5416 u127 127),Z1389,Z1389⟩,⟨Z2183,(R Z6024 u116 116),Z2183,Z2183⟩,⟨(R (R Z3118 u116 116) u128 128),Z6851,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4829 u76 76) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1600 u96 96),Z5534,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u126 Z2384 126),(R Z6228 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3445,(R Z7014 u116 116),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3530,Z7094,(R u65 Z20 65)⟩,⟨(R Z912 u84 84),(R Z4860 u76 76),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1723,(R Z5586 u127 127),Z1723,Z1723⟩,⟨Z2438,Z6358,Z2438,Z2438⟩⟩,⟨⟨Z288,Z3754,Z7384,Z288⟩,⟨(R (R Z1101 u30 30) u54 54),Z5016,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1876,Z5678,Z1876,Z1876⟩,⟨(R u20 Z2681 20),Z6558,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z464,Z4267,(R Z7687 u116 116),Z464⟩,⟨(R u121 Z1277 121),(R Z5327 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2054 u48 48),(R Z5834 u127 127),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6753,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z652,(R Z4737 u76 76),Z652,Z652⟩,⟨Z1410,(R Z5438 u96 96),Z1410,Z1410⟩,⟨Z2242,Z6082,Z2242,Z2242⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6885,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,Z7133,(R u1 Z40 1)⟩,⟨(R u20 Z971 20),(R Z4892 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1753,(R Z5604 u96 96),Z1753,Z1753⟩,⟨(R u57 Z2518 57),(R Z6396 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z321 71),Z3805,Z7517,(R u71 Z321 71)⟩,⟨(R Z1128 u118 118),Z5198,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1919,(R Z5716 u127 127),Z1919,Z1919⟩,⟨(R Z2766 u118 118),Z6606,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨Z514,Z4383,Z7743,Z514⟩,⟨Z1326,Z5353,Z1326,Z1326⟩,⟨Z2079,(R Z5872 u127 127),Z2079,Z2079⟩,⟨(R u121 Z2964 121),Z6801,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u80 Z693 80),(R Z4782 u76 76),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5484,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2271,Z6126,Z2271,Z2271⟩,⟨Z3353,Z6906,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3658,(R Z7172 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z987 20),Z4944,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u99 Z1805 99),(R Z5622 u96 96),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R Z2584 u58 58),Z6448,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z361 71),Z3862,(R Z7576 u116 116),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R Z5236 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1957,Z5766,Z1957,Z1957⟩,⟨Z2851,(R Z6682 u116 116),Z2851,Z2851⟩⟩,⟨⟨Z555,(R Z4455 u96 96),(R Z7796 u116 116),Z555⟩,⟨Z1366,Z5391,Z1366,Z1366⟩,⟨Z2151,Z5992,Z2151,Z2151⟩,⟨(R u121 Z3046 121),Z6829,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4807 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1553,(R Z5511 u96 96),Z1553,Z1553⟩,⟨Z2323,Z6184,Z2323,Z2323⟩,⟨Z3415,Z6968,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3710,Z7260,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,(R Z4980 u96 96),Z1056,Z1056⟩,⟨Z1837,(R Z5645 u96 96),Z1837,Z1837⟩,⟨(R u99 Z2658 99),Z6514,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4027 u76 76),Z7609,(R u65 Z421 65)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5282,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u7 Z1997 7),Z5792,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2885,Z6723,Z2885,Z2885⟩⟩,⟨⟨Z625,(R Z4619 u127 127),Z7850,Z625⟩,⟨Z1393,Z5420,Z1393,Z1393⟩,⟨Z2188,Z6036,Z2188,Z2188⟩,⟨(R (R Z3123 u116 116) u128 128),Z6857,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4834 u76 76) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5543,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u126 Z2391 126),Z6244,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3452,Z7030,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3550,Z7102,(R u65 Z28 65)⟩,⟨(R Z916 u84 84),(R Z4865 u76 76),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1734,(R Z5590 u96 96),Z1734,Z1734⟩,⟨(R u112 (R u80 Z2484 80) 112),Z6366,(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩⟩,⟨⟨Z293,Z3775,(R Z7393 u116 116),Z293⟩,⟨Z1105,(R Z5020 u127 127),Z1105,Z1105⟩,⟨Z1893,Z5693,Z1893,Z1893⟩,⟨(R u20 Z2686 20),Z6568,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z483,Z4303,(R Z7695 u116 116),Z483⟩,⟨Z1288,(R Z5339 u127 127),Z1288,Z1288⟩,⟨Z2059,Z5855,Z2059,Z2059⟩,⟨(R u121 Z2952 121),Z6760,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4745 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u20 Z1414 20),(R (R Z5442 u96 96) u127 127),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2250,(R Z6094 u116 116),Z2250,Z2250⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6890,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,(R Z7143 u116 116),(R u1 Z45 1)⟩,⟨(R u20 Z975 20),(R Z4899 u76 76),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1757,(R Z5608 u96 96),Z1757,Z1757⟩,⟨(R u121 Z2542 121),Z6406,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3823,Z7526,(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),Z5208,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1923,Z5740,Z1923,Z1923⟩,⟨Z2771,Z6620,Z2771,Z2771⟩⟩,⟨⟨Z519,Z4411,(R Z7761 u116 116),Z519⟩,⟨Z1337,Z5371,Z1337,Z1337⟩,⟨(R u57 Z2095 57),Z5960,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6807,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4786 u76 76) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1495,Z5497,Z1495,Z1495⟩,⟨(R u112 Z2279 112),Z6136,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3373,Z6913,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3666,Z7204,(R u20 Z155 20)⟩,⟨(R u20 Z992 20),Z4950,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5627 u96 96),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6464,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3868,(R Z7586 u116 116),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1175 71),(R Z5241 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1971 u118 118),Z5777,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2857,(R Z6694 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z562,(R Z4463 u96 96),Z7809,Z562⟩,⟨Z1373,(R Z5396 u127 127),Z1373,Z1373⟩,⟨(R (R Z2161 u46 46) u58 58),Z6000,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),(R Z6837 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u112 (R u80 Z799 80) 112),(R (R Z4813 u76 76) u96 96),(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨Z1560,(R Z5516 u96 96),Z1560,Z1560⟩,⟨Z2342,Z6200,Z2342,Z2342⟩,⟨Z3425,Z6988,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3716,(R Z7270 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R Z4985 u96 96),Z1070,Z1070⟩,⟨(R u99 Z1845 99),(R (R Z5649 u96 96) u127 127),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2668,Z6524,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z428 65),(R Z4071 u96 96),(R Z7625 u116 116),(R u65 Z428 65)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5301,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u71 Z2013 71),Z5809,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2914,(R Z6729 u116 116),Z2914,Z2914⟩⟩,⟨⟨Z631,Z4639,Z631,Z631⟩,⟨Z1397,Z5425,Z1397,Z1397⟩,⟨(R u99 Z2217 99),Z6048,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u126 Z3198 126),(R Z6861 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u20 Z875 20),(R Z4838 u76 76),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R Z1627 u16 16) u30 30),Z5551,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨Z2413,Z6260,Z2413,Z2413⟩,⟨Z3501,Z7043,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3568,Z7114,(R u65 Z32 65)⟩,⟨Z954,(R Z4872 u76 76),Z954,Z954⟩,⟨Z1741,(R Z5595 u96 96),Z1741,Z1741⟩,⟨(R u112 Z2491 112),Z6378,(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨Z297,Z3782,Z7496,Z297⟩,⟨Z1113,(R Z5035 u127 127),Z1113,Z1113⟩,⟨Z1898,Z5700,Z1898,Z1898⟩,⟨(R (R Z2741 u54 54) u61 61),Z6584,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z487 u76 76),Z4316,(R Z7710 u116 116),(R Z487 u76 76)⟩,⟨(R Z1312 u58 58),(R Z5343 u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u112 Z2067 112),(R Z5862 u127 127),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2956 121),Z6775,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z4750 u76 76) u127 127),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R (R Z1443 u76 76) u96 96),Z5459,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2257,Z6102,Z2257,Z2257⟩,⟨Z3323,Z6895,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R Z7150 u116 116),(R u65 Z65 65)⟩,⟨(R u20 Z979 20),(R (R Z4903 u76 76) u127 127),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1761,(R Z5613 u96 96),Z1761,Z1761⟩,⟨(R u121 Z2550 121),Z6416,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3833,Z7535,(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1146 7),(R Z5221 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1931,Z5750,Z1931,Z1931⟩,⟨Z2830,Z6656,Z2830,Z2830⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4431 u96 96),Z7772,(R (R Z540 u67 67) u76 76)⟩,⟨Z1341,Z5376,Z1341,Z1341⟩,⟨(R u121 Z2119 121),Z5974,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),Z6813,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4793 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1499,(R Z5502 u127 127),Z1499,Z1499⟩,⟨(R Z2292 u76 76),Z6158,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3382,Z6931,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z163,Z3677,Z7223,Z163⟩,⟨Z1032,Z4956,Z1032,Z1032⟩,⟨Z1829,(R (R Z5631 u96 96) u127 127),Z1829,Z1829⟩,⟨Z2613,Z6484,Z2613,Z2613⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z3976 u76 76),Z7592,(R u80 (R u71 Z369 71) 80)⟩,⟨(R u20 Z1194 20),(R Z5245 u96 96),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R Z1975 u118 118),Z5781,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2872 u127 127),Z6708,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z572 u16 16),Z4472,(R Z7835 u116 116),(R Z572 u16 16)⟩,⟨Z1379,Z5410,Z1379,Z1379⟩,⟨Z2169,Z6014,Z2169,Z2169⟩,⟨(R u64 Z3088 64),Z6843,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4825 u76 76) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1577,(R (R Z5520 u96 96) u127 127),Z1577,Z1577⟩,⟨Z2347,Z6216,Z2347,Z2347⟩,⟨Z3433,Z6995,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z247,Z3729,(R Z7288 u116 116),Z247⟩,⟨Z1075,(R (R Z4990 u96 96) u127 127),Z1075,Z1075⟩,⟨(R u99 Z1851 99),Z5658,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2672,Z6534,Z2672,Z2672⟩⟩,⟨⟨Z440,Z4191,(R Z7641 u116 116),Z440⟩,⟨(R u57 Z1242 57),(R Z5309 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5815 u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6737,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z638,(R Z4707 u127 127),Z638,Z638⟩,⟨(R u20 Z1402 20),Z5429,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u99 Z2224 99),Z6058,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u126 Z3209 126),Z6874,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z895,(R Z4843 u76 76),Z895,Z895⟩,⟨(R u65 Z1694 65),(R Z5565 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2425 u48 48),Z6280,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3512,(R Z7051 u116 116),Z3512,Z3512⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41280 ok41280)
