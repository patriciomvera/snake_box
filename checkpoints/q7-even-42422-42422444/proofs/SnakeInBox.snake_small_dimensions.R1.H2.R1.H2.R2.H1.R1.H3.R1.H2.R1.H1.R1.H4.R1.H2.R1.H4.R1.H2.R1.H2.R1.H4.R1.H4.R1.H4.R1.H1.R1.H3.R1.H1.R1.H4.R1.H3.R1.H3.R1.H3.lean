import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s17512 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 737332) (lf 90117) (lf 90117)) (node (lf 34638441930775) (lf 1117018059967332438) (lf 34638441930775) (lf 34638441930775)) (lf 131407546245291) (lf 9328836636)) (node (node (lf 1400971) (lf 6863008545114027376684) (lf 1400971) (lf 1400971)) (node (lf 55531042054213) (lf 828737105206640648) (lf 55531042054213) (lf 55531042054213)) (lf 2040053) (lf 1053944576715079738)) (node (node (lf 50031738724379) (lf 131948912230452) (lf 50031738724379) (lf 50031738724379)) (node (lf 1053954476615417994) (lf 747680008495218710) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 3293467) (lf 954857684640038936)) (node (node (lf 1417261) (lf 8412634141893413404744) (lf 1417261) (lf 1417261)) (lf 15504023779) (lf 3473755) (lf 5771788316))) (node (node (node (lf 1335435) (lf 131953878499386) (lf 1335435) (lf 1335435)) (node (lf 66524279136281) (lf 8855491123045232099428) (lf 66524279136281) (lf 66524279136281)) (lf 15906676941) (lf 13691347020)) (node (node (lf 11678072966) (lf 8855337969871575646252) (lf 11678072966) (lf 11678072966)) (node (lf 8412634141899923931268) (lf 6493920523659648335884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2039929) (lf 1117004865827602439)) (node (node (lf 11208532131) (lf 8486403093894271664182) (lf 11208532131) (lf 11208532131)) (node (lf 5436465223) (lf 765702102512386084) (lf 5436465223) (lf 5436465223)) (lf 3457325) (lf 954865381221548056)) (node (node (lf 8707709976289488486564) (lf 1080973869248593992) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1603338648727093284) (lf 3457387) (lf 954873077803057180))) (node (node (node (lf 11074084997) (lf 125358553464916) (lf 11074084997) (lf 11074084997)) (node (lf 12685107373) (lf 134700107169812) (lf 12685107373) (lf 12685107373)) (lf 16040911023) (lf 918828887084204043)) (node (node (lf 12013756563) (lf 837769590141796404) (lf 12013756563) (lf 12013756563)) (node (lf 40136939708425) (lf 738667310608580620) (lf 40136939708425) (lf 40136939708425)) (lf 991345) (lf 1080989262411497483)) (node (node (lf 125905692565637) (lf 8855473083357955145782) (lf 125905692565637) (lf 125905692565637)) (node (lf 116562394103954) (lf 96764003287088) (lf 116562394103954) (lf 116562394103954)) (lf 3440955) (lf 1117009263874179096)) (node (node (lf 11879702695) (lf 9150666034429723279432) (lf 11879702695) (lf 11879702695)) (lf 61029808136231) (lf 3424633) (lf 1117009263874179100))) (node (node (node (lf 9739988966106397196292) (lf 136354743648356) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1548465) (lf 134703328591940) (lf 1548465) (lf 1548465)) (lf 974931) (lf 131948911951879)) (node (node (lf 100065692762246) (lf 109956934729780) (lf 100065692762246) (lf 100065692762246)) (node (lf 57730333745161) (lf 693635712381304852) (lf 57730333745161) (lf 57730333745161)) (lf 3260685) (lf 11543085080)) (node (node (lf 1035927981531652230) (lf 9150539925943575281722) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48934106603545) (lf 891820485338775620) (lf 48934106603545) (lf 48934106603545)) (lf 3490125) (lf 14227767324)) (node (node (lf 1466419) (lf 1053958868151484500) (lf 1466419) (lf 1466419)) (lf 66527500755045) (lf 112159514787864) (lf 109962706092076)))) (node (node (node (node (lf 155659) (lf 16107044916) (lf 155659) (lf 155659)) (node (lf 93696104703966975552176150) (lf 1080992560946430038) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1071986469458690250) (lf 131948911755275)) (node (node (lf 80999653353768227677749252) (lf 8855256905078282829868) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125907840311491) (lf 882780300735184904) (lf 125907840311491) (lf 125907840311491)) (lf 8121147495) (lf 918844284475113544)) (node (node (lf 102264984453258) (lf 136347495645236) (lf 102264984453258) (lf 102264984453258)) (node (lf 42336231399437) (lf 855766399552307222) (lf 42336231399437) (lf 42336231399437)) (lf 3522845) (lf 1116987273641295896)) (node (node (lf 26941055082509) (lf 9150503904843137646664) (lf 26941055082509) (lf 26941055082509)) (lf 15772475619) (lf 3514795) (lf 837769590141796380))) (node (node (node (lf 1597603) (lf 13422477384) (lf 1597603) (lf 1597603)) (node (lf 1531963) (lf 9150666053121420951658) (lf 1531963) (lf 1531963)) (lf 1957999) (lf 15436144742)) (node (node (lf 3288473609) (lf 8634031084182186917932) (lf 3288473609) (lf 3288473609)) (node (lf 1630279) (lf 7305577262904345001996) (lf 1630279) (lf 1630279)) (lf 16712122612) (lf 1080980468130512980)) (node (node (lf 11476983971) (lf 9150503894947532996662) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 828752498369429540) (lf 7449731143) (lf 7449731143)) (lf 3309873) (lf 109956934729752)) (node (node (lf 8707709976289488437388) (lf 1053952271081750600) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 130307497435301) (lf 3309935) (lf 1035937872303685660))) (node (node (node (lf 13221601413) (lf 737366) (lf 13221601413) (lf 13221601413)) (node (lf 11732412989545260630046) (lf 134701181108260) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 62129856913457) (lf 1053936877918584843)) (node (node (lf 29139004497941) (lf 1080963973643681844) (lf 29139004497941) (lf 29139004497941)) (node (lf 57730333745223) (lf 765688909446594572) (lf 57730333745223) (lf 57730333745223)) (lf 3350935) (lf 1080992562758418538)) (node (node (lf 125355399856260) (lf 900822185827434554) (lf 125355399856260) (lf 125355399856260)) (node (lf 1531272257522401300) (lf 891813887195267128) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3244351) (lf 128649974693912)) (node (node (lf 12819226795) (lf 1117004865827684428) (lf 12819226795) (lf 12819226795)) (lf 127008828350631) (lf 3187075) (lf 131948912230428))) (node (node (node (lf 9195012228) (lf 131957099724906) (lf 9195012228) (lf 9195012228)) (node (lf 5033746499) (lf 134703731245130) (lf 5033746499) (lf 5033746499)) (lf 679987) (lf 900819990092513334)) (node (node (lf 31337759301653) (lf 1117002666804314164) (lf 31337759301653) (lf 31337759301653)) (node (lf 110514207752328) (lf 6789167512429386874900) (lf 110514207752328) (lf 110514207752328)) (lf 3260687) (lf 13422362648)) (node (node (lf 90067113590792198824411146) (lf 1116994970223034426) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 66526426865737) (lf 107759119499332) (lf 66526426865737) (lf 66526426865737)) (lf 3342673) (lf 16643981340)) (node (node (lf 12550856883) (lf 1117009263874228308) (lf 12550856883) (lf 12550856883)) (lf 66527500755017) (lf 9328869400) (lf 11543461932)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125356540198966) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9076653869361651925158) (lf 1117018059967332442) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1071985919098699946) (lf 11543863340)) (node (node (lf 112159649513604) (lf 837764094731173932) (lf 112159649513604) (lf 112159649513604)) (node (lf 125908377215173) (lf 74772696924168) (lf 125908377215173) (lf 125908377215173)) (lf 7986798647) (lf 109960491647048)) (node (node (lf 1279038238836817932) (lf 7379535399074901999670) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1495237412451287052) (lf 6789167515727921758234) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3227943) (lf 5771788312)) (node (node (lf 97318390292645) (lf 8486457146985404858440) (lf 97318390292645) (lf 97318390292645)) (lf 8634112179769926238370) (lf 3457381) (lf 1053942375476805660))) (node (node (node (lf 1409359877) (lf 128656283091016) (lf 1409359877) (lf 1409359877)) (node (lf 1414164371814629418) (lf 1103463281961631756) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 13503516619794991923246) (lf 16107044875)) (node (node (lf 1812127763) (lf 1053936877918928940) (lf 1812127763) (lf 1812127763)) (node (lf 127007083520195) (lf 666609717644263436) (lf 127007083520195) (lf 127007083520195)) (lf 2007277) (lf 131950724382806)) (node (node (lf 15235113123) (lf 100061598629942) (lf 15235113123) (lf 15235113123)) (node (lf 1728595) (lf 855775195645329446) (lf 1728595) (lf 1728595)) (lf 3424565) (lf 954875276826345496)) (node (node (lf 4228259887) (lf 8634103157169387765832) (lf 4228259887) (lf 4228259887)) (lf 9003074083391570215076) (lf 3391859) (lf 1080976068271767580))) (node (node (node (lf 73735) (lf 16643981398) (lf 73735) (lf 73735)) (node (lf 1564847) (lf 134701315325990) (lf 1564847) (lf 1564847)) (lf 7584161873) (lf 100064886702132)) (node (node (lf 10000416900) (lf 954865381221548084) (lf 10000416900) (lf 10000416900)) (node (lf 57729796874309) (lf 76972793987084) (lf 57729796874309) (lf 57729796874309)) (lf 3178761) (lf 94560953008152)) (node (node (lf 10847144907794593103878) (lf 8633977048683239768122) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 134154714382484) (lf 101160975990840) (lf 134154714382484) (lf 134154714382484)) (lf 3162439) (lf 1053968763756265496)) (node (node (lf 16040583343) (lf 8855473095452583051340) (lf 16040583343) (lf 16040583343)) (lf 135805189808295) (lf 9328361496) (lf 1035953265466703900))) (node (node (node (lf 13422895236) (lf 900814488306352172) (lf 13422895236) (lf 13422895236)) (node (lf 15235326147) (lf 5460866824533992112136) (lf 15235326147) (lf 15235326147)) (lf 2007219) (lf 1080963975456096310)) (node (node (lf 48932092846103) (lf 116554004594740) (lf 48932092846103) (lf 48932092846103)) (node (lf 50033081294923) (lf 7453313349478921994260) (lf 50033081294923) (lf 50033081294923)) (lf 3227927) (lf 737304)) (node (node (lf 129205167038635) (lf 8634103149472806371386) (lf 129205167038635) (lf 129205167038635)) (node (lf 190221619183690) (lf 108858631127110) (lf 190221619183690) (lf 190221619183690)) (lf 3473749) (lf 954857684640038940)) (node (node (lf 12550824083) (lf 8855491114249139077204) (lf 12550824083) (lf 12550824083)) (lf 66528037642313) (lf 94567328481308) (lf 131952938975276)))) (node (node (node (node (lf 1335429) (lf 136351656640566) (lf 1335429) (lf 1335429)) (node (lf 9076653868811560468630) (lf 1117021358502264922) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15906726061) (lf 12214255627)) (node (node (lf 647185) (lf 7822320301741961707564) (lf 647185) (lf 647185)) (node (lf 125907840311429) (lf 5682263784414951669772) (lf 125907840311429) (lf 125907840311429)) (lf 16712130743) (lf 1117002668079775816)) (node (node (lf 4228112407) (lf 7527172402059630149686) (lf 4228112407) (lf 4228112407)) (node (lf 129756131049612) (lf 882790196339834906) (lf 129756131049612) (lf 129756131049612)) (lf 3195179) (lf 954863182198259736)) (node (node (lf 130304007577765) (lf 109957203279944) (lf 130304007577765) (lf 130304007577765)) (lf 57731139018789) (lf 3342697) (lf 954865381221548060))) (node (node (node (lf 4630618117) (lf 125358016593996) (lf 4630618117) (lf 4630618117)) (node (lf 855787295844221082) (lf 1103466581033435156) (lf 855787295844221082) (lf 855787295844221082)) (lf 16175194343) (lf 16644137080)) (node (node (lf 14161191059) (lf 8855464070661142249516) (lf 14161191059) (lf 14161191059)) (node (lf 126457193447558) (lf 6125012663782550487052) (lf 126457193447558) (lf 126457193447558)) (lf 2023663) (lf 131948912263179)) (node (node (lf 55528894341157) (lf 1116992771199811638) (lf 55528894341157) (lf 55528894341157)) (node (lf 5839151171) (lf 828755796904312874) (lf 5839151171) (lf 5839151171)) (lf 3359031) (lf 1026937269984591896)) (node (node (lf 4228243495) (lf 8855473093253559795784) (lf 4228243495) (lf 4228243495)) (lf 61029942616103) (lf 3539315) (lf 1026937269984591900))) (node (node (node (lf 1122439) (lf 16643981402) (lf 1122439) (lf 1122439)) (node (lf 1564861) (lf 134701986283568) (lf 1564861) (lf 1564861)) (lf 132507124990128) (lf 9328836660)) (node (node (lf 47832447000599) (lf 1080966172666970164) (lf 47832447000599) (lf 47832447000599)) (node (lf 57729259970569) (lf 675621313871790100) (lf 57729259970569) (lf 57729259970569)) (lf 3293449) (lf 125351036682264)) (node (node (lf 127005875364007) (lf 8855355991966666555450) (lf 127005875364007) (lf 127005875364007)) (node (lf 103367511405016791359471638) (lf 1071957873766760504) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3195211) (lf 1117024657037197336)) (node (node (lf 132503030849709) (lf 9150666036628746534988) (lf 132503030849709) (lf 132503030849709)) (lf 1108012517094375590) (lf 9328558104) (lf 1080992560946429980))) (node (node (node (lf 352267) (lf 94564040212524) (lf 352267) (lf 352267)) (node (lf 15235375299) (lf 6789077433839769534472) (lf 15235375299) (lf 15235375299)) (lf 1859795) (lf 918836587893719098)) (node (node (lf 48932092846089) (lf 1117009263874179124) (lf 48932092846089) (lf 48932092846089)) (node (lf 99740291179273090748661770) (lf 81369766690836) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3490073) (lf 16107044888)) (node (node (lf 8633859947400709554314) (lf 9150639005135377612858) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1859683) (lf 3408215) (lf 100059182432284)) (node (node (lf 1387137825643986964) (lf 131948912263254) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1630363545429098570) (lf 109960223064092) (lf 13422362676))))) (node (node (node (node (node (lf 155653) (lf 15301640244) (lf 155653) (lf 155653)) (node (lf 31339772698647) (lf 1053968763756265558) (lf 31339772698647) (lf 31339772698647)) (lf 130307900137643) (lf 6040027147)) (node (node (lf 1663115) (lf 7379517379178834346028) (lf 1663115) (lf 1663115)) (node (lf 55531042086981) (lf 7305793433487435923464) (lf 55531042086981) (lf 55531042086981)) (lf 2007269) (lf 1080966172666970123)) (node (node (lf 85231410240267290920763402) (lf 136347495612468) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 128656485138570) (lf 765694405930991638) (lf 128656485138570) (lf 128656485138570)) (lf 3375389) (lf 94563771711512)) (node (node (lf 26941055131685) (lf 8486421118188385828936) (lf 26941055131685) (lf 26941055131685)) (lf 15772459235) (lf 3490139) (lf 125351036878876))) (node (node (node (lf 1597579) (lf 136351925076026) (lf 1597579) (lf 1597579)) (node (lf 66524279119897) (lf 9150639028225121796196) (lf 66524279119897) (lf 66524279119897)) (lf 15906676909) (lf 1138778)) (node (node (lf 1140957193) (lf 9150485875051465343020) (lf 1140957193) (lf 1140957193)) (node (lf 8412670170696942895236) (lf 6789068428839538032652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8121032793) (lf 1117004865827602443)) (node (node (lf 11476967587) (lf 8855337975369133785142) (lf 11476967587) (lf 11476967587)) (node (lf 7449747535) (lf 765702103586127908) (lf 7449747535) (lf 7449747535)) (lf 3506477) (lf 102260353220632)) (node (node (lf 8707655931444491223180) (lf 1117002666804428872) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 130307497681093) (lf 3506539) (lf 109956934729756))) (node (node (node (lf 13221568645) (lf 126458065109076) (lf 13221568645) (lf 13221568645)) (node (lf 1548461) (lf 134700107366420) (lf 1548461) (lf 1548461)) (lf 1080995317913796782) (lf 94567328825388)) (node (node (lf 14161240211) (lf 900819985864507444) (lf 14161240211) (lf 14161240211)) (node (lf 48933703852103) (lf 738667311682322444) (lf 48933703852103) (lf 48933703852103)) (lf 3187075) (lf 1080989264223535204)) (node (node (lf 94569074278532) (lf 9150666024534118629430) (lf 94569074278532) (lf 94569074278532)) (node (lf 1531272257522516036) (lf 855785090176237624) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3473723) (lf 6040502296)) (node (node (lf 12819243183) (lf 954875276960628812) (lf 12819243183) (lf 12819243183)) (lf 108203214782563847118798918) (lf 3449251) (lf 6040502300))) (node (node (node (lf 79791760533807327459983364) (lf 128658296356966) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1515697) (lf 134703462613062) (lf 1515697) (lf 1515697)) (lf 974899) (lf 131948911951883)) (node (node (lf 10134634630) (lf 109957203165236) (lf 10134634630) (lf 10134634630)) (node (lf 110514274869385) (lf 6272631656766815633428) (lf 110514274869385) (lf 110514274869385)) (lf 3293453) (lf 426008)) (node (node (lf 8486322024707295297670) (lf 1026922976333447226) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 66526426882121) (lf 909834882237677636) (lf 66526426882121) (lf 66526426882121)) (lf 3539277) (lf 15301640220)) (node (node (lf 3691421747) (lf 1117009263874195540) (lf 3691421747) (lf 3691421747)) (lf 57731273498697) (lf 116553869885451) (lf 112161729380396)))) (node (node (node (node (lf 286731) (lf 16643981364) (lf 286731) (lf 286731)) (node (lf 105015777091751) (lf 1117021358502264918) (lf 105015777091751) (lf 105015777091751)) (lf 1071986469458690218) (lf 131950724382748)) (node (node (lf 81000833945388945089052676) (lf 9150404810258172526636) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125908377182403) (lf 891787498379329544) (lf 125908377182403) (lf 125908377182403)) (lf 8121147479) (lf 954873081225707592)) (node (node (lf 15944730714125) (lf 1080989262411497524) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535388872717) (lf 82470352125974) (lf 44535388872717) (lf 44535388872717)) (lf 3309861) (lf 102258474123288)) (node (node (lf 1351106279510458404) (lf 954873077937373256) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 15504007363) (lf 3375461) (lf 900819985864507420))) (node (node (node (lf 7158066364012550996100) (lf 13422510152) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34638576115739) (lf 1103478674856214536) (lf 34638576115739) (lf 34638576115739)) (lf 62129856929895) (lf 15435874315)) (node (node (lf 5435957257) (lf 8855392013067104190508) (lf 5435957257) (lf 5435957257)) (node (lf 56630687899719) (lf 7453151215494289850380) (lf 56630687899719) (lf 56630687899719)) (lf 136905708437688) (lf 1117009265149542484)) (node (node (lf 12013854883) (lf 954863182332723254) (lf 12013854883) (lf 12013854883)) (node (lf 12396576851988690042896) (lf 90166933520420) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3326257) (lf 1026930672914726936)) (node (node (lf 1433647) (lf 1080973869248626760) (lf 1433647) (lf 1433647)) (lf 1099008066820260036) (lf 3342703) (lf 1053952271081603100))) (node (node (node (lf 11074183301) (lf 15301640278) (lf 11074183301) (lf 11074183301)) (node (lf 12819325111) (lf 1103475378334548006) (lf 12819325111) (lf 12819325111)) (lf 7584211025) (lf 1080958476085461003)) (node (node (lf 46731190542357) (lf 1116992771199516724) (lf 46731190542357) (lf 46731190542357)) (node (lf 48933166964745) (lf 792710506137124876) (lf 48933166964745) (lf 48933166964745)) (lf 3514795) (lf 1117021358502264843)) (node (node (lf 1026915284114751620) (lf 900822186095870010) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 134154714497220) (lf 891813888269008952) (lf 134154714497220) (lf 134154714497220)) (lf 3277119) (lf 131948912230424)) (node (node (lf 16040452267) (lf 1080976068271882316) (lf 16040452267) (lf 16040452267)) (lf 135805726941383) (lf 3219847) (lf 136347495612444))) (node (node (node (lf 109960357789828) (lf 136355146301546) (lf 109960357789828) (lf 109960357789828)) (node (lf 13356277955) (lf 16442523728) (lf 13356277955) (lf 13356277955)) (lf 1666396739890462770) (lf 918834388870463542)) (node (node (lf 48929945346069) (lf 1026932871938015284) (lf 48929945346069) (lf 48929945346069)) (node (lf 13490503816) (lf 765693306419363860) (lf 13490503816) (lf 13490503816)) (lf 3293455) (lf 13690830872)) (node (node (lf 90068884532267569981440010) (lf 1026922976333479994) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933972287513) (lf 107759119564868) (lf 48933972287513) (lf 48933972287513)) (lf 3375445) (lf 94561490010140)) (node (node (lf 12282388643) (lf 9150611997831264501844) (lf 12282388643) (lf 12282388643)) (lf 66528037642341) (lf 128652189450264) (lf 125355869110316)))) (node (node (node (node (lf 1106053) (lf 126456051843126) (lf 1106053) (lf 1106053)) (node (lf 9076653869361651925142) (lf 1053968763756265562) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16175177963) (lf 425995)) (node (node (lf 918828891447050372) (lf 8633913990591875072044) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 117111478853765) (lf 74773770665992) (lf 117111478853765) (lf 117111478853765)) (lf 7986667575) (lf 1053952273296474184)) (node (node (lf 156132597465100) (lf 7822257256844736544822) (lf 156132597465100) (lf 156132597465100)) (node (lf 112713566560397) (lf 765696606027989018) (lf 112713566560397) (lf 112713566560397)) (lf 3260711) (lf 125351036878872)) (node (node (lf 95119232770189) (lf 8634031099575349706824) (lf 95119232770189) (lf 95119232770189)) (lf 1876069) (lf 3506533) (lf 1080963973643681820))) (node (node (node (lf 2483101701) (lf 131954818023496) (lf 2483101701) (lf 2483101701)) (node (lf 1414164371814629402) (lf 1103478675124649996) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 132507192090855) (lf 16107266160)) (node (node (lf 10134659219) (lf 1080958476085805100) (lf 10134659219) (lf 10134659219)) (node (lf 109964519030918) (lf 8781316788803793485836) (lf 109964519030918) (lf 109964519030918)) (lf 2007229) (lf 125351037190155)) (node (node (lf 8338730055520019054755) (lf 1080963973643943990) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5839167571) (lf 882796793409601574) (lf 5839167571) (lf 5839167571)) (lf 3473717) (lf 112155958018072)) (node (node (lf 7449485359) (lf 8855464086054305038408) (lf 7449485359) (lf 7449485359)) (lf 1099008066820014244) (lf 3424627) (lf 1117004865827602460))) (node (node (node (lf 188423) (lf 15301640282) (lf 188423) (lf 188423)) (node (lf 12819325111) (lf 1103478677137915946) (lf 12819325111) (lf 12819325111)) (lf 62129454063665) (lf 109960223064116)) (node (node (lf 14228299922) (lf 102260353220660) (lf 14228299922) (lf 14228299922)) (node (lf 44535120437257) (lf 5682272796012252938260) (lf 44535120437257) (lf 44535120437257)) (lf 3211529) (lf 100059182235672)) (node (node (lf 10847144912193109417990) (lf 8855337977568157040698) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48934106488855) (lf 101162049732664) (lf 48934106488855) (lf 48934106488855)) (lf 3260743) (lf 1080990361923141656)) (node (node (lf 1369121227842879504) (lf 9150621000632472748108) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1108016365720846534) (lf 1105944) (lf 1080989262411497500))) (node (node (node (lf 1138699) (lf 918828887084269612) (lf 1138699) (lf 1138699)) (node (lf 13624729795) (lf 5534689829625983565832) (lf 13624729795) (lf 13624729795)) (lf 2023651) (lf 1116992772475125814)) (node (node (lf 31337759285257) (lf 116554273030196) (lf 31337759285257) (lf 31337759285257)) (node (lf 58829979623499) (lf 828743701202665492) (lf 58829979623499) (lf 58829979623499)) (lf 3277079) (lf 15301640216)) (node (node (lf 129205167055019) (lf 8855464078357723643962) (lf 129205167055019) (lf 129205167055019)) (node (lf 190221619183642) (lf 108858631192646) (lf 190221619183642) (lf 190221619183642)) (lf 3490133) (lf 1053936877918584860)) (node (node (lf 837769598262853778) (lf 9150666041026793046100) (lf 837769598262853778) (lf 837769598262853778)) (lf 13282160193960349040712) (lf 9328558108) (lf 136350985551916)))) (node (node (node (node (lf 1597573) (lf 109963645616186) (lf 1597573) (lf 1597573)) (node (lf 1515577) (lf 1117024657037197402) (lf 1515577) (lf 1515577)) (lf 16175177957) (lf 12214951990)) (node (node (lf 647215) (lf 900814489246040108) (lf 647215) (lf 647215)) (node (lf 125908377182341) (lf 6051198665889813790732) (lf 125908377182341) (lf 125908377182341)) (lf 2023655) (lf 1053954470104891403)) (node (node (lf 1335331) (lf 7822320307239519846454) (lf 1335331) (lf 1335331)) (node (lf 1062962225558880396) (lf 909811794104107034) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3309867) (lf 100061329932312)) (node (node (lf 130304007577741) (lf 1026930672914841672) (lf 130304007577741) (lf 130304007577741)) (lf 1603338648727339076) (lf 3359083) (lf 102260353220636))) (node (node (node (lf 4630683653) (lf 126457528238156) (lf 4630683653) (lf 4630683653)) (node (lf 855787295844155546) (lf 1103472078591655956) (lf 855787295844155546) (lf 855787295844155546)) (lf 16175194287) (lf 819749699509993516)) (node (node (lf 10403111059) (lf 8634112148975479734316) (lf 10403111059) (lf 10403111059)) (node (lf 1646665) (lf 6272586616372495335436) (lf 1646665) (lf 1646665)) (lf 2023615) (lf 131950724382810)) (node (node (lf 55528357404677) (lf 8486529194683838267446) (lf 55528357404677) (lf 55528357404677)) (node (lf 5839151123) (lf 7453367404769078444074) (lf 5839151123) (lf 5839151123)) (lf 3522871) (lf 1035944469373550616)) (node (node (lf 7449468967) (lf 9150620998433449492552) (lf 7449468967) (lf 7449468967)) (lf 57731273252903) (lf 3252619) (lf 1035944469373550620))) (node (node (node (lf 1237127) (lf 126459138850916) (lf 1237127) (lf 1237127)) (node (lf 1564857) (lf 134701986414640) (lf 1564857) (lf 1564857)) (lf 132507124990128) (lf 9328869428)) (node (node (lf 47832447049751) (lf 1116994970222805044) (lf 47832447049751) (lf 47832447049751)) (node (lf 57730333810761) (lf 6125012668180596998164) (lf 57730333810761) (lf 57730333810761)) (lf 3178765) (lf 128649974218776)) (node (node (lf 819750800901554310) (lf 9150503897146556252218) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12618104419007622332438) (lf 882809987549134910) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3244363) (lf 11543085084)) (node (node (lf 16174686383) (lf 116554273046612) (lf 16174686383) (lf 16174686383)) (lf 1108016365720617126) (lf 102263909990424) (lf 11543150636))) (node (node (node (lf 614411) (lf 1026915279751774252) (lf 614411) (lf 614411)) (node (lf 1613893) (lf 675614716802023432) (lf 1613893) (lf 1613893)) (lf 1859763) (lf 954865384912748602)) (node (node (lf 10330573028832560988180) (lf 6040502324) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 129206375243971) (lf 81370840498196) (lf 129206375243971) (lf 129206375243971)) (lf 3522841) (lf 16643981336)) (node (node (lf 8633913991695816810634) (lf 7822338331533634011208) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 6913040483) (lf 3359067) (lf 102258474123292)) (node (node (lf 1387139475112755220) (lf 136347495645270) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1630363545429098538) (lf 109960491499548) (lf 13690830900))))) (node (node (node (node (node (lf 286725) (lf 15435874356) (lf 286725) (lf 286725)) (node (lf 34638307581975) (lf 1080990361923141718) (lf 34638307581975) (lf 34638307581975)) (lf 131407411962027) (lf 128649974218763)) (node (node (lf 1155085) (lf 7822239236948668891180) (lf 1155085) (lf 1155085)) (node (lf 117111478853827) (lf 882780299124572168) (lf 117111478853827) (lf 117111478853827)) (lf 2007253) (lf 1116994971498381370)) (node (node (lf 10403070090) (lf 125351037190196) (lf 10403070090) (lf 10403070090)) (node (lf 1679437) (lf 828744800714293270) (lf 1679437) (lf 1679437)) (lf 3440925) (lf 1053936877918584856)) (node (node (lf 26941055131661) (lf 8633995070778330677320) (lf 26941055131661) (lf 26941055131661)) (lf 15369789635) (lf 3539291) (lf 131948911951900))) (node (node (node (lf 1335443) (lf 112163608428616) (lf 1335443) (lf 1335443)) (node (lf 16711622839) (lf 9150666049822886068324) (lf 16711622839) (lf 16711622839)) (lf 15906480301) (lf 15301640203)) (node (node (lf 3288473613) (lf 9150503889449974857772) (lf 3288473613) (lf 3288473613)) (node (lf 8412670172895966150788) (lf 7010429357724455305228) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8121032761) (lf 1117004867103031372)) (node (node (lf 12013838499) (lf 9150485880549023481910) (lf 12013838499) (lf 12013838499)) (node (lf 5302214727) (lf 792723700276658212) (lf 5302214727) (lf 5302214727)) (lf 3522861) (lf 1053944574500093976)) (node (node (lf 8707709976289488486540) (lf 1026930672914874440) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 130307497681061) (lf 3539307) (lf 109957203165212))) (node (node (node (lf 10000375941) (lf 131955623329876) (lf 10000375941) (lf 10000375941)) (node (lf 1564735) (lf 1103478676735262756) (lf 1564735) (lf 1564735)) (lf 1974385) (lf 94564040146955)) (node (node (lf 7748434236364146507923) (lf 100061329932340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 57729796874311) (lf 7453250294686092181516) (lf 57729796874311) (lf 57729796874311)) (lf 3227907) (lf 1080990363735162982)) (node (node (lf 125355869642914) (lf 7527172404258653405242) (lf 125355869642914) (lf 125355869642914)) (node (lf 1531272257522515988) (lf 855785091249979448) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3506491) (lf 125351037157400)) (node (node (lf 16040468655) (lf 8855392030659290234956) (lf 16040468655) (lf 16040468655)) (lf 131407143526599) (lf 3473785) (lf 125351037157404))) (node (node (node (lf 9740205138888510980100) (lf 131956831289446) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 104466222612656) (lf 134703462809670) (lf 104466222612656) (lf 104466222612656)) (lf 811091) (lf 131950724382772)) (node (node (lf 12215050374) (lf 1035937872303685684) (lf 12215050374) (lf 12215050374)) (node (lf 13490503876) (lf 747678907909849108) (lf 13490503876) (lf 13490503876)) (lf 3162383) (lf 12214255640)) (node (node (lf 1400875) (lf 1053944574500323386) (lf 1400875) (lf 1400875)) (node (lf 48934106505241) (lf 909834883848290372) (lf 48934106505241) (lf 48934106505241)) (lf 3211601) (lf 15435874332)) (node (node (lf 3959857203) (lf 1026937269984641108) (lf 3959857203) (lf 3959857203)) (lf 66528037642343) (lf 116557561364504) (lf 116559775957036)))) (node (node (node (node (lf 286739) (lf 102266795671606) (lf 286739) (lf 286739)) (node (lf 135802102669463) (lf 1117024657037197398) (lf 135802102669463) (lf 135802102669463)) (lf 1071986469458493610) (lf 136348770959388)) (node (node (lf 81000834017446539126980612) (lf 7379535393577343860780) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 117111747322053) (lf 891787498916200456) (lf 117111747322053) (lf 117111747322053)) (lf 8121147447) (lf 109960223178824)) (node (node (lf 156132597514260) (lf 1080990361923141684) (lf 156132597514260) (lf 156132597514260)) (node (lf 1495239061920104516) (lf 6272631660065350516762) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3162407) (lf 109955995041816)) (node (node (lf 1351106279510458380) (lf 954873078205808712) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 15504007331) (lf 3391845) (lf 954863182198259740))) (node (node (node (lf 1089541) (lf 125357748158536) (lf 1089541) (lf 1089541)) (node (lf 34638576050203) (lf 134699301863432) (lf 34638576050203) (lf 34638576050203)) (lf 13503521126143666995246) (lf 15436177510)) (node (node (lf 5436219409) (lf 9150539918246993887276) (lf 5436219409) (lf 5436219409)) (node (lf 98530627489893313900199942) (lf 666609716033650700) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 136905708437688) (lf 9328869462)) (node (node (lf 15235080355) (lf 8855392018564662329398) (lf 15235080355) (lf 15235080355)) (node (lf 101553901283135817486237712) (lf 828753596807315494) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3375413) (lf 1080973869248479256)) (node (node (lf 3288719403) (lf 1117002666804461640) (lf 3288719403) (lf 3288719403)) (lf 1099008066820260004) (lf 3482023) (lf 1080973869248479260))) (node (node (node (lf 13221666949) (lf 15435874390) (lf 13221666949) (lf 13221666949)) (node (lf 1564859) (lf 1103478676869480486) (lf 1564859) (lf 1564859)) (lf 7584210993) (lf 1116987273641295883)) (node (node (lf 46732801155093) (lf 900822184887795764) (lf 46732801155093) (lf 46732801155093)) (node (lf 57729259986953) (lf 792710507210866700) (lf 57729259986953) (lf 57729259986953)) (lf 3547567) (lf 1117021359777448042)) (node (node (lf 125355869642884) (lf 8412616119798322495546) (lf 125355869642884) (lf 125355869642884)) (node (lf 134154714497172) (lf 909828285704781880) (lf 134154714497172) (lf 134154714497172)) (lf 3350935) (lf 136347495612440)) (node (node (lf 12819226791) (lf 1117004865827717196) (lf 12819226791) (lf 12819226791)) (lf 135805726941351) (lf 3416479) (lf 125351037190172))) (node (node (node (lf 109960357789828) (lf 136355548954736) (lf 109960357789828) (lf 109960357789828)) (node (lf 13624713411) (lf 134706147213392) (lf 13624713411) (lf 13624713411)) (lf 2023669) (lf 100064886997046)) (node (node (lf 31337759301641) (lf 1080976068271767604) (lf 31337759301641) (lf 31337759301641)) (node (lf 13490487432) (lf 792714904183635988) (lf 13490487432) (lf 13490487432)) (lf 3326223) (lf 14227767320)) (node (node (lf 102816082665643) (lf 1116994970223067194) (lf 102816082665643) (lf 102816082665643)) (node (lf 66526426865689) (lf 1071964470836527172) (lf 66526426865689) (lf 66526426865689)) (lf 3391829) (lf 819749693805658140)) (node (node (lf 12282388627) (lf 8855473099850629562452) (lf 12282388627) (lf 12282388627)) (lf 62129454227529) (lf 131950724382744) (lf 126455380754476)))) (node (node (node (node (lf 1138821) (lf 128655075131446) (lf 1138821) (lf 1138821)) (node (lf 9076626847213796245654) (lf 1080990361923141722) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15906726117) (lf 1138740)) (node (node (lf 112161729912970) (lf 8855274919476792344620) (lf 112161729912970) (lf 112161729912970)) (node (lf 125907571875973) (lf 74773770731528) (lf 125907571875973) (lf 125907571875973)) (lf 2040055) (lf 1080973870792310856)) (node (node (lf 2080595991) (lf 8855274924974350483510) (lf 2080595991) (lf 2080595991)) (node (lf 129756131049668) (lf 828746999737548826) (lf 129756131049668) (lf 129756131049668)) (lf 3309863) (lf 131948911951896)) (node (node (lf 130303739125901) (lf 8855392028460266979400) (lf 130303739125901) (lf 130303739125901)) (lf 57731139264581) (lf 3539301) (lf 1116992771199516700))) (node (node (node (lf 4630585349) (lf 136352864600136) (lf 4630585349) (lf 4630585349)) (node (lf 1414162721943142426) (lf 134699570298892) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 16175194347) (lf 16644104312)) (node (node (lf 10403094675) (lf 1116987273641639980) (lf 10403094675) (lf 10403094675)) (node (lf 1035937878814244998) (lf 5682272791614206427148) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1941693) (lf 128649974726667)) (node (node (lf 1351717) (lf 1116992771199778870) (lf 1351717) (lf 1351717)) (node (lf 6107603027) (lf 792726998811541546) (lf 6107603027) (lf 6107603027)) (lf 3506485) (lf 116554004594712)) (node (node (lf 3154468903) (lf 9150611991234194735176) (lf 3154468903) (lf 3154468903)) (lf 1892455) (lf 3473779) (lf 116554004594716))) (node (node (node (lf 319495) (lf 15435874394) (lf 319495) (lf 319495)) (node (lf 12819325103) (lf 1103489672657010736) (lf 12819325103) (lf 12819325103)) (lf 7583965233) (lf 109960491499572)) (node (node (lf 116558232961156) (lf 102260621656116) (lf 116558232961156) (lf 116558232961156)) (node (lf 57730333745221) (lf 6272568606372032331796) (lf 57730333745221) (lf 57730333745221)) (lf 3227913) (lf 102258473926680)) (node (node (lf 88859811120685952352403462) (lf 9150485882748046737466) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12618104419557713788998) (lf 101162049798200) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3293511) (lf 1117019159478976536)) (node (node (lf 1369155862660497424) (lf 8855491109851092566092) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 1108016365720846502) (lf 1138712) (lf 1053968763756265500))) (node (node (node (lf 106507) (lf 954857684640104492) (lf 106507) (lf 106507)) (node (lf 14161600707) (lf 6789068426640514777096) (lf 14161600707) (lf 14161600707)) (lf 2023635) (lf 900822189115768890)) (node (node (lf 48929945329673) (lf 1026937269984591924) (lf 48929945329673) (lf 48929945329673)) (node (lf 58829979639883) (lf 828743702276407316) (lf 58829979639883) (lf 58829979639883)) (lf 3293463) (lf 15435874328)) (node (node (lf 129205167022243) (lf 8855473085556978401338) (lf 129205167022243) (lf 129205167022243)) (node (lf 190221619118106) (lf 6980042832) (lf 190221619118106) (lf 190221619118106)) (lf 3539285) (lf 1080958476085461020)) (node (node (lf 1387139475112869924) (lf 125351037190230) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 1925227) (lf 100064886702108) (lf 12214255668)))) (node (node (node (node (lf 1204359) (lf 125356808634426) (lf 1204359) (lf 1204359)) (node (lf 31339772813337) (lf 8855473108646722584676) (lf 31339772813337) (lf 31339772813337)) (lf 16175177933) (lf 12483387450)) (node (node (lf 81605370723245044590002182) (lf 900814489514475564) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8412670172896167502018) (lf 6124985642184786214924) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2023607) (lf 1080976068271767563)) (node (node (lf 2617548835) (lf 900819986804178998) (lf 2617548835) (lf 2617548835)) (node (lf 129756131000460) (lf 84669375315994) (lf 129756131000460) (lf 129756131000460)) (lf 3375405) (lf 1080963973643681816)) (node (node (lf 103915460010125) (lf 1035937872303800392) (lf 103915460010125) (lf 103915460010125)) (lf 1603338648727339044) (lf 3391851) (lf 1080966172666970140))) (node (node (node (lf 9463472261) (lf 131955086458956) (lf 9463472261) (lf 9463472261)) (node (lf 846779546229620890) (lf 1103478675661520916) (lf 846779546229620890) (lf 846779546229620890)) (lf 16040943847) (lf 900814492534374444)) (node (node (lf 12013723795) (lf 8855491092258906521644) (lf 12013723795) (lf 12013723795)) (node (lf 44535120453701) (lf 6789095450437302304780) (lf 44535120453701) (lf 44535120453701)) (lf 1958079) (lf 136348770959450)) (node (node (lf 10773348923200854310916) (lf 8855464076158700388406) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14295916739) (lf 882798992432857130) (lf 14295916739) (lf 14295916739)) (lf 3359035) (lf 1053958868151468056)) (node (node (lf 7449600047) (lf 8855491107652069310536) (lf 7449600047) (lf 7449600047)) (lf 56631493189671) (lf 3375481) (lf 1053958868151468060))) (node (node (node (lf 1368199) (lf 128658162139236) (lf 1368199) (lf 1368199)) (node (lf 1564849) (lf 134702523285560) (lf 1564849) (lf 1564849)) (lf 16175186096) (lf 125353654517812)) (node (node (lf 84022336846697872777953286) (lf 918844280247222324) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 48933703852041) (lf 6789095454835348815892) (lf 48933703852041) (lf 48933703852041)) (lf 3195149) (lf 131948911755288)) (node (node (lf 1035923583015338118) (lf 954865381355978810) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48934106603593) (lf 104460584681534) (lf 48934106603593) (lf 48934106603593)) (lf 3375437) (lf 426012)) (node (node (lf 16174686381) (lf 1026937269984608340) (lf 16174686381) (lf 16174686381)) (lf 9076870067985174806694) (lf 109960223064088) (lf 100067101294636))) (node (node (node (lf 1155211) (lf 1080958476085526572) (lf 1155211) (lf 1155211)) (node (lf 46734412161093) (lf 765686709349597192) (lf 46734412161093) (lf 46734412161093)) (lf 1728691) (lf 102263910219834)) (node (node (lf 10330573028832560971784) (lf 125351037157428) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 112163810721930) (lf 6272586621870053474326) (lf 112163810721930) (lf 112163810721930)) (lf 3195163) (lf 94561490010136)) (node (node (lf 8633913990596238000266) (lf 918844280918343752) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 7181475939) (lf 3391835) (lf 109955995041820)) (node (node (lf 1499191) (lf 1035953265466703958) (lf 1499191) (lf 1499191)) (lf 1630363545428901930) (lf 116553869918219) (lf 14227767348))))) (node (node (node (node (node (lf 548869) (lf 15704342580) (lf 548869) (lf 548869)) (node (lf 93696104730989123407855638) (lf 1117019159478976598) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 131407411765419) (lf 128652189450268)) (node (node (lf 42334217805837) (lf 819749696221659180) (lf 42334217805837) (lf 42334217805837)) (node (lf 125907571876035) (lf 882780299661443080) (lf 125907571876035) (lf 125907571876035)) (lf 2023543) (lf 918844284206678088)) (node (node (lf 12483518602) (lf 131948912263220) (lf 12483518602) (lf 12483518602)) (node (lf 44535388921925) (lf 828744801788035094) (lf 44535388921925) (lf 44535388921925)) (lf 3490077) (lf 1080958476085461016)) (node (node (lf 24741897609229) (lf 8855355999663247949896) (lf 24741897609229) (lf 24741897609229)) (lf 15369789603) (lf 3318163) (lf 136347495333916))) (node (node (node (lf 1597587) (lf 116561655005256) (lf 1597587) (lf 1597587)) (node (lf 16644513974) (lf 9150666050922397696102) (lf 16644513974) (lf 16644513974)) (lf 8855504637150434525356) (lf 15301959780)) (node (node (lf 5435957261) (lf 954857684774584364) (lf 5435957261) (lf 5435957261)) (node (lf 8412670172896167501956) (lf 7231790286609372577804) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 13872496543862660726840) (lf 1080980466318344203)) (node (node (lf 15235063971) (lf 8855355989767643299894) (lf 15235063971) (lf 15235063971)) (node (lf 7449731147) (lf 792723701350400036) (lf 7449731147) (lf 7449731147)) (lf 3178801) (lf 954873077803057176)) (node (node (lf 8707709974640019669132) (lf 1035937872303833160) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 125909316706469) (lf 3285391) (lf 1026930672914726940))) (node (node (node (lf 11074117765) (lf 136353669906516) (lf 11074117765) (lf 11074117765)) (node (lf 1432179320012783646) (lf 134701180911652) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 62129856913489) (lf 94567328858156)) (node (node (lf 1220629) (lf 1026920777309929524) (lf 1220629) (lf 1220629)) (node (lf 44535120453641) (lf 765688908372852748) (lf 44535120453641) (lf 44535120453641)) (lf 3318163) (lf 1080992560946429963)) (node (node (lf 1026915284114751620) (lf 7822320309438543102010) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1531270608053633044) (lf 882806689014251576) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3522875) (lf 126450683002904)) (node (node (lf 11745452199) (lf 9150539935839179931724) (lf 11745452199) (lf 11745452199)) (lf 131407143526567) (lf 3539321) (lf 128649974693916))) (node (node (node (lf 9740205143287027277830) (lf 136354877866086) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1597507) (lf 134703731048522) (lf 1597507) (lf 1597507)) (lf 811059) (lf 837769595577647158)) (node (node (lf 13745439023113) (lf 1080973869248479284) (lf 13745439023113) (lf 13745439023113)) (node (lf 110514207752328) (lf 6494019607249497178132) (lf 110514207752328) (lf 110514207752328)) (lf 3244303) (lf 12482723864)) (node (node (lf 58827831877675) (lf 1080966172667199546) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526426882073) (lf 107758045757508) (lf 66526426882073) (lf 66526426882073)) (lf 3244369) (lf 16107044892)) (node (node (lf 3959873587) (lf 1080980466318393428) (lf 3959873587) (lf 3959873587)) (lf 62129454243913) (lf 9328836632) (lf 11543429164)))) (node (node (node (node (lf 548899) (lf 109963377180726) (lf 548899) (lf 548899)) (node (lf 7010591510958326464662) (lf 1080989262411497562) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1062978719843958954) (lf 11543085067)) (node (node (lf 94567463469188) (lf 7527109346167288709164) (lf 94567463469188) (lf 94567463469188)) (node (lf 125907840344261) (lf 891787499989942280) (lf 125907840344261) (lf 125907840344261)) (lf 7986798679) (lf 109960491614280)) (node (node (lf 156132597514252) (lf 1117024657037197364) (lf 156132597514252) (lf 156132597514252)) (node (lf 1495239061920104460) (lf 6272640667264605274138) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3211559) (lf 116553870114840)) (node (node (lf 1351104630041640972) (lf 8412670170690432434248) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 15772442819) (lf 3424613) (lf 100061329932316))) (node (node (node (lf 872488965) (lf 126457259802696) (lf 872488965) (lf 872488965)) (node (lf 32439015923739) (lf 134699302060040) (lf 32439015923739) (lf 32439015923739)) (lf 13503521126143398363182) (lf 15704612970)) (node (node (lf 1204243) (lf 1035922479141011500) (lf 1204243) (lf 1204243)) (node (lf 98531217785703672605851654) (lf 666609716570521612) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 136905708437688) (lf 131950455947350)) (node (node (lf 12013887651) (lf 9150539923744552026166) (lf 12013887651) (lf 12013887651)) (node (lf 12396716465226540187664) (lf 828753597881057318) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3391797) (lf 1117002666804314136)) (node (node (lf 3288719399) (lf 8486529204579442917448) (lf 3288719399) (lf 3288719399)) (lf 1099004218327990436) (lf 3359091) (lf 1117002666804314140))) (node (node (node (lf 13221798021) (lf 16107044950) (lf 13221798021) (lf 13221798021)) (node (lf 1564855) (lf 134701315129382) (lf 1564855) (lf 1564855)) (lf 62129856716849) (lf 1116987274916986924)) (node (node (lf 46732801187861) (lf 918836583665713204) (lf 46732801187861) (lf 46732801187861)) (node (lf 48933703852101) (lf 828739304229896204) (lf 48933703852101) (lf 48933703852101)) (lf 3383707) (lf 229400)) (node (node (lf 10846928735012479320070) (lf 8486403096093294919738) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1098995421161226388) (lf 909828286778523704) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3547567) (lf 1080989262411497496)) (node (node (lf 16040452263) (lf 9150611993433217990732) (lf 16040452263) (lf 16040452263)) (lf 131407143297191) (lf 3383707) (lf 131948912263196))) (node (node (node (lf 13422895238) (lf 837764092583641132) (lf 13422895238) (lf 13422895238)) (node (lf 14161584323) (lf 134706147213416) (lf 14161584323) (lf 14161584323)) (lf 2007267) (lf 1053942377691824182)) (node (node (lf 48929945346057) (lf 1117004865827602484) (lf 48929945346057) (lf 48929945346057)) (node (lf 1663051) (lf 7010591491709087449108) (lf 1663051) (lf 1663051)) (lf 3162391) (lf 704536)) (node (node (lf 102815948431523) (lf 8486529196882861523002) (lf 102815948431523) (lf 102815948431523)) (node (lf 66526426767385) (lf 108857557385286) (lf 66526426767385) (lf 66526426767385)) (lf 3424597) (lf 900814488306286620)) (node (node (lf 12550824099) (lf 9150621005030519259220) (lf 12550824099) (lf 12550824099)) (lf 66527500738633) (lf 1138716) (lf 128654404042796)))) (node (node (node (node (lf 1204357) (lf 131953610063926) (lf 1204357) (lf 1204357)) (node (lf 9076653869361651826838) (lf 1080992560946430042) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15906726093) (lf 12214919222)) (node (node (lf 253969) (lf 7527172396562072010796) (lf 253969) (lf 253969)) (node (lf 125908377247941) (lf 5534689831825006821388) (lf 125908377247941) (lf 125908377247941)) (lf 16712130791) (lf 1080973871060746312)) (node (node (lf 4228112411) (lf 9150422830154240180278) (lf 4228112411) (lf 4228112411)) (node (lf 112713499443340) (lf 828747000811290650) (lf 112713499443340) (lf 112713499443340)) (lf 3326247) (lf 136347495333912)) (node (node (lf 97318390243469) (lf 9150539933640156676168) (lf 97318390243469) (lf 97318390243469)) (lf 55531981545509) (lf 3408231) (lf 900822184887795740))) (node (node (node (lf 2483134469) (lf 116561923440716) (lf 2483134469) (lf 2483134469)) (node (lf 855787295844221098) (lf 134699570495500) (lf 855787295844221098) (lf 855787295844221098)) (lf 132507192090799) (lf 16643981323)) (node (node (lf 12013707411) (lf 1116987273641672748) (lf 12013707411) (lf 12013707411)) (node (lf 126457260597382) (lf 6051225687487578062860) (lf 126457260597382) (lf 126457260597382)) (lf 16376496316) (lf 128652189450330)) (node (node (lf 55528357404707) (lf 1026920777310224438) (lf 55528357404707) (lf 55528357404707)) (node (lf 6107619411) (lf 792726999885283370) (lf 6107619411) (lf 6107619411)) (lf 3522869) (lf 116554273030168)) (node (node (lf 7449468971) (lf 8634112164368642523208) (lf 7449468971) (lf 7449468971)) (lf 65428391796839) (lf 3506547) (lf 116554273030172))) (node (node (node (lf 581639) (lf 16107044954) (lf 581639) (lf 581639)) (node (lf 12819292335) (lf 134701986218032) (lf 12819292335) (lf 12819292335)) (lf 16175186156) (lf 116557561364532)) (node (node (lf 14228299908) (lf 1026922976333217844) (lf 14228299908) (lf 14228299908)) (node (lf 48933166948361) (lf 6789077440436839301140) (lf 48933166948361) (lf 48933166948361)) (lf 3260681) (lf 109955994845208)) (node (node (lf 127005875298467) (lf 8412634134196832010298) (lf 127005875298467) (lf 127005875298467)) (node (lf 12618104419557713788950) (lf 1071957873766629432) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3342663) (lf 1080992560946429976)) (node (node (lf 11879702701) (lf 9150639015030982262860) (lf 11879702701) (lf 11879702701)) (lf 1071983720075411622) (lf 94567328481304) (lf 1080990361923141660))) (node (node (node (lf 221195) (lf 94563771777068) (lf 221195) (lf 221195)) (node (lf 14161633475) (lf 666607517547266056) (lf 14161633475) (lf 14161633475)) (lf 2023603) (lf 900822189384204346)) (node (node (lf 48932092846101) (lf 1080980466318344244) (lf 48932092846101) (lf 48932092846101)) (node (lf 99739700883462732043010058) (lf 855765298966937620) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3408153) (lf 15704342552)) (node (node (lf 6862972516324592599178) (lf 8855491099955487916090) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1558295504352788506) (lf 3359063) (lf 1116987273641295900)) (node (node (lf 1387139475112869908) (lf 126450683035734) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 61030076604459) (lf 102263909990428) (lf 12482723892)))) (node (node (node (node (lf 1204363) (lf 126456320278586) (lf 1204363) (lf 1204363)) (node (lf 66524279136309) (lf 9150621013826612281444) (lf 66524279136309) (lf 66524279136309)) (lf 16175177901) (lf 13690830859)) (node (node (lf 1433739) (lf 8486403088396713525292) (lf 1433739) (lf 1433739)) (node (lf 7822338331541218279556) (lf 6272559594774731063308) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577781943) (lf 1080976070084001868)) (node (node (lf 2886000675) (lf 900819987072614454) (lf 2886000675) (lf 2886000675)) (node (lf 5436465227) (lf 84669375381530) (lf 5436465227) (lf 5436465227)) (lf 3440941) (lf 1116992771199516696)) (node (node (lf 6936768500368374268044) (lf 1053952271081717832) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1603336999258325028) (lf 3441003) (lf 918844280247222300))) (node (node (node (lf 10000343173) (lf 136353133035596) (lf 10000343173) (lf 10000343173)) (node (lf 1548475) (lf 1103483073708097556) (lf 1548475) (lf 1548475)) (lf 16040943791) (lf 900814492802809900)) (node (node (lf 14161207443) (lf 9150638997438796218412) (lf 14161207443) (lf 14161207443)) (node (lf 57729259987013) (lf 7453178237092054122508) (lf 57729259987013) (lf 57729259987013)) (lf 16510730430) (lf 1053967664244621323)) (node (node (lf 125905692565667) (lf 9150611981338590085174) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295916691) (lf 93465468403754) (lf 14295916691) (lf 14295916691)) (lf 3391803) (lf 1080980466318344216)) (node (node (lf 11879702699) (lf 9150639012831959007304) (lf 11879702699) (lf 11879702699)) (lf 65428391780423) (lf 3408249) (lf 1080980466318344220))) (node (node (node (lf 1630343) (lf 131956697071716) (lf 1630343) (lf 1630343)) (node (lf 1548473) (lf 134703328395332) (lf 1548473) (lf 1548473)) (lf 16175169712) (lf 126453166161972)) (node (node (lf 84023517546408279781031942) (lf 954873077803057204) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 57729796874249) (lf 7453178241490100633620) (lf 57729796874249) (lf 57729796874249)) (lf 3244301) (lf 136347495137304)) (node (node (lf 1035927981061849222) (lf 8855392020763685584954) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 66526426882133) (lf 891820484265033796) (lf 66526426882133) (lf 66526426882133)) (lf 3457357) (lf 13422362652)) (node (node (lf 131953275027628) (lf 1035944469373567060) (lf 131953275027628) (lf 131953275027628)) (lf 62129454243941) (lf 109960491499544) (lf 102266124582956))) (node (node (node (lf 1269899) (lf 1116987273641361452) (lf 1269899) (lf 1269899)) (node (lf 55530505183301) (lf 828737104132898824) (lf 55530505183301) (lf 55530505183301)) (lf 1108019663920054450) (lf 102263910252602)) (node (node (lf 1269787) (lf 126450683002932) (lf 1269787) (lf 1269787)) (node (lf 128656552321162) (lf 6789095455934860443670) (lf 128656552321162) (lf 128656552321162)) (lf 3277083) (lf 900814488306286616)) (node (node (lf 8633913991695749628042) (lf 918844281186779208) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 7181492323) (lf 3440987) (lf 116553870114844)) (node (node (lf 34638441930791) (lf 1080989262411497558) (lf 34638441930791) (lf 34638441930791)) (lf 1630361895557480490) (lf 116557561364508) (lf 704564))))))
set_option maxRecDepth 524288 in
private def p17512 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x98613084b6981b1624605c57f06e130260e284be980f009c15c4c05803e0382601c02501a115a60fe80e4865f15a41974c01802e01a25ffc38307552ff621a840c97f707f40704bf98706103a5fbc1e504612e5e21d80a0972309ac15945cf890212da2e1c54708d516ee13582b88b73009400b81428b6f0ed415c45b389aa01922d8c26b0569068e262852c833f068c25a819e854709ac151427184e209bc23f45278a7214b228ac5510a4e074a0cec0450339085e05980e2841f083c23b82168987015428a415380aa054a02bc3250985001e02b800682d301e40b445ad83620752031c07500c516ae0258b968b5301d42d8458f85ba2e42032c05100c9019e0288066820701dc081414f80aa053a046c07501190abe02b82ae811301d404442f980f60be2156c0570559055602a815482a301540a840df80a6037a06ec05301b90bde03d82f682d701e40b545898b8616ca2a7c5c30b1d00462dd80108a8f153c2a345378a9e14da292c54f0a4914262a7850889f7153c27d45838b12160a2b9c5890ae515862c485608a0f162428345a18b5a16822afc5ad0abd16462d68590898b173c262459b8b9e166a2a6c54d0b5516662a685988ad315342b445878b0e16a2285c5870a1511ae2dc846a8b6b16dc23545af8b6a11aa262c5af08d5004626280108b9701542e54be380ba2f8a5d3c081174d2e8e0408ba2974b02045d244af890212ba049c07d01250eb624183ac82b701740ad430181060c020b1c05d02c5057e02e815e82bb01740ae416180ba05820bfc08102fd05de040817682f302040bc417b810205ea5c1c081170505f6040817c869b12141a6440181021002037c05900dd024603e8090811f01f4047409580fa02521d5c48307550ece24183b2875f120c1d743b189060ec21a8c48506a10d2e242834a869f12141a74b7b80fe2dea082c07f02090ad602f82b4856f017c15b4bf5892e12a25f9c27305652fc60e880a097a302cc0704b85882e12da290c5ad0a412246209845e833b01f4048808f033a10942a4c2430341039602d80e4833b01f4048808f084a067425b40e180b60382288c42517250ae602f82b8849306e402a8117045a2f4412485110b761522274c081170901ae02c804100d50276274809c911f2244179888e97df0104034403d807a01a2038c04300e12f4e03c84f08a27144c26844c380a201ec26185a682a7054c04e45cb836a2f422acc5cb0ab1172604081bf01410bfe04182fe89cb014404e84e50b92134403280050a29173602e81c10141018610280608b6300bc04645a7863e014413482c7055d139e04e84e709aa019228acbd302a113be2e685b108d5132602580d080c3014403085870a2a053c006800509dd018602884d909ea01820a9c4c902a5152e2d3854a8a37161c28d40e380b6038a5f6c12303492fae5e48bda8327011c0c98be98246050a5f3c04b0242050a5f2c4a1044d018e02880a30112018c26fc4d509bd05a611681688a7f01e40b444ed8b9a14fa271c51b0b0e138a0cbc07d032e13b25f1c1c102b515f62e6857c8b83170c2e044eb89d602722b6c5cd0ad92f7e0f281f697b707940fa4bd7820214f60f2853c8aaf16ec28844d58b761352278c053013a13c406f453d83ea04b411945198b9e14f226ec5cb09b914362358bd70b1513b6023808e89b7172c28c44c997b61442263c05517bd022e04e808b09ca172426d44c38aae027426484ec800f143428a84c3098e13442aa800697c3139c04e4007800e01925efc11f02a12f76434816710410186030800301b913c62788bdb8b76139a294c4c70a51001e00382ae979f01f45e744ff8b4e13fa5eccbd90a1915462e4850c89fb172c27e45138b921542083c07f020d13ce27985a70a2513be06e806109de2f662e484d097af173c2d7414d81020532181c08306052f5626385148b3b17342ce4bd38a2a027426384ea829b07240bd4145828a00640a64bd1823e053a5e7c045011d01b602c806c979b006c0148142821301fc0844bc5887212fa29dc485051a0d2a266c4cd0a7504b65e2853c825704ac096847e979704040864bc98b7e14be2e6852e895b1264240822509592f1e093802a8a73173c29c4bc58b9e14b25e1c33506892f0606c82068b6716cc2354bbf8a0a15be2e1856e8af715ec2e7850289f3125425f44ab890212aa265c4cb09f12ef624a84a8899f133c2bd837097770dcc1198bb98b0616242a24bb786860dc42b58bb58b9e15ea254c48109512ece1b9846b0afe170c2d9435586aa2ec62b585778b9e15da5d7c239047607bc0bc4bad8a0a14c62e1853083b7076c0504bab866e0dca5d4c025004e0e425d3c131039605e25d2c1c902ed2e8e0e381789743120c1a54b9f86660d0a5cec017004e0a7a5cdc24d04712e6613982fc93b3020c139830293a727641ef83eb13a527664ec83e113a10b261648a91058a2a32164cb9115260b245454b9781a200940a44b95848208f25c9c243096d2e4616d82c3151d154e2a98b8f8b4e13ca093c125024e11fa159c05f05652e3622b845f171707140504b8981720d02257c497095d01a602c8068970f120424a84ac85fb020c17e440188022e160e5817a970704a40bb4b8185e60ff22c6c5cd0b192dfe21284b696fb0bcc1bb4b7b818604125bcc33d067e00aa5bbc33706e1) (ReplayFast.packedGroup 6 0x303e1628c0e811b06240464c7588361a7a61fc5750a6e07ea5afc6af094d131e2638b5f05c22d82263c2d7187d0b2e16082cd05962daa161c2c3151a131a261c11f098531ce32d83a0951b0b2c16682c716e9131e161805f16dd06d60da84c68587017c02c82c9151e017c02c82c9152a017c02c82c905862a4a15fc2bf1519310e21e84be9623127458842bf950e0afc54a4c3f85b22dca5b7cb6f05ba0b7c5b94b6f96de0b845b84c15894e13142de4c11803a004c0684c0f857e2a121edc38107590f5e1ed847307ad2f1624d8bc4801f003c0028c10980b0dec1cd4bfd88462e4a0d1c1a303e9190e32180d689e7055427980de978b017c02e843907b52ece0668bdf0a6a15cc6414bb198f22f7a588c05d00b6094c0f482188b67124455a456787020f6228dc05d00b6093c1074501896631d2003c00702a113fe120823889c70474270c1bb02a105a619585b30acd04ae1c484108207127425f40898256056a001c22d030a02240818003001a138a044c50109fe146c2708169000a0222271c1ad09c52c3e13c847e95ff06d40aa4afd8536012c1d84adb8b42160256acc1506312b4e2cd852c957b038c10c46af8912122c2468487098224cc35786b1140a093c25f844101411ee611f8c4c872b14b429b84c50b8e0e5425346d9957a2b4c36c80cd0f712b4e06480cf0e712af63898783019623d255cc05d02ba00840504ab583ce04045d946c9847e12da35dc2b905d11ade01f806c8d5b0a04352c37d07351186230846318f91a7e1c083aa861b0c342b085928ce70df462183f88ce30df42c5859b07f119be215837f07f119b61438295005518ce0248092840f081c31984ab092a18ce01186570c66130431c464786fa0e74321cc3f0b2918ee6078064804718741038b870045175e1998bb082c7032c64140238bae008c1038c050c9e18340b186bd0c9e183404f8081004201fc08086470d9a059c5888afd0406056c5874163980a027c041807d0102008403f86a5010e190c0b386cd0d7a040431d81630cd70e2421e84108c8701f4040807f19022aea311c2450beb126c5e245f3848a12fa2ebc0230ce6081c5c340238bae008c2fa866d020201f4040807f098219c4321866f02ce2aec04385ff0cd5008e2eb85ef040e301401184c10bfe18ca011c4c1013e020c03e80230102008403f85f30d3e1aec0438101157618ec0b381630d9210f41c4853f081917ce32186210d5a17cc0b386228d5b027c03e802100fe021c0ad863a8c8f020c03e84170631190e2098bfc8c47020c03e8081010e2b1417986228c772af455a8203157116d62da85f18ae60d0a2ebc63b040e3014323807f0bae08842f8810115fe036432145ff883a17fa333c39d0cb716442994657848601f404081dd18e519460f180c903ed18b60f181f68c4f10bc2c384ea8c0f189c1f0862c8bff020c03e83188bef0df41ce45f38d6e181a2f2c37d02ce0fea283c2f306e1081e10385ef0baa032430a4207803e0054068821b180a020403f85070bea17dc2e885f303ce07dc29685390c02079c10345078c3a196c10d86670ca207940fb85350a0e0434080866c8bb317fc32b85d9019e179232bc0cb0192195a2ffc5d10be603342ff42078926036456982068cb7007c00a80d1180a086c04f802102b632140f3808100fe196c0fb852d190e2b4c06c82050d5a040456d4ad395aa08b4569465b80fe196c32c810101b22b4a643c1e70a72146411981010d5a2f062498bc0990b079c03f85d90bd207dc080852d15a62b6c28c82050465320e19983610689320608086bc9763124c06c836101960d5c5d8834498ff0df40b382f307fd31f61a28c7b83ee31e629b857498ef090c03e8015010200845c98c7597f2069a639c41f034931c60b3823507f616842a14c6f8b220e6a589c16702022c4a609c325182531b604f81de8d6f040435b4bfd810602045fe4c6b87d618ca30dcc6b0c35133626685c698d7087c30a4c69838e04a40ae4837908220dc13f8826825f04bc098847e98cf01e40d684ea98cb04840ae4c63824605da630c3ef07d626e262fc3e507d20f844d9439f86fa0e7a2e0c5c107f5317655780ef152d14fe208841705f9138e0c2808909c614fa058c1150162040a62dc4df0111316604081c90141315e20b840a98ab03040844c53809e00aa628c49f08fd313e22781d4989b092c0f482369897202440583eb1005035e1bd839c81a7035c00b80d282232efc0884c4988f20eaa623c413096d311621184b698870e6c2a7859e9883106c22f42a7870e04fc1d6429d853a006c1534c3f8a6e07d261ec56d0b1a0e6c232834298770a441a8426f88f20eb41d5804f04de0a7a61cc59b0a3930de14b83b0986b0e0c2044ba185222e82619c387005515be2bf856f068930c61c38385005507660ec80a0985f033c0884c2d8a4a063a615c171081530a60ee845a984f079411a4c2580f601e461045c18b82167a611c1db08b530861be83fe983f107c5c94c1d866a0dda60dc07d0141306625a8314982f01240484c1585fe0c0c136831c982709a41668c11855e144c0324bf989060522185c3890811029e03f80a1003a041201cc0a700720c2c046454b882a2fe21e5c03300c90f161e283cb08fd091e2a5824687230e4423f419b979e01140cd80d7090a0982607cbd902a1)) (q (ReplayFast.packedGroup 6 0xa044bf4cab866a0cdc4f14b8384aa32ec11b4adb95b62df2389ccab118e088438945798af207d21cfc13917060e7a67bc3f915b60dd267ac22704c90e56246839499e711a41b94c9b84a6127464d4cf185de0dc2611c3e10a1a035a2dac43918450e560f1821f098a16d41ca85bd03ea0e6425341a383c6087c0d14cef82ca10a41fd4ced98f20d1a66bccd70a5932be1418281130d196e0f1821d185d19263248a728af3196c1cf44cf899e162a1abc1f70af20d5a64dc1e9195e326a2adc4c50b1617da17bc1e309261622008c011064e156c17b452586fa0fea0c7c139031e17dc292859499d704e432344f78a5e13da674cadb07f1339e02f80a099cb00a41a04ce3868e19243524ce197de0b9a66fc0cd0b4533760e7808899b70eac027814296e7123c19985b485570aac5b94cd9893612fa66bcbb506e5335633683aa99a72e8c105c20b046d334614a83ae985f03346174cbd849a32f2667c381075d333620d83da9997106c1d94c5189060e046284cc990860fa441345dd85861772329c2c30ca507be0f78236998f038c1074cc586fe10ac1fd48c5891a122c4624cc390120fc43fc4cc180fe020411d41ef83de07c40154cbd847608e40408477197932fe181831a82f306fc0bc4cbd849a2ebc11d8cbb839612fa1fec23707fa11fa65cc1e103e932de0ab8cb585660f62322c4210c8930d63dc824b186915e62978578936332d41f583f1136132d651083ef1379181606486049967070422c4cb1804e006c0684caf974608da656c23d047207240bc4cab843e2042654c485083a1b223f4c1390fd1329e61f839e994b013c025834e8d5b107c61445f185021ab42f8859299470cd44fdc33313f515562c385549943056c1ee4c9f819a0d1264ec28318793266012817898f731ec1a446e58dca164a630c1e309221312619c3b3075a0a64619468b85861a2a627c1e303e930fe32d81fa9873033436b4c359746326a617cc7b190530b6252839c984b086c5c344ab843612aa60ec1e3043e07d2587c277161d303e11f8bb983d2092c11c4ba7858617e25cdc04701212e0e32d81f8957f11a41a346e58ae60d22301c0cf0c051b2e1418b9e8d8f09cc18046c185ca010c17546bf820a2e522bdc57b18391ad613b83028d670fa442d46a3843e205a1f6c3eb07da26fa2e7c2430b9d1a7605a80d08d372ee411a464d8036052213cc279060504b60968bf68c970d1c324c5730b251916147869e8c8316fc297856d03ee163e234834485930b242c746318a6215fa2bdc57b185d187e11186f68c33309c0968bda87870aac1e146138b12167c1ff460f851e0ec2302c21f0c59180e29b862c8bfb0a642f1c141076116a62c4859e8a8f151c11a45a5843e088c37245a3987e0d222c2c129038e05fa2b1c46903ed05a60558168800706c4001450189621402046c0ad189d015e0558056806f00dc0464561859a303a165c2cb098d15761f08c608a9f107422f4063805e018a28ec0bb01c512a605185a8892f08fc5cd4405882a30d21fec405174d0c460e38b82821f0c44087418d8782001a087c10f0c2601dc03d807500f2125c363818d08361afc09c818f0a3a2ed41fe44978c26043c24b84a90c61148e0e580a08953106c03a80790c4a183c30c86250272183a24bc07700f6108c20f86c1184a168c2c183750d710636363841f0c91043e3098311031a01dc03d810f07fb0dd435a410f831a01dc03a85850a12043a188c07700f60ff41ba85810abe0c421fec4150832184c03a80790622158c29286b3089a1912188c613092e105403a807b062212a420c830501a602541fe86d9050617f406485e2895301ec03a8497062209ec20c807700f20d441a58bcf16f62afc2018aba821f043c302444d8272063a1fec07b00ea01e454f84031555063624b818d00ee01ec03a8079089a30941fe866f07fe18ac23284a908960c3c2ae86b3176a0dda254c49b084612a4326444d80f601d42d185830b4a142403b810f06ea180a0c6c07b00ea01e422683fd0b4a168c292856119320632226c07500f2148c226818c8a4701ec03a85230ac2112c1874497892e108430f44978c4a01d403c84970a9e190420e84170d8e192c6128139185a1692320c54f00ea01e434e8641082604e434d8619831e30e4612454f883e109434e4497892e183c212861e892f01d403c8139031e147c28e85310b36309424b846706f607d431584c1043612bc351449780f201d409c818f0a3a166c612851f0a9e14c41ce83df07d618ac35184970956086c0fa81e3095a1862351c6cb082e1a8a326c4c10c99326e0f48210990703346414c9988aa0c3a64bc24d097d32561278102992709140814c9183820582647c025002e0522646c2fd0a9514fe1c184150759003e29f840a800f003c0034aff823e2bfa5accb4f16b20fdc59c4a7385060e7a07bc0f714e5321e1f68c86943f0fb41f383f1143d322e16384c696df127c1c083d2951b20d41f2882e85932a34164458f951a2a4c2c78a94951b2a345b74c89905a321e1f88860990b0a0c140882498bf0f7c1f683eb137526be4da8c5f135d32060618108974704a45d142fb882e0e3c17d840898fb1d6c3b181390eb92b66024808e81db29dc0768ad889c30f0427042c1866a0d0a0cec2c116d1066e23c834e832b066c5e781950339) (ReplayFast.packedGroup 6 0x15bc1b8460b82022eea15ec2c7057a2a22303c10118e117be1be81a3891a068a2f4c47908ea34ca2f0c33306be0d1212cc42104b1176619a80cb068917460b3808300fa020403f8087158a2aec17981010d010b2e1488c490695096614b82ca81db362430380ed04b234942f682230d8610846c9869707d20dbc362838107b635fc09a827b052e337c35442599b1219941f583f107ca197432a86450cbd03b630a8d890106007c00a808100fe03443618d7b04b203b430d82230f7217442ed85e90bc217ac0808ade84b3005400f80d10c0e36242ec8c3b04b20fc42ef80c90bf509662f680c90c1503b66bd8015003e03446c484a100fa0204010807f04b203b412f82631b16050c30e8ae715c62a7c0c4861084b3005400f80d11b122b7412c825d1b1617ba56ec08315e20204574807f15ba360c577822d0cfe19e417986808d87181c6928c6b0d8534962608d888c43005401081488c0f36543108d250c0d188632b85ff1b12098c2f7c015003e034403e86150bde18842ea8611044603240438aa28c0f181c6c44d958836120c1308c4098d731ac6c44ce985e633a41b84d93810601f414783169b2308fc11e412b8106020409543d388ee11ec1e94d8f848608fc0114d8d866e3182263c2cd098d36266c486389b1701f404081a500fa00540408021084605240cf4d89895a081c1268d829b0f07a411e4b95810201fc0f48b949b0b2a6c1cc8aa69b07020403f862f847e08ea30ec62f1a62059c30e4d81897a0f5a6a8c49b07123542619c421186507ce014802703e535fe21083aa83370a5c0cd84ea9afb009c0b88c8c9af70204041854a8bc7108c14d85e29af302440d34387870e04fc2754d75945e35d45354d6b858e0b4c6b54d778cae008a6b5cd6b14c935d61638a649ae713044044d71815602a452b4d6f88ce07d26b6c37b0a1b14341cd4d6b94c2013c1514d69823a359e0d781509acb2654260899686270c4c15245b386f616ca6b1c0cf0f5d0a8e2418485054535863e080cd0f0d357e1b687449abb127c10c4cf785e633da6adc1e51ab3059c11a4d5788320e242054b2f965e2c1c1028b44969307340444215842a2d240714d55849a09922f9c4290be50d5615483549aa70c441ea4d51887a0f4a6a7c43d1929353621183ac9a970a5c1a543e7893610f41ea43c387ce0f0a3e8c3eb0fa1133e19a837d05060e6c17984ce809b01341a54355973e0ccc1aa4507866e141a68ec1710476281e68e82368bfb0e242fe49ef88420eca219c43306151d56503875506c227ba0c6c3290319352605180649a8f072c0bf4d459a82218443683df10cd34164308d051015350e260885e9a83350442f83e510b535061f083eb10c902d605a81049a7f02dc0684d3d825e05da157c12f174909a61348325055d34ee246848b12392b7e1798ade9a73005c01382a083ab06b40ea459988460eaa094c129038e056a271c27305710fce1dc84e30a2e16641f94d2b882a34aa2a4c41f0a9134de067862c9a6b078c10f8c2e9a6710e41e9432d863e0cb2685c1570285229e4538d0a89cf01442734d31810201f40cf86109a5f02040e380a0855b0c9413482ac826305ec0bb8131081134b612c84b69a570e0c2054d29886a102a61bc0a900c930ae14884230d3d2b1e1c48419185506ce148869e832b12c40ca408d836602322fec413158d16b621285fc89d7108461b4037814a00da153c423054d06c60d884eb0a5216b2693c1d70141349621c845c87170f5c1ea838b0565110624d8441097d348e20d85b49a43033c5ef4bcb97962eb45ef4d1f897e072c5c1823b1a3b03040824bbf866a032c1a28bbf17952c1625f8b8b04c92bce12880a094ff03a45798a7f01ce2c1266dc1a9034e075c0bf43dd88160c441ee431b99b6077a165c07d01060c6a15fc2cb057d346e1c2828b075534660b38bf680070294001429f853e0eca68bc36706de1a3a1e6c3cd08fd345624f83d89a2707b40844d11870e29ea106c20d08fd2cd60b3818a964b2ca4567818716712b4e56983fa964314dc2e384a695970a2c19e834e958f10cc205423d80fe020411e4ac195822cd4565818716492b06560818303122b1a560cac1030a2c82687c1bf02f5336e0df81c5081508c60b38230965b0e0c1d68cab165929ee20d83ac824b048c0be40f388f6049466d40ed981e089a074c0ed01e603a453d426f84de11fa686c1670c3132ae02783aa96af07740d4429f853e0e141d6427784ee0bf25a8c1cd02b927ee65589fb13d12d3624f8b1508fd2d2610a8b43817e11fa596c383081e2fa41d64b1583d607b40154a0d839e057202bcb51169a2cb45a18b4914fe2d5c58a81bb0782045c02b49e183e611fa4edc04d01a902de05b80b908fd1d0e0f682108e6f1cdc1af836d0e851d36480836311cd1cf639e835f06da1d2239bc73706ce276a1b5cd0d0e9a0dac1b089a28eb327cc3ac836114191cd61b4836f0e69229e453835f0e070db438148a7914e0d9c380473d93c20d9c39e4d0d93c61d041b289968e9b1cbc1ae874c9a1722b445a83610e11342610e86fa9a0f0f841f5890c8c7b0b0c31e4d0582721fca513c3e3144d340e1f783eb106534062df84a699ff03645824cfd86fa0e5267dc49f07a933e61418cf8878710ac1e1455b86fa04e40f1855a99f30a044c44cbb8506))) (q (q (ReplayFast.packedGroup 6 0x3060068a9d0cbe18aa030c007155201841594097955a01540038aa90012003454e81af008629c4054805100f210b45f083b509aa0234553826b056a01860218a710012003454e82bb00c1023601a82d30a5501565568009001a2a740d780a9008629c400e8055154a001c554805f06460c7c5598aab01062fc2003caad0012003454e81af008629c405482c706421954003400d833e073c5598009155a0734552804314e200140468aa9012e0ed40ac80e1152e046400640099542002455840bd954a081435440ad837e064204cc11d006614ac09e850b09b1002607680ad001203b41dc83bb15662aa40e28ce68013002404c8628813b00cc36140998012026402f805d1b0102660218a7100ba2a7402d80bd154a06e402a40098a2e010c538809901822a741eb85c9153e02f40da855109a20274021800914e1030607685cc813303b404c80ad8b9a2a7204cc5171566010c53881bb0b922a7c05e81b50aa213440568aa906520262056c04314e213cc0218a71013b019c00e8c5c81330b340034097812e070455c409795420ae455782dd07e600a4133826b04e62a9c555831f18d2283454f8ab3089e0be2030c1af0152001426a855700ce03745fd8c5c80ab2a5c08c806080a70e0c1d8401d800a038a004c2bb05b22e445534005800a2aa404b8447013a014c54e80051552007454b81ab017a015455983c100122a940e1809880ab02740298a9d003a2a5c0d580af03a2072c5528a9f023208145e94053888e014c0e08aa10152007454b81cd154a04640564053803a2a5c0028aa900a6111c0e08aa10152007454b81cd154a04640e38a9f00f206ac057802500a902760028aa9003a014c54b409982a62a8204bc3211559014e1a98aae800b001400e8a9700a62a741028203154a096c5514053812e301c00281fd003a2a5c0298025079e2f8c094815b15662ac45508a9f039a11240548aa50232319c29481d4812f001400e8a97155a0c8c5598099153a08142174005804e0acc00e82bb01822e3c26b804314e2001454e809715423174054806681330c8c1568ab2812f009404b81c1013900160218a7101822e3c26b84f517aa0aec0d580dd000a2a8404c8096800b0aec0d5800500c9037661b8005800a053a060c01d152e009c518811f154a037408a8a990182030c15c83c505522aca06ec01d152e02bc06e411f803a2a5c057811901bb03740218c5d14e1025e00e8a9700a606ac01384470382070c0df8a9d154a2a7c08c8079012e2f8405ec3f3155902763328ab3079e057204bc5570b6e2bfa02ac4f103fa057a00ec027013a007415c8aa8803b111c04b8ab3039e2a7400e81cb153e047c0d5865502a1007622380971566073c54e805501762a640e88aa503962a7c116811f038a2a84054801d00ee06ac013850f0aae136c5f0816b064a0fd41e8409d888e025c55981cf153a072c54f81c5154202a40e88aa501762a6405f80bd14620ed41e285231551025e2238097154206fc0e08a9f153a0274287818d076a06d20c6c09d0a1e111c04b8aa103822a740df8a9f023e301c2708aa8813b02ec54c8447012e2a840e18aa5037e2a7c11681c1153a047c0d5802709b605ac1fa83f6812f02fc05e80271462025c54e809d15520f2415c409d81762a642238097153a073455281c7153e08b400e80a900ee06ac6008a7100a20ca4123809c82a7023455640978cca02a4197801d01762a6403b81ab004e025c55483c102a5025e15c82b3076a0aec272401d888e02ec54c81ab003a007c04b8117154a2fc402181cd156629c454e82a9155219740c642a985522ac20a9c56902a5148e08b81ab004e047c116842d036a0c942878aab09b60c0c1fa816a87ef0fdc1e8c30315550f261e483d108fd0ab601383cf0571037e06f8553055906ae0d58447803a007c05043cd878e0f32106c1ed017e0832217c4bd15490fce055832e815302a4197c04314e106460c881de8553017c07680a118b207340e18a9f153a0cbc550419f956203b402e80a080872ac4021805901da02840e78ab30b9a2a842248d2f153e2fbc54d819f030611743f84043953a2ac41548ab317de01bc0348a9b0576010c6c283f3088e2ab2154cab10a462a841548aa9085e2a7c0378bef05c62a6c6c2819f155a060c2a684530766106c3f8452380b2145c55844f385760b6415a826b154d10be02c81558102148a056c3b5038e2a7c0e08aa1039e2acc02981ab18ce161c2178449156100360e38a9f00f2070455081cf1566014c0d580ad0646113c31340098232014c102800917c213c42ab800d02a90026004800b09e51b1605e8b428d872f6403246a981c22a5a332c3231559197e1dc8ab08cbb0b1c556427184e2314a32ac3bb156118ee019852a8a9b2a7c54d8aa1033e060c3f5452b8156019228bc0ed17150aa615484c305ca01ba261c04300d110b603c84c2865f0ee40da85170a9a0cbc1fa83f713b22aaa197c449077206bc21640018002002c31d4061952e3174030408d95620234162844f015a0c84197852a8c3b187432a8771019a1daa32ac0c9019621d230ec7010da2033c37e4559866e33a2196c48302420522189c0490906121418942f9860e0cb41fb85650ab20be2189c26d06250cb6183832c8c371b8c37680cf0d9d0a8e02482a28c2303cc0a2456f866a) (ReplayFast.packedGroup 6 0x4ba116c4c1137504c620384031aca04c44e089b91366060c12389a08263001c14e862705062c645b08b6d02620c4459983c1129e06de080865282630a0c5308b9281eb2ef407a863b0cd60a7431a80070c4e35941fa833505062cf458c8b6505e204bc116822f16b612f42088b6d06f20e3c0db850d056a2d841df843104d104be1418955129e091c4a440f582621554240849509f204bc21f80f502ed155631d81310c6a1954003829d0aaa189c32e894702022c6458d83071639197619a828316b62c6408086430455195624d8c428aab0a7400386271aca0cd41418b5b1632194c11544318aaa10c2115c953138226e411584891ad9194e26087ae8c8713044aa463d89821eb2098c1c9026212c420c84bb1a7918ee4c484c1130d18d64d5862b898226b2314c4c11329189e4da84c1136504c60e48627097a04c2313cb9308de12f42044617932e33e44da460b8e1a04e439545f98efa04e43d345dd9ac6265a2e9c43d158d15a621f84be8a370e3c17e4173802609346c1819f08ee02840b985488787055c67d435790c2088c40142c38d8a038a02dc37f078501660f2815e8027004c10d851b170e18d430b82210ba5004e1618bbd0c6a130402c868d0d2a194c02d85dd06ae15a43458c11002515a61618d35176619a458886748027097c16184850bf2004c13380eb083e1a1c04885690c790d5e0648ba680b701645de863505861a34161851b0cd2016c13885dc80bf03640f1835680b3017c02c82ea8b9f093c10c45cd86c22e7a2e5cabf03ed0806215880683ff08040ff8b008407080c59845c9818e0d422ddc37b07be0e6a0cfc23f049a33040cf45b7866e182a15ec83510c20f8c433419d857a2a4c0ce8b7087a711ec23b847d07b233741e942bd99160af4547458d851e35fa1f6c9b114460fb451445878b0e340c644885e8b0f21b464388348ad3021c000455d91d213044734205840a033c1fb43538bee16442e28b5e822b2de41a740df822a0d4c06f455786fe10ac6744253896a094c6268cef097d154e1b783630e9500be032802f006200022a6cbeb094d15261268531847e08da101c203161114ae10e8bb28a47019c36e80cf0e29145e28b85230e3e0d7c38d452386c20db449a45178e3224ac1b3892e80c32bcc030450b85061b9406d431986322b6418a4505866e04040d5450384ae110227bc33f01a113d66a5847909d513ce63c8bc289e3033426a44e796422f7a185c43d06151396147805289c305946ab41d5820234845d681d489b70a9c66a44d791821e2406789128007042c001443389ae10cc38544d78192032c468410d821a14142818531176a33cc0fb44d597622f0a223c4471ac2032c06488f8888f1d0436f80cf0e2d10de0f2864683db11ec0f68cd4886710cc3cc80cd0da910ce06780c90e4110be4af879d019e2362216cd39069d0fde63c81f8858b33045d741c78712071a05dc1ed01750af616282bc87e7090468e4003822e000a1f3c2df0c750f461c483e6879307742a4402f805e35221e2c4131a510cbe20f832e877710545ff43b9882610ca1cecb9d13b5095612a8d1e86d7090c66d4349978a16d2197c24316ad0ca60dd836a864b087c6844323847e32f2190c3ef0d6509d61358275069d0be60258bc6858f1084147831482c307340b0424786f60f841af8246855b10e464a4247848e2e7a154c2ed0b760baa099c157026509ce0f38bc084e30d9c67f4267890a12da123cc6f0ae101461218050840b033c1a441d5819e04320e8c13901ad071e21e830b0822106418841bb83760d8c39a41bb83760d9c1b6898a83771c9c1af8728837307940fc41ab85e62b6c1fc419f849a2c12029c41500a5064611f8d54831b079c2774185827216342978d6f0739060e657899504fe27120b8c37b091e11aa0b5c28f13dd057e1f0864282b72e2c25f415382a620e441b815304fa20b20a9cc85106d053e06785a2827b0c0c18b411f886a325208cc167198903e61418ce281ef05c46be86be81eb10642e740ef8192087407d84f70c59003e0e281bf001d001e0038a1f01de0fbc1f48a1c81df287c0778a2481e311b428840ef8726287c5134097812e129a075c41d096d03a621a84be8177303c3dc824b017631a410c40e1883e077422f40dd886e028206dc283073503061c08cd0812f025c245848d090e12fc1278930817b2d1459c822d162d025e04b84390d5d02a65d18d5c812f122c24489f680cf019c06580cd0f09019e3df80c911ed00260048acd1586060c5644061896a099202ec1e91a25002e53f800b00ba2b5c07a8a7880bb03bc0758a7480ab120c622405183ba0992002c05d0009010e1468350806b108c1d8401d88ea2e82006c35f0d95002e07480f101f203da004c009166e061c5934009831206145914007935e157462f89c0800b04841384001808629c400e8c5d000e2aa40068a9d0002007454b8119154a017c62c8a9f000a13442a885cb01b61bba002caad000e2aa40218a71001202a40468067154e0aec5c84001955a01540038aa900be00240068a9d035e010c53880a9000a025c54f8001154e00d4169808d09ce13440058551029e07f462c80bc8003025c54f808100aa001c554805f0012003454e81af008629c4054805104d601845f0807b155602840e58ab301820ed400082bb17e5)) (q (ReplayFast.packedGroup 6 0x214242855513821cb43d689a106ce157411180c9079a248c02f833713550f3639687ad019226841e689531356166e5ef8589866e16060808cd68aab130441a43cd992a093c24e823f177207a41fe851d16f60f3410c454d820226b2185c30b093606da295c443097d14962c5859b0a49018e085806289f309346c183b684a7127412944f38882028212ec1e519d5056e12e815a89e3093c011839688232554208853c89b723a4386836711c113564da872b06ce266a0b8c1710a1a14dc13d85c917bd017e249805e886310f4274441191d204e445141d982f630e2042c085049a076424a8d83047e101e12a80a083b3209c04281d90807100c12685f507fa089a201c24d1b06076c0c843fd893a303c05d81048653130449141d98652161c06981d902f62bea0f8cb7b020a07c41fe41d98c7a1eba08ac41f03b2117a009c013022905560098154833f004c0cf42f980260be20adc01302b50186009806087db004c26d41ed802607b21eec0131609037600980dc8793004c5c543c580262d321e0c01318610efe0098d2283df004c0f743b78026349a1cbc01315e50e560098b96871f004c58a4373802630ca17dc0130cd9076600981d885e3004c60d41db8026076a15ec0131719028600980a08057004c015429d80262de20bdc0cf01961c32084c5730bc103d664e8d00810b004c07a817b083a02142568d770b6a206c14e898d131e1e8448d8991021216ca14ec81b010a12b440787f90dd214ac4144085904e0ca4042418f819e087c26a411186f205941e24085853a0e5c04289a5135a22743d288e30272033c0dc85350ae617844cc4085853a0e5c04289b5114623a42ee81390579021619a80f502f6107414e8397105a0bc4042838f072a087c1bc837b09aa033c1b987a9086a0bec24d82b307b9021620e811f049e04443d58ad50bea1dbc0b380850f520f840c7438f91060e3c3c542f18efa2efc17841118202107408f8ad5010a04441784397929a252c4aa888d0f2e23341c7c139019e2f0c2b885750b2214dc0fc81fb08ce30b21b9c7ab0efa33f43c5429d81c205ea0e4c435083a30a20bfc17f1a8e072425f4233883a2b54047831900360c0a088c5d901960442115c41d045505ee07a817b053a251c4c7872711be26341b98899027207944c583370f42040406481f90a5a14dc28c81711ab608cc4c88993048a19521b9c4810a210a760bd829d170d0bc637f870d0dae182c06782bd89e606e214ec81b04361ba43fc8bb31051091e20b830b17e635420dbcbf307b905ee6b2858701ea189c0db817b135a0cd44748247114604e43d785dd04d30404134424784862dfc47489ad0f5e1774080810701a628e20bdc0130c4e06dc26089ab0d2e239c19a817b124612741278247160a090c45087ad02720404067826986e618c40dc424784361cb41b684f082f70cd4246821f02f60e54253822f8a9a16fc1cb8c3c82f70d7c4d040f5977a03d40bd897f131225144bd8981066a09a411784390bea060c64a8245130a24641be848d0b1215043568231112d08be1348335130226244c1837b07c212241178985098a091c2de8429192a24644be835f094e087c46e426983ca2372123c589098a167c2c585250bee05940b381350792225a117c989130612244c0837b066a047c48c8ab50f3d060e00985f518b217f20bdc0f5053a060c4168247093610e42fa8c9504a209a417f882b087232540bd8993132e246c179837d03ce12340848c0c82f710e419a817b137e0bcc1b885810d5a1684117417b866a0a0c2fa825108723254356817b10620bcc1be8371167615fc0b3888303ce12342c4426987120ee45cc826905f9091e41682bd131a26b465d89a7048e266215ec82d057a0bc44c9899713220f84244838f192a246c0f3810906fa0bcc2c485af0b3e16441ff8c7f01ae059444c813507910e3e4c9837d0852042467442f1866a0bc44df89bb06fa133c1c78429076e325435689251146079c2d48c7e871f0df467442f18622133c14189b7048e267a15ec827023e0a0c19a82f1137624941bd81e709220af428642f1823e104c21a82f106230f8441742f1866a0a0c178892103ce1234286837908120bbc4ce800d0ad60c365da8b7685e30a0c1bd8489048e14340f3891c84d300a4650422f98fe228a116c413045710d422b418381ea25344a3894b12aa0a0c19a822b12a20bcc0c18bb68457251c19a8183058215ac5da8949048e253c67883b881eb2ef407a4109866e262a07ac63b1aca03d43138109135626f42c384ce821318ac07a829d0c4e0a0c08483ed05e60bfc2288b6282130a0c08482f30d4a19cc225830c821313044df40f5977a03d4115843d0712126c640810918aa009c23f82fd09621022115c63b1aca03d400380ff0c4e08b414189ab137208ac602422d845a0a0c07f85bb0c5608ae2c58bb5066a0dca07acbbd01e9071e0128ce481eb04c407a41b78c86254a0c1c94706be2522098cd5107a204be5cc81c681eb18ec6b280f5000e04bc198829d0c4e0a0c58c8131138226e4115848906f62d6c286824f03ce248a098cb19098226b408087ae825f2534097894681eb2ef431d80f51732354407a8b990c6a35940988007053a0cd40db8953138226e44d9818309120dec58c8b3d045e14320dbc007053a189c1418b19036e) (ReplayFast.packedGroup 6 0x209c05983810176053c66182050082128c0d9420587e218ac4228d4d026a108c1d5827b0082205c0f182050ecd053e05d814f0c52053c05d83f1108907362418421096d053e25180bb029e0104250855d0367130449187ad043e033c69b85350ae62f0c4d5414f8176053c661400181a600020a7c041016602ec1f884a5070206cc09a81cd189e14d42b982c10596053c2d186dc859709f441e42c19afe09ec0a782c10f9d07363c9814f04f609f46bf89268367333c1ed827b08420e7431981b303c631ec0678766836722243c98927010e033c00040bb816603b41df40b3816602ea084cd21019e042429a40b381da0d2420e84b100be06cc1f780410166210424685f5093610e41c581cd1096054c04483550bd106ce1f7836306d2277205dc4a10b0d02ce408804189b6127402080b3082a08b41dd829108d6182a059c04109b602cc05d8423059502ee26d8041016606cc12783af074e0a4424e84830b722f3416583a5017611f417c41b389b60104059824f03660ebc07683a3009630ea1d7c3a70522333c12783ae874f0a44076841b077e332c68d80f385723382059c041093a136c24180ed078203cc21182a70282346c235838f00560a74305847f0bde0e9c21d80b3069d03ce26d849d008203cc305846b07820ea41c08bcd196a2f9c1a8446b870203b468d83ab196a055c2fe40f38782136c24e841b0b7203cc12b80ed077e038c127865c8783136c020857f0c16106c15ec0ed0579017628e805d04310d06245848911fd07061448d7e82d731a40e040bb893a05aa020c0bb093a136c241846b00822ff42dc8bcd02860d040934321893a2af2020c3210c16006c02780410d750e8e24e84230b722f340a1838f02ae2af205dc24f064211ac30584db0a7e127424180ed075e0a54143838f01760e8c0b5c2c30b9d02ee26d832108d6182c1d7829501da0eb41e08287071e09ec29f816b0c4e127464a80bb0a56073c108821b0c7618d430980cd0b9a15d42b385370ac50ebe29f83af08f60e142e780e3002e01a435d45678ace201c3fe83430ad613045da890111da141c48345678ace130403389e70f7e10444af4567868603342ba84c10a6e2f7c410426b8702159c1358cb48cbf16e41a0465d98ca08622fcc5f90ff1173e24e852b097e073c10c443b893a173a12bc2570876040a2fec28b0bf9194e14b8d7e8b47088c066836d0b45190e476880705e6241a2e6c2c10de21734424463d8c7a0fc43f0883102ce206a31ecbdd0fe118ee42183e5108918d631883e50b7518c6422835f109d18ae1f883691089189e40283e51011188e1d7847906950fb621183ec8c271bd41f286f8838305740e081a08c17182c2508a8d1065182e1f883e910c915fe1c0849f01da333c14d828b196e15fa17cc48301da0be22fec381053615fa2fcc3e9100917be0ae8a0d1965138e27183168bb311ec2ec45dd852e31246a545d981e60eb22e4c37f19d116f65d480b687ef0fdc6af89dc8b7716ec4ef83670e7516ee1b6835f0e8d16ce1be855889b7136c190c0ed0b510c461908311064220b22c0c1e9049602a660787b90a3a02a21abc4a106ae1bca2bfc485053a0f1201fc29305da00fc1a8455584ae028222cc4b508b11536258845e8a8f0bac36080688a7b0d8c1b786ee8633107418c40b5834202d40d24527883a115a026c04d06990be617c834e8a07140c387836711e1140e1af836d0e21136e2508d4508d703b4216c503014110462c08bde87ef0d9c1af87388773055c68a430b8666033c1fb8344836f248410f88e482930cd46768bde8223206c3f0882b105220c43af882503ce059c2cf40b5808e0522042c51d0431017e5de805f010a044405a805f010a06dc088c11112aa26d434c805f010a16a44d189250f5e153418589ad0bea26ec1bd8493066e2ad2185c8e9090a307c1228411043a1cba088c11100be021418580b5995208fc2428c4706462dec08280b508590c2e042805f022206de11f81a3883e099a0b8c57f16f90446416805f0b6604440b886910b5105c6042805f02e2247c0d188e303ce04e410f81f502be14b428c89a70bea091468c89a88347121460f81a311c6079c09c821f02be269a0d1c413086a126c1c481b7077105c62428c1f113904462d98085090a017c60f882d0222047c2d485fb0bfe18fc34786890a4e1a4a088c82d0b660214242805f183e34ec0b885bd0222068c080830b066e23844cf8139043e3432185c10103ce15542358807136e04e410f815e83471df43d185f90f560cdc2f741118b66017c4168085090a307c0b885bd03ce34ec185810102220cdc4708139043e057c2a3853c822304040f3805f0aaa0444110821f0e1904460f384db0272068c088861889b7136c2dd88e48617017c20984350efa1e8c2fc821f066e068c0af837906161ea22decd3b11861e2c48e81e502720cdc2aa892106f6308a0b8c8710ede226c44181e5066e087c2aa8171113d11ae1be816708d516ee1bd83e1182916d60b386128a4f040419b85268b67021433b848500be20b42d984b5057916ce33b8c1f188e16a44a4888d129623344a88911066e04e42f745a9872a32522cfc2f3066e040434d83768aab04042fa8245177505c624581e506f60f840b845478c462672293cadb18fd11ae2a3846a879b149c139405f977a)))) (q (q (q (ReplayFast.packedGroup 6 0x93c24e83dc8bd3089c59445dd8522333a230c4c111d9106e26088f686df063c1b743bf819e118432084a686df14fc1b78d110836117c53d80e102f211ec2a4802303b50dbe1b785d709820efc49688c90f26163e06786af007e129c2df852f0ada163a1dfc36f0982211426083bf0a7e12342eb85e9094e17742df45e986da1c521dfc4c10ece34dc06783be84e3130413845e7819e33b469b445b908a34dc3b3436f86de0a443114055848601521b7c45b0982175c1b785e18836120c13045df91f604043c0445b988213042eb836f8df220cc40b88090ece0dbc06485de81bb037422d458f8c5a07dc2c7892c8bbf078c10f81f717922d7a2eec57d120e24043218b768bb713042a9c55313420d9c3964235984e08d40f388c889ff021427f436b982e0daa105cc690415175e29f801c8ba31274295419d833a0b9c02f45cd810203b403e85cc82fb256c179896c82ef05dc0be45cd801234c22ddc2770cd516d621e8d2a8b6335ec22045a5939e28441798a228b470f446a045258a4a17da144c28913dd0e460938390888310fc050425184a211022b3c5670f6a0cdc3db458586fa0dfc42d457f898216fc3188b5e8ad313044224567866a0ccc3e14563898224b22b0c8b5010e27222aecca3068d09f613e86168a97103c204843f18c5038e24e80e3042509b6646826d0a9514f645689c7010e1f0228dc4e9029a12fa06dc33501b505de0bb8ba50ad1135623984d4881b0bf420743158816146c206427984f20c5226ac4b905fa102219ec4a1067a1352291c6b106ce17b228ec9d1140a00344f6450b891612244fe428189360a021e0c41704cd036e141864b01b50ebe2c283c085030e246a98c5684ff18c43ac427d84fe27ac13e8281139d09fe13f8281138d0b8632781670d090b6e1d080d70506274216cc36d07490b5e2d882c885ab13043b342d389821fc2168cafb075e2a52167c2cf05a20b8416a82db1509000e5a08b1f167e2d7457d800315a10b3e16882d305ae0b3c54942d395120b745b442d18a160b6416882d315290b6654882d916e90afe15982be841f303c125851d041d133620c8b928543013c15044a58a7a1292139c4a7099a09ca285cb6b16ce0b7c54344f386fa1412278c6930d1219dc31f85fb0ba21a4226dc4c10df1131e2608926858319c42fb419d85820672262c70906ca22d2252c6fb06ca2142251c83f05e62162221c1c508850f7e1ef837b0a150e1e33e83670bb5066e68b85e706c6177a009c19b04b20a5c2108acb197e011c0098387011d0cf61b783630e8906ce14681b281eb0d7c07a41958c06165209ec0430a760a340d98267067a065409e40678a46019c39f41d982f607643be41b386961ad460c401f803e06ca247c24d09e110ee15d843a86e707041b943c3871a0f0a235c21d0ca107061c281c088770b7c6b543f18b761d521f7c415165907be66081ee80b7123c02d43e988420eb21f2c3e506be0db439143e58e420d9c4ae43d786de0d8c3a443d3898218c21e0cd4707ad0ebe0738b0a874f093429543a58e620d9c4e142e583ce3562138c81704421be2059c22104e100fe496836d0e39007617280610c4e0b9403080b30942312c1c083a5090630ec00e803f1a7d0e9603082e50eba010426088c911ee1c542eb890087170e941f287d085cb0e2c059806109420e9c6a28c3b052232c415c82e4874f03b41cbc39709e50e2e26083a700c201041d7863b0d460e2c2918d37077f14d42b985e1109d0ebe02080610f7e0efc3c943a7898201042d284a1044e01841d383af0f7e0efe36e8d350f910ebe03088450082018425082270b4a0e9c2918d370a6a15cc2f084a3178627e21d3c92d0f26126c0cf8933021224521d2c7d707c21f4a1d1c4210bb90da606785e0865324041b387148623078c48a42f98522332a165c28d06390af6149804b06a106de2468489127506ce1208027002e07bc0b680a0832f079c63840618082128411380ed057a076c030418f8b4a1fd411086e28223079c2da40b38166182c0c78485183e0b2c0cb81b30836063c0db84850d9204420d9c1b70365065e0c781b7032e017a0dbc0b30bf202cc30580e10166063c16581b7032e106c0f183e9090a02cc43187ed0eca20ec364881f109a059c2cf8854836f0fa40208812832f106c14b854f063a065c665418f816606dc0c78cc8836f02cc2fc418f831e06dc0d981e3043e12243af88311a6e0dfc29684c5066620a20dbc18f0166010449081b70f5234dc29a85730946033c5e189a6831f02cc30580b3031d0b2e0598310831f17e466483e90082204c1f48765031e0c44241841b0d91063e40f8369031e21520d9c041101d02ce0d982cb00820e0405982a701da178c14e84231a36121424d847f05660f4a0d9c0b303660e8c02f82f9090a0ca426089bd130e1eb41aa89a10c7a254c4d581e70b3d0ca60d9804106520e8e07683bf0597017c0d9c1b3016612145fe82ca873b109413341b3816612141aa81b28717010440b41b383660e2c1f88041102e21a441e863d10421d9c0f3884f0b3e215a1c5c1b307e20fbc05982f910bd0d5611f849b049a0c8c0f884be85f30e0432942cb83660fc41f7885e8583131c2b08a8305a22a2a102c2f302ce021c56241b381da053e21c80bb83b61172059c0b3070202ec0a78cc3040a) (ReplayFast.packedGroup 6 0x60c242814505920be45c9819906de061c32381f51412285c2c48976830f0794188418380a204d4260814501c21abc0c18187032a078c62786470a6614dc2c885c70742129c14189f1087a174c0f741958b1e24b20c3c9ed1282065416d41838982057c06b81e30b26165449685730a6e0a0c0c340f580a204d42608183028a03d416488070346243410583528347090c0d140f58982038435780f48307014409a84c10912035c2c885c5094e05140708328801b003400e8061025e0e2a006c75d03061d740068051026a08e416981e3091a313c32385370b8e0a9c2534239826a1e3c245828b0f2217dc2c885c5094e0d9c369400d801a060e10f82230da500360288135030600340f18c4f0c8e14cc3de85910471060e0288135001a078c0af8c4f098214cc2c883a105061eec0c187be801b1e3414183a10b2615cc006878e85f3121460f814485a70144145c2c90289069e23c81a684e70bbc0b2840e842f0a0c1a341ed81920d9c24584e680a3016402881d19ae6088c26d40a98ea60744383405180b2086c0f68041006a01440548c95023e10a41ab82170446187c37786e70de21bac27986ce80a3195c2aa8050825f19546a883d1049a04ba105c251051507b60c7805882670e34099414f849e0c82094c1eb03d901760f48c0f0416017202cc03500b202562508041003a08b46a285a3093610f41c48129097e16ec20584b11691016604a8035029e3254214805904e60b4c0b884c110421d9c41e8869109e13cc42b42d3848610642f78081002a35e2139c33f192a05c426087d312e6283c4ff83370e9e0324208417182aa1ee20a7c09500b200d46a18d73029e130440b88210ece20f413982c910d2213c42b837d066e040417b817084e71d9c422845b050614cc2f3859108ca0e6a0f7c2c9094207bc122827303ca2f6c0af852d0a6a14642b98bf709c2147207ac8f701ea24020f7c20704860edc67a414f894213e41b7409581c201660a781ef00b202a408380951ae50a2e29180a0815332541fe843d015101660a78c95085207bc2508035023e100c10b805902721fa43f187e70b661fba02cc257055a047c64a842900b206142df828b0c8e118c0f284a7070e0282145c28b03ca057c50187510faa284c160c0c90b350a2e4b2828b0916129a02cc0590c8e0b040f2888e80b3224c02c88ba842f201c1be821705a631f43fd87ff100214143fb42d38a4a0b040b388cf05e6235210bc8730ed621dc43c850510dd05ce08081671619053e0f78173029e085c083809585a604e426088210ece20f442b80870202025455b427392ce0d7c4af42179ae6053e0b98023029e05cc13983b303de0be41228217027233ac116815f10c5085e3ef87dd0fce085c1e686e08767078c0f2880c85f309cc01a8173004607bc250822d06aa0ecc214813918fa1f7c3f787e70fc60df428287e884e705cc3fb82730bea0be2139c7f5091a09143ff86e306ce09ca17cc1ef094220141bd87f5091a05cc3fb87db004608b41aa82f9100e10a425381670b810ece25085e886ab076c22c8cf485f3008c2508503012a0be427481db00110be617c84b503b633d20b9c4a102e605e2054c24f03d202a41fe41ef806a0d546a14179847e0934191836f020a009400b802702f207ba1aac03506aa128420183b3192a0ab421483f1107221743b1884b10a6161428243f192e2255c4b7896312d60dfc2ac43b3894200d41aa840307661fac40e883910ba1d8c0f281671096167c42943b3894200d41aa840310f623ac3c18807118e235c0b381e711fa167c48243a586be0ccc60a436f844e06421aac035045a350a0b9c22702e50cfe260890a85f3099c0ed845885b3076c44842c9890a1332153c6db06ce1f1a145c72506ce2592124c7eb07d61fc211cc2830741085e370875b0fb618143ee41f383e62c3a0ebc4c100cd02160f480850471069e13b8408830f033c2e5403586de093c01a81a7030e075c66683d283af061c29f836f094232541fe84290e7a1cdc1f882d907ca0dfc6748cf70202159a0c3c03506de120c0c3829118760d2c667847508f211f419f81d701a200645a8825b0429075e01a8187034f0a441a5847d1876333c17c853f06de085c2e7418786de093c0c3842307b6069c0eb81dd0a7e17441b74187834e025429f836f0bae09246878186849308fc6c387b9037e02820d3c53f06de175c2418bfd192a310424181a7199e0f6c1aa86330802061a0d3c24f01a6325424e81fd07fa14ac28d8107039e0254560861d15d62bdc570824915c900d61b780350bb632540cd839482d70d34026869c806b05ac1b7828b07020a9c2118243006a305c0d3808107923252153c28b199a0e040b5853f06de1604687813318da0a9c2fe8cce854f0dbc29f828b0b0205ac68780950bae061e0698b3f16562b4457d81870c390a2e14585e102d50a2e29f816b06de110c64a416b89062ff40b582a7199e0dbc1c0849f0a7e160428d8133051617f403882b3059213c2153c36f0a7e05ac2eb80d3093e160428d824f020e0254001413383d604ca0b5c53f06de05ac29f836f0bae3104127849d192a14ac0e5809500120b4a0b5c2a702d611cc6a6436b8e86331a153c42307660a9c1b5416b8f7205bc211823f049607a40b584fe85b30e9416c835f0e6517be2208c9487bb)) (q (ReplayFast.packedGroup 6 0x17942f98230852304240a240a38ac21f2a017c0a318b600ba0dcc1fb037203ac48b42018402243a146cc95044d087643f88b51116078c10e80d903ee14d426580fa80bb090c32b83dd093a093c02e8108851713ac01a4289852230ec02580b885071f143c0879b086e1f1a09dc1e302750a0665583ac8447088c465417d82fa25e213acbcd17d23232097c12f0de509ce6828b28831f063c138821b170e1bea135c27104d500062238000831f03ac0c7427184e23094075818f103109c6612821d0442202a135c0eb031e1c5c192871e83bb09440ee426989ca00d2130c0eb001907761c084150b6a318c1d6410983ba107c121849d04ae047c0bf810881130f14044425d81da01f40408c6d0012193a11cc1e50c0d02e606980d101720d2a11bc4df007108d652184b6846703ac006871282db1d843fe80c90dd905a616e8168803f007c050810502da18ba0bfc25702fe146c09182f1065d076636c800d088d05ee0ec877d02f6237a0ecc1d90f42032439342238f2a033c49742038032300a0ffcb2f03fe080a107c943001a24f20e8c1451a0a29220bac24b1a9e08fc3dc817503d20744107849d044508be144803484571304419412d825a2f7a111c23f00b9085e0b38ad317bd084e1f480348417108430741c7838e049a0f7caeb14fa039c58141ed85ae0b3a0f5c1051959079e24e824f06d5063617086cc81d703ac25686150baa088c31c416f82de04ca075c0eb043606320e8cc6916a208da0ccc4790bc60a72075c19901d6086c1ee8c95049e07441ab41998332086c1ee8c95049e074625a849d090600941b58a0d078e0b0c1d686110425023e0478017008e0dca0ccc0eb095a21820c1c49f18ea3334135804f1a1503ae0c180eb0c7206620e4c241177106ce28c842919262fda0d2c0cf108d068e45680cf0eed0376209848504c203720ccc18301d6202c10d818d01d6060c10d86fb0ed203243f9813910a212740cf885910460cdc134418d84860f720c2c7f1027220220c1c499095504be09786e081c732c413a4025804a07ac0714179820224220afcb0f0601051e324821682770d745b9413786660d742f8410985e20692075c137072603ac00a8021028e027c03e80810082042402885ff03be002209bcc9509820e54054412f82721b8a084c7db04461b8207ac42503320142075c0e103a102a637c82231011025629d84f70085019e014864c8023051402c400d831e004400e83eb001a128404a80a90486105c16484b701a6019c1138a3e815307742a74095801a004400e83e107d608b40ca80951a0e28544ba87d7140a0b043a94095887a0a0201fc28d06960d4435a8bcf062d0046006803f090a144404a83f5094205e42608095001a0044054818719d61fc2008c09507ea12840bc800d012a00fc1fa813d09821fd4462837d060a02a4331887d12021d3433088d916be0d4c0b381e70b7e04ec09b84ef0b3a0ce419d833707f6004461040a987ea08ca01fc03f047e00341268cc1015200fc00680a70346003401f80a7030502a60788406814f08fc1268cc101d611b41ca84be807f02a404a80a701ea00fc070856903c612341be83bf074a0db4260874a807f03842b183bf098200fa07ac0a901c20b52053c0a9012a0df407a80e10836123426088d9014e240207ac0e109822322054c0a9012a0df407a8109091a078c67587e5077e0e943814109821233ac09c81e50bee135c61f4109910e22040ea888481eb03d40f18ceb0eb503d63b6825d0f1102a604a837d015223143fa810910ea234447888f303ce040419b80f482130df408481e70fed04261d288d310ee23ec2ef833501eb170c17240a9918a1dec3bc877f0f02029e0f383a4812b003404a8425014e12145c940a7812a02a4121800d084a03c405386c88153025405480f5098203844f887d912ee042450440f581ea00340e484c10d5e061c09783d316be0efc2df892d0a5e116a097c7bf0f3a1f241af83a5045e2d7a054c0950152201a07ac24d07e502a60c181c90019025604a800d01ea0e4c09780a9027a017c0af84c11179057e0c284c10b7e28241b18b5e81530034242841707821b246c780a9098222543ba88b303da1c1a054c1390982061c0fa815f0a660e5c2c889750fae28140f680a8825f025407a8807025e1304194412f890a003420b86c9118a2d7c2df84ed0afa130409788d9119224044838337020206341bb823506f209ca04ac095001a03d46548023083a0e4c13382d90366205402f848d07ae129c2df852f030a18b438280c90ee5025607a8807001a32a404a4195847e2e1423680a788e2125c5c180a681eb03d40ca81a383460f4c26088ab077e1dd20d1c1850afd065607a818387a613045af88f7120e16fc19a856d00ce0d12097c4c10f0903d607a812f102a060c3b988a9077e0d7c4584183891a06142df873d094d04be115800c81eb00342ff82d9100d025601182d8801b0e4c07a801d001a01442508095025e274a07ac183001a03d40ca81a300a204d426381e30982191c4ea419581ea060c00681950346014409a84c10f621954122824d13962f5c4ac419581ea060c00681950347087c263419580a204d426381e302be13044e84183801a118407ac051012b03840a2400d812a0034028814501c209c2006c00d01ea014409a84c10942) (ReplayFast.packedGroup 6 0x12241a088af14063654675850a8113122c1b384a680e7041464c810e807701cc01d407980e606c2031c9d7114a059c4ad40058702018c0768005075612d41ee4005893e01e45f7828700c603b414a838f18a20e0424180bf000a085203cc06301da0e04241849f199e0f6c0608d4d0a7e0a1c25a838f078a01e417180bf05f6055c09982111936053203cc06301da333c1ed828709060e0406083c5071e12d429f8d4d0bba12bc020816305f6030c656827b01d6111c0a440638c8a0e04241849f01d602bc04481631a2a018c06e8a7b095e333c1ed80c10bba353414384b51746097417d838f078a030c05b8cad15ea024c0af8079164a068a06ec08917de0baa031c08900c614fa044c089079e079a044c0af01d60e0424f83d516de0f0c0ac80890c8a0372044cb5305620e041ea86450d8e037c171808881bf2d3c32283810b322d1c5d1830716b212bc4eb408987020f5424184af05da0a5406f808905f602fe05f80b70253002c09740df81022d6436640af825203ac0578b5480c703ac1c08d1517de2a040ac81630c8a0aec241849f082a35ec1dd82810216022417d80bf018602dc17e840d160e2c5c57a83ef0326039c0c08063159d02be1c08d15040a2fbc0ac80eb1696058c32282bb0906127c0fe805d05d235ec143829501120bec05780bf01860bf45838b1701be2d3a094c1470702120c24f83cf02e2017420a8d7b025208520b8c0eb16a9051e32280eb16de2d5402e80dd97321012004c0090006017426240618372018406e8bbd1435037611681b900c2365406e8bbd083e107435e89091432284445b8139028e07140ad839508b9051e4e689e913f605c40a341c5921211d424e834b069a24e413d80c703c60e7a06ec1b900c22ef422f86bd03b5018642b8d9500be0184028841d0bfe0d240b940619b2a04d406e80610522003206ec13500c236544b589050f9a27d40f2809713ca0d7c18540979b2a0be2030cd95049a360c030816d001a24dc48287cd13ea087c60e85350a6e15cc2e38369012e279406e805c837f09a41028035070a0c0c16341b9977a130442c41a584662062077c0a9085621aa071cc4f044606e2056c1a5101501660c381c8801f126c24e80e304ca080c24a80e503b6003c6a281ff041e130440c400f84ca127410181db031e125423b8475001e04bc42c885100ae232c3ca80550192077c5e581bf0a62245a02bc12f01b2202c3b481e301de30bc252884717420772007c1cd04ca126c24e820303b6038c0c78059015a2fbc0878055093611cc0c781df179a071400782ff0572017402b4205841600d2101cd83040d05c6066812e82db05c464a401f9982007a087ca07020d01ee4778787010e21fa03cc80711de1e1c48488db040a21fa03bc203009601540a14075898220243578b2103f501ce03a862504a601dc03985a9001901de03d80a880eb3654129807700f61ae4331860900ea05b43534077831e01ec03b8079026a365435c810f0cc608fc30c8682821f198c08782670d4e01d43044257991e041203dc4c104a501d603b807b00ea15ea129cbbd0c6d06460c8891682f305e446d422597da06a20e4c1f51011052642c884710460524405419b96f605aa0bfc65b025d058603886b706a104f60b2854881c7058464882648173038c159405d81720174260817e80bb017405c8485033604f42608c1f039104f60cd805d027a08860a2805083931d3c1b389fe83370174144816c8173066c00680b906ce17ac26085a90ead02e60cd83d7044a017409e8749100e098400e80510f8e04d415e80c9017207ec13d8c728337130400681c9033616a42a941c9801a01741c9813d00a208840e48621072d0886371880906ce095c32c80a08393003424e839300ba1214130801d00a204d415e86470172078413d8285194e0e445bd8145039204bc1b380c90505017600e84a10e7a088412983f7001a140c260827f00ba0ab445383fd19d607941f242539b2a0f4a110c4a101d6098428b83f7044208aa112c12f06ce20a20bfc5531b2a0cf20b9c2a9007a130c2718546817302e41a8416d89ea00d2065c16d019603343ae412f977a04bc37d826b04561bcc26080a900b200340a2805d855a0172097c22504561bcc00686cf093a094c37b84c101520384053817f0de2041c370812f028a05cc373429b898202a2129c4c1023e02a2115cd9501521304112cbbd0df507c65f783da830b05d461a4163871a0ee2059c1f1020d02a637c8bbd10da1abc427836702c6031c40480d30152205c5e88227016502a624280a90082129c27385bf104214bc2ce81750d9207dc434846704a5058e3b3884f10da058c40b80d90152202411380c901ca2b5a0b1c84f06ce1abc0548041094e20242df80c909ce14bc2b6882103f6058c11f8135108a01641ce81cd030a217a0eec225170e0772112c75f03ba08943fc880f17ea1ba4235882f0a5a20ac2bb85390922078c10d86e910520cdc06c8c6104120ef41ad421783d203da0eec8350456365402f41bd887a126c64b81dc82170a1c34f408b85e604045ef852d176a0dd2029c383082a006c14d85e300a60bf42a5403b82720df40f2816717b618642bc85330a5a00ec29085a10a32113459a83fb07fe2fdc052810b061206f41938117011506ce0b380eb17be085c0d9852c853b))) (q (q (ReplayFast.packedGroup 6 0x12544fd849b10ce365424e848708ee004446589090402201c1bf801711de0bcc0d5811101fe125c46d401786fe073411f878702f2065c46d4011892a27ec24d8867093a004440a89390856155c49481cd092a126c433837f093a08fc3ca8239122d004624a89fb0936219c243847703c60044435837f0b5e1684662866f023205942a4817c8023078c24a89fb0936219c24381cd0022282c1bf85af0b42046411f8968802305fc007c495001b000c423400986f60dfc5114001849a360c11f8407177a000c126816d025e08fc23a8477092e041400b809102d6111c000801f000614f403d80a306c2196c10e8929010e1e52002c005087a04ac1cb4005800a2ef4004822d1a8a000c0c78a5d099a05141394009977a0a3421f82f104be098c00280090b9a1102004c1450c42019c64780dd17de1064112802b009e0bb2002cd7b070610540018d950b6217bc0d3800505762ef4030812f044e09ac428805710161e5402a80c906362f2c0c840058b62105424180551a5a12fc00d84d48007001402a8002800b000c00882130052000c002800d0022003c013851b020e00742508381006a093c64a8d950a56110c0df809f011e00240ee4035800611ec23c8029000a0044013810700460dcc07280c48053000c002800d0022034c210828b052e09e2008c00d000600142dc80110992004a008cbcd001a000c0028421001e120c0e381430532011c65f400d800606f46ca800d01d6022464a85bf087e14fc29781350b723194008814e801b000c002800f0906003411f824d097e02cc24b84210bb10036001853f000a000c1c1865300060e0c0064005801e000c2418035004e001401484150706152c13b81f3024e05dc646402980ba000c6ca8027003a001401a8135031e024a006c00f090600a2002c0031b2a00d409a80eb008200140368027001e000c2418035000a071c0bb800c800b000c002824f1b2a009c01a800f00a214ac029827480a33254127809f039e2f342dc8abd08fa32941c740298b72071c05f89e0804f003c0cf816d17c9003e0018051006a127424d848708ee016425a84150752007402e818f094e16fc00780f308ea01ac0138077069d009e06982bf02f62bea007c52f006a04d46ca8029004e07ac0074059893a03940018051006a365424d847308ee12845e685b917de09ac082849700b20a2403984d5024901ce01a81351b2a323400e806d80ba075c03a40598942089c135860b05022c1c54080d115ea039c11540518006127423981cd04be03946bf829705320a3c069806d0251003e2608058801b2f346464003814e000c041800d1a9e05ca006c0830006325421f805101820512001c0c3003a029c15d806100060174007800d036e05cc0288135012e0034250823303b2129c2df852f0ada07ec5e188f4801f003c053829102e60142001c0c3003a003c053810700e612741278c950a56110c02e8173039601445cd85ab000501ce0068d428023078426081c8801f08fc12680df001e126c12884bf087a01ca007c0df014e003c10d81730021003e126823f001e067a06fc0af047e09341f980f500a2042406f847704ae125a084c24d1b06045207ac23f049a0fcc07080f101bf09541d34083801a020c6a140dd80d6019c15a82a10339029e061805f00de07b2041c0e104660a6c04180a70021020e14d808300460e5405d408381ba008400a80830296014418c8c6d0b99037664a83c901d600442a7829a8187030c156829a8187030c12880dd087a037c11f824d00e701cc16240df801a037421e801d018610e4083843109821f4c507897314422c4c45c40dd801a030c24d84bf048a093401180bb098220240c387d3141e25cc2db89fe81870944060c2430142362c07a8c76815f09441268d830141024e5af85bf098214bc02cc0591011006e00d8bcd1a36070414f403b807606ca042c48315fa34fa002c09309060e0424f81e908fe00140428b95015e0662002c005010b127c0498085030900160498241039a0012057c13f02dd001624f83810126120c0f48005084609ba049c093015e02242df852f01d6030c01a81350181030e04980050376024c0618135199a15a42108381018604d41d8829904f608bc05780890b7e15b402080eb077e0e042418343173e0cc430083c48187024c05780eb011216fc29780c197b607ec2608d95085d024e00280af07020a2c0498183011216fc297813501d607ec5ed84c10f3a03240974093815e03ac04485bf0a5e0e04145813517b6024c241849f027e066465c847e812702242df857d1af6096433e86810cfe141c33c4005815e0e0404485bf0a5e03ac0028205026a07ec0638c3a800b00141c08205015e024c0f48c51017f2f3432f408583d205d4125823f0109024e07580890b7e14bc09a8bdb07ca03ac04485bf0a5e04d42b681f5025e11a464f813517b607ec2198798800b02bc07580890b7e14bc1c08205026a2f6c2b68c2b0b3209ec05f805d000a2e5433e8b9f0cf5001605f805d084607c41c0810b012630ac0028483078a0fb45c4820d00820b4409740bf8c8a085c09840b780d601c41d8408599a60212057cd951ae5024e0a085ad0069022604984c1008203ac05785ed01121ac2057c093008203ac35784a70bde0172049c16d008203ac08f82ad0212017425384630916) (ReplayFast.packedGroup 6 0x17fc1ca8526801303845de8d95000608b401b837d0012003c222805d00c2019402f800100a2018c00880eb0075004602881e5066e04e402e837d00ce124c17b81110a3e150417a818b089a08c46ad80a5022e01e2004c3050012001c0088413086a069c074831501c209340114011801e2ef401b8009002236540018031099e0032018c0ed017500465de800f006e00240038077097a00c2004c00f177a36540018011085210e421a807d006e0dec25e84b919d200cc1988009009a0342008c457083e004424784be8023325422b841f177a11dc00884bb06a9000e00188608067000c0194031800600c200ac0030029018e00180628107000c0774081800621b203fc003014501f6001886680f7000c0c64077800627ea03ac0030c1901ce00186aa80db000c4f1406b800625a2033c0031251019600188a480c3000c477405f8006272202ec0030d41016e001876880b3000c3d9405780061dda029c0030c710146001895a809f000c4b0404b8006208a024c003107d011e00188b4808b000c4284043800621fa020c0030fe500fe00187ca807b000c3ca403980061f0201bc00310d500d6001807f01da02f43424033869a0cc423a800f006317d425f886708521722017c00313e500b609c81fa8057032c30d4009801216f2014c0090585009e004851080470024157402180121b2200fc01f084a105c01f401f80860b2c02280948033002425b4015920603243e540119b22008a007cbbd00062162004c00f17de00240018481090a111a004c48501a612c400884b3002a06a400184830902002200ac03d001f003c008854c801f00540088483090200841da800f015200645158a53149a35c40da855109a2007c6438a5a803f0044241848507960194522802d0062323c06a8a3c8033003c01083b5002a004424184b30962007c0a28181016a046c0138d710032293c0d785151acd00660088d71096212cc2418145016a046c00c8181191e02a41da848508a610ec01480650062035411a402989a213642a885291ace074c0d68a4a804f009c054400f801e064c0918bf9009e012c0168483028a06040548029004e12c418e8483090212140158a3514be29040a982bb005e000c056402b88a6298404684d309ba00e451b40298022295c5158a3314aa08dc046400f80420ed400a8011090611bc23684b30902121425880a9003e295c5158a45149a00cc08e83d9001e296c0c081a90b0e321c1f38099056213441cc855114aa0544024809b054a29641828168803f02a400f8027945a114c517401f802a02a400f8a4f08a6294200fc021090202a40138033076a120c6b4850f0aa213742688c370576321c6ba8a6b003e02341518a60804f291c2298a48801f00841da80150022120c24080a9001e321c0138453145a293c5238d71013a35a2013c4810906004400b8a448043004424184811a8a296c53584550151005600884830966120425880211a8a31a400a8a490342005a00ac011090612cc25881210029008601080270052003a013c02700420f3c5358a6f089e02a2014c021145e0084532802700420ed400884b3096229ac6ba81dd05ce00a40d48a49062600cc61b8a690a26169a013c0210022296a010c0a9002200842288a5680430ed401080a90892114c53683cf14c60b340ee82e7004e00a6027832c804f00446b88483096612042588a470066304c5338313146a06a40c482491a09008651684530151007e524801114b6120c2598481096206a451b8d0504420c1401b4015816a0512007c003001d00460088263002a0204010807d0a0212cc238823d004603ac0768a5c803b000c22340118022028200bc0031a09004623681c31811003e241848103a100266828a3a800f000c24a880b000612540088009000e1054007849d08e611dc1dd853f050209ec136813517d203dc0c780e30a6a15cc2ae80cf0ed1004600384730b1a001c0048495093a11cc09780e5082a02dc11380d30015001e004822d0022125424d8867002e017c003800f056e007a00bc2bb00c2004424a89fb0936219c004800f093a121c236812f031e033464183610ad6005c00e893f12860f7c494401d8aee14e40f18d8d01b208241de8358802f063c5d984170d92196c48b4011892a2142004c49b092a000c00880171a8a003c00b801d092a1274001849b10ce004400489fb090e11dc0978029019a282c500802701f203c44e44029800604bc0c78c83176615c42b585a118c220544a18917027a3312013c935141628042ad88b4803f0d741554017803e005c20e84b908ad005e24e80030022017c00e84950936219c00489fb001e121c13e8017127e04ec500401f803a125424e80030936219c008800913f60aec0b98061003e24fc50085a505ee302a00fc495093a000c008801d13f6003c40c801f093605cc24a800310ce0024630858b1a0a21ac539883e803f11b460f401d892a006e001880a802f0f8c28681e3102a04dc49a4011802212546ca886c80231254008801700360074078887e803b12544fd849b10ce127400e80f1111500761bf848703c613bc2d785970b4219bc17782c701e222d402d88a28037125407888be802f125400b8a0b001e127440a817f100d005e24a89fb0936219c24e848710160dfc00b81e30b5e1684251866e802f24e42ab89288023)) (q (ReplayFast.packedGroup 4 0x4021806500322f7c17985330a5a16845da83f908ca0dc2008c0010452001401b80090006063c007800b001a126c01180110086022c02b40118022006a000c0010095006600784290016006403e8cd9037a091401b82f3031e079409681f702ce14b41868046803310a421580371a56059420282ef001e016c18281010896309c2a185450abe160c1878377066e01fa00bc055001b00340138016801b000c6a2801700fa0dec0058049001e006406d800c8033003c16480370106156402240178016000c03e837b1a8a005c06b85950a6e005c0018041003600640fc81e30061006609c8667005900560ca8322801700ac00480150032031c012812f01ca05840054025802a00640b6824f192a03ac5de81e7017200940e7815d1a9e0ebc01a8396802b00645de80c704b6097c1318051025e0054019815506a20d340cd823b00e211d423c847d005207bc1138219039e028455c8d8b1a9e01ea00ccbbd018e30ec001805d00320b2401b837d0036003c00f8051025e10a400a80c90ab2016202ec0c7069a11e423a8351052600a409780690015006600f80c71876097c00c8005084d014612d8bbd0206089a026c2bb065500ee16f81dc80670d940ee403181d60692011c06500a20184008c13917b614cc29685a10a32079414e40098012) (q (ReplayFast.packedGroup 3 0x4bc004801d01a62be40018007005d000e13883051766320c2b7856b0aea0bbc18f8bb509f6142429b82c7175603ec07e8003015600b4026856509fa137405884a90225001e002801d01a62be4003807302b611545764005825e09c40008361001e007401c8bcb021a013c07f8027002900060048081000a00dc00882430036006421182670092002400b800b001e0004012802301d6075403a842c804b00e40c7808a8047003c0008023031e0752011c03f02fe00f200cc009001a014c1cb4011831e00440028037003200dc00d800102ce002c0078bdf025a14cc12285a1023201f466c84291702012200cc00b001e) (ReplayFast.packedGroup 2 0xbbd0006001400080070032126c1c08421010a004a003c0010006007c1238005800a000c1d18000800b00240064003803600140078003025e09c4035806d03aa00fa002c0010012008405784210019000e0018005003a034c57c800700de29da003c03b15f5000e000800f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17512 : (runProg 6 (evenMask 217) (s17512,get4 s17512 0) p17512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h90 h96 h111 h112 h116 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u79 := (R u111 (R u80 (R u71 Z740 71) 80) 111)
  have u16 := (R u80 Z758 80)
  have u78 := (R u112 (R u96 (R u80 Z800 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z804 80) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2433 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2435 111) 112) 127)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u112 (R u111 (R u80 Z2484 80) 111) 112)
  have u108 := (R u112 (R u111 (R u80 Z2487 80) 111) 112)
  have u104 := (R u112 (R u111 (R u80 Z2489 80) 111) 112)
  have u128 := (R u112 (R u111 (R u80 Z2490 80) 111) 112)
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
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s17512 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1347,(R Z5805 u107 107),Z1347,Z1347⟩,Z2749,(R (R Z4088 u78 78) u107 107)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5208,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1726,(R Z6846 u116 116),Z1726,Z1726⟩,(R u126 (R u121 Z2992 121) 126),Z4408⟩,⟨⟨Z609,(R (R Z5387 u90 90) u107 107),Z609,Z609⟩,⟨(R Z1922 u109 109),(R Z7225 u116 116),(R Z1922 u109 109),(R Z1922 u109 109)⟩,Z3447,(R Z4774 u76 76)⟩,⟨⟨Z1076,Z5657,Z1076,Z1076⟩,(R u121 Z2535 121),Z3738,(R (R (R Z4943 u78 78) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5112 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1404,Z5857,Z1404,Z1404⟩,(R u126 Z2815 126),(R (R Z4148 u20 20) u84 84)⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103),Z5255,(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103),(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103)⟩,⟨Z1761,Z6890,Z1761,Z1761⟩,Z3071,Z4545⟩,⟨⟨(R u65 Z840 65),Z5449,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1984 7),(R Z7508 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3531,(R Z4816 u76 76)⟩,⟨⟨Z1124,(R Z5677 u107 107),Z1124,Z1124⟩,(R (R Z2586 u54 54) u58 58),Z3806,(R Z4992 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5151 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u126 Z1535 126),(R Z6150 u104 104),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u127 Z2869 127),Z4211⟩,⟨⟨(R u65 Z430 65),(R Z5313 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1822,(R Z6955 u108 108),Z1822,Z1822⟩,(R u64 (R u62 Z3275 62) 64),Z4683⟩,⟨⟨Z909,Z5500,Z909,Z909⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z7728 u108 108) u116 116),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3593,(R Z4866 u76 76)⟩,⟨⟨(R u71 Z1161 71),Z5705,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2632,Z3860,(R Z5019 u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5181 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z6622 u116 116),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,(R u57 Z2940 57),(R Z4301 u90 90)⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z5354 u90 90) u107 107),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1838,(R Z7064 u108 108),Z1838,Z1838⟩,Z3376,(R (R (R Z4751 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z968 u84 84),Z5549,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2246,(R Z7801 u116 116),Z2246,Z2246⟩,Z3677,(R (R (R Z4911 u20 20) u78 78) u84 84)⟩,⟨⟨Z1235,(R Z5757 u107 107),Z1235,Z1235⟩,Z2668,(R Z4008 u76 76),(R (R Z5061 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5085 u20 20) u84 84) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1365,(R Z5811 u107 107),Z1365,Z1365⟩,(R Z2766 u125 125),(R Z4111 u78 78)⟩,⟨⟨Z268,Z5219,Z268,Z268⟩,⟨Z1744,(R Z6861 u116 116),Z1744,Z1744⟩,(R u57 Z3020 57),Z4472⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z5395 u90 90) u109 109),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1931,(R Z7263 u116 116),Z1931,Z1931⟩,Z3458,(R Z4782 u76 76)⟩,⟨⟨Z1088,Z5661,Z1088,Z1088⟩,(R u121 Z2544 121),Z3763,(R Z4952 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1447,Z5869,Z1447,Z1447⟩,Z2825,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R u7 Z340 7),Z5273,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1765,Z6894,Z1765,Z1765⟩,(R (R (R Z3118 u108 108) u116 116) u128 128),Z4580⟩,⟨⟨(R u65 Z849 65),Z5462,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),(R Z7529 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3550,(R (R Z4840 u76 76) u107 107)⟩,⟨⟨Z1128,(R Z5683 u109 109),Z1128,Z1128⟩,Z2605,Z3824,(R Z4997 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1579 u63 63),(R Z6394 u116 116),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2885,Z4239⟩,⟨⟨Z452,(R Z5324 u90 90),Z452,Z452⟩,⟨Z1826,(R Z6980 u116 116),Z1826,Z1826⟩,Z3328,Z4712⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5523 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7750 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3609,(R (R Z4872 u76 76) u107 107)⟩,⟨⟨(R u71 Z1169 71),(R Z5723 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2655,Z3866,(R (R Z5026 u78 78) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z5187 u20 20) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u1 Z1672 1),(R Z6666 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2947 57),Z4322⟩,⟨⟨Z549,(R Z5361 u90 90),Z549,Z549⟩,⟨(R (R Z1868 u108 108) u116 116),Z7108,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z3386,(R (R (R Z4756 u20 20) u76 76) u84 84)⟩,⟨⟨Z1044,(R Z5557 u107 107),Z1044,Z1044⟩,⟨Z2256,(R (R Z7810 u104 104) u116 116),Z2256,Z2256⟩,Z3696,(R (R (R Z4919 u20 20) u78 78) u84 84)⟩,⟨⟨(R u121 Z1274 121),(R Z5766 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2674,(R (R Z4020 u76 76) u109 109),(R (R (R Z5065 u20 20) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5096 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1389,(R Z5826 u109 109),Z1389,Z1389⟩,(R Z2771 u125 125),(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z5227 u109 109),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1752,(R (R Z6874 u104 104) u108 108),Z1752,Z1752⟩,(R u57 Z3033 57),(R Z4484 u109 109)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5419,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7333,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3501,(R (R (R Z4790 u76 76) u90 90) u107 107)⟩,⟨⟨Z1103,Z5667,Z1103,Z1103⟩,Z2556,Z3780,(R Z4962 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5134 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6030,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2851 u63 63),(R (R Z4179 u20 20) u84 84)⟩,⟨⟨(R u1 Z398 1),(R Z5281 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1794,(R Z6899 u116 116),Z1794,Z1794⟩,(R u126 Z3204 126),(R Z4612 u107 107)⟩,⟨⟨(R u65 Z856 65),(R (R Z5473 u107 107) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2083,(R Z7603 u116 116),Z2083,Z2083⟩,Z3566,(R Z4849 u76 76)⟩,⟨⟨(R u7 Z1137 7),Z5694,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2611,Z3835,(R Z5009 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u127 (R u96 Z1588 96) 127),(R Z6442 u116 116),(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,(R u64 Z2895 64),(R Z4256 u90 90)⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z5330 u90 90),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1830,(R (R Z7032 u108 108) u116 116),Z1830,Z1830⟩,Z3351,(R (R Z4734 u76 76) u78 78)⟩,⟨⟨(R Z940 u20 20),Z5528,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2188 u108 108) u110 110),(R (R Z7759 u104 104) u108 108),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3642,(R Z4894 u76 76)⟩,⟨⟨(R u71 Z1175 71),Z5744,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2659,(R (R Z3976 u76 76) u78 78),(R Z5042 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z5196 u90 90),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u65 Z1695 65),Z6713,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2953 121),Z4360⟩,⟨⟨Z556,(R (R Z5373 u90 90) u107 107),Z556,Z556⟩,⟨Z1873,Z7131,Z1873,Z1873⟩,Z3425,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109)⟩,⟨⟨Z1058,Z5573,Z1058,Z1058⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z7825 u104 104) u116 116),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3712,(R Z4927 u78 78)⟩,⟨⟨(R u121 Z1280 121),Z5783,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2683,(R Z4056 u78 78),(R (R Z5070 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5100 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1393,(R Z5833 u109 109),Z1393,Z1393⟩,(R u126 Z2807 126),(R (R Z4131 u20 20) u84 84)⟩,⟨⟨(R u7 Z306 7),Z5248,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1757,Z6885,Z1757,Z1757⟩,(R u121 Z3048 121),Z4508⟩,⟨⟨(R u7 Z722 7),Z5443,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7375 u116 116),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3519,(R Z4803 u76 76)⟩,⟨⟨Z1115,(R (R Z5672 u107 107) u109 109),Z1115,Z1115⟩,Z2576,Z3800,(R Z4969 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5142 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1496 u125 125),Z6106,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u127 Z2856 127),(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R u65 Z422 65),Z5300,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6919,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R u127 (R u111 Z3254 111) 127),(R Z4639 u109 109)⟩,⟨⟨Z882,(R Z5486 u109 109),Z882,Z882⟩,⟨(R u57 Z2097 57),(R Z7650 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3572,(R Z4862 u76 76)⟩,⟨⟨(R u7 Z1146 7),Z5699,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2620,Z3841,(R Z5015 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u96 (R u80 Z1635 80) 96),(R Z6518 u108 108),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,(R (R Z2926 u116 116) u128 128),(R (R Z4280 u90 90) u107 107)⟩,⟨⟨Z503,(R Z5337 u90 90),Z503,Z503⟩,⟨Z1834,(R Z7049 u108 108),Z1834,Z1834⟩,Z3357,(R (R Z4745 u76 76) u78 78)⟩,⟨⟨Z961,Z5539,Z961,Z961⟩,⟨Z2213,(R Z7768 u116 116),Z2213,Z2213⟩,Z3663,(R Z4901 u76 76)⟩,⟨⟨Z1212,Z5750,Z1212,Z1212⟩,(R Z2663 u116 116),(R (R Z3988 u76 76) u90 90),(R Z5051 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5200 u90 90) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z1704 65),Z6754,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2961 121),Z4380⟩,⟨⟨Z566,(R Z5380 u90 90),Z566,Z566⟩,⟨Z1894,(R (R Z7163 u104 104) u108 108),Z1894,Z1894⟩,Z3437,(R (R (R Z4765 u20 20) u76 76) u84 84)⟩,⟨⟨Z1072,Z5582,Z1072,Z1072⟩,Z2507,Z3718,(R (R Z4937 u78 78) u90 90)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),(R (R Z5793 u107 107) u109 109),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R (R Z2740 u54 54) u61 61),(R Z4074 u78 78),(R (R (R Z5076 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1349,(R Z5807 u107 107),Z1349,Z1349⟩,Z2755,(R (R Z4091 u78 78) u109 109)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5210,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1729,Z6856,Z1729,Z1729⟩,(R u126 (R u121 Z2996 121) 126),Z4411⟩,⟨⟨Z620,(R (R Z5388 u90 90) u107 107),Z620,Z620⟩,⟨(R (R Z1923 u103 103) u109 109),(R Z7234 u108 108),(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,Z3451,(R (R Z4775 u76 76) u107 107)⟩,⟨⟨Z1077,Z5658,Z1077,Z1077⟩,(R u121 Z2538 121),Z3739,(R (R Z4946 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5113 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1410,Z5858,Z1410,Z1410⟩,(R u126 Z2816 126),(R (R (R Z4160 u20 20) u84 84) u109 109)⟩,⟨⟨(R u7 Z335 7),Z5256,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1762,Z6891,Z1762,Z1762⟩,(R u64 Z3088 64),Z4547⟩,⟨⟨(R u65 Z843 65),Z5451,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1987 7),(R Z7510 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3533,(R (R Z4817 u76 76) u107 107)⟩,⟨⟨Z1125,(R Z5678 u107 107),Z1125,Z1125⟩,Z2592,Z3808,(R (R Z4993 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5152 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z6162 u116 116),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,(R Z2874 u103 103),(R Z4220 u107 107)⟩,⟨⟨(R u65 Z431 65),(R Z5315 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1823,(R Z6957 u116 116),Z1823,Z1823⟩,Z3318,Z4684⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5506,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7737 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3594,(R (R (R Z4868 u76 76) u107 107) u109 109)⟩,⟨⟨(R u71 Z1163 71),(R Z5708 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2634,Z3861,(R (R (R Z5021 u78 78) u107 107) u109 109)⟩⟩,⟨⟨⟨Z163,(R (R Z5183 u20 20) u84 84),Z163,Z163⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z6634 u104 104),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,(R u57 Z2941 57),(R Z4303 u90 90)⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z5355 u90 90) u109 109),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1848,Z7083,Z1848,Z1848⟩,Z3378,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90)⟩,⟨⟨Z969,(R Z5553 u107 107),Z969,Z969⟩,⟨Z2250,(R Z7803 u104 104),Z2250,Z2250⟩,Z3679,(R (R (R Z4915 u20 20) u78 78) u84 84)⟩,⟨⟨(R u57 Z1239 57),(R Z5759 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2669,(R Z4011 u76 76),(R (R Z5062 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1372,(R Z5812 u107 107),Z1372,Z1372⟩,(R Z2767 u125 125),(R Z4112 u78 78)⟩,⟨⟨Z269,Z5220,Z269,Z269⟩,⟨Z1746,(R Z6864 u104 104),Z1746,Z1746⟩,(R u57 Z3021 57),Z4474⟩,⟨⟨Z657,(R Z5405 u90 90),Z657,Z657⟩,⟨Z1937,(R (R Z7288 u108 108) u116 116),Z1937,Z1937⟩,Z3495,(R (R Z4785 u76 76) u90 90)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5663 u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u121 Z2547 121),Z3775,(R Z4954 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5130 u20 20) u84 84) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1459,Z5986,Z1459,Z1459⟩,Z2826,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R u7 Z341 7),Z5274,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1773,Z6895,Z1773,Z1773⟩,(R (R Z3119 u116 116) u128 128),Z4584⟩,⟨⟨(R u65 Z851 65),(R Z5464 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2052 u48 48),(R (R Z7562 u108 108) u116 116),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3551,(R Z4843 u76 76)⟩,⟨⟨Z1129,(R Z5684 u109 109),Z1129,Z1129⟩,(R Z2607 u116 116),Z3825,(R Z4998 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z1580 96),Z6402,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u64 Z2886 64),Z4243⟩,⟨⟨Z453,(R Z5325 u90 90),Z453,Z453⟩,⟨Z1827,(R Z6988 u108 108),Z1827,Z1827⟩,Z3337,Z4715⟩,⟨⟨(R Z915 u90 90),(R Z5524 u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7752 u116 116),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3610,(R (R Z4873 u76 76) u107 107)⟩,⟨⟨(R u71 Z1171 71),(R Z5729 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2656,Z3868,(R (R Z5027 u78 78) u107 107)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5188 u20 20) u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u65 Z1689 65),(R (R Z6682 u104 104) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4328⟩,⟨⟨Z550,(R Z5367 u90 90),Z550,Z550⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z7114 u108 108),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,Z3388,(R (R (R Z4757 u20 20) u76 76) u84 84)⟩,⟨⟨Z1049,(R Z5560 u109 109),Z1049,Z1049⟩,⟨Z2257,(R (R Z7813 u108 108) u116 116),Z2257,Z2257⟩,Z3707,(R (R Z4921 u78 78) u90 90)⟩,⟨⟨(R u121 Z1276 121),Z5777,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2677,(R Z4036 u76 76),(R (R Z5067 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5097 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1390,(R Z5828 u109 109),Z1390,Z1390⟩,(R u126 Z2800 126),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z296 u72 72),Z5231,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1753,(R (R Z6876 u104 104) u116 116),Z1753,Z1753⟩,(R u57 Z3034 57),Z4500⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5421,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1957,(R Z7341 u116 116),Z1957,Z1957⟩,Z3503,(R (R Z4793 u76 76) u90 90)⟩,⟨⟨Z1108,Z5668,Z1108,Z1108⟩,Z2560,Z3782,(R Z4963 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5135 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6058,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2852,(R (R Z4180 u20 20) u84 84)⟩,⟨⟨(R u65 Z415 65),(R Z5282 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1813 u103 103) u107 107),Z6900,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,(R u126 Z3206 126),(R Z4627 u109 109)⟩,⟨⟨Z859,(R Z5478 u107 107),Z859,Z859⟩,⟨(R u57 Z2086 57),(R Z7610 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3568,(R (R Z4850 u76 76) u107 107)⟩,⟨⟨(R u7 Z1139 7),Z5695,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2612 u116 116),Z3837,(R Z5010 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u127 Z1592 127),Z6450,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2897,(R Z4266 u90 90)⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z5331 u90 90) u107 107),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1831,Z7037,Z1831,Z1831⟩,Z3352,(R (R Z4736 u76 76) u78 78)⟩,⟨⟨(R Z942 u20 20),Z5529,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2198,(R (R Z7761 u104 104) u116 116),Z2198,Z2198⟩,Z3647,(R Z4895 u76 76)⟩,⟨⟨(R (R Z1203 u20 20) u32 32),Z5745,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R Z2660 u116 116),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z5044 u78 78)⟩⟩,⟨⟨⟨Z194,(R Z5197 u90 90),Z194,Z194⟩,⟨(R u65 Z1698 65),Z6731,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2955 121),Z4364⟩,⟨⟨Z560,(R (R Z5374 u90 90) u109 109),Z560,Z560⟩,⟨Z1879,(R Z7133 u108 108),Z1879,Z1879⟩,Z3427,(R (R (R Z4762 u20 20) u76 76) u84 84)⟩,⟨⟨Z1064,Z5574,Z1064,Z1064⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R Z7828 u108 108) u116 116),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3713,(R Z4933 u78 78)⟩,⟨⟨(R Z1282 u90 90),Z5786,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R Z2689 u20 20),(R (R Z4060 u78 78) u90 90),(R (R Z5071 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5103 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1394,(R Z5835 u109 109),Z1394,Z1394⟩,(R u126 Z2809 126),(R (R Z4132 u20 20) u84 84)⟩,⟨⟨(R u7 Z316 7),(R Z5249 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1758,Z6887,Z1758,Z1758⟩,(R u127 (R u121 Z3055 121) 127),Z4539⟩,⟨⟨Z811,Z5444,Z811,Z811⟩,⟨(R Z1975 u110 110),(R Z7386 u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3524,(R (R Z4804 u76 76) u107 107)⟩,⟨⟨Z1118,(R Z5674 u107 107),Z1118,Z1118⟩,(R (R Z2581 u54 54) u58 58),Z3801,(R (R Z4970 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5143 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1497 u125 125),Z6114,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u127 Z2860 127),Z4196⟩,⟨⟨(R u65 Z424 65),Z5303,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1818,Z6920,Z1818,Z1818⟩,(R u127 (R u111 Z3256 111) 127),(R Z4640 u109 109)⟩,⟨⟨Z883,Z5494,Z883,Z883⟩,⟨(R u57 Z2099 57),Z7661,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3579,(R Z4863 u76 76)⟩,⟨⟨(R u7 Z1148 7),Z5700,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2623,Z3854,(R Z5016 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5178 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z6526 u116 116),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,(R (R Z2928 u104 104) u128 128),(R (R Z4284 u90 90) u109 109)⟩,⟨⟨Z512,(R Z5338 u90 90),Z512,Z512⟩,⟨Z1835,Z7055,Z1835,Z1835⟩,Z3372,(R (R Z4747 u76 76) u78 78)⟩,⟨⟨(R Z964 u84 84),Z5540,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2215 u47 47),(R Z7774 u116 116),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3665,(R (R (R Z4904 u20 20) u78 78) u84 84)⟩,⟨⟨(R u96 Z1217 96),(R (R Z5753 u107 107) u109 109),(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R Z2664 u116 116),(R Z3996 u76 76),(R (R (R Z5057 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5202 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1712,(R Z6760 u108 108),Z1712,Z1712⟩,(R u121 Z2962 121),Z4384⟩,⟨⟨(R Z569 u16 16),(R (R (R Z5382 u90 90) u107 107) u109 109),(R Z569 u16 16),(R Z569 u16 16)⟩,⟨Z1903,(R (R Z7168 u108 108) u116 116),Z1903,Z1903⟩,Z3439,(R (R (R Z4766 u20 20) u76 76) u84 84)⟩,⟨⟨Z1073,Z5653,Z1073,Z1073⟩,(R u57 Z2509 57),Z3733,(R (R Z4938 u78 78) u90 90)⟩,⟨⟨(R (R Z1314 u30 30) u58 58),(R (R Z5794 u107 107) u109 109),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R (R Z2741 u54 54) u61 61),(R Z4076 u78 78),(R (R (R Z5077 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1358,(R Z5808 u107 107),Z1358,Z1358⟩,Z2758,(R Z4107 u78 78)⟩,⟨⟨Z247,Z5212,Z247,Z247⟩,⟨Z1740,(R Z6858 u104 104),Z1740,Z1740⟩,(R u126 (R u121 Z2997 121) 126),Z4416⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z5391 u90 90) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1924,(R Z7253 u108 108),Z1924,Z1924⟩,Z3454,(R Z4780 u76 76)⟩,⟨⟨Z1079,Z5659,Z1079,Z1079⟩,(R u121 Z2541 121),Z3741,(R (R Z4949 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5127 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1427 96),Z5860,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u126 Z2818 126),(R (R Z4167 u20 20) u84 84)⟩,⟨⟨(R u7 Z337 7),Z5266,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1763,Z6892,Z1763,Z1763⟩,(R u64 Z3089 64),Z4548⟩,⟨⟨(R u65 Z845 65),Z5452,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1990 7),(R Z7518 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3534,(R Z4822 u76 76)⟩,⟨⟨Z1126,(R Z5681 u109 109),Z1126,Z1126⟩,Z2593,Z3809,(R (R Z4994 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5154 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1553,Z6358,Z1553,Z1553⟩,Z2878,(R Z4223 u109 109)⟩,⟨⟨Z436,(R (R Z5318 u90 90) u107 107),Z436,Z436⟩,⟨Z1824,Z6976,Z1824,Z1824⟩,Z3321,Z4700⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5521,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7739 u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3595,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨(R u71 Z1165 71),Z5714,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2651,Z3862,(R (R Z5023 u78 78) u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5184 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z6646 u116 116),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,(R u57 Z2945 57),(R Z4304 u90 90)⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z5358 u90 90),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z7103 u108 108),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,Z3382,(R (R (R Z4753 u20 20) u76 76) u84 84)⟩,⟨⟨Z1023,(R Z5555 u107 107),Z1023,Z1023⟩,⟨Z2251,(R Z7806 u116 116),Z2251,Z2251⟩,Z3690,(R (R (R Z4916 u20 20) u78 78) u84 84)⟩,⟨⟨(R u57 Z1242 57),(R Z5762 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2671,(R Z4012 u76 76),(R (R Z5063 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5088 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1377,(R Z5814 u107 107),Z1377,Z1377⟩,(R Z2769 u125 125),(R Z4116 u78 78)⟩,⟨⟨Z270,Z5223,Z270,Z270⟩,⟨Z1749,(R Z6865 u108 108),Z1749,Z1749⟩,(R u57 Z3022 57),(R Z4478 u107 107)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5409 u90 90),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7308,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3498,(R (R Z4787 u76 76) u90 90)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5664 u109 109),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u121 Z2548 121),Z3776,(R Z4956 u78 78)⟩⟩,⟨⟨⟨Z35,(R (R Z5132 u20 20) u84 84),Z35,Z35⟩,⟨Z1461,(R Z6010 u104 104),Z1461,Z1461⟩,(R Z2847 u63 63),(R (R Z4172 u20 20) u84 84)⟩,⟨⟨(R u7 Z344 7),Z5275,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1787,(R Z6896 u104 104),Z1787,Z1787⟩,(R (R Z3120 u108 108) u128 128),(R (R Z4592 u107 107) u109 109)⟩,⟨⟨(R u65 Z853 65),Z5470,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2053,(R Z7593 u108 108),Z2053,Z2053⟩,Z3563,(R Z4846 u76 76)⟩,⟨⟨(R u7 Z1132 7),(R Z5685 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2608 u116 116),Z3830,(R Z4999 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u127 (R u96 Z1583 96) 127),Z6406,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,(R u64 Z2887 64),Z4247⟩,⟨⟨Z456,(R Z5328 u90 90),Z456,Z456⟩,⟨Z1828,(R Z6990 u116 116),Z1828,Z1828⟩,Z3339,Z4716⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5526,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z7755 u108 108),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3613,(R (R Z4874 u76 76) u107 107)⟩,⟨⟨(R u71 Z1172 71),(R Z5730 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2657,Z3875,(R (R Z5030 u78 78) u109 109)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5190 u20 20) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u65 Z1692 65),(R Z6686 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2949 121),(R Z4340 u109 109)⟩,⟨⟨Z554,(R Z5370 u90 90),Z554,Z554⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z7124 u108 108),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,Z3390,(R (R (R Z4758 u20 20) u76 76) u84 84)⟩,⟨⟨Z1051,(R Z5564 u109 109),Z1051,Z1051⟩,⟨Z2258,(R Z7817 u116 116),Z2258,Z2258⟩,Z3708,(R Z4922 u78 78)⟩,⟨⟨(R u121 Z1277 121),Z5780,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2678,(R Z4040 u76 76),(R (R Z5068 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5098 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1391,(R Z5829 u109 109),Z1391,Z1391⟩,(R u126 Z2803 126),(R (R (R Z4128 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z5232,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1754,(R (R Z6879 u108 108) u116 116),Z1754,Z1754⟩,(R u127 (R u121 Z3045 121) 127),Z4502⟩,⟨⟨(R u7 Z716 7),Z5428,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z7358 u108 108),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,Z3505,(R (R Z4796 u76 76) u90 90)⟩,⟨⟨Z1112,Z5669,Z1112,Z1112⟩,Z2563,Z3783,(R Z4964 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5136 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6082 u104 104),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u127 Z2853 127),(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R u65 Z418 65),(R Z5283 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1815 u107 107),Z6901,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u126 Z3208 126),(R Z4635 u109 109)⟩,⟨⟨Z864,(R Z5479 u107 107),Z864,Z864⟩,⟨(R u57 Z2089 57),(R Z7639 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3569,(R (R Z4859 u76 76) u107 107)⟩,⟨⟨(R u7 Z1141 7),Z5696,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2613,Z3839,(R (R Z5012 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u127 Z1594 127),Z6502,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u64 Z2898 64),(R Z4268 u90 90)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5332 u90 90) u109 109),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1832,Z7041,Z1832,Z1832⟩,Z3353,(R (R Z4737 u76 76) u78 78)⟩,⟨⟨Z943,Z5530,Z943,Z943⟩,⟨(R Z2210 u47 47),(R (R Z7764 u108 108) u116 116),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3649,(R Z4896 u76 76)⟩,⟨⟨(R (R Z1207 u20 20) u32 32),Z5747,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,(R Z2661 u116 116),(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z5047 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5198 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z1700 65),Z6738,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2956 121),Z4374⟩,⟨⟨Z561,(R Z5376 u90 90),Z561,Z561⟩,⟨Z1885,(R Z7135 u116 116),Z1885,Z1885⟩,Z3428,(R (R (R Z4763 u20 20) u76 76) u84 84)⟩,⟨⟨Z1067,Z5578,Z1067,Z1067⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z7844 u104 104) u108 108) u116 116),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3715,(R Z4934 u78 78)⟩,⟨⟨(R (R Z1310 u30 30) u58 58),(R (R Z5790 u107 107) u109 109),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2719,(R Z4064 u78 78),(R (R (R Z5073 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5109 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1397,Z5854,Z1397,Z1397⟩,(R u126 Z2812 126),(R (R Z4136 u20 20) u84 84)⟩,⟨⟨(R u7 Z317 7),(R Z5250 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1759,Z6888,Z1759,Z1759⟩,(R u127 (R u121 Z3057 121) 127),Z4543⟩,⟨⟨(R u1 Z814 1),(R Z5445 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z7390 u104 104) u116 116),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3527,(R Z4810 u76 76)⟩,⟨⟨Z1119,(R Z5675 u107 107),Z1119,Z1119⟩,(R (R Z2582 u54 54) u58 58),Z3803,(R Z4976 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5145 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1498 u125 125),Z6126,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u127 Z2862 127),Z4206⟩,⟨⟨(R u65 Z427 65),Z5307,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1819,Z6922,Z1819,Z1819⟩,(R u127 (R u111 Z3257 111) 127),(R Z4644 u109 109)⟩,⟨⟨(R Z887 u20 20),Z5496,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u121 Z2117 121),(R Z7665 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3589,(R Z4864 u76 76)⟩,⟨⟨(R u7 Z1149 7),Z5702,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2629,Z3858,(R Z5017 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5179 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z6562 u116 116),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z4292 u90 90)⟩,⟨⟨Z514,(R Z5352 u90 90),Z514,Z514⟩,⟨Z1836,Z7058,Z1836,Z1836⟩,Z3373,(R (R Z4748 u76 76) u78 78)⟩,⟨⟨(R Z966 u84 84),(R Z5542 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2244,(R (R Z7792 u108 108) u116 116),Z2244,Z2244⟩,Z3671,(R (R (R (R Z4905 u20 20) u78 78) u84 84) u90 90)⟩,⟨⟨(R u96 Z1223 96),(R Z5755 u107 107),(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2665,(R Z4002 u76 76),(R (R Z5058 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5205 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1723,(R Z6825 u108 108),Z1723,Z1723⟩,(R u121 Z2963 121),(R Z4388 u107 107)⟩,⟨⟨(R Z572 u16 16),(R (R Z5384 u90 90) u107 107),(R Z572 u16 16),(R Z572 u16 16)⟩,⟨(R (R Z1919 u103 103) u109 109),Z7176,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,Z3443,(R (R Z4768 u76 76) u90 90)⟩,⟨⟨Z1074,(R Z5654 u107 107),Z1074,Z1074⟩,(R u57 Z2512 57),Z3735,(R (R Z4940 u78 78) u90 90)⟩,⟨⟨Z1341,(R Z5802 u107 107),Z1341,Z1341⟩,(R (R Z2743 u54 54) u61 61),(R Z4083 u78 78),(R (R (R Z5078 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1364,(R Z5809 u107 107),Z1364,Z1364⟩,Z2761,(R Z4108 u78 78)⟩,⟨⟨Z267,(R Z5214 u109 109),Z267,Z267⟩,⟨Z1741,(R Z6859 u108 108),Z1741,Z1741⟩,Z3018,Z4470⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z5394 u90 90) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1925,(R Z7255 u116 116),Z1925,Z1925⟩,Z3456,(R Z4781 u76 76)⟩,⟨⟨Z1082,Z5660,Z1082,Z1082⟩,(R u121 Z2542 121),Z3756,(R (R Z4950 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5128 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5866,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2821,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R u7 Z338 7),(R Z5268 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1764,Z6893,Z1764,Z1764⟩,(R Z3095 u58 58),Z4579⟩,⟨⟨(R u65 Z847 65),Z5461,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1993 7),(R Z7520 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3545,(R Z4839 u76 76)⟩,⟨⟨Z1127,(R Z5682 u109 109),Z1127,Z1127⟩,Z2596,Z3823,(R Z4996 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5155 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z6382 u104 104),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,Z2884,(R Z4224 u109 109)⟩,⟨⟨Z440,(R Z5321 u90 90),Z440,Z440⟩,⟨Z1825,(R Z6978 u108 108),Z1825,Z1825⟩,Z3326,Z4711⟩,⟨⟨(R Z913 u84 84),Z5522,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7746 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3596,(R (R Z4871 u76 76) u107 107)⟩,⟨⟨(R u71 Z1167 71),Z5715,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2652,Z3864,(R (R Z5025 u78 78) u107 107)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5185 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1659,(R Z6654 u104 104),Z1659,Z1659⟩,(R u57 Z2946 57),Z4316⟩,⟨⟨Z548,(R Z5360 u90 90),Z548,Z548⟩,⟨(R (R Z1867 u104 104) u116 116),Z7107,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z3385,(R (R (R Z4754 u20 20) u76 76) u84 84)⟩,⟨⟨Z1032,(R Z5556 u107 107),Z1032,Z1032⟩,⟨Z2252,(R (R Z7808 u104 104) u108 108),Z2252,Z2252⟩,Z3691,(R (R (R Z4918 u20 20) u78 78) u84 84)⟩,⟨⟨(R u57 Z1248 57),(R Z5765 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2672,(R (R Z4016 u76 76) u107 107),(R (R (R Z5064 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5090 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1388,(R Z5825 u109 109),Z1388,Z1388⟩,(R Z2770 u125 125),(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z5224,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1750,(R Z6867 u116 116),Z1750,Z1750⟩,(R u57 Z3032 57),(R Z4480 u107 107)⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5415 u90 90),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7320,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3500,(R (R Z4789 u76 76) u90 90)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5666,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u121 Z2550 121),Z3778,(R (R Z4957 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5133 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1464,(R Z6022 u116 116),Z1464,Z1464⟩,(R Z2850 u63 63),(R (R Z4176 u20 20) u84 84)⟩,⟨⟨Z387,(R Z5280 u107 107),Z387,Z387⟩,⟨Z1788,(R Z6897 u108 108),Z1788,Z1788⟩,(R (R Z3121 u108 108) u116 116),(R Z4610 u107 107)⟩,⟨⟨(R u65 Z854 65),Z5471,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2055 u48 48),(R Z7595 u116 116),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3564,(R Z4847 u76 76)⟩,⟨⟨(R u7 Z1135 7),Z5693,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2610 u116 116),Z3833,(R Z5000 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5162 u20 20) u84 84) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u127 (R u96 Z1586 96) 127),(R Z6430 u104 104),(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,Z2888,Z4248⟩,⟨⟨Z459,(R Z5329 u90 90),Z459,Z459⟩,⟨Z1829,(R Z6999 u116 116),Z1829,Z1829⟩,Z3341,(R (R (R (R Z4733 u20 20) u76 76) u78 78) u84 84)⟩,⟨⟨(R Z938 u20 20),Z5527,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2187 u110 110),(R Z7757 u116 116),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3620,(R Z4891 u76 76)⟩,⟨⟨(R u71 Z1174 71),Z5741,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2658,Z3881,(R (R Z5033 u78 78) u109 109)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z5194 u90 90),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u65 Z1694 65),(R Z6710 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2951 121),Z4356⟩,⟨⟨Z555,(R Z5371 u90 90),Z555,Z555⟩,⟨Z1871,Z7128,Z1871,Z1871⟩,Z3422,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107)⟩,⟨⟨Z1054,Z5572,Z1054,Z1054⟩,⟨Z2262,(R (R Z7823 u104 104) u108 108),Z2262,Z2262⟩,Z3710,(R Z4925 u78 78)⟩,⟨⟨(R u121 Z1279 121),Z5781,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2680,(R (R (R Z4052 u20 20) u78 78) u84 84),(R (R Z5069 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5099 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1392,(R Z5832 u109 109),Z1392,Z1392⟩,(R u126 Z2806 126),(R (R Z4130 u20 20) u84 84)⟩,⟨⟨(R u7 Z304 7),Z5247,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1755,Z6884,Z1755,Z1755⟩,(R u121 Z3046 121),Z4504⟩,⟨⟨(R u7 Z719 7),Z5429,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z7360 u116 116),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3506,(R (R Z4797 u76 76) u90 90)⟩,⟨⟨Z1114,Z5670,Z1114,Z1114⟩,Z2570,Z3786,(R Z4967 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5138 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1495 u125 125),(R Z6094 u116 116),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2855,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R u65 Z421 65),(R Z5290 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1816 u103 103) u107 107),Z6918,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z4636 u109 109)⟩,⟨⟨Z871,(R Z5482 u109 109),Z871,Z871⟩,⟨(R u57 Z2095 57),(R Z7641 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3570,(R (R Z4860 u76 76) u109 109)⟩,⟨⟨(R u7 Z1145 7),Z5698,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2618,Z3840,(R (R Z5013 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5169 u20 20) u84 84) u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u127 Z1597 127),(R Z6514 u104 104),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z4276 u90 90)⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z5334 u90 90),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1833,Z7043,Z1833,Z1833⟩,Z3355,(R (R Z4739 u76 76) u78 78)⟩,⟨⟨Z958,Z5536,Z958,Z958⟩,⟨(R Z2212 u47 47),(R Z7765 u108 108),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3651,(R Z4898 u76 76)⟩,⟨⟨(R u96 Z1210 96),Z5748,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R Z2662 u116 116),(R Z3984 u76 76),(R Z5048 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5199 u90 90) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z1703 65),(R Z6744 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2957 121),Z4376⟩,⟨⟨Z562,(R Z5379 u90 90),Z562,Z562⟩,⟨Z1893,(R Z7141 u108 108),Z1893,Z1893⟩,Z3433,(R (R (R Z4764 u20 20) u76 76) u84 84)⟩,⟨⟨Z1070,Z5581,Z1070,Z1070⟩,(R (R Z2320 u46 46) u61 61),Z3716,(R Z4935 u78 78)⟩,⟨⟨(R (R Z1311 u30 30) u58 58),(R (R Z5791 u107 107) u109 109),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2735,(R Z4068 u78 78),(R (R (R Z5074 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5110 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1398,Z5855,Z1398,Z1398⟩,(R u126 Z2813 126),(R (R Z4147 u20 20) u84 84)⟩,⟨⟨(R u71 Z325 71),Z5253,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1760,Z6889,Z1760,Z1760⟩,(R u121 Z3059 121),Z4544⟩,⟨⟨(R u1 Z823 1),(R Z5446 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1981 7),(R (R Z7393 u108 108) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3530,(R Z4811 u76 76)⟩,⟨⟨Z1123,(R Z5676 u107 107),Z1123,Z1123⟩,(R (R Z2585 u54 54) u58 58),Z3805,(R Z4991 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5146 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6130,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,(R u127 Z2866 127),Z4208⟩,⟨⟨(R u65 Z428 65),Z5308,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1821,Z6926,Z1821,Z1821⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z4679⟩,⟨⟨Z897,Z5497,Z897,Z897⟩,⟨(R u121 Z2119 121),(R (R Z7683 u108 108) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3591,(R Z4865 u76 76)⟩,⟨⟨(R u71 Z1158 71),Z5703,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2630,Z3859,(R Z5018 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5180 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z6610 u104 104),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z4296 u90 90)⟩,⟨⟨Z519,(R Z5353 u90 90),Z519,Z519⟩,⟨Z1837,Z7062,Z1837,Z1837⟩,Z3375,(R (R Z4749 u76 76) u78 78)⟩,⟨⟨(R Z967 u84 84),Z5548,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2245,(R Z7799 u108 108),Z2245,Z2245⟩,Z3675,(R (R (R Z4909 u20 20) u78 78) u84 84)⟩,⟨⟨(R (R Z1231 u72 72) u84 84),(R Z5756 u107 107),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,Z2667,(R Z4004 u76 76),(R (R Z5059 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5206 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1724,(R Z6844 u108 108),Z1724,Z1724⟩,(R (R u121 Z2964 121) u125 125),(R Z4392 u109 109)⟩,⟨⟨Z599,(R (R Z5385 u90 90) u107 107),Z599,Z599⟩,⟨(R (R Z1921 u103 103) u109 109),Z7178,(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,Z3446,(R Z4772 u76 76)⟩,⟨⟨Z1075,(R Z5655 u109 109),Z1075,Z1075⟩,(R u57 Z2518 57),Z3737,(R (R Z4942 u78 78) u90 90)⟩,⟨⟨Z1346,(R Z5804 u107 107),Z1346,Z1346⟩,(R (R Z2744 u54 54) u61 61),(R Z4084 u78 78),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17512 ok17512)
