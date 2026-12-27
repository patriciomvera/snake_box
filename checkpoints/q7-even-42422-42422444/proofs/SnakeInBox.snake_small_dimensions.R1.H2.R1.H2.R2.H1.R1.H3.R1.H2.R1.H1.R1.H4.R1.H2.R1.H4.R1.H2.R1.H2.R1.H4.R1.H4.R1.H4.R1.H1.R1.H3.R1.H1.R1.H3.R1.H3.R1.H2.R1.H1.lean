import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s29555 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 57349) (lf 57349)) (node (lf 11476983971) (lf 8412670146501176623132) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 1103512759717183496) (lf 15235326147) (lf 15235326147)) (node (lf 12913288357382309134366) (lf 792724800862027814) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 79791760605869319544422404) (lf 3490139) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10994466657705893576714) (lf 126452293746728) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119311039013001) (lf 1103496270263746616) (lf 119311039013001) (lf 119311039013001)) (node (lf 57731273498665) (lf 118754235842630) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14026940557) (lf 98965107179572) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446957) (lf 1053941276905127988) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027448523) (lf 6494019600652427411464) (lf 14027448523) (lf 14027448523)) (lf 1080995317913796814)) (node (node (lf 48929945346057) (lf 954863182198259736) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651826838) (lf 1080973870188331080) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 6789077440436839301140) (lf 65426780905495) (lf 65426780905495)) (lf 1941693))) (node (node (node (lf 1335429) (lf 3375413) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 94566456066088) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311491) (lf 1103475377126588436) (lf 125907840311491) (lf 125907840311491)) (node (lf 1810649) (lf 1071947978162110502) (lf 1810649) (lf 1810649))) (node (node (lf 42334217805837) (lf 3342697) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 981879282807078956) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314800843) (lf 1103496271471706186) (lf 129207314800843) (lf 129207314800843)) (lf 66527500509225)) (node (node (lf 12013723795) (lf 1035945571099918422) (lf 12013723795) (lf 12013723795)) (node (lf 1482931) (lf 100064014827574) (lf 1482931) (lf 1482931)) (node (lf 16174948559) (lf 7969876220142187741192) (lf 16174948559) (lf 16174948559)) (lf 132507124990160)) (node (node (lf 14698111123) (lf 963886874261880856) (lf 14698111123) (lf 14698111123)) (node (lf 31339638497305) (lf 963886876543598676) (lf 31339638497305) (lf 31339638497305)) (node (lf 48934106603545) (lf 7674755343157132083220) (lf 48934106603545) (lf 48934106603545)) (lf 3252619))) (node (node (node (lf 4630585349) (lf 3227975) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 125351036977192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 1103483074781839396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 972874283515314224) (lf 1876069) (lf 1876069))) (node (node (lf 647185) (lf 3375481) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 1053936878858616876) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301387) (lf 5534689829625983565832) (lf 121510062301387) (lf 121510062301387)) (lf 1071986469458690250)) (node (node (lf 117110136283283) (lf 900805692213133336) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447573) (lf 117655797940288) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698586323) (lf 999873891047030792) (lf 14698586323) (lf 14698586323)) (lf 2023651)) (node (node (lf 14832345229) (lf 128650914381848) (lf 14832345229) (lf 14832345229)) (node (lf 12819259563) (lf 117656200872022) (lf 12819259563) (lf 12819259563)) (node (lf 119311374647496) (lf 7969732114849716273178) (lf 119311374647496) (lf 119311374647496)) (lf 3326221))) (node (node (node (lf 13221798021) (lf 3244369) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999399) (lf 963886874261880872) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745223) (lf 134701583482922) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029942616135) (lf 972881980096708670) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433735) (lf 119855827861528) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 7822320306140008218676) (lf 7449468967) (lf 7449468967)) (node (lf 8117504253868195217548) (lf 6125057697579801018376) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129856929895)) (node (node (lf 84023517438318590189256710) (lf 8456044568) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091735) (lf 8456699968) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311307530437) (lf 666609717644263436) (lf 119311307530437) (lf 119311307530437)) (lf 8523800631)) (node (node (lf 12819095703) (lf 7379508363183486566428) (lf 12819095703) (lf 12819095703)) (node (lf 69823350956087) (lf 1080992561483350122) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810651) (lf 7453313358275015016484) (lf 1810651) (lf 1810651)) (lf 3162395)))) (node (node (node (node (lf 548869) (lf 3162411) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 963856090620674076) (lf 15235113123) (lf 15235113123)) (node (lf 46734412161093) (lf 1103475376589717516) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038159) (lf 7453313359374526644262) (lf 14967038159) (lf 14967038159))) (node (node (lf 900799099506311300) (lf 3318163) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745468587) (lf 8456699944) (lf 11745468587) (lf 11745468587)) (node (lf 118760746287240) (lf 1103512762938409016) (lf 118760746287240) (lf 118760746287240)) (node (lf 66527500755017) (lf 999917871512141912) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1450129) (lf 9329115200) (lf 1450129) (lf 1450129)) (node (lf 132503030849709) (lf 918834384642506806) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714443) (lf 792708305905909768) (lf 16040714443) (lf 16040714443)) (lf 1080995317645164718)) (node (node (lf 48932092846101) (lf 116553870213144) (lf 48932092846101) (lf 48932092846101)) (node (lf 31339772813353) (lf 954875279242330188) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415255) (lf 7231862348601457147924) (lf 135804250415255) (lf 135804250415255)) (lf 69826438225983))) (node (node (node (lf 1597575) (lf 3506485) (lf 1597575) (lf 1597575)) (node (lf 810742502000967812) (lf 954862082686615592) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 112713432342661) (lf 1103496267847827476) (lf 112713432342661) (lf 112713432342661)) (node (lf 1859683) (lf 7969822195638356869162) (lf 1859683) (lf 1859683))) (node (node (lf 81000834017453136196747268) (lf 3457387) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318390292645) (lf 94566456229932) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634058124478226456714) (lf 134704133898320) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1925227)) (node (node (lf 7748434236364146507923) (lf 125353386246244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 109959216431168) (lf 12282388643) (lf 12282388643)) (node (lf 14027432081) (lf 936823494653034504) (lf 14027432081) (lf 14027432081)) (lf 132506990543024)) (node (node (lf 1279038238836817932) (lf 116556286296088) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 66524816023593) (lf 1026937271326900308) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526426865737) (lf 6789140491931134230550) (lf 66526426865737) (lf 66526426865737)) (lf 3383707))) (node (node (node (lf 2483200005) (lf 3162443) (lf 2483200005) (lf 2483200005)) (node (lf 1035923583015338118) (lf 8456241192) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217785703672605851654) (lf 1103496268921569316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603338648727339044) (lf 936849882932101176) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 647199) (lf 3539321) (lf 647199) (lf 647199)) (node (lf 8707709976289488486540) (lf 819754092523339828) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871749) (lf 7674512142180183867400) (lf 130305886871749) (lf 130305886871749)) (lf 16175177963)) (node (node (lf 117110136283269) (lf 85770362912792) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759956) (lf 119855223881792) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134467) (lf 6051198665889813790732) (lf 14430134467) (lf 14430134467)) (lf 1859763)) (node (node (lf 4228112411) (lf 85766202261532) (lf 4228112411) (lf 4228112411)) (node (lf 104466222563498) (lf 119855224127578) (lf 104466222563498) (lf 104466222563498)) (node (lf 1558297154224275482) (lf 6494001601647080685604) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260687))) (node (node (node (lf 319495) (lf 3424597) (lf 319495) (lf 319495)) (node (lf 57727649128485) (lf 116556286296104) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874309) (lf 1103483075587145776) (lf 57729796874309) (lf 57729796874309)) (node (lf 108203214782563847118798886) (lf 107759119417412) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695919) (lf 810733704162213916) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 918833288083767348) (lf 12819243183) (lf 12819243183)) (node (lf 8707854109071898083468) (lf 738665110377365512) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 69826438324327)) (node (node (lf 100615985488019) (lf 954857684640038936) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669463) (lf 8412670170690432434248) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307415701) (lf 7969732107153134878732) (lf 119311307415701) (lf 119311307415701)) (lf 16577781975)) (node (node (lf 1286289) (lf 819740902544556060) (lf 1286289) (lf 1286289)) (node (lf 12819292335) (lf 1103463281693196296) (lf 12819292335) (lf 12819292335)) (node (lf 1810645) (lf 828752498369429540) (lf 1810645) (lf 1810645)) (lf 3293467)))) (node (node (node (node (lf 548875) (lf 3440941) (lf 548875) (lf 548875)) (node (lf 29140078370853) (lf 85770363666460) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926090784102505085681668) (lf 134699570216972) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1004422578034032798) (lf 828753597881057318) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 221195) (lf 3391845) (lf 221195) (lf 221195)) (node (lf 15772000427) (lf 8855247897879028072492) (lf 15772000427) (lf 15772000427)) (node (lf 58829979623499) (lf 1103500669115629636) (lf 58829979623499) (lf 58829979623499)) (lf 62129454227529)) (node (node (lf 1543675923) (lf 963882479503720524) (lf 1543675923) (lf 1543675923)) (node (lf 1080961229026328720) (lf 100063611715638) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12396576851988690042896) (lf 7674674271766769500168) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 62129856913457)) (node (node (lf 85232590831888008332066826) (lf 8456241176) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35737953558553) (lf 8486529206778466173004) (lf 35737953558553) (lf 35737953558553)) (node (lf 999917878962176150) (lf 7969822183543728963604) (lf 999917878962176150) (lf 999917878962176150)) (lf 1040449))) (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 98964502642728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 134700241305622) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772459235) (lf 7969822198936891752496) (lf 15772459235) (lf 15772459235))) (node (node (lf 112711552966797) (lf 3285391) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739125925) (lf 954857687056285740) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388921925) (lf 134705073422430) (lf 44535388921925) (lf 44535388921925)) (lf 1630363545428901930)) (node (node (lf 46732801155093) (lf 131950456062064) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 1053954470104891456) (lf 1482805) (lf 1482805)) (node (lf 132505178546321) (lf 1071931485487415304) (lf 132505178546321) (lf 132505178546321)) (lf 811091)) (node (node (lf 12684861595) (lf 117655797940248) (lf 12684861595) (lf 12684861595)) (node (lf 12416630964) (lf 1080980466855444564) (lf 12416630964) (lf 12416630964)) (node (lf 12691900403601495457864) (lf 828744799506333718) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3260681))) (node (node (node (lf 10000343173) (lf 3342667) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663461) (lf 1035937872303685672) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 1103512761596231716) (lf 1646665) (lf 1646665)) (node (lf 125909316706469) (lf 7969903268128231079992) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187975) (lf 3359103) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 918833285130879028) (lf 3288719403) (lf 3288719403)) (node (lf 121510062301381) (lf 6789077433839769534472) (lf 121510062301381) (lf 121510062301381)) (lf 16175177957)) (node (node (lf 954862087049461892) (lf 4295295000) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1499191) (lf 125352782102592) (lf 1499191) (lf 1499191)) (node (lf 8043744303020015894674) (lf 6789068428839538032652) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007253)) (node (node (lf 6375858207) (lf 85769960357916) (lf 6375858207) (lf 6375858207)) (node (lf 104465551409306) (lf 1053967665184194660) (lf 104465551409306) (lf 104465551409306)) (node (lf 121510733373595) (lf 7969759141945038684196) (lf 121510733373595) (lf 121510733373595)) (lf 3195157))) (node (node (node (lf 1368199) (lf 3424599) (lf 1368199) (lf 1368199)) (node (lf 31339370061833) (lf 1035947767908483112) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259970569) (lf 1103496269726875696) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365720846502) (lf 8191327254005001420868) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3288473613) (lf 116557292929064) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 954862085505450036) (lf 16040452267) (lf 16040452267)) (node (lf 6376005711) (lf 6272640657369000624136) (lf 6376005711) (lf 6376005711)) (lf 110621361578709332299202606)) (node (node (lf 963857191810515078) (lf 98960341893144) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015642742935) (lf 981894677983346760) (lf 105015642742935) (lf 105015642742935)) (node (lf 9002984002601856041108) (lf 765688909446594572) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8121032793)) (node (node (lf 2885984291) (lf 1053928081825726492) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 1103483072902791176) (lf 1597507) (lf 1597507)) (node (lf 14832803997) (lf 936838887815823396) (lf 14832803997) (lf 14832803997)) (lf 3490077)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 981879282806915112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713432342723) (lf 1103503963892465676) (lf 112713432342723) (lf 112713432342723)) (node (lf 14967054545) (lf 972868784883286054) (lf 14967054545) (lf 14967054545))) (node (node (lf 1269899) (lf 3539301) (lf 1269899) (lf 1269899)) (node (lf 8633859947400709554314) (lf 8412535047308448284716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 113813212455107) (lf 134704670638150) (lf 113813212455107) (lf 113813212455107)) (lf 57731139051561)) (node (node (lf 10403094675) (lf 1035944471588290644) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 963870383869182006) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 855758700689211400) (lf 114912858317001) (lf 114912858317001)) (lf 7583965233)) (node (node (lf 10537361555) (lf 1035937872303685656) (lf 10537361555) (lf 10537361555)) (node (lf 66524279136281) (lf 1080976068808933452) (lf 66524279136281) (lf 66524279136281)) (node (lf 1108007568553951382) (lf 936830091722801172) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162371))) (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 100064014286888) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172896167502018) (lf 1103483074110750746) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007363) (lf 7969876242132420296752) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046286980976582794) (lf 3359091) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 8855464070661142249516) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495239061920104516) (lf 6272523563778688778248) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 131407411962059)) (node (node (lf 83418980732527781374738436) (lf 85764591550488) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1387137825643986964) (lf 1026937269984591936) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5839167571) (lf 8191291192222633558024) (lf 5839167571) (lf 5839167571)) (lf 2023669)) (node (node (lf 10537312397) (lf 1080989262411497496) (lf 10537312397) (lf 10537312397)) (node (lf 1515700) (lf 1026938371241181270) (lf 1515700) (lf 1515700)) (node (lf 14564384981) (lf 972859988790263830) (lf 14564384981) (lf 14564384981)) (lf 3195149))) (node (node (node (lf 11074117765) (lf 3490125) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061863) (lf 954875276826345512) (lf 31339370061863) (lf 31339370061863)) (node (lf 40136939708425) (lf 134701315325990) (lf 40136939708425) (lf 40136939708425)) (node (lf 1099004218327990436) (lf 8191327247407931654200) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1302667) (lf 98965375057944) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 1026919677798383668) (lf 3154468903) (lf 3154468903)) (node (lf 130306155323533) (lf 675614717875765256) (lf 130306155323533) (lf 130306155323533)) (lf 15906676909)) (node (node (lf 30238650343447) (lf 125351036780568) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633159703) (lf 128650914381888) (lf 65424633159703) (lf 65424633159703)) (node (lf 1531272257522516036) (lf 7453151215494289850380) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 8121147495)) (node (node (lf 1826975) (lf 7822194192156302082076) (lf 1826975) (lf 1826975)) (node (lf 12685058221) (lf 125352782266468) (lf 12685058221) (lf 12685058221)) (node (lf 999920078253867162) (lf 792723701350400036) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227927))) (node (node (node (lf 40134926082057) (lf 3342681) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678582308) (lf 125352379449384) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57730333745161) (lf 1103486374658949176) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108016365720846502) (lf 972891874627551302) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5436219409) (lf 900814492534374444) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 8855464075059188760628) (lf 1450033) (lf 1450033)) (node (lf 7449731147) (lf 7453232278088559411208) (lf 7449731147) (lf 7449731147)) (lf 132507192090799)) (node (node (lf 13745439023113) (lf 98964099989528) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 8855473093253559795784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232775721031) (lf 7969822179145682452492) (lf 52232775721031) (lf 52232775721031)) (lf 2007277)) (node (node (lf 11208532131) (lf 8412616103305648078876) (lf 11208532131) (lf 11208532131)) (node (lf 5570617411) (lf 1103496267042521096) (lf 5570617411) (lf 5570617411)) (node (lf 69825364451415) (lf 972867686445547556) (lf 69825364451415) (lf 69825364451415)) (lf 3211559))))) (node (node (node (node (node (lf 90117) (lf 3375401) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 8634031075386093895708) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 1103463281961631756) (lf 14161633475) (lf 14161633475)) (node (lf 14967070935) (lf 7010591501604692099110) (lf 14967070935) (lf 14967070935))) (node (node (lf 79791760605869320014209030) (lf 3162463) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90068884478223274941366282) (lf 128650914381864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118761216090308) (lf 1103500668310323256) (lf 118761216090308) (lf 118761216090308)) (node (lf 66528037642343) (lf 122052770775110) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187977) (lf 126450682822667) (lf 1187977) (lf 1187977)) (node (lf 62126769446953) (lf 1053941277307781172) (lf 62126769446953) (lf 62126769446953)) (node (lf 14966989007) (lf 765686708141637640) (lf 14966989007) (lf 14966989007)) (lf 1080995317913796782)) (node (node (lf 48932092846103) (lf 100063611633688) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653868811560468630) (lf 109959619477576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 675621312663830548) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1810621))) (node (node (node (lf 1597573) (lf 3391797) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 819754091852234792) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182403) (lf 1103478675661520916) (lf 125908377182403) (lf 125908377182403)) (node (lf 1810641) (lf 7969786166841337839658) (lf 1810641) (lf 1810641))) (node (node (lf 80999653353768227677749252) (lf 3359083) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 1026915279751872556) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314768067) (lf 1103500669518282826) (lf 129207314768067) (lf 129207314768067)) (lf 108807456308923179341512744)) (node (node (lf 14161207443) (lf 1080981567373705302) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 918844280247222336) (lf 12148170915) (lf 12148170915)) (node (lf 14027432137) (lf 8191237149027105013768) (lf 14027432137) (lf 14027432137)) (lf 132507124990128)) (node (node (lf 8043492070650799079562) (lf 1026937269984591896) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 66524279119913) (lf 981901275053113428) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426882121) (lf 936830093333495828) (lf 66526426882121) (lf 66526426882121)) (lf 3260675))) (node (node (node (lf 1409392645) (lf 3260743) (lf 1409392645) (lf 1409392645)) (node (lf 127005875298467) (lf 128649974513704) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172896167501956) (lf 1103489671851704356) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731139264581) (lf 1071953475720249392) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 385035) (lf 3408249) (lf 385035) (lf 385035)) (node (lf 6936768500368374268044) (lf 1053936879261270060) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323595) (lf 6789068426640514777096) (lf 130306155323595) (lf 130306155323595)) (lf 1071986469458690218)) (node (node (lf 99516339626117) (lf 1026906483658555416) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 117656200593472) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916739) (lf 1071931485487693832) (lf 14295916739) (lf 14295916739)) (lf 2023635)) (node (node (lf 8117414155484147122316) (lf 131949449314328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819259547) (lf 1026940569861783642) (lf 12819259547) (lf 12819259547)) (node (lf 1794139) (lf 6789149501329412243482) (lf 1794139) (lf 1794139)) (lf 3162383))) (node (node (node (lf 1105927) (lf 3342673) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 1026937269984591912) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964745) (lf 1103496269324222506) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029942616103) (lf 936856480001867844) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695879) (lf 131950455947288) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 8412616116499787612212) (lf 7449600047) (lf 7449600047)) (node (lf 8707800064226900869260) (lf 6272631650169745866760) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 69826572574827)) (node (node (lf 84023517546404981246148614) (lf 810742494416699416) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505339063) (lf 8486421118188385828936) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311307530389) (lf 8781316788803793485836) (lf 119311307530389) (lf 119311307530389)) (lf 7986798679)) (node (node (lf 14966579351) (lf 8412526031313100505116) (lf 14966579351) (lf 14966579351)) (node (lf 69823350956063) (lf 128651317149802) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832853205) (lf 7674674287159932289060) (lf 14832853205) (lf 14832853205)) (lf 3195163)))) (node (node (node (node (lf 155655) (lf 3195179) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 981870488727535644) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 1103478675124649996) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967038111) (lf 7674674288259443916838) (lf 14967038111) (lf 14967038111))) (node (node (lf 109960827576454) (lf 3342687) (lf 109960827576454) (lf 109960827576454)) (node (lf 129204361732267) (lf 6715425585324827770924) (lf 129204361732267) (lf 129204361732267)) (node (lf 118761216090248) (lf 134702925938750) (lf 118761216090248) (lf 118761216090248)) (node (lf 66527500754985) (lf 1071975465952804952) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1712273) (lf 9060728896) (lf 1712273) (lf 1712273)) (node (lf 132503030833297) (lf 963870381587300406) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040845519) (lf 792708308187611144) (lf 16040845519) (lf 16040845519)) (lf 1076488969238724782)) (node (node (lf 48932092846089) (lf 117653516058648) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339772813337) (lf 954875279644983372) (lf 31339772813337) (lf 31339772813337)) (node (lf 122609976631447) (lf 6789149498030877360148) (lf 122609976631447) (lf 122609976631447)) (lf 14093884494345342271550))) (node (node (node (lf 1204363) (lf 3522869) (lf 1204363) (lf 1204363)) (node (lf 1026919682631049378) (lf 1026919677798285352) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125908377215173) (lf 134700107366420) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913040483) (lf 828755796904312874) (lf 6913040483) (lf 6913040483))) (node (node (lf 95117487743109) (lf 3506539) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292621) (lf 7822320301741961707564) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634058123378647646346) (lf 1103503968992739416) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 61030076604459)) (node (node (lf 1220629) (lf 1053968765702455398) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 109959619084352) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579089) (lf 972852292208869384) (lf 132505178579089) (lf 132505178579089)) (lf 974947)) (node (node (lf 156132597465100) (lf 1026938369496236056) (lf 156132597465100) (lf 156132597465100)) (node (lf 66524816023577) (lf 8855473099850629562452) (lf 66524816023577) (lf 66524816023577)) (node (lf 48933972287513) (lf 7969732112650693017622) (lf 48933972287513) (lf 48933972287513)) (lf 3178761))) (node (node (node (lf 4630683653) (lf 3195211) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 918844280247222312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821732469624815622) (lf 1103500666968145956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1603336999258325028) (lf 972878680487936056) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 647215) (lf 3187075) (lf 647215) (lf 647215)) (node (lf 8707709974640019669132) (lf 8412535051706494795828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 7969660047360073564168) (lf 112713566560397) (lf 112713566560397)) (lf 15906726117)) (node (node (lf 810733704834072708) (lf 94560953106456) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002839869819446395028) (lf 1035953265466703936) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 6124985642184786214924) (lf 14430134419) (lf 14430134419)) (lf 1728691)) (node (node (lf 6375596059) (lf 900805692213231644) (lf 6375596059) (lf 6375596059)) (node (lf 104466222563482) (lf 8855473108646722584676) (lf 104466222563482) (lf 104466222563482)) (node (lf 1558297154224209946) (lf 6789149506826970382372) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293455))) (node (node (node (lf 581639) (lf 3473749) (lf 581639) (lf 581639)) (node (lf 31338833158153) (lf 116556688949288) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 1103489672657010736) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143526567) (lf 7969930296323065118788) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7600842271574581133446) (lf 954848892238331932) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 918833288486420532) (lf 16040468655) (lf 16040468655)) (node (lf 1695823) (lf 7674584199774221926408) (lf 1695823) (lf 1695823)) (lf 61030076833839)) (node (node (lf 118209782145171) (lf 1026915279751708696) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841255) (lf 954873080219074632) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510330671253) (lf 738667311682322444) (lf 121510330671253) (lf 121510330671253)) (lf 16577781943)) (node (node (lf 10604478608) (lf 918820090991345692) (lf 10604478608) (lf 10604478608)) (node (lf 12819292319) (lf 1103472077786349576) (lf 12819292319) (lf 12819292319)) (node (lf 1810637) (lf 8781478931584518651940) (lf 1810637) (lf 1810637)) (lf 3326235)))) (node (node (node (node (lf 286739) (lf 3457325) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 819749693805658152) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926681079912863791333380) (lf 1103492968776024076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967087321) (lf 8781478932684030279718) (lf 14967087321) (lf 14967087321))) (node (node (lf 352267) (lf 3424613) (lf 352267) (lf 352267)) (node (lf 11745452195) (lf 810742498980167724) (lf 11745452195) (lf 11745452195)) (node (lf 99739700883462732043010058) (lf 134703328591940) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129454227497)) (node (node (lf 1812111379) (lf 963886877550231636) (lf 1812111379) (lf 1812111379)) (node (lf 1080961229026328720) (lf 100064014368822) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 101553901283135817486237712) (lf 7969822176946659196936) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 62129856716849)) (node (node (lf 10404368998033136959498) (lf 954873077803057176) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 66524816023607) (lf 1026932873280389196) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002144061571222) (lf 828743702276407316) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 991345))) (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 1026919682631049348) (lf 100059853537320) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117111747289221) (lf 1103500666028621846) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789635) (lf 828759095439196208) (lf 15369789635) (lf 15369789635))) (node (node (lf 6346382602072256233604) (lf 3309935) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460059277) (lf 954857687458938924) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921869) (lf 134706147213416) (lf 44535388921869) (lf 44535388921869)) (lf 1630361895557480490)) (node (node (lf 46731190509573) (lf 9060728952) (lf 46731190509573) (lf 46731190509573)) (node (lf 1387139475112869924) (lf 112158239719488) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16174948497) (lf 7969903241739952013320) (lf 16174948497) (lf 16174948497)) (lf 811059)) (node (node (lf 14832345243) (lf 117656200593432) (lf 14832345243) (lf 14832345243)) (node (lf 12416630964) (lf 116556689244244) (lf 12416630964) (lf 12416630964)) (node (lf 12691760790363645214744) (lf 7674674279463350894614) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3293449))) (node (node (node (lf 11074084997) (lf 3391821) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174565) (lf 1053952271081603112) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453701) (lf 1103483074916057126) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497435301) (lf 909828286778523704) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1302673) (lf 3383707) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 954862082686713908) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323589) (lf 675614715594063880) (lf 130306155323589) (lf 130306155323589)) (lf 16175177933)) (node (node (lf 7822230220957683957892) (lf 109955994943512) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638441930791) (lf 126451891093568) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 7010429357724455305228) (lf 1744981) (lf 1744981)) (lf 2007221)) (node (node (lf 1302683) (lf 85770363011100) (lf 1302683) (lf 1302683)) (node (lf 1548469) (lf 1053967665586847844) (lf 1548469) (lf 1548469)) (node (lf 122610245066955) (lf 765702103586127908) (lf 122610245066955) (lf 122610245066955)) (lf 3227925))) (node (node (node (lf 1122313) (lf 3178841) (lf 1122313) (lf 1122313)) (node (lf 57728186064937) (lf 119854821228584) (lf 57728186064937) (lf 57728186064937)) (node (lf 57730333810761) (lf 1103500667773452336) (lf 57730333810761) (lf 57730333810761)) (node (lf 130857387704486) (lf 972885278631592004) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 5435957261) (lf 116557561364520) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 963869284357554228) (lf 12819226791) (lf 12819226791)) (node (lf 7449747535) (lf 6494001586253917896712) (lf 7449747535) (lf 7449747535)) (lf 110621361574202983892762670)) (node (node (lf 963870385950048390) (lf 900818886352863256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505322663) (lf 8486529204579442917448) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 7969786150348663422988) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121032761)) (node (node (lf 2886000675) (lf 85769960554524) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 1103489669972656136) (lf 4765294659) (lf 4765294659)) (node (lf 14832738461) (lf 972867685371658276) (lf 14832738461) (lf 14832738461)) (lf 3522845)))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 1106053) (lf 1106053)) (node (lf 99517413499043) (lf 1026915279751708712) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111478853827) (lf 134699570495500) (lf 117111478853827) (lf 117111478853827)) (node (lf 1827033) (lf 91266445000742) (lf 1827033) (lf 1827033))) (node (node (lf 1400971) (lf 3359079) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 819749698234925100) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 134705073340486) (lf 120410416455883) (lf 120410416455883)) (lf 66528037642313)) (node (node (lf 12013707411) (lf 116557293224020) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 1026920778652483638) (lf 3691421747) (lf 3691421747)) (node (lf 132505178595533) (lf 882780298453483528) (lf 132505178595533) (lf 132505178595533)) (lf 132507192107185)) (node (node (lf 120407060603027) (lf 109959216431128) (lf 120407060603027) (lf 120407060603027)) (node (lf 35737953542185) (lf 112158642733132) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777753) (lf 972858889278636052) (lf 1777753) (lf 1777753)) (lf 3187075))) (node (node (node (lf 872488965) (lf 3342661) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 109955995140136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7822338331541218279556) (lf 1103473179177041956) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007331) (lf 936845484885590064) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046286980775231620) (lf 3424627) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915728511117) (lf 1026915281094344748) (lf 103915728511117) (lf 103915728511117)) (node (lf 1495237412451287052) (lf 6493884492663606050824) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 131407411962027)) (node (node (lf 83418980840614172431630340) (lf 774704900767711256) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1387139475112755220) (lf 116556286296128) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 6107603027) (lf 936823496263729160) (lf 6107603027) (lf 6107603027)) (lf 2007267)) (node (node (lf 12684861589) (lf 125352379449368) (lf 12684861589) (lf 12684861589)) (node (lf 12819341483) (lf 1035945570495938646) (lf 12819341483) (lf 12819341483)) (node (lf 119311441764553) (lf 82470351978518) (lf 119311441764553) (lf 119311441764553)) (lf 3244301))) (node (node (node (lf 13221601413) (lf 3539277) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 1026932871938015272) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933703852103) (lf 1103512761730449446) (lf 48933703852103) (lf 48933703852103)) (node (lf 9003074083391570215076) (lf 972878681561825336) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1433739) (lf 116557292929048) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 1053941275965259828) (lf 4228243499) (lf 4228243499)) (node (lf 121509793800333) (lf 693629114103578632) (lf 121509793800333) (lf 121509793800333)) (lf 15906480301)) (node (node (lf 47830836387863) (lf 126450682626072) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957927) (lf 128651317035072) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531272257522515988) (lf 7674512144379207122956) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 8121147479)) (node (node (lf 10671579287) (lf 774704905868115996) (lf 10671579287) (lf 10671579287)) (node (lf 12685058205) (lf 1053968764695822438) (lf 12685058205) (lf 12685058205)) (node (lf 999920078253801626) (lf 7010591500505180471332) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277079))) (node (node (node (lf 79790579942186610048679940) (lf 3359067) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89464347826477860678565896) (lf 125352782102568) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119311039013061) (lf 1103489673193881656) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129454243941) (lf 999913472794427462) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9731940489) (lf 94567060668460) (lf 9731940489) (lf 9731940489)) (node (lf 26941189365801) (lf 1026919679140855860) (lf 26941189365801) (lf 26941189365801)) (node (lf 6375989319) (lf 7674593206973476683784) (lf 6375989319) (lf 6375989319)) (lf 132507192058063)) (node (node (lf 31337759301653) (lf 98964502642712) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651925158) (lf 1035937873511891016) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232775720983) (lf 882782499758440460) (lf 52232775720983) (lf 52232775720983)) (lf 2007261)) (node (node (lf 11476967587) (lf 900805695434719260) (lf 11476967587) (lf 11476967587)) (node (lf 6644359235) (lf 1103500665089097736) (lf 6644359235) (lf 6644359235)) (node (lf 12913288357382577635406) (lf 6789167522324991524902) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3227943))))) (node (node (node (node (node (lf 155653) (lf 3408169) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 954848890963263516) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 1103466580496564236) (lf 15235375299) (lf 15235375299)) (node (lf 14967070927) (lf 7231952430489609371686) (lf 14967070927) (lf 14967070927))) (node (node (lf 79174032212100) (lf 3211615) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994736874783114616842) (lf 131949449314344) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 972891882211803272) (lf 1103503966845255736) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 62129454243913) (lf 972888577166475338) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11879456905) (lf 9060679744) (lf 11879456905) (lf 11879456905)) (node (lf 91882494582086001678942224) (lf 1080962874669400116) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16040730831) (lf 765686710423339016) (lf 16040730831) (lf 16040730831)) (lf 8855513644349823500462)) (node (node (lf 31337759285257) (lf 109955995140120) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 8412670172889455689804) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 7969669061156398088212) (lf 119311441748119) (lf 119311441748119)) (lf 134156258083004))) (node (node (node (lf 1204359) (lf 3424565) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 98960341893160) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747322053) (lf 1103483073708097556) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777873) (lf 792726999885283370) (lf 1777873) (lf 1777873))) (node (node (lf 81000833945388945089052676) (lf 3391851) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351104630041640972) (lf 1053936877918748716) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8043708269824413548682) (lf 134703731245130) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 108807751456828358694338600)) (node (node (lf 12013756563) (lf 117656804851798) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 963880277192015936) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579145) (lf 882780300735184904) (lf 132505178579145) (lf 132505178579145)) (lf 1085498367919390896)) (node (node (lf 1286173) (lf 1053958868151468056) (lf 1286173) (lf 1286173)) (node (lf 66524279119897) (lf 8486529211176512684116) (lf 66524279119897) (lf 66524279119897)) (node (lf 48934106505241) (lf 972858890352525332) (lf 48934106505241) (lf 48934106505241)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 3293511) (lf 2483134469) (lf 2483134469)) (node (lf 127005875364007) (lf 131948912050216) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687899719) (lf 134701180829732) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731139018789) (lf 882806686732550200) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385031) (lf 3449251) (lf 385031) (lf 385031)) (node (lf 8707709976289488486564) (lf 1080958476622889004) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082829) (lf 7231790284410349322248) (lf 114912724082829) (lf 114912724082829)) (lf 1062978719843958954)) (node (node (lf 117108525670533) (lf 1053928081825431576) (lf 117108525670533) (lf 117108525670533)) (node (lf 103915996881045) (lf 1026940568519524416) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 5534689831825006821388) (lf 14295916691) (lf 14295916691)) (lf 2023603)) (node (node (lf 1302559) (lf 8456699928) (lf 1302559) (lf 1302559)) (node (lf 12819194011) (lf 1053962167626055770) (lf 12819194011) (lf 12819194011)) (node (lf 52232909840411) (lf 7969822186842263846938) (lf 52232909840411) (lf 52232909840411)) (lf 3211535))) (node (node (node (lf 73735) (lf 3375445) (lf 73735) (lf 73735)) (node (lf 31339370061861) (lf 1035944469373550632) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729259986953) (lf 1103500667370799146) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273252903) (lf 972885277557702724) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433759) (lf 9060679704) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 900818889574252596) (lf 11879702699) (lf 11879702699)) (node (lf 8707854109071898132620) (lf 6493992579054663139336) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69826572574823)) (node (node (lf 84023517546408279848181766) (lf 94562295316504) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107859607) (lf 918844283200045128) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 6789140486433576091660) (lf 117112149942421) (lf 117112149942421)) (lf 7986798647)) (node (node (lf 14966841503) (lf 810733702887145500) (lf 14966841503) (lf 14966841503)) (node (lf 11732417495893667069982) (lf 131949852033136) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832853197) (lf 7969822192339821985828) (lf 14832853197) (lf 14832853197)) (lf 3244315)))) (node (node (node (node (lf 155659) (lf 3244331) (lf 155659) (lf 155659)) (node (lf 29139809902627) (lf 1026906485001322524) (lf 29139809902627) (lf 29139809902627)) (node (lf 55531042054213) (lf 1103483073171226636) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610245099727) (lf 7969822193439333613606) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 109960827576452) (lf 3514795) (lf 109960827576452) (lf 109960827576452)) (node (lf 11611234467) (lf 810742495222071340) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 134703328313412) (lf 1663051) (lf 1663051)) (lf 57731273269289)) (node (node (lf 14027202705) (lf 8456241163) (lf 14027202705) (lf 14027202705)) (node (lf 97318457409680) (lf 981884780365217846) (lf 97318457409680) (lf 97318457409680)) (node (lf 1071978771065200842) (lf 7231952413996934955016) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 1974385)) (node (node (lf 1269787) (lf 125351036977176) (lf 1269787) (lf 1269787)) (node (lf 66524279136309) (lf 963882478497087564) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653068439) (lf 792714902975676436) (lf 135804653068439) (lf 135804653068439)) (lf 1040505))) (node (node (node (lf 1335435) (lf 3277119) (lf 1335435) (lf 1335435)) (node (lf 1026915284114751620) (lf 1080962874132037672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111478853765) (lf 1103512760522489876) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181475939) (lf 828759093157494832) (lf 7181475939) (lf 7181475939))) (node (node (lf 112710479126669) (lf 3162479) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577771) (lf 8855355984270085161004) (lf 130304007577771) (lf 130304007577771)) (node (lf 8634058124478159274122) (lf 134704670769240) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1630363545429098570)) (node (node (lf 29139004497941) (lf 126452293746699) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466531) (lf 981896874993221696) (lf 1466531) (lf 1466531)) (node (lf 16174948553) (lf 999873890375745544) (lf 16174948553) (lf 16174948553)) (lf 974931)) (node (node (lf 10537361557) (lf 1035945568885194776) (lf 10537361557) (lf 10537361557)) (node (lf 66524279021593) (lf 1035944470581657684) (lf 66524279021593) (lf 66524279021593)) (node (lf 66526426865689) (lf 6789149499130388987926) (lf 66526426865689) (lf 66526426865689)) (lf 3211529))) (node (node (node (lf 4630814725) (lf 3244363) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981531652230) (lf 954873077803057192) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 98531217821735768226848774) (lf 1103503965503078436) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1603338648727093284) (lf 101162049650744) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 81605370723245044590002182) (lf 3219847) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488437388) (lf 819754096684089396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849485) (lf 8191020976244990836744) (lf 121509793849485) (lf 121509793849485)) (lf 15906726093)) (node (node (lf 954848892909928580) (lf 98959536488472) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002857884217955877012) (lf 1080989262411497536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569923) (lf 6272559594774731063308) (lf 14698569923) (lf 14698569923)) (lf 1108019663920054450)) (node (node (lf 4228112407) (lf 954848888546983964) (lf 4228112407) (lf 4228112407)) (node (lf 104466222497946) (lf 1035953266674679908) (lf 104466222497946) (lf 104466222497946)) (node (lf 1558295504352788506) (lf 747687705076613156) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326223))) (node (node (node (lf 1122439) (lf 3490133) (lf 1122439) (lf 1122439)) (node (lf 57728185999397) (lf 1026938369496236072) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745221) (lf 134701986136112) (lf 57730333745221) (lf 57730333745221)) (node (lf 135805726941351) (lf 8191291225207982391364) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187857) (lf 1035913685262712860) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 8412670159695316156468) (lf 11745452199) (lf 11745452199)) (node (lf 5436465227) (lf 7969732104954111623176) (lf 5436465227) (lf 5436465227)) (lf 110620845065368920025317422)) (node (node (lf 118209782210711) (lf 94566053412888) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841239) (lf 963880279473832008) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834406084) (lf 6789149493632830849036) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577650871)) (node (node (lf 1335331) (lf 954848888547180572) (lf 1335331) (lf 1335331)) (node (lf 105015575691422) (lf 1103475376321282056) (lf 105015575691422) (lf 105015575691422)) (node (lf 1810589) (lf 7453367401470543560740) (lf 1810589) (lf 1810589)) (lf 3391773)))) (node (node (node (node (lf 548883) (lf 3522861) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 94562295316520) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681115941660810297348) (lf 1103496267310956556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967087313) (lf 882796793409601574) (lf 14967087313) (lf 14967087313))) (node (node (lf 614411) (lf 3457381) (lf 614411) (lf 614411)) (node (lf 15772016811) (lf 810742499382820908) (lf 15772016811) (lf 15772016811)) (node (lf 99740291179273090748661770) (lf 134703730999366) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 66527500738633)) (node (node (lf 1812127763) (lf 1026937272333533268) (lf 1812127763) (lf 1812127763)) (node (lf 131953275027600) (lf 954863184614424630) (lf 131953275027600) (lf 131953275027600)) (node (lf 12396716465226540220432) (lf 8191183105831576469512) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 7584161873)) (node (node (lf 87421711769747) (lf 963880277192015896) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339772715033) (lf 1053954471044661324) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108004270019068054) (lf 882786895523250196) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 991297))) (node (node (node (lf 1597603) (lf 3178821) (lf 1597603) (lf 1597603)) (node (lf 56627600613411) (lf 1026920777309929512) (lf 56627600613411) (lf 56627600613411)) (node (lf 125907840311429) (lf 134700241584150) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789603) (lf 882802288686039088) (lf 15369789603) (lf 15369789603))) (node (node (lf 7526974222789667537028) (lf 3342703) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739125901) (lf 963864886311043116) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336231399437) (lf 5460866824533992112136) (lf 42336231399437) (lf 42336231399437)) (lf 131407546245291)) (node (node (lf 46732801187861) (lf 8456699915) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387139475112869908) (lf 112158642372672) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 8855378520966094717072) (lf 909801898499457032) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 679987)) (node (node (lf 86322065875085) (lf 119854821228568) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416630964) (lf 8634058128869695373398) (lf 12416630964) (lf 12416630964)) (node (lf 103972048106303450790821912) (lf 7969822184643240591382) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3326217))) (node (node (node (lf 13221568645) (lf 3440973) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 1080973869248479272) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964805) (lf 134701315047462) (lf 48933166964805) (lf 48933166964805)) (node (lf 1099008066820260036) (lf 7969930289725995352120) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1433745) (lf 9059893259) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 963869282075672628) (lf 4228259887) (lf 4228259887)) (node (lf 114912724033677) (lf 7674521149379438624776) (lf 114912724033677) (lf 114912724033677)) (lf 16175177901)) (node (node (lf 954862087519248516) (lf 116553870016536) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 30239992635415) (lf 126452293746752) (lf 30239992635415) (lf 30239992635415)) (node (lf 46734814781461) (lf 7231790286609372577804) (lf 46734814781461) (lf 46734814781461)) (lf 2023543)) (node (node (lf 1302679) (lf 6641602571436743295004) (lf 1302679) (lf 1302679)) (node (lf 1548461) (lf 1080989262948466788) (lf 1548461) (lf 1548461)) (node (lf 122610245001371) (lf 6789194542823244169252) (lf 122610245001371) (lf 122610245001371)) (lf 3162391))) (node (node (node (lf 40133852209157) (lf 3227993) (lf 40133852209157) (lf 40133852209157)) (node (lf 57727649128457) (lf 1035953265466703912) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933703852041) (lf 1103503966308384816) (lf 48933703852041) (lf 48933703852041)) (node (lf 135255434215590) (lf 972888576092618822) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 3288473609) (lf 117656804573224) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 963869284760207412) (lf 16040452263) (lf 16040452263)) (node (lf 5302214727) (lf 6789149491433807593480) (lf 5302214727) (lf 5302214727)) (lf 132507192090855)) (node (node (lf 963870386419851398) (lf 918833285130780696) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135802505322647) (lf 8855464086054305038408) (lf 135802505322647) (lf 135802505322647)) (node (lf 9003002018649834291348) (lf 792710507210866700) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 66527500640313)) (node (node (lf 3422871587) (lf 85770363207708) (lf 3422871587) (lf 3422871587)) (node (lf 5033730115) (lf 134699301781512) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 7969903257133114802212) (lf 1826911) (lf 1826911)) (lf 3227941)))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 1080958476085461032) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571876035) (lf 1103512759985618956) (lf 125907571876035) (lf 125907571876035)) (node (lf 1827025) (lf 909818391173873702) (lf 1827025) (lf 1827025))) (node (node (lf 1663115) (lf 3228009) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 819749698637578284) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410282221763) (lf 16442523718) (lf 120410282221763) (lf 120410282221763)) (lf 66528037642281)) (node (node (lf 14161191059) (lf 116557561659476) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 1026920779055136822) (lf 3557187619) (lf 3557187619)) (node (lf 14027448521) (lf 7453367386077380771848) (lf 14027448521) (lf 14027448521)) (lf 132507191877809)) (node (node (lf 14698127515) (lf 1026932871938015256) (lf 14698127515) (lf 14698127515)) (node (lf 35737953542169) (lf 8412679184486756958292) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106603593) (lf 999880487445512212) (lf 48934106603593) (lf 48934106603593)) (lf 3195139))) (node (node (node (lf 1409359877) (lf 3162439) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 112155286831144) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 1103475378200330276) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772442819) (lf 972874282441424944) (lf 15772442819) (lf 15772442819))) (node (node (lf 253969) (lf 3506547) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 1026915281496997932) (lf 130304007577741) (lf 130304007577741)) (node (lf 1495239061920055308) (lf 630578719320277000) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 131407411765419)) (node (node (lf 99516339626131) (lf 819740897712504856) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517816152213) (lf 116556688949312) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107619411) (lf 8191327221019652587528) (lf 6107619411) (lf 6107619411)) (lf 2007251)) (node (node (lf 14832345237) (lf 1080990361923141656) (lf 14832345237) (lf 14832345237)) (node (lf 12819341467) (lf 1053959968602800214) (lf 12819341467) (lf 12819341467)) (node (lf 14564384969) (lf 936831192845123606) (lf 14564384969) (lf 14564384969)) (lf 3260685))) (node (node (node (lf 11074183301) (lf 3178833) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128487) (lf 1035940071326973992) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874311) (lf 1103483075184492586) (lf 57729796874311) (lf 57729796874311)) (node (lf 1099008066820014244) (lf 8781623057767711047736) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1695883) (lf 116557561364504) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 98964100087860) (lf 7449468971) (lf 7449468971)) (node (lf 130305886822541) (lf 7969687068957837836296) (lf 130305886822541) (lf 130305886822541)) (lf 8855504637150434525356)) (node (node (lf 47832447000599) (lf 131948911853592) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957911) (lf 131949449314368) (lf 101717107957911) (lf 101717107957911)) (node (lf 1531270608053633044) (lf 7969660049559096819724) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 8121147447)) (node (node (lf 12819095707) (lf 774704906270769180) (lf 12819095707) (lf 12819095707)) (node (lf 12684992669) (lf 1080990362460094566) (lf 12684992669) (lf 12684992669)) (node (lf 990912328639266970) (lf 7231952429390097743908) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293463))) (node (node (node (lf 79791760533807327459983364) (lf 3440987) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 1080990361923141672) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 134702523007032) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500755045) (lf 114356189265990) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187981) (lf 954862086377865268) (lf 1187981) (lf 1187981)) (node (lf 35737416605737) (lf 1026919679543509044) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449731143) (lf 747672311913824264) (lf 7449731143) (lf 7449731143)) (lf 132507192058031)) (node (node (lf 48929945346069) (lf 100059853537304) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651925142) (lf 1053952272021405768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106488855) (lf 972854491232124940) (lf 48934106488855) (lf 48934106488855)) (lf 2007229)) (node (node (lf 12013838499) (lf 918820093944234012) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 1103503963624030216) (lf 13624713411) (lf 13624713411)) (node (lf 12913148743045081579550) (lf 765703203097755686) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3260711))))) (node (node (node (node (node (lf 286725) (lf 3522857) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 954848891365916700) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 1103472078054785036) (lf 1613893) (lf 1613893)) (node (lf 14967070879) (lf 828753595599355942) (lf 14967070879) (lf 14967070879))) (node (node (lf 900799099506311300) (lf 3277151) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10994736874783047434250) (lf 131949851967528) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114362699776136) (lf 134702523285560) (lf 114362699776136) (lf 114362699776136)) (node (lf 62129454243881) (lf 972891875701358672) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14026940553) (lf 8053587979) (lf 14026940553) (lf 14026940553)) (node (lf 91882494649641645491159056) (lf 98964503199796) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14966972619) (lf 6789194527430081380360) (lf 14966972619) (lf 14966972619)) (lf 1080995317913600174)) (node (node (lf 48929945329673) (lf 112155286831128) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558581) (lf 8486457149184428113996) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610110881943) (lf 6789140490831622602772) (lf 122610110881943) (lf 122610110881943)) (lf 8523735135))) (node (node (node (lf 1335431) (lf 3473717) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 900818886352863272) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840344261) (lf 134700107087892) (lf 125907840344261) (lf 125907840344261)) (node (lf 122060556402896) (lf 7453313361573549899818) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 81000834017446539126980612) (lf 3441003) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351106279510409228) (lf 94566053576748) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8634004080183119200394) (lf 1103512764146368586) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 108807751488355205487591464)) (node (node (lf 14161240211) (lf 117656200593419) (lf 14161240211) (lf 14161240211)) (node (lf 1499315) (lf 1080973869248479296) (lf 1499315) (lf 1499315)) (node (lf 16174948557) (lf 909801896486158344) (lf 16174948557) (lf 16174948557)) (lf 132507124760752)) (node (node (lf 15944730714125) (lf 1080980466318344216) (lf 15944730714125) (lf 15944730714125)) (node (lf 35737953443865) (lf 8855464092651374805076) (lf 35737953443865) (lf 35737953443865)) (node (lf 66526426882073) (lf 999880488116797460) (lf 66526426882073) (lf 66526426882073)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3342663) (lf 4630618117) (lf 4630618117)) (node (lf 819750800901554310) (lf 8053588008) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98530627489893313900199942) (lf 1103492970386636836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1603338648727339076) (lf 7674728341350577111096) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 385055) (lf 3506553) (lf 385055) (lf 385055)) (node (lf 8707655931444491223180) (lf 94566456688684) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793849541) (lf 666607516339306504) (lf 121509793849541) (lf 121509793849541)) (lf 1071985919098699946)) (node (node (lf 117110136348821) (lf 85769960259608) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 119854821228608) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698602707) (lf 5682263784414951669772) (lf 14698602707) (lf 14698602707)) (lf 1859795)) (node (node (lf 2080595991) (lf 810733698323644444) (lf 2080595991) (lf 2080595991)) (node (lf 12013887643) (lf 1053962168028708954) (lf 12013887643) (lf 12013887643)) (node (lf 1558297154224275530) (lf 936833390257684506) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244303))) (node (node (node (lf 188423) (lf 3391829) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 1080980466318344232) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933703852101) (lf 134701583761450) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029808136231) (lf 999906875724578884) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695903) (lf 9060728856) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 8412634130898297126964) (lf 11879702695) (lf 11879702695)) (node (lf 8707854107422429315212) (lf 6789140484234552836104) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129856897071)) (node (node (lf 84023517546408279781031942) (lf 900814488306286616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669479) (lf 7896161336625625464904) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510599237829) (lf 7231862344203410636812) (lf 121510599237829) (lf 121510599237829)) (lf 7986667575)) (node (node (lf 1302685) (lf 810733703289798684) (lf 1302685) (lf 1302685)) (node (lf 11732696719070564040734) (lf 1103458883646619656) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 14832853149) (lf 8191183121224739258404) (lf 14832853149) (lf 14832853149)) (lf 3277083)))) (node (node (node (node (lf 286731) (lf 3309867) (lf 286731) (lf 286731)) (node (lf 55528894275619) (lf 1053928083168247836) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042086981) (lf 1103486371706159116) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610245099679) (lf 8191183122324250886182) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 106507) (lf 3375461) (lf 106507) (lf 106507)) (node (lf 129204227498147) (lf 7822230229749414133804) (lf 129204227498147) (lf 129204227498147)) (node (lf 50033081294923) (lf 1103496271069052996) (lf 50033081294923) (lf 50033081294923)) (lf 66528037642341)) (node (node (lf 1204243) (lf 9329164352) (lf 1204243) (lf 1204243)) (node (lf 131953275027628) (lf 1026920777310011446) (lf 131953275027628) (lf 131953275027628)) (node (lf 1712209) (lf 828737102924939272) (lf 1712209) (lf 1712209)) (lf 62129856913489)) (node (node (lf 10404098780955983101962) (lf 8053587992) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 35737953558569) (lf 981896877006602316) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568621101266) (lf 7231952420594004721684) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1040497))) (node (node (node (lf 1597579) (lf 3309887) (lf 1597579) (lf 1597579)) (node (lf 1026919682161262724) (lf 98964099989544) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125907571875973) (lf 1103483073842315286) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504023779) (lf 7453313364872084783152) (lf 15504023779) (lf 15504023779))) (node (node (lf 112711552868493) (lf 3260783) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059301) (lf 918828890037256236) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679437) (lf 1103512765085892696) (lf 1679437) (lf 1679437)) (lf 1630363545429098538)) (node (node (lf 46731190542357) (lf 131950456012912) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466515) (lf 1026932871938015296) (lf 1466515) (lf 1466515)) (node (lf 14027399313) (lf 74773770584072) (lf 14027399313) (lf 14027399313)) (lf 974899)) (node (node (lf 10537361549) (lf 1080981565829988376) (lf 10537361549) (lf 10537361549)) (node (lf 12416630964) (lf 1053958869091172436) (lf 12416630964) (lf 12416630964)) (node (lf 66526426767385) (lf 7969741119849947774998) (lf 66526426767385) (lf 66526426767385)) (lf 3227913))) (node (node (node (lf 9463472261) (lf 3260747) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1026930672914726952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768159698950) (lf 134701181108260) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307497681093) (lf 1071957873766481976) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1187979) (lf 3416479) (lf 1187979) (lf 1187979)) (node (lf 1433647) (lf 900818886352961588) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 666607518621007880) (lf 130305886871693) (lf 130305886871693)) (lf 15906726061)) (node (node (lf 954862087519248530) (lf 100059182333976) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9002857885867424645268) (lf 125352379449408) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698569875) (lf 6493920523659648335884) (lf 14698569875) (lf 14698569875)) (lf 2007269)) (node (node (lf 6375596055) (lf 1080949679992406044) (lf 6375596055) (lf 6375596055)) (node (lf 103366039781530) (lf 1035953267077333092) (lf 103366039781530) (lf 103366039781530)) (node (lf 122610379350219) (lf 6789167521225479897124) (lf 122610379350219) (lf 122610379350219)) (lf 3178773))) (node (node (node (lf 1237127) (lf 3539285) (lf 1237127) (lf 1237127)) (node (lf 57727112224777) (lf 117655797940264) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166948361) (lf 1103492971191943216) (lf 48933166948361) (lf 48933166948361)) (node (lf 135255904018658) (lf 936856481612562500) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 1140957193) (lf 100059182333963) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 954862085102796852) (lf 12819226795) (lf 12819226795)) (node (lf 5436465223) (lf 738665112659066888) (lf 5436465223) (lf 5436465223)) (lf 110621361578709332567638062)) (node (node (lf 819742003734659206) (lf 819754091852234776) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 100617327796375) (lf 963880279876485192) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406036) (lf 7969759128750899150860) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8121147481)) (node (node (lf 2617548835) (lf 1026906483658850332) (lf 2617548835) (lf 2617548835)) (node (lf 35738356228145) (lf 1103478674856214536) (lf 35738356228145) (lf 35738356228145)) (node (lf 14832804045) (lf 8191237164420267802660) (lf 14832804045) (lf 14832804045)) (lf 3440925)))) (node (node (node (node (lf 548899) (lf 3178801) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 954857684640038952) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943860034904068) (lf 1103500665357533196) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1827037) (lf 936839987327451174) (lf 1827037) (lf 1827037))) (node (node (lf 1155211) (lf 3506533) (lf 1155211) (lf 1155211)) (node (lf 15771984035) (lf 819749694476828716) (lf 15771984035) (lf 15771984035)) (node (lf 99740291233317385788735498) (lf 134704133701702) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 66527500738601)) (node (node (lf 10134659219) (lf 1026937272601968724) (lf 10134659219) (lf 10134659219)) (node (lf 131953275011216) (lf 954863185017077814) (lf 131953275011216) (lf 131953275011216)) (node (lf 12396716465226540187664) (lf 828737105206640648) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 62129454063665)) (node (node (lf 10671595675) (lf 1026930672914726936) (lf 10671595675) (lf 10671595675)) (node (lf 66524279136297) (lf 1053954471447314508) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108007568621101206) (lf 7969876226739257507860) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 925761))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 100063611633704) (lf 56628540153895) (lf 56628540153895)) (node (lf 125908377182341) (lf 1103472078994309146) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772475619) (lf 7453367408067613327408) (lf 15772475619) (lf 15772475619))) (node (node (lf 7527046280383705464964) (lf 3482023) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511141) (lf 981879284820557868) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 6051162634893771505672) (lf 44535388872717) (lf 44535388872717)) (lf 130307900137643)) (node (node (lf 83417800140907063963435012) (lf 9329164408) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11363446580124630417428) (lf 963886874261880896) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1728595) (lf 7969930263337716285448) (lf 1728595) (lf 1728595)) (lf 1666396739890462770)) (node (node (lf 103914386186381) (lf 1035953265466703896) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515702) (lf 981902374564741206) (lf 1515702) (lf 1515702)) (node (lf 12691900403601495359512) (lf 936831191234428950) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3178765))) (node (node (node (lf 10000375941) (lf 3457357) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 109959216431144) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 1103496269055787046) (lf 57729259987013) (lf 57729259987013)) (node (lf 1099008066820260004) (lf 936849884542795832) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1695889) (lf 85771235328024) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 981883680853590068) (lf 7449485359) (lf 7449485359)) (node (lf 121510062301325) (lf 7969669054559328321544) (lf 121510062301325) (lf 121510062301325)) (lf 15906676941)) (node (node (lf 1237015) (lf 117653515862040) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 1080992560946430016) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972254741) (lf 666609715362562060) (lf 48933972254741) (lf 48933972254741)) (lf 8523817079)) (node (node (lf 1564831) (lf 774704902110019612) (lf 1564831) (lf 1564831)) (node (lf 1548445) (lf 1080989263351119972) (lf 1548445) (lf 1548445)) (node (lf 999920078253867210) (lf 7969786163542802956324) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211543))) (node (node (node (lf 40133852274697) (lf 3277145) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999369) (lf 1080989262411497512) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874249) (lf 134701986414640) (lf 57729796874249) (lf 57729796874249)) (node (lf 135255904018598) (lf 111057654333510) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 5435957257) (lf 94567328645164) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 981883682867068980) (lf 16040583343) (lf 16040583343)) (node (lf 6375989323) (lf 747672309632122888) (lf 6375989323) (lf 6375989323)) (lf 132507192090831)) (node (node (lf 7896026205551422750854) (lf 1026919677798285336) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968320663) (lf 1026930674257133640) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 7453313345080875483148) (lf 1761367) (lf 1761367)) (lf 13872496543862660726840)) (node (node (lf 6644097059) (lf 7822320292945868685340) (lf 6644097059) (lf 6644097059)) (node (lf 5033746499) (lf 1103492968507588616) (lf 5033746499) (lf 5033746499)) (node (lf 52232909938767) (lf 7969930278730879074340) (lf 52232909938767) (lf 52232909938767)) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3326257) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 94566053412904) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747289283) (lf 1103472078591655956) (lf 117111747289283) (lf 117111747289283)) (node (lf 14832836817) (lf 972868785957175334) (lf 14832836817) (lf 14832836817))) (node (node (lf 1155085) (lf 3309929) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 918828887084367916) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314784459) (lf 134706147213382) (lf 129207314784459) (lf 129207314784459)) (lf 62129453998121)) (node (node (lf 10403111059) (lf 981902375571374166) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 1053942376416755766) (lf 12282405043) (lf 12282405043)) (node (lf 132505178595529) (lf 7674728314962298044424) (lf 132505178595529) (lf 132505178595529)) (lf 132507057660081)) (node (node (lf 14698143899) (lf 112158239719448) (lf 14698143899) (lf 14698143899)) (node (lf 66524816023605) (lf 8855401042256591503444) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426882133) (lf 81370840350740) (lf 66526426882133) (lf 66526426882133)) (lf 3227907))) (node (node (node (lf 2483101701) (lf 3211591) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952419553286) (lf 116553870213160) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412670170696942895236) (lf 1103478676735262756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772442787) (lf 96764003139632) (lf 15772442787) (lf 15772442787))) (node (node (lf 385041) (lf 3252619) (lf 385041) (lf 385041)) (node (lf 103915460010125) (lf 1035922480349102124) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 630578721601978376) (lf 114912724082885) (lf 114912724082885)) (lf 129207851638955)) (node (node (lf 117108525670547) (lf 85766202163224) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447589) (lf 1035945568885194816) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150867) (lf 972852293282758664) (lf 14430150867) (lf 14430150867)) (lf 2007219)) (node (node (lf 12684861581) (lf 126451891093528) (lf 12684861581) (lf 12684861581)) (node (lf 12684976283) (lf 1080981566367072342) (lf 12684976283) (lf 12684976283)) (node (lf 14564368585) (lf 972859989864153110) (lf 14564368585) (lf 14564368585)) (lf 3293453))) (node (node (node (lf 13221666949) (lf 3211601) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174537) (lf 112158239719464) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453641) (lf 1103489672254357546) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 1071957873766760504) (lf 1892455) (lf 1892455))) (node (node (lf 1302663) (lf 117656804573208) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 98964502741044) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898132676) (lf 8191047997842755108872) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1957999)) (node (node (lf 84022336846697872777953286) (lf 8053391384) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 131949851967552) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531272257522401300) (lf 8191020978444014092300) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 8523800663)) (node (node (lf 14966579355) (lf 810733699129049116) (lf 14966579355) (lf 14966579355)) (node (lf 1564735) (lf 126452293894246) (lf 1564735) (lf 1564735)) (node (lf 999919527894007962) (lf 828752496087728164) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326231))) (node (node (node (lf 79791760605864921497911300) (lf 3473755) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58826892337187) (lf 126451891093544) (lf 58826892337187) (lf 58826892337187)) (node (lf 119310502109321) (lf 1103492971728814136) (lf 119310502109321) (lf 119310502109321)) (node (lf 57731273498697) (lf 999917870841004102) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879456909) (lf 1035926879402246196) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672361) (lf 1035926878395613236) (lf 62125695672361) (lf 62125695672361)) (node (lf 7449862223) (lf 8781397851398063046664) (lf 7449862223) (lf 7449862223)) (lf 131407411994831)) (node (node (lf 31337759301641) (lf 900819985864507416) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076626847213796245654) (lf 1080973869785677896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641372183) (lf 76972793839628) (lf 52232641372183) (lf 52232641372183)) (lf 1941725)) (node (node (lf 15235063971) (lf 918820094346887196) (lf 15235063971) (lf 15235063971)) (node (lf 14161584323) (lf 134699302060040) (lf 14161584323) (lf 14161584323)) (node (lf 12913288357382577569822) (lf 6789194543922755797030) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3309863))))))
set_option maxRecDepth 524288 in
private def p29555 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b404443498ea60d221a7c753069d0d1e3a98346834702640d14ec98ea63b22756c0531d593ace02a8eb29d1b01c47464fbd83723ef27e2c2bf0f093f0e17b8f4c8c7b18f401b4fc18d9a1e127dfc827102722dc4094f4381ea3d0a7dec0fd03d53d460378f508ffb013c03787fc9e2f01bc0ea8f169df3072403483571df120be444882e90a320c442847e191961f827ddc08f01e20a8c02280a29f7300cc2204fb78132077c7d44fb580e207541b2816e958704245614fb383aa03aa7d8c03508813ebe0fc822c9017202c1434fad85e21c2a3e4c06d00a602222ffc8b1110e17fa066c7c901993eae027806d0ff93b5e0298ed69f5304347d3c50301d53c5e78b816e9f4b01bc78b8170811b01540464fa38e26144a7d0c52d0e513e7e30d85949f3b024c7a34f9b907a1eaa7ccc7e3107d3e5e2bb86109ed70fdc7b54f239e460332782c2d91e093e560868f909f2720fc425c8cd10953e4604d82e501d512a604e84a89e5304240f54841861603aa3e3c0cd1e5205823e1c0cd0f861f1c46588bf0f56210403e8009088d3e3e0848f8a895b02742564f8d8e26145a7c5c07105ce03aa7c4c46b0a213e1e29387289f0707240488f829f0b042407547ff86ae1ffa7c1c1151f030d5c7a34f7f81ae0c527bec03b014d3dee3d7880c8f4303d427a87a09eef13b403283f71eed3de60328f7788be11227bac0f509f619943d04f719ee203327b9c0fd01d53dc63e387af00fd1f363e680cc9edf1e241f34f6d81a603941864f6b8d56125a7b4c7af10c11e8613a846500ca1e827b3c7c301993cce119823c9d8b01747624f1380ca095401f807a8fff019479988890ffe08ec00980071e253cce03287b30fba3cca791cf23047d20b6458882c9ecb3cac3f2480f9112203a7b1c2eb0e153d8603781e30b0e05c241cc8bf10713d7e0fd82c8908f20c44234f5d83f608a23e2c7c501993c660668f19031d3d6e17587209e4307e47904bd78f1a2f5a7acc06501de028c03e8f578f5e1eea77cc11502bd2c0e0388ef88503024c1404ac385ce0c32552cac30f222a9256dcb030f222b6a7aac86310621f023dfc80f11121efa79cc0ff05720c32501c09701fe0ae479c49a580a63ada4a2c945025a04c45014945934a04d44a24ef380da3bca7a9c06f022e3d460ea816e9df30b9c77c47cb8f960332779c0511de5219e46788669e9f1e545f14f0181fa3c023e8c7d1119a1eb27a6c50501d53c1e03781e11e0d3c5e00f8ef29017033478b880a9013232c4044f4b8f2a2aa27a4c6190b291fee45f87fa8f5f22fc3d74f4380d2096c7a14f4780ce033479481669e8b2d645adc78d16b52066405881906093d0e01e807a8f7323343dc4f0b8c921cdc785888e9e7301640594f27919a202a791cf270ff51fde0348f388f4f013c02881c28f4b211c06687a70f991e6e3fb87ff0f361e943d588451e453d063e380cc8f4303343e187c70f361e843d588411e473c8c03f4f3f917e210279ec7ff1112211279dc5070c213ce60f9823c9e6f06e40f54f3587ee15fc22747d980ce03d4138817f019a1f0c3e3879b0f421eac3ec8f3380f600140af4819919a2062042c05101093cc602880869e5f0274796c50101d53c9679280cc9e5722fc3ec4f298fb23c9e45f87c69e4b1f24765815e903b1e9440e4f2380121122780c09703723c023eac8cb0fa93c0e03d80cd1e061eaa790c2f300e20d7c12347e791621f9a78fc1d701d53c3e78787f69e3b071c0af4f1b91961fda3f1c8cd0fc520f6465883c9e331f8c78bc8cd0f893c56069830c8ffb03ec04247db8fb622c43fe4f1382be01ec788c7d51e1f232c3d54f0d919a1f42785c8d311713b1e04e8ec69e131e943ff48a5919e2292783c36102dd08ce3ff80cd0f4a1f2a115c22b004208ca782c1f304753c0e46587c29e03015c0594eff943e3bf63c68a209df701c41798ef983f2091a77bc07105e607e41244ef5804600d41144ea380aa3a8a779c10301093bc63a884250bde15b2102c203040a1d32411c8cf10453bbe3a9831f06913bb60ff8036917714ec2ad487b91761cda434c8c510d11ea63d4887b0b8d3bae29387209dd32194773c8d310f53b96084830c9dc70f2c1e6832d0531209646288249dc3082417882989dbf0bb414c4edd8a72156276dc01f006610ea0fec1fd03f60f3a76cc3cb079e026c0fd82ef05313b5e036810501093b5619e811b02953b4e08b814a9a6f3b4c69b845d1a553b4e7678d3b08c234a2768c3d5079d3b3e239845b1a5d021e0368103010d00060048005000213bc22d857d088e0584766c8431d9722c43ed4ec987a60c841a340dd81ba038c01b41ff83fa07fc3a64ec78a0e12b2762c34302953b0e036810b0902021a760c7210e520bac75fc50b01d53af608e85509d7717ac2724eb989da145275bc1031d6b01b40424eb3820601b423f80869107232c4414eb1822e0532757c5eb09d13ab6036810501113aae08483149d53144441e88cb10b9165e2cb87430b213a9e31187849d4b18543c24ea1813a0ff47504ea380da041c23e80869d4312fc28084a49d3f15242a5874b0e7a0d1c74ec227043e00da74dc6db0e7a17cc1ee87849d3317cc3c24e979186224646788909d2b17ac3c24e9389221732748c51d0a5e03aa468c8d311a13a3e2a18545006d3a3610082ed049d) (ReplayFast.packedGroup 6 0x28ae57c8a2b145e1a4c57d4a2b8d3a1a3c5154af9960a28b434b8af8a15b18ac32450ab91221922785c62b1e1542a62f48784a14f17a42b641558a8e17620a7c155003e053a852c7470ca9428e17783eca1431814253509f8a8215b284ec6c90f09426e19c87330c95110e3688728843b18d410e8656887310e40118442a133016c265909787fa10ea84ac82b0665424e3a4865aa123178c2a0856ea11f127c817508d86420f3a845c8671122191c3988558a11315042b950878eda1662842c76d06f915c629f8570a107042431381d91d8142063a386570caa01841ff843aa0ff14fc2b7507d863e0d2a83dc4310cb541e61488ed0a0ef18c436050758bce41ce0ce85d8a0e318d401b506f906e217a836c4070c8d41ae0a28572a0d318d4319803690830c24420506787aa1e12832c1e903ce03aa831c1470699418609a81a8a0bf0a44361505d8c62195a82dc291079141660fd8298a0af140c29980ea925b18b4359490392061e444965055828e15ba2e6c53b0b99414e03488451e7e3c247a0800f0479414604a84f911193dce04b8f72a09f016c05a504d895212b41fe8eaea0971ee441f504984ea411e1fb8465208b1124821cf9b00fd3e9e0ec810b1f4d4106033857f116e3b340b3503f8ea61d3c117503d808203d413a847100fd40ee31b86c09c733e6c03e4e359c7238f42378e349c7311642318e38a073013c05a5037823e3d4281ac6db09cd40ce38786610dd940c60e6835702bd40be2a385e10c06175a816c22b07b608ac1168323069140ae0798047096e029a7f0c6cb1fc1206614e81f110313cde0848f36a05312040455027807e01fa31ec63f0c794096175871d0629408e38d8312a0431e04390501f8be21e1280ec2bb0f09406e42384469e33024c16d8f18a0330f6c1a3480b81260b6c4054ef986ae3be43ed823aa02f0aec7535015837e1e12163c2bd058d404e174830ca02314ec2e34f0f9e1e08ea807c31f068d40363d584f11119402e01d846b096e402603e90079eae0292802c8630a2d400e0f1816e9e0f3c1c00f8eb4a00318c432a4ff387da0f5c7f94fff85d60c327d9c06f1f653ff607281ea8e3f1c7c3c24ffb8c56192a7fcc2dd1e813fde08485350e3e3a9a7fac3ed1fe70c9c1e74ff185d207947d44ebf83ca3afa778c5bb0a7e3bc27f7c3f3088d3fb637b80ea9fd7018421d4fc383c201bc7e14fe99eb210fa7f3c23d002e11227f2c351047d3f8e1ba836d0e993afe17b8ebe9fc318c43624fdf8d921b127eec7e103213f6e25b80a48033058476580189fb300d421e4fd5911a1f343d588471fa93f5e0ff822c9fab01fc7e9c009088d22860b087d50f9d1a9611e87f9100220dc42388a1082a112c2cf86a49fa315fc0b34fcf8aae04e27e6c2f70e113f2e2c381749f9317bc3c24fc78f5e01fa799c0f508ea3cca7e2c7a3104113661f98448858f136405b42c3858e1e04161481985a220641414f898ff6218215fc05901fa0afc7c1c1bf01653df617b83ec9ef3040426a80b69eeb1b3c1644f6b9ef601fa7b3c1bf03821e127acc40107fe1d32160c0590582137405b4f3d85823f1279ac1cb11193cce38984f30a253c8e0288eb49d9f0e040b848d380a63ad21c0c76d06f50de61bc87450701233e79e8448919b01a479948cb80d23c8a3d0c0950f4123161698f748f3701ac3cd48bf81ee3e2245ec0951ed522e616f8f82916f13dc79a48b5811e3d62459c4ef1ef122c60478f7c915b11d4767407f80ca01fa03dc06500f50206032808080fb019403e408380ca020a0c7c091031d08ee034823a814f023c05340a9811e02a2141c093050506460488190832702440c9444b80d6112a224c06b0891028e04780a2892b025424a444780d6111a227c06b089d1136035844c848301a4120423d80d208f211fc069047d059e033816682c3019c0b0416380ce058a0b2c06702c9057e033815e8927025424940a5811e0292143c093050d125e04a8496850b024c142408580de021243dc8c510f521c64628870912723144494853919e214a3f6c8cf0fd91e7e45f879e913b22fc44e4875917e21d23fac8bf0fe91f4e45f87d2911b232c7b3479991961e62424c8cb115920ce4658848905720cc415481590662052403c833100d1fce41987f291032234440486d911a21b242cc88d10b11fc644687f0915322dc4544857916e215a44ac8b711291e8e46987a29147234c451489b91a6226a418c8311169228641888a0911720c44454879906221e2431c83110c520ee418883a91132224459489f9112227a443c8b1110d21de45888768f3b23343ce4837919a20da39bc8bd0e6d1e8e45c873680331e8c00c479f8f3e00623cec79d00311e663cc801887cb072416d83e49e0b01a47824f1d822a019c78e4ee181363b8276fc09b1dbd3b5602e8ed4894b027425240bb812e02ea05bc097016d195e3a7865686971d4c1a5434d8ea60d32123c071048d129e04e84a689570274255424f80e2093a125c071049509260388248849b01c4126429981360a622b7c7510add05be037816e82eb01bc0ba417780de05da045c06d011502d604b80b48167025c05940b9812e02e20b9c06f02e505c603781708cab1d3c32a465d8e9e197232cc74f0cb1196e3a7865a8aeb1d442ba45718ea215c22b6c7510ad915ce3a885728113)) (q (ReplayFast.packedGroup 6 0x347e0fb8e67236e347c228861323a2114c8d151c5a3aa47128d1c06d234634948eac5691cd9474e012801b0ea6474a8d1c06d17fe468c69251d38ea205428d1c56923461e128e8c1f71cce46dc68f91cf80da34ea68fc45100da00a400d845d08ae367468f51b79cce07dc228806d0052006c69491b708d2367468d51b79cce01b46974e679cce1164238846b236e186474151b78c3639ea733c1f70c36399a73cc4771cd139b6014801b087e1b5c21d4e6788a200a400d8e6708be36743128e6c9ccf00a400d8e671b3b15a46ce4da78052006c6ce4d9f9a42115c69f4d9d887e10ec36b91c4999b11c474043f987f211d423b8e8087f339e423c8e7c83ef07dc1fc8d9900da0fee66384771b3d0fe60fb806d198e36746cf84790c32366a0fbc1f708be11942318da51b4618646d341f780da333403681f706b3118466741f780da332c30c91b7199107d60fb81f50f450d5633382e11e823cfc227801507f60fe47a3835906aa1ddc3d188c0a39b210c79f8ecb1e8200340b051cb88ae347a8e4c62f0cad471e3a387410b29342e6858cfca38b009400d8151029a470e3a98e988fff0b7c3ff48e791ca1e34473467790460cea339c6770e8219ca8dfd1bf08f247062318e4ca37f392c2328e5aa37b1b6c05884e8925300a400d86d30da210f2480c3f7092523ee47d8901042e24a28ddc6d30d92129a8dcc06d1a1e117468b51b780da333c22e8cc6a08b005c0039044a36b01bc0368cd908ba334a8d9c06d0d1a111469751b18da219528d7c04100fa104c41b87aca35b18ac323504ba09602928d5c45f08ba3502789c6d90f0908e678987ab047222327e2cfc5066546a684a90aca34f14fc2ca51a58302237a8d1c025003605341ed815091ff09043ed816691db23fc74c88ec9b6706140bc8db29a1709446854dbd88ca36f28d0c25d19c9467e1e987849d330f6c74c519d84b609546ea50938db2088c8498346a33701c48ccc62f0ce938b60368d0f04b638b288dc77d2235465e75a91958042091a8c9c7b11086117c223800900f9464635e86bf0cdd463e16988cc8f371e6c11e518d8532462e193918987aa0f2a8c3c3f308aa111a8c2c2e10479460e0a8814b230317c42b64fc78a223f1c43049e3809e278a8bfc0d701aa1c2a8bec4cb22f70ff4252517987de09cc1835177816602dc8bac3d71d3145ce2e281929edf07441718f6e8f7f0b443df5171838e04540b3516f80ce073c3e5516d81fa06bc059516b8a9245a6202874c95db0b641204a01839a059a4f1c0fb0111268e1d3839d145d232628486b9080a129a43fc8a90d592086454887e8c87208441587a31192190c3bb494393c6268c4a181311401268e09681351345278e4bb89e3025e2bb28b3c06f02e200ac07551658a7e458e3b6874ca2c3150c21e4337881a157c435886f112a20ac3258733066d457e20691238c5a191a396c72d0e5e448a8aec40b0d2a191a8adc1d72191456639885550c95455e3178654a2ab19fc31586470972454e42c8896a12f195c32a8061212d4546318828b0d85453e3b6858ea29b0c940a0834ca2970f7436d80b10591452620e842f006d3ee600f8fb8a28f084c17e82a6a28b33d470284591c0d450e6fd8e090d56384a8a0c62d0c92425684a8898a27f025c04d86d904460b2a89ec2130c9923a62f588e8a277103c39bc737227321b42ac51378da21e1289ac5f309c923a636988e8a26716fc2b651318c9244be44a8826a25b0c6c0968334a2570c6c19a51298ed2165247ec5e90b7241fa475c6f111121f2a474c09d012e149c27248dd8c5a192246cc09d0132178c88e48d791ae23a446c813511b923a6097812d11f9235e46b88e9026223aa893c5390b42156a892c4910d65448e2ad9121866a447e415886ea23b15042ee511ba07e0b2a88cc2132159411e27a9046a22f00ec03e8f571161445617682010491444e238826f0c8a293a888c2e7220d443e02d80b694b3298c52c840b1499443610382090e99442e3a68209079d442604982d10f95441e0fc82489f2713d41fb844f1f26125a882c4f907ee199c22751038cce1132880c1150f8d43fe04a84f7111943f613a90ef1c2143ee07f82ab016d43e60848f1ea1ef17ac2648784a1eb0424879c1d901d543c601990c11d1e0532877d0ef1a16097c70050ef84e609641388cfca1db1e545aa50eb8d2a1a3c5bc4b5f8f262d7a874c6830d1219f45ba4797a1ca1e5c3c7879116b91e5e5f2879716c1439e5d98791167543963c9878d16bf1e545af50e380de165a870c54720e541562f685b90a7e415286fc62d0c9543760308fe8a1b743240758099079d436643488a69c7338e422350d79aba06046a250d5821603f46ad504389de117c821844ca1a7171424947bf853e1efa868c05d02a11efe05187bf0501433e0e38115031d43367b48512a1973d5c0514fcf80963f3a377c6ab0ddd432604d82ef01d51f4623785570fa201f2863c111022a351a3e8c7d1027143163ce87ac8f8f019c3e34f658222069c0e3818f1eca0582861c061006d430631c90bf8ed61d3285ec0d701aa1c1a85dc0af059142e616881f1053a0a0a85bc4fd0cc2112285ac713060d42ce0ed811f02ed42c618f83db069142be1e18ff2960b16e42de843a857b0af457cc0ff016d0c5e3bf861b0bb10c3e18b80d5061d) (ReplayFast.packedGroup 6 0x24c0f9879c856701b4159892511ea34ba159c06d056634ac31283bf0bda11442dc835900da2fd46638da6877f037c69642b380da01bc66984510052006c0be84d70aa6155c68d843b114217ac736806d17ea1e14036806f19a604440388cf701c6038447181610fae1f74793882f1e120acc66d83bd077e346468182df06ae0f9c0f9828704821ba4354865f0e1634c2159c06d00de334c014801b087601c467b80d101223d9465e909909aa02cc6938d2905660aec2768d091b2e03e488048a188a2135c2a98029003601b42ab8d1b087612bc736806f19a605f4088812b01c206942f988a1197a010c46d8cdb0386071c1ee81610fae1ee405280f11b45236e0368bf503621e12450c4510052006c21d85f31cda01c40368cf700de334c5fa909909aa02c46938d29012a13b46ca8d0905a603e43e381c722da336a26bc06d00de334c0be812b1226228465e8bf501a2006c46d80b501661b6c26b906689b71b6c83344d780da135c26d8d2908ce346a46dc06d00de334c0be859b0256236c46f8e318be241fa450c06d00de334c0888e3119b6071c4508e2c9c63010c036806f19a604440388cf701c2037c01281a3034a04e43e787d30faa1eec81881611a3202f41e280a31a060a6c14f8da39dca3422489c59b00de424448986030b2d1ad60368da31a521ad44568d2a9c5b010c0d381389a5b03440f548e380da01bc66981cd038e34641de8cda905b00a400d85e923a11ad60368da31a5207dc0378cd30222343c5fa84510052006c471815d02b6188430d8d2d198e1e1435a86db0db210f41ac46b589e201c40368cf701c2034471886b505a60b8468490231a611ad671a807100da33dc0708063004e03347a087e7105a1fec7168d0305321adc35a8d271a6245cc7b78cdb078a346271ac0e100da009c04980951a06349c35b82989c630384068806d003603cc07c8cbd1a1202dc36983129c5b07cc16c8f0523660902663c0df01a2331a471cda30c42238a6dcc3d703d5238e0368d0f17ea037c06888e511c61e14663ccc703d5238e228806d1b72346c3c9892911c536e620383589b4f39b43c24da380da01bc669861d0c4a34b42bd8d2a87f71d1c2b9435980da0d646d38d1a86b3366469284531a7507de1fd81f706b201b46d18d1b0c4a369e69484691a5d368e0368da30c4a36646924da38c4a115c22991ce9b3b01c46cdc7690ce9365e1698d969b3311748e54d9785b23402690c7690b310fee690847108d60fec1ac86251cf9360e15180a69a430fec0fb8d83199f39e47314cc98da2455a1fdc46508be11640fb8d831cdd07de1ac81f708a200a400d83fb199210ec2b48ccf08be365a667c06d08a200a400d843b0ad201bc6608ccf0afe2c1449288f58d4223d2664c35908a236741fd83591a4233246cbc4650c4a368a664c06d0c4a33226cac0e101a240741864d2187f601b422f845d199d0fee0368d831a420fec6cc4d8d83de08ea690c35908a234826c1c62506b134862b48da6998f0f6c1dc4cc587ae068a48fc86f10560cea445c5db0b8a247a2b5c7df111618021acc35908a200a4012801b0bd617b42f4843b198a05342b54cc5804a006c0a6806d198a331c2378d94998b118c22a8cc48ad701b46658d9b08b2365a1acc1f706b217d4313435988a20d64690856b08b2119423191df1ce636948ed91d51d4d15ae1ac80710ad6386423c8e1a8ad70d64037856b1a3f36e423c8dba8ad715ac1ac8d2108a2347c6c68e3518da47546c14d1f86b2096c0fb8d210bea438c68f84511b3632648ea87851b63476c38f4d2381ea096c169888d0f8e1eac002807a9a430d642b581f70bea438c038806f1a42392c6da8e0d1c6215fc12d88f49a4307dc2fa90e300e201bc2318db11c0e38b468fc57b11e90d660368d2300da347c6958bfb06b247542288d3f08ae34846c1d1db0f09347e1ac91d508a2463c8ed8451231e35043c2446d88c211b468d435980da0d622b5c06d0ad6347c1acccc706b2332a68fc56b1a3e11942318da49a3f07dc2fa90e300de360c68f8d9a8ad715ac72c91d5237d39668ea806d1a47343c68984611a2d347e2bd91a48ad715ac0fb4ccd80da3a1c8eb49238afe248c34d89248e3f1c7c73284791cd11c7e2378ccc8ad7474c2b5461588b211942318e728ad717d4228878501c6038406886271fee1c7c36d831283ef11440fb8d1f1a46476422f845908c639642b58e710c2a39aa72ccd2323b2118c22f81f71a3e477472c91d51ca947960f988cc9cb307dc68f8d2323b2118c8ee861d23aa39628f1c21723c30cec897864ca3bb114422c846323be477474351df9a8232428eec46308ca1164228878523b639ca743c46308ca117c74351d99a3e348c1fc8d1f1a4618748ec47f785b21fda8edc0e301a2134c4948534a3b339fc23c8e829a47347c0368d231a6e34bc03691d79a6e34fc0368d3708b634ea8eac02500360d040dd814a8ad700a400d856b23a317ac21d4d239a3e187469151c59a5e115469251b78daa1e128d1cd9f1a55463e036918f1a3611b4697518f80da11542308d249ccf09448c74d418052006c3a8874f087d348e0368d2d1a7a11846a04d1f83ee114403680290036399c68f86191a5a350422b8d229b3b15a48e24d1f9cce07dc228806d0052006c8db8d1f1a72114c691cd9d1a45))) (q (q (ReplayFast.packedGroup 6 0x8c72cc29901d2129a71fc2f105ca1c9a71ec6670f35176e0ce85da9c771e043bf8e39833a38d62ec874b079d38ae3bf8dc69c37035406b8299006a129a70cc50b05e203aa70bc0fd016d371e2df8626997f067465f4dbd83f2091a6ddc131224d36e68a78f529b6f16ec2b64db387a60f226d8c6812231369e173824c9b47155c09d4d9f8062007c11747c38f86000c0088e389b3b03f47c14d97911a00442234d958c621b2c32b4d8581ea1e6a69ec32107a60f2a69cc3f3089534de08080b89a67142417886bd0e091e6e822879a9a6307bc129823a95db07cc5764d2780ba054a68fce531cbe1aac7154d19881e437a68ac5e90add337e3b1875b0ebe2f7a660c18919811a463488cde8d371a44342869b1799342622f88f49a071dac317866e99f733ec341869d14a133ee52b868716f50fe61fc8d3695c70f3c1548ed8959f2b8c56783a513092b8e1cf83ab12e522b61fc8d3b115a34fa4fccae316d204d44fc43f99d0e0fe267bccdf16ee1a745274cdf8d3e1a6c53c4a4b881e10345254cdd8cf61a443478b7a99b72ddc8748b72924300ec4904cd583de0b7c11d4ccf81f640e2666c0511d61332e0fd822c998f178465fc5410bb132f631d803692530fd42588492924b080476f492385be0d4c465492181de432c03d491983aa3ef2489c04d08d21914209491187b2424a0d9c1b30bc2068a476c10903d60c3418a88e78bda0f748db48a180460ff48b5831f23051c0e0fc824e8e031c0407487028feb0a4416245f785ce092226bc05b01651326665817f1b090efe23384b701e613bc1f983bf1d52461a1dfc467096e011c07985a1082241bc28842b3812201ac2bc81cb0f4a461a0fbc6672309006e03782b3003607dc1df846308ca36fa1dfc06f00da335c2308cd883ef1894037806d003607dc8da8cd484331eec3fa821883ef0acc00d806f08be36f200dc2b303ee116422f8465003639bc31285f683ef17dc31281f686b31cf439c859883ef006c1ac40df835e02d2031c53b0ab1006e03184510bee135c15981f70256239c0bc83bf0992006c038806d0c4a33ec33288fd0c3624842bf8d38803705e422884c9077e04ac036801b1252476c47e861b124634e200dc17908a213242b38d410052006c3c280df087a18bc8cd86570ed60cfc1d940df88a201c447686750c6e11446a081790992159c3c2856101c6037c06880290c4a186c0f588a103623aec2ec84ac91db350406f80d10ed607ac74c83b289933504014801b087e10ec73684c90c5e36742e044c980e201b41df84c90cca189467d44c9923204c409788ec877f01b43128d3a86ab07bc733406380c60acc22e845f08a235042fb806d06aa32fc26e88a086ab17dc22882b308ba117c6a0806d0052006c21e8cbf01a2006c05b86d91141018e15985f703ee0444095804312260d5447e861b00c6117422f806d1a6a46ac259857f1221018e30d80f3013e023c22e84ef08be143c070807100da018c0138ebb0db61b3414c8cfd1a6a34148d583f705b20efc0e787c486ab07dc15984d70bee244c0798043011e1174277845f08a235042cd81110256038c038806d00c600a447e8cfd0c3646ac0e7857f124a0d546a184c9094a129c2e186bd0bfa341444382d90199132626484af01be0344036861b21ee07ac0d281b11d3202941d987bb06a23cac8b88167039e337a489c4511a8200a404f8913003610ec06f80d11b7243da489c4511cda00a400d843b0a1e3aea471c5d50345187e30f878491b708a432d48d58502203c884488b88b239ba2a8c5510e9917de1598ccd056617dc0fb81790c3a438c46f857f056611942318e888bef0acc66681f70bee05f4159857d00de237c416c61d0b2d17de03682b31b3e0acc22881f7025633340368bfb01be034447191db1a6620b430e8ea721c634f42bf81eb0362222c66e44d783ee01b426b85f711aa05e40be8d1291ab17dc159806f00da33442318db48bef07dc26b806d056601bc2fb8cd108be18946d945f780da135c0fb81790c4a235226bc06d09ae17dc46ad1b91a2117de26b82b300da189430e8d1321c634542bc88de89af0acc232845f237e189472b43e7839e15fc0b042b389ae0acc1f38e4d08ee189472444d7856646fc1f3c2b303ee0f9c2fb84d71c7a11e471f44d78bee135c0fb82b311aa05e407a812b08a201c403183f911c6244c23c8e1b1cee0b4c7a187ab0c3a236c741491382f203d403880631c3239d41698f430f56187446d8e7e91c700a400d88e1897e3a84848843a91b7073c87f48d580de347a2fbc1f7056618941f380df01a201c403188db02f2044446a81eb0c36069447184771c2e38ec73d82d301ea3d0c0e787ab0faa1f8444681610bee0644470819d1b8d238e0bc807100c6386c73e8e3f1d060b4c07b8f43039e403246dc06f1b6e11dc6dd44d785661c7c31288f487cf236c26b83e691b7114446d862511c623d6667846b08e239f2471c0e101a200a400d892906261b6c36c843c91b711446d883f887cf04ac22880e30052006c47188db07f21c7c7fb843b087a188c2b787470cae0adc1f348db8c42236a471c5eb11b7038406f80d103d61e141ee8ee49143037c06881eb0c42405226bc4511a82135a35ac4711919135e646847119390f9e00d8027067e08a2159c06d03ee343c35a82b2877f) (ReplayFast.packedGroup 6 0x14943904def86360e1c10b8332941f12ec8a9864a90ab103c050885493d718b442b88a913d527fe25d91532245216e02c80ba8f0f3d3c70d8e3910b61e1c4f8ca0f0f2227c23c3c49d23a6127470d8e3910b6475c8ec878723b527ae35691ab09711e1e24689eb14221e444f7862d042e103c8c18d19094e223c01a802307fa228c1188def0f0e1ab24f5c9ff0f2227aa8edc9dd0f22275a8ecce39219542561c690951a31475e4f3879113bd38e62f383d71c71216e42d8864a2d3100c8b4485b893a474c42d5061a39219cc3938d031605216e24e913320c21e4442d848d23ae463c050919b169d418642d848d093a44cc8eb8b9b0142466c5ec485b893a44cc24691d710b61e4424e8aa690b712745634855826a12ec42a885b10d21fcc2ae90610a6e06342ec51d78f2a1e348ea8b3501422d448cdc217081e466a8eac78d1e95474e46d84a7237f1404284872091b700d401188daa30703a406b91829ccf028425d4e5f8a5a1c8272cce591cbe399c8df51d18bb21cf43c251cf842e028415251cb90560ce28dfc3d7033a46f60a881c29c37127470d91bd094e00d4497c92f053146f60749183861a14a272cc0310066396246dc40507fa236a71ac059016912767a78e3510ca12748c151b9a25e0ce28c1d13323061d3c8dc81352327464c865c795219546e68de918f237e1e445a7840f2372085452351bf97b2103c8dc8215151146f63ca878d166a2d4420791b5237334648dbc897113220ac43691b3a3660ce28dac215149146ce39a855ca3571b7c2878720a34b21b42af519d8eb62d0a8cdcd1922a612ea8cbc389148d464e508879113e5463e5998791173546163c6879522662cd44fa8b51081e04d4316892d114e224c43486470ee2157a8c1c5e120cd14a62808528a2f3153c0d085d8a2e71404253516b881e3b728b2c7690cdd455619390c0a0d7120c02a848a893b179c0ce849c9c6b0f542f280af1c721ac605783d50d621d3c83384cd0982131c164915706121c84696c5090e151ac60578d2d0d620f5471a84cd05920b2c1848d9f22c938d60578d2d07aa419c39f8ed122aa41ac0f546b187aa0f2439f874920ce133426382cb0caa1ac2696c3d5015e027424d85e51c6a067c69651659fea039c0ee84ad03fa440a7fac1a31fe91ac61e483cd065a1ac4117515583a6075c1e650bb864e0fac1e44d2d87aa149c833873f079234b442090bb05ee1c9285dc841217603aa835c0d320d536e66dc8596a2a31a843448a74a27f1da433c50fd813a3a3c2b6856f07fa04fc01b50d98bf2171a732c09d006e052c732507781ce0fb2835c1a301ae00cc25646b1803e008c0d180e7095910ce2f7843320d502be05786b105121e5c5a4d0fd1dd52d1e5a487910f1a2d1a5a4cb490f2a2f22358c6b11e9f3d143c890769e8b2cf43ca8bb28d631e5c1ea827d091a44cc2f585270f0a189c3a7859b10ca1ac43c8879517922f647a28a108d633d3c3c689f3168e04d43584f4f93ea2d245a88f45826a14ec86c892c90cb3d143c88f4e8d6314ec2ad886b10ca22a477386b10f0e171a899d11b224f1e54820511b960e1e4456e51198066008c0a85103804608ba5abc79516ad038e01480e2a203152401b50ff8772310287ec3dd0be6027428484ad00520ff473f852b01d61e140cb873f03ae4622071c0e3095943e64368896a1ef10141fe8654841308240fd8656a1d71d1c3a0858ea1d3109c8ab50e383b6047c0d150e19186208c43383350e6a156a86cd0d90ab5252609a8131129122b62a5874c87f30fe445645cd8a7617347748558a1971e344fa505d826a04c449f4e9b8e721e12294c5090e4902be29480ae92630bbc832492f85ca4172294c5e5033a3a6c2ec40af815e14a243dc87b114e1aca294c5e5093b176439e9066815f126c24e809d015e24bc14681a107aa179429440af8bca0f540cf828d0342127404e81eb01a202bc8658036925f24bc3c78793126524be498878d125d42d60e981eaa093074c0754529a09200dc29480af09d2042485a50cb8a560c2c27490b580c20b3284cc38d074a0e8c4a75093923e157a83bc78d167541ce3c68b50a0bb0bc439150498512067c075497b8f1a25ea821c2f10e0d41063c68ade9f8f03dc7e3503980e643f2819c4f520913c660e48f18901707244054da38096368a159c4fb056540c63bc911aa04703dc8c9501d8206022a80ac2d522f11efe07887bea01b102c8aa500b81f242d27edc0f720853ef60e790409f0713f48194ef985be3be2684c50f1a111fd636787f49c5b044c7164d83808a360a7bec25f2339366617391968e3f11946cc46158c2a1c7a7b7c1cb22e5268e1d589a29ecb1d448b24f4389fa440a770c67d21d53b7e0798fda9d330ba487c4e8981e6402a743c2db050122f627a88bc916f01ac45b48b5807622d2741c5e92265176e2f385da997f178c65f492989da24a2471c1df11c539fe2f991bc9cf71b3c8a84e7983aa05c273bc1e51ef939d62f390e09ce71b4482e42c782020b1a458c0ef116136ce1908db29ce31b2c83b4e6f87b244fa736c6bb1dc139ae35b84cf056a399a734c6d50d921b4c7338e6901ae02e405b8e3b004612aa734c6d50d921b4c73384a9094e38ec01180ba9ccf386c72f80b69c7f38fc14c4e6587fa15ca731c4a9094e100c8394e5f8042)) (q (ReplayFast.packedGroup 6 0xb4446a464386360e343d187370c86230419986450eed3f1618d838d1f8945d636991748b071d9c2c1522f876e3b2290ed21d21bd160e0ae8582a3d7085c8f5522da1f2346271bd12f21bd37b620580791bda38dc76b8d1c8b07160c2e44b23a1f2437a3d4c7a9111d28f651e8699164548ae06688870bf946ae1eb8031235547f61eb91fc9433085450c50b3a16605cc018832f1fe947ae8f58a94a453101c32546af8c5a1aba7dfc217054a3efc19d510ba2163fd2913c2a5244b205444c514184262532219c433083e466a438c217228119a611b86688b0721c42c1482190421ab2911cf23090948862ae90f9224542b633f90aca23b17c40ce911ca3cf124425c4855842e479a2e6c491081e018c2e6886b031a22a442a83cea43f17c40a38575069a01847ac843ca43b3b9c447521b881e018c90cd0f90c99236e20788daa40b00840189204a42f0edc1a4521580ae0542909c3df1b6548462a48e9ca41f141c254520d8a921d32905cf0d107d48260a182270699481e2538023240b054470b4389863608441c452039c2e480602d81c2a3ff0d7c1e451fd83ae428e1e790a3079547ee28384a6a3ef18bc32c51f58da247228f9c6d10cb9215e42b886aa17f04c44cd4e179c2e070a838c021006a10ea717c74f0c5e42fa713ce27072641c2713ca2307522b223dfce2f1aee389c02287be8b233d4c2c851ef959e2b948efc99b073a2ca21cdc39b12bd475e1c3896f12e20e4c4bc4ee381b23b8a8c2c099005a3fd21c3d099070e46128dfcadf075228c28d9c3cb079a026c8cd51ab83323fd28cdc32d065e00da8cbc099012e070a585c75d0eb62c2a1c3c39f070e0e744c15185a32e2c428c1c2e5053144de3a79136a2f30ff42534ee381ca0794771516d85ea19d2874c6d721d144e63a786d722e9436629e90d8a1ef0ff4255487190e221f285dc0570165399636a90669263140487b84a6833f1dfc39040e3815e1d4404e819f01c617a449884a9095603a407380350066008c20183fd1cca15cc1eb81ad0f0a1b5414c8ff31dc5422e3b5863b0e9919e63a387430cf134b61938d2d02320f3a7fac3cf07960bbc14c4f6382ba085c6d44a19842e2862498c5ef0da61d448ba89308cf3090c33c4931a0ce24c27a5c749079124c63698bd112622d260738b489d2f101c2b94e699d2e1dda72cc05f087938ae2968e2a9b132cd40508aa8833f02bc65f85410bc645e42ec819f1b121b4c8ef4d9d9ec6437a6c4cb49094e00d401480231cc92d2606b81ea815f02bc7a74a158dbe0be439249f1864e0f4246dd1232272225a3f9c539176d14a636a8720893b085c10a8a14815f02bc24e86d30efe1b54255803500461b4411883fd006639a43c0852922661e343c88b4f231e2a9c207821702a2263c0988d888a5312a428086270b3603a425580350532008c01980e7091a14a44f88b4702a2070c0c685cd081e47c2358cf4b158d14a68fa8bd8815f02bc432438987120cca057c49d015e236c24e8d9c815f12740578bd1230624c2057c7f3093a12340578309168e14ec5e891930bda189c2cd8b490a52463c3588e3b97b21e445a745298f1a1e545a886b1166902be24e8529015e12a26cec74f07aa419c2f685eb095212ac07480e70a5200cc20283fd13e20aa432d4bd18a022f42498c0e3013a12b4826802301fa36748bb916d01661cfc1e78931079538e6030843e93d7103c84546b1881e27ac4358558815f1ac4057914a97a700d414c47f38fe621925e8c52709511fce5e8849d0fe6236e46d918309591fce5e98bd10fe644cc71c87910bd604d45a78aa7042e475a71ccbd317a21fcc899849d0a4e04d45a38bd9158e14ec2f582170c4e166c8d5855a9b33035c074830c97a3069424e86b117a11fce899849d1b3238e409a8b470a7617ac29386270b36156c43787f30356027c8c1904c9c731e543c68135034a123425484ab01ae00d4019802311b602e4118815323aa2cd4050919b1a92084453d4d99834a127424683d50d6212a425580e901ce14a4019840507fa27c413e82a90cb64612696c327079e42ec0d14bd3893a2f468df84a8972f1ce439d866e96633d6c6964aa58bd638e24f8c1a31fea0f3224ec49d1e9d25262bf8d5e927f04146cc485584fa24b224ec49d0da61b542468e3b127e27c4369877f15b625245528855172e1e445984aa58da22f4c3c68bd092931b54552493f893a1b543698e3b226639648f991f7042e103c68c91ef112e2264436882b236604c44a48791127d4486890855ea3ef127436891f70f221e345a751f9913e21128fbc49d0da22f6424e86d123eb1e545a851f3893a1b4c8f9878d231d47ce36991f1a3da2e6a8f7c135236e437a8f6c795166946968d288969cb3127472c878d0f221b545534e59893a1b5472c8aa8a3d708545104e598daa1e545634e3b8efe396471d51e986361d943d151df8a4e477c0f55071873225c221ac65d0cae10d483851e786360cca7b1d12f06753d6e7ad87288f0f3d8c394449d8f0e127429391df0e423ffc39451df82121ca28eec76b06fd476e2a3914ea3b304247fe830c928304c44a051d187ae06748e851bd815a46f28ebc5270c4e166c8d5855f0ab6103429c8b290b7a2d028d5c86b10de22543f991ab21bd474e1cd8a88a35706ac203809f09d138e629386269c37) (ReplayFast.packedGroup 6 0x9c01a827d15420f0443284ab0c3641941e1850d23de1b7c35788a71126160c46d91d321be237420587911479160e56e89a312f10f0e2f6861b20ca143436f86af114e44cc46d8824878317b465f8317a14217720cbc5ed015a1d441eb87970f0a45d42e585b90b7e475c0cb874b06320f041e18573080e0c5c88d87bf031a160c71b88648b07085c55a8ab7158e2a6c2c1896c8f7f17b41eb83cd15ae070a18bc19d062d0f0e1e08197065a1e5c1eb81ad0c4a38fc1e643c1832e0cb43a585cb015a475c1d983d70b7242cc2f687510f2e45d45c683c10786079c30d90af197e038c17482f705e62cb40d28145037208c43df8a96832f0f5c2e580ad0b7e16e43cb875122ea2864586911b11b621940cb83c923ae0ecc85981e90c4a186c0d787c3004238fa3e1c1a501122b2414c8231059e0bc46b28d871bce36a46f18ddb19ce377c6f580f303a213fc03381790afe117c3e14ac9806a07ec21e8d651b0e36a46f18ddd19ce05e47444197833a065c8eb83b3078a0fb407482f7095208ac5644a1987ae28640d683ca91b7236c10b91c2943302b42e591d707661d443cb917523fa065c0ce83c507da03a417482f705e612a450c88648d6712343594b2d965a070a5c6c0d501a60fb2596d10f0ae528660d281b504561efe5648a190f7d2c9e10b8215143d2c7e1d991d71b6a39747288e290d562c7c5de815d13812c362f683d71fea008470b4ad780b6443c21e80d517a52abe557821715d1286650c849124722aba564cdcf1bd61aac6f047bf9c1207bc3df4aa18a4214cc86d4a9795822c0458f8bbd1ec62702356c62d0d59236e24e8adc918319fc5ee45cb86420f5c0568147069a3b640ce818d04161d442f6879722ea1e1446088db1a2a15d43a18407243e38ac2fa878d0f2a21945a385cb1669236e1eb8321015a051c1a687970ea245d446089a50bda16fc54b85bf07ae0c840a3834d1db206742a1856109561e343ca8865168e26445248b2b166a01e4248840b1a39230605687510f2e45d41eb8321028e0d344d288db1a2a1d0c460921e91b70f5c19080ad028e1e5c3a89175069a17b42df88db152f183c2b948db8b7e0f5c82a814706420d3476c819d0ea245d40c6820b0a8615842558865168e17e43c88ac717362e0c54489c5092237b22fccb4116662d8459485f923a12306296848a91531a5434b868f14a9190e2488b8c8b9b230c3bb40ad90ca173419383210e7e0c64056862d1e9e1e5487291751152236c550853b0c862a5c584821711812a865508b0d165a085c84a48db95ae2b24568853b0eba44ea454c73f22ea2c9a2e6c865015a1e5405685cd0f1a2aa22e6cbc5015a3d3c46d88a90bda0f5c3c68b472266173410b91750da6149c91d8b23080e103426f8b2b01c62f247718f3a91b71e5446d4b958a5a2e5246dc75322ea0f5c46d85cd8f1a2d1c2e68b3491b739d43c68b43166a14e491888da91532c64454507585d20fb2321c62d0c8537be18d8870978b43940564b958b7a120a496c697148902b6056892d0f2d2e062079232925b1cfc8ba832706422c9c8739133125a2d1c90282171646103c8c7492d95822e545e28b1f16b2103c4964a17842a285a593c321065e1d2c2f683d7033a41d42ee8605240d0cde0988336925b37bc88f80628c1b2e043c88b26815b2194056860d1e9e39d41eb892ca47b1b743c2492d925a2d1c2e68791166548e61098a5e9ceb180c73a460d815a21943069205954e470e3c88ac68c1b18347a787970da645d48e1923b168e44cc10b8bc916461034731cb830f222ca2591cb2300c52f261eb85bd189606bc76c45db88ee2faa056c0ad0bb524b65e485cd1735176e1eb8f4f0bb62d1c43285cd231d176e43283d7033a398c85188a90bb63d3a454c3d70bda06749028ff48bb70f5c0ce83cb079e0bbc7fa802700423b648c28753068e0d8c885853707ae17b40ce8e17025609f42ad886b115224b424685db0c0a4192731c5ed01ce181c73185daa3a3102c2e54ee387ae065c77140ad87ae48e43cb85270da645d48e18b19247602b45a391330f2224145538b410bf206bc10b91851db20f2c62681e51d812c6636983d7033a47440138ff48ec31d7c3b08b18a4732b1c49987970da6470c583821723a248ec36991c322ea06bc91c523b8da6149c75d80e30a0e413291ccb07176646ac1eb8ed91fea00844e281510262307a8e8c5ed07ae06748e883cb079e07a43028607219148d6425885e89370f5c0ce923507960fa41f5849a8b0717e429e8582a46f035c308449b87ae46140ce8ff503d2009c075849b0c0a176a91ac3d7033a079c8515233881a2d926f6c2fd1bd948a629d853d174110ce3a58432a0ff17c42b7460d87ae06742a3907f0c1a3fd41e7876d0ea6443271bce37066546e610b91b921bd32f63b4874d0c7232f2321c75d0c8546f684580368c1b183483f460f80c210f401a822c8c1b46ac1eb819d0a8e39d42f383cb1fea1774307860d07d200840138035094e46f486d507f87ae067483f8e74a3a7474c5b048259126209419d833302561ccc9148572a3af0e1c8eb89a315b941fe30790a29433286457b45cba1be12444478ee70b9516ee2dd907e94431a5c51052318d2e292268cc40f234a346287cc549218123567aa85109183103c68c90f900c51e8e41987b68e6f)))) (q (q (q (ReplayFast.packedGroup 6 0x468a73ac16b06fd39a65638b009cbb1d0c3a281289cab03ec05b4e518c66108c32a4de79bce2cea484c7911211243e3c68795121d38fe3f187ac8cdb19b43a64e2b8a761572714c76b0ce9389e02f81509c4718d45de4cdf8eda48323acccdf0eb137d66fc8d3f04aa387a59bc227166d28ce4be8a331bdb0e644a8497d875a0e5c4be4deb875a26426f3cb290b3a2d026f1c31f2181378637c8dc50e49377e37c86c282ab180c0aa4ddd8f1a1e544c84a9b8f2a2a6a6ebc3b91ba9374621185430ae535ce37a86c2915b1da44564d6f8132026c1e74d65813a35920f2c1e5079535a66b48e231ae60a846eb4d699ad20a741518d6e9ad335a414f8dd09b9f2b1c6e74ddb819e036c1864dcf8a8e458a6e2c2e505d61b0a6e0c055010d36ae0ed81709b530d8c1e54cd7a2fe3ffa5dec6d10cad2ede0238ede87471e341d144c986420d220bdc4c9030a05ec66b4643976e190c5de4d7980c219526b2c3fd006d0e8e1d191be9a4704440b043a387460e944b04d1d88061292683c37f06f607840b84cfb8e9e2e0c5e9c74f160248425e4c0d3246d2cde1ed8b36978b0bcc1244bbf85ee1c2a0cac19503aa04a25c6c31f11f52e0e18f916296f30ea41d5896091f73b3c1bc419b87520e4c51c40dd8bce153c0cd83170bce23ec2ec84a7033603723f9d2290fe62e8a5b6c6d10e9e1f0e1eb87c2966f3a741918b3696af1dac563874c966f04f41a44b2d807a01f24c1c7951305160e2c18ce71efa372a58fc37f1633048c3a64b0d88ba11dc6874b018eda22b256bc6570e920d1a564c6570e9218cc31a834d064b04f401b432386460c9401b4ac786522b1a557c05b1ef116262c485850e990e6e4d1878d0735160e5578582958f0cac01b4ac185ea092255bc0691a452ad61a7834d063e0eda557c26704a233d21e0c147069d0a4e14983c09557345c719825b1c212a6e5248b550d1a2caa54bc5f11d1e00dc09f856e947b02c489a4a37a29e1db43a5837a934728dc4d191d3160d28de4c88b61074a2b7a4d1c39f237d260e4c881311679160e6ff8f7d1a0d0e8602f843b02a20c7c7ac439b8b060e844d1839a8743291c1d0898e872b0e541c8c983071e0e444af498393060e9c51b43959622291c1ca898e929f0eac1c983a9129d2866877827704e6098467949a7823604743a649a18d9e1e123b0c7570ec123e647c8dff04c6341a2f9c5f32069259e67d8a5516f21a2c5bf48fb8bce175a405c1f310151d663ac8bba91f3097413a8cf491ef126c8eb48718d9e20961ee87c38bda1e1224dd0991c4d0f064388b3a85270f042cf83c10b5a262a0f4c2e50621009e00d859b0bda0f5c4128327230a126c3cb86d30a4e189c0f487c3035e0f3c7fa83cb0526009c75f8ee50e49126e193849a91b7169c4d343c1966e169c4c441978782065c2d585a116d9126624c8eba914f2ec44e185a1177d21c65a085a1131d209600d859b0bda0f5c3cb86d30a4e45d4313873f03ce2c6485181af0f87139424cd04d09323b1a359c6971439172e2e585a90b5a259a2e5caab0b5e25a2261c5a90b5e2682219c4c30f090f065d089a90b4a2daa0cbc99b0b3a26c2056c983074228da00dc19707820c9c3e18825015a065c1e085ed0e9621c42b6856f0f86172c19383b3065a051411890991bca085c00d832f07ae0694228841b01ba129c72884330e1a14b472a81ad03723d4c2768dc51af236d486780f309661fac431851288671d442f6923c80370c9c84c84250d66006c21946b38f2a23da357c5952006163a1e0c1970b9602b43a883d70d6645d41e087c310e21e343ca8865168e2aa459a88a7042e12446fa8ed911b61abc1d990991ca1236e0c6875122ea2cd42f68b43035a14f42ba8e93080e4872453d20f01c521c63e180ad0ea21acc8ba81970b7e16e43c6879510ca26445a18b35165618b41d2875b0d2a39a48ae4825a1321e343ca886516262aa4595831b0d2a21c23e1c5cb22651abe3a883d711fa14fc35747bf8c5a4572359d0e5032d006e00d88f88a1b1e4c5ab448584fa1aca0cbc5cb015a1d442f681970f2e45d4242874b06320cb4193856f0ada04ac0a2840704620ecc8eb8de511f62abc87e8e510a1a1efc560821716011efe2488af723722ada286c19d0bb91216056875107ae143447e853f090a1abe3b681ad22151216056850d090a23f2286c0ad0ea21e5c8ba83c1235617b41eb8785032e172c0f3817110ca44cc31688db0d5e1efc68a8575161a14dc203818d0c96223c7738b470a1a17242fa8e2a8f7f079c38683d7034a06e40d68ed907963fd46e08d691b560fa40138035219e2a8425587eb1bee37d443180f309663ae2357c75122ea0f048d581e702e217b41eb8785090a0ecc8eb8d150aea37942a18061095610f41188e2b03f618442858b1e8ac70a8c49043c187ae15040ce8ff5006a0f02242c3d703ce06b485143c39de612120cbc5cb015a1d442df85b90f2e45d40cb83c32266236c3578327161a0674432818d0ac51abe0cb83270f2e02b43a8917507862c342df85cb0b720674432913311b606342f686af0ae6101c71b87350a191abe432913311b614dc286cb470a1a2e0c5cd840b0bf3487474943c3832e02b43cb85cb035a0f0a2b1d1d30a1b2d1c3c885f88787158c1eb8327230a1d448ba85bf07963fd41e783eb07d2) (ReplayFast.packedGroup 6 0x239413989c303ce1dec3be87790c12495c3a787510ea631ec620822b1b3e01841178035088210a421f497b8ea625ec3a8878d130529867cd910a945f3e6c0404a2b907a20d2513cea92215272e265844081f7122424580fb137b135482749b981e6442c259904a936f1d3c3a98afb026a28324cbc1cd1a45257607b8f7892b707ec8ae46098ef618242908626923b1cec3bc8dde922f1d443a98b6b15ca04d44fd48f18e721cf40ec81d50b251a0e2cd874f122e16b4478891d136e1a0c4dc49178b3623c448b4953940a04c44f2491d922e1a3c33e891c91af04ac3bd877d0ea21d4c46b491d8b5a26f248dc16f0062093a48bc74f0ea2245c341868f1749245e3a78751174e19f45d548f38f222f02478c77b0ef223c237ece010e4114be29786fc91e314b48418fa08dfb23cc47886fc91e71d445ce8ba091e31d3c3a988f115e604c44d848f18d2e16b44d546fd8ea2255c53085ad14dd14be2cd874f11e214bc47985a90b5a254c4ac868f0cfa257437e895a922b289c09a89ca91e714bc2cd88f10ea628bc098895e8a5f166c478874f0ea614bc34086970d321a4c47989170dfa28ac09889c28dfb1ce439d866f0e7a163c285859503c61de437e90f11229245e3a989bf02622bfa479c753217e2b92297c59b11e21d3c29785ab0b5226ea297c59b11e21d3c3a9852f15f604c44dd40fb820203ec245452f8b3623c42d6874f132e1cf439c859b0b1e16540f1873b11e614bc281891522da1d3c2968a7c922b01bc095877b0efa1d443a980eb11af465c46b48f3891641ac75b48f18e9e1cec39c87510ef21cf447888f3122e2ea448a868b0d421a745d28b6923862e9a479c73b0e721d443bc873d0d021a5c34c8693175a246c48e8b6b23862ec2478c74f0e761ce43a887790e7a23c453188f314d21a3c34a867d14ce293453291c38b2a19bc2c781e30a161bf407590f18a621ca4082848a973b1d3c3a88b9d0d2e298264dc04b21e11d962be857b19350a5e1488297045919a63b286689b4f470c6d38722a03f1d441ee901e9be3100c2e984ac99d733ac2318df0a2db45b43374fd980423f6205dc0570175497636c822323913b3e36c86569cd339a401b4e018a163b3a0f2c1df03c9151e2a38d1c9a1738046858cee9c03380412d82551bb138066e682671c01496e55a83b8a4b311042df843ca4af1e1492ac7530771334e032806700d6334a929c7510bc61e128a5c5f1229539560278e54a4a30ab418747a98a7618b4207864709221ea2927c8fd0bd216e402f856c9ae718dc6b9524d8be215ca6dbc53f1b6d38f637a903a9bab1e344c842738f1e2712132c4fd1c790966077807e84a3099413982591c660944708427384e609a412b8dfe84e7375412e8dca84cb0994139826d04c23722132c25904a6099470045839432160a12ccdd91b9a09646f4524b8bde15d2924c40b0c8d491e0858626919f35546a58d5709fa07bc1f98455119d29f653e924714f22a1433d8a7e959729e45178217143d2a66108821315f529f69248a7d14ee1a0c53a4a8b95162b2c1088a98951708541098a8a94fb19f43478a7ca4931a2c34b869d1795491e9238bd50d0e2f32923c6810d262f7210cc69917a9011602282a30432360a918c03f2461491613a8082a48700fc03e424d849a09241b38204a48300bc21e523f8076028a91ec11502c148ee08a8190a473141c8bd523791fa17a430c81e30ade15140b852338b86068a918c26700f5487e2be85b2a43b0fdc27a8448a42300ec03e520f8a0245e2906c0a112d9481e00f9206a413078c0ba5207806610f28fec2d1060d20ee41d87c0a053041c81451ef80a608bc11486d90ca9475e10082ed048d36ae08f8daaa3a701440a851d18022005c46651cd87fa47ea873c6cb21cd1bce27f86f2a3870bd412651bf89da144a118c061046146e61e9834ca35717a42968dc6a3470d1c3c08656a30b051c85844058e8e17642ee840523f545d628384a49bc71d4c6f148858bfa06443f18884a2c717bc274514b9d1e15b273fc7830add10a629286d31082452c73f80b107ba10a416681fb006d45760308d649b0b0b4c6c24f2d83a602640858f2ca2af03e47d141b5836a068a7b8c0651ee1453e35e8d3d01c538fe0c88e3f00f944ee2588912a26b073c2bd8d22a23f13ec8c3511b89de15f48c3413b8fae3c3409d510d81360bb4075510b89ea0fdc223500988de12d480450fd823e238a3e8c03d0fa13f460e78fd0a1e30fcc22a8557082143be0808501098a02d401184a4a1cf18c436150db81ea01fa862c8390825430631b905ea1670f5c1e550af8d7a129a851d0c500fd416e1ea905aa1430fec32d509fa0be0a447a5505f8d9e417a826c6d10856455a5e8c4a90da62f44826509985e244348c6502389de408a805c2d7201535ce3648d728be702c42f9509587b6482283dc6d720f51fd61ea87f49b0703c46c141558bc2055210ec6d9043913261e984c8a06b178c84f5015822e39e27ffc03521e1228620188a0847301a411c4f2580ce3c92271c06723991386271877f09c13df616a87cb103a4052467c667119e07da7bcc46b008201f27b1c05f1db60532695c44500f234aa79dc05101113b8e1ec87849dbf017c21d4ecf85d643d23c3c7870e4136d60bd8d911a2605e46da44e7812e02742734eb98c2a)) (q (ReplayFast.packedGroup 6 0x6bc768402988be13bc15c82ab187a024c04b874f0ea2016c49c8c4707ee061449e8441209e00a40d281af0372380461b8c1f189a044c01e85c5039608d43f28190830b1d443a984af0162144c0a98861183e1ebc01e81848a531a0c28785289273016c3a7875113951a0e05f82b9055630f4184829b18921c7449c81e518a20b7451e40bf85720aac61e819506160c2414d80bf01ee312438e81e50d0628f6621871d18a2313c39d8739188a19bc1f990b7147a20fc1248f2703da0a02341c74f0ea2016c26a80b5087211040dc847b0052307c62581870d0529d602f815293970ff44e5451b807a146a532c4b1237d29763a78c5516f6294434b8b72947b1d3c3a88c4f18a230ec621866304c629d45288a650a4a103c52e493983ca1c743a7873b0e721d4c18489390cde24f41248af3189e31446228c3b05c2098c132493d8e9e1d440108fb091af1d3c3be875306161b544208f91012e386c16546838e761ce433787510ea60ee41cd8e27129a321c6448c8318fa235c3418661137d24e60f281950ea21d4c36a829b095e149426a91970552313c603803b11621eec3d781850a37389c60f41958ea60ee43a9839b032a2fc400f802500560c2c49c8841127a03dc0778c81181a146c0dc80b4927b00940158939108206545f887530e9e367c620803f053600cc00f84eb0e9e1d443a9870d029e3cdc0d28c0d0a42028c64087c110c6145c228846b087e31ea49ccbf10ea61d3c6cf8c41007e065408b8c2f004a00ac01887390e7e1d44184829b01ce053c0d28e9903720df463c8c0d048e03bc0518c530f7609541ab87fb19a90656012802b00621ce439f87530e7a0c2c18483b90736253464f8c8f025230bc49c80eb032a07741be8c79048e24f41ab8c529273327c5f8875307360ee43a78d9f188224e46418625190203dc019801f0ea228f421f8c7b2226321a647c11f03aa0094015884109d61d4c1cd83b918722fc449c8c830c4a320407b8065021e1dec3be830b0612323a64fcbf10ea60e6c1dc894d1272320c3128c8101ee0194087802b0ef61df4185830902f230bc08f8fb303aa30e42758c8f83d606940e182ab18ba3fcc62dcf1918f128f65f8803f09d601cc019801f0e9e1d44386845100fa1ed44318513095e420a47bc753076223dc641494d8ea60ee41cd8c2492732fc43a9874f1b3e0094015873f0ea21cf418583090daa28f429080eb032a0ee41cd8c87188230941378187129a255409a8938947b166c0878033003e0094015877b0c4e43d40ec8507147930c607b84750a2e3da403e4a3d8e9e1d443a983b9073607ac6408c25034a28f407b81870fa2110463d4bf1803e0c2c5f84a6394c629e42cf8a6c8ecb30c464c8c270eca062262acc550cc6199464f4c5598b6198462a4bf19d6a37320c2c75300fa01fc0c2826f21fd08d603287531e7e1ebc3cf844900fa01fc11a865f030a09241dc8c52949b3d542894915922a29320f2c30b08a2079467f8bf11952323c64b8465011a2fe25f8ccff17e2324c646846108ca32448148bf297e31d4c75183b917e1465e3a7877d0ea20b2c6858e3897e31d4c1cd8c7d190e11945f84cff8ea60ee467f84710ea60e6c6434cff99fe37363a983b907362fc26a0c753076223dc6434d0b806a008c8184cff88a20c2c04541e588a20794234846b19fb465c5ff41e588a207944f1850f14ce117423b8bf483cb1b54287872108a21dec3a7873f0efa1d443a9830b19fe10e467e84e505961af46a085091f2207940714cff88a2324c23b808b17e533f63bd874f0ea210e403084e507fa10fa377c2dd0ddd1f1e3e384e319e700542234ce799ce37a470882551a2d339e679826304ae339a679cdcb04de33d2670ccf31b9a09dc6704cf384d609b467e4aab943223e45554cb99a1633cc65c8cfea4af041c79d52258aae11544c951c3944a12745204cf39a1609a4137825719e5468e3648dc50df21c8a692c45f08a634928d0c1050119465e082808aa12f425c21c516d8c261e122e7c4c70b9e48e24b0c9510f2225827e2c75d1f89454e0a383db0be2465a218c6d70861429629d812f0ab5139e21590a51d0510c62f7843109cd36de2158db69c370074016822e921f16fc68a4821921e24222e3c4911042171a6e4c6d31c3533963a287490cdd23d623288f49977036406781ea9973098c13a826f1b9132de06d80d911d924de65c8937196e0a7465d4937853e0a846724909921224da878cd490c8a355285fc5e10bb933fe8d08ce099e333c43558cfea11b14fc2dc85949f3315a421f4d01813602641ea83cc99c7026c04c83d3211922de45b8f991edd32e665c8ce305463402841c441090d10d636b84349fc31d043a291a29bbf1b5c32a43fb8bde10c41fd907a97630f5415582e9079e07740754bab813602747f04ba785220f543fa8ba1859603fc05a4b9d9d92132402e8296833f067c3134a6797fe299c6544b69854e489432549c58f2227124c0c1030f9125be2de86030c4d24f63a8875312de260409a893c95f71d442e04af380c208ba533c45f1939260e3c68b4292f706944dc48e581ee03d463844bd897a454c326452f8e660cca214c83d10e50626214852f03121d4c304c3b9190d10a63a9897b13620e6c3a989790ea226a409a89470aae235c2cd875312f21d3c4dd895f042a) (ReplayFast.packedGroup 6 0x35141b88d529633048458c4df189de355a6d0c16f1a890a06168829d0501367e0e781cb1a8a40dc6a34d33907a1f54699835106e20d7c6a28d5102fe0592699ce8d1aae197c685c44d19ff11946b04cd59aba35440c5877512bd327e6a88f211a91323e3318d60820b01b408280ea98ff117c2318d5b0c323572631c46504ee11247cd808298bb024c16d8f4098b70b4c16c8d4f1f2a353262bc2771ac131467ac90c2989b01c4601923100f6352401c81f9008200dc7ac8d549877062c61d4c3d86be354261dcf611ab9078e0f18170951f114c6aa8055151d30e62248c258cca3582602c10321aa32d46078267007e1742161cd4d1a92353c161829d04d2286a532c1d711d925260ea8fa49227007c04341c587e6303c2778821184a30dc3228d4f01f21c5c60286651a960bd40e28447122614246ac8a6520de44ea489c10300da3ecc0758d4503b225220e2c645009a0fcc41f88372276244c6ac84af03891a8e1378269196a30dc6a741c5908e1ed4422889f181e174465a8c25186e14246a78717038a1a8a2e8c0f700fd07163308d630cca352c17a8071108e1ed479f882109de01ac07c903d0ba232d408180eb038a075c7a082d51aa530166028448986f307c6ae8eb31aaa3b5c6a4804d184a01b44108e011abe0bac1f98103181e13bc0358c03062a23b40e981d503ae351c6a28091022a15fc223883f106e1e7489d81f11ab2453c6a64c25983e35747598d5507e6040c2878d63103e1c3c6a78ed71a92302413682571aa2352c17383152042496a60fc1030a1e166c60e84830115307602a8eb6983303e438b8516981f117c22d8453196a30366ae8eb31aa9174632f80911a8e02546ac80931a9a300c40f86651ac6352c28486bd1a6612a449285d11cc90fbe13883ef23f930263308d5521e2115c85b8c05a3f21a8a5f8c29101c62f1e2838df0919b01a43e688cd10a2005c24b4b8581264792579c25d1ac12b9e33384fd1e7e1fec224801703ed2a3e228808694bb03e4170825b08be099251ec4bf241d27e63698722913b358440fc81f113a27e4805489d913a27e613a8269196a27664d28d48913b1c4c07c845d09de22744308516913b1c4c330845d113a1e54353481f88ba1c4c07c84ef200a207a4eac8450f6642dc004807e9397043c7a8499d8cce0fcc27e844e930f3e7c2cc4975868e3bbc4b4c05d029906160c28969074a0e74599496995a20eac574494d81a63ad249dcb3b13e604d456e452982da0e7e3b68592832b06541cf89d9026227521cfc12d025e2a3a0cac969127604d44b14185933e25d41cf89868147028c6d084b51ab5028e25b84b11ab100a60148dcd0ea60ee4051877b0e9e1d443a986d503ca309476b8c41032a320c75990291f5606142948c87190213a432284b7170a26740988ae6832b028c0f28c25032a06242bb8e79185e15f463e40a3832a028a341c3f3216d08d63a7875303f208ba051c7510ea6474a014c7530772028c1558029032a1d443a9830b061248544a6839b139630bc38682350a5a1a0a11ac179007e320407b8235190630c42778c7c9397317404b80651f66075427581eb0a4206940d78c8118723fcc07b811318b5145601080b4846b186c64284f113961eac42e8235095e14524e5cc8502221f541f38c7c8d071d3c3a88527190e10e48898c7a846b1d3c3a892431ef2114421c8c7a83cb1d4c1cd40af881e14e491040a3830a0794051830b053622d40d287510ea60ee41cd814f015e2532051c23501ee0794014803f0ea60c2c14d83b90736061434180a30f761ebc03f826f190d1a0e3a9839b07721d440d281eb029e25340bc81d5185d08d60f28029007e1d443a9829b0d060ee41cd8185190203bc643826f04b21eb43dc80a3034a053c11a894c8d0707943a8875306160a6c1dc839b030a22d40d28683029e2532495ccb3193a199c62c49178afa0622341cc0d116a0694057c1a7216a30e2014c1e5005202bc0c2452580c21102057c0af005202fc1548d0b0e9e1d4c70d819506160c2414d870d0d06149425b85298ea614a2292c0f70ea21d4c88b88b10f820ee41cd90d10a491a0e07b874f0ea21d4c0308441095e445c45887c107720e6c7138525929a218c0bc8513185e13ac7d940af805202fc1548d0b032a1d3c3a886d505361a0c057919700c2114422084af0a4a305446bc0ef222d02be0f28029017e0aa4685874f0ea6386c3bd873b0e7a0c2c36a80af182a1c7460d86c311ae304c2809173095a149448b81d303b2176248bc73b0e723e2c3378a5c91af1c7460e82a90daa1cec3618c1b18121ce43558917182219bc33091111256297428f88d6922f30743bd873d03a6075c0ec8c050bb2303c60c87890b8a2f1a057c195017e1a0c14d80ef015e445a341c7510ea60ee41cd90d1129a320411ac1870c4a320a057c029015e06163a983b907363032057c4af005202fc1548d0b0ea606140578235096a14a61dc839b18f508d63a983b9073631fa057c7510ea602ba0c2c03b05521cec36a829b0d5235cc36191110e3a315c6548c6303e60b6413182831ef60962057d1fb015d02fe3a983b907363102014c6830a1e02fc15c8073032a1d443a9830b06121c34622845f0a52313c0148487030a08d460f891580ae054a11ac74f0ea21d4c48b89f90d2e24520c2c2ab0e7e))) (q (q (ReplayFast.packedGroup 6 0x351c04880c30392307c7a08f3f0f963c246ab8667052e35441a98923048234c4579825f002e35246a78cb5089211447564297a41203146a5866700d2047c6a38091018607243e58f0907be048c090801f0062300c1a8836915da09043a68d4d03de46346a48631052d0ab68c48298818b048c0908c0305b20ddc3a68a8f0c6e0312061c2cf0062030c12386bf1ac6355c15680c30196043c015803918060d441958bb50cbe19ac37f866d1ac22c04091854f1a8a18446af8fd11f7a1f7c6ac88470d7a30246a6845d0d46356a5dac0c3059e2a3e01882488d7f0ab406182cf00621b7c16e82d71a9a353c35f824920761b2492846bf81860b3c0188247055a0b746a686bf05c6354c36f80c3059e00c41b9866f04911bae86a80ea85b300c412342ad81860b3c01882471aae00cc0158025003e030c16c8d6305ba35348cd82e31aa60f141b881290a9e0eec16b8d4f124a0aa41a682cf055a35642568bf11efd0ab6019802b004a007c06182d91ac60b746a6919b05c6354c1e283710252152c2a780311d1e35141a88d4705ae353c49282ad0776031c167810f0072300c24686eb1abe3ea475d8d5b151e2b8c2be916d1ab92b8e61c8166951f11442298edb1aa91bae2e2857f1f7a1bac5da42d981860b3c087803105b2141428585091ab6355c6af8d59151e093c1a88c0f15c635142bf8fd118733b348854ae38062030c1678a8f049e300c08f812306ee0dc46a9909920150316195811f06e20312547c2d91aae14246ac83f70a16357c2828d5b0186032c0878033003e00940158c030cbe358422e8449107e1f8c8cd8f6f0cda049c6a342d980560b3c01280c30066007c0188c0323360b64124866d8cd619b216cc033059e043c01c81230a9e049c2a58d45095a351c6ac870b0cbe355c45b86111abd03168c4892507a1030e6a582df1aa60b4c6a7802b0186009474c40c39a960b846b185091ab2355c1fb850b1abe009462d8d5b05b235341698d4f05be354c06580c50186043c019801f0056466c1e283bb1a8e17147b787e50fd63cfc42884970d522b8c6a481ef0f3e00fc65a8a8f1871316e1708d630072141462d46a38d460b646a5508b83a20edc1b08d52a10700e40b8506f82e23512812c6ab1a9919e6194867921151f6e170857f0cce1f6a805c2db1a99401627982e31e813ec612d90da9f4b30646b04f9f89da14427cac03907d93d361758f4c9df3200478d88470f561124004808089c7138c2234eb79e122bb2681c4771ac130de4318510981b03dc78b40399aae00e460648b984c63582101c4531fdd00e661b8d5b09de080c6a5803903a607640eb8cb51a8e357c6a980f70afe22e261bcf171ac2080c6a5826303aa074c0eb8d451a8e354c1ab8c371a063be476580070f623ada61bc625186d3de63bf87289e3b03d478bc06d19690c1e16b83069d6f02042328d569a0707540e98d451e3a351a101c1d51a8a0394101824706a2355c0368cb503a607640eb90c71abe354c7e887d70fbe3c9c4238d0303da07e41008d491a9a3a1c14d829d1dca353a681c2490cbe355c6b084fb08ca3022101c1d703a6080c10083d098c735241378d608c0315e488f8601110e210a61bc1d521ad307e27e8d56981b07546a24c098afe11325dcc6611aad2b060088d4d089e197c88a4a6da3ae024c6a643078e220c1a517c351048d24fe3308465145e1132467ceb5196920c60848d4e8eeb0dc41af8d451aa205fc63146a385a20b746a78d63021a14147c542c387b23bba136c70f0a2d095e277803f08ee17443da886301ee1c5428b41c589da0fd424a406d84ae355c01c8d61104201b40e28d5d183e356c7518d5507e609b44d28eb721e2008400f8fb51a8a15f416186a304922b041738d631812353a351c24523ee3e9c2cb8a6c85873adc0108d6104ae07146ae8c1f1ab63a8c4d290f10072475c49f824b23ee0b0a136cd6104ae07146ae8d510eea355c60f8d5b1d4600e44d290f11d6e008453c91f7158229fc3308d6284af09b46a28d57007220c46a98d611042040c03689a51d6e095c6a490f1004209a43518d4f1ab60b9c49f902520523e9c1248d631aba165c6af8d030afa1e245dc426d8072358478b89a506ca35241368d508d4b0b9c47642579d6635747518c1f1ab500e66a58d6102061a946b180391a9e3b5c75a8d4900aa095c0e288cf1ab91a966a58c0d1a9e00e66ab8d6104ba07146ae8c1f1ab63a8c6aa83f308c2199416981031d6a269401c8d4921e207bc35241c59ac240a44d28d5b1a9207146ab4c0d9ac20bac08183150e3a356c61b8d56906320c475b41c5838a307c6064c098e223022418cd6105e6008412383711a8a0d44124865f00da040c0eb801d01d613ac02a8d5500a635247bc8d5121e209b48fb8d57038a0fcc22b8d5b0892293c7d388430902357c7658d5d039e20c27bcc2f306be465475b48318afa060c0b246f18cbe20c46ad82ed1a9a0b9c6a782f51ac6019c167910911123de43788f7b8e2235827bcc78911ff18746af483185da353404982e71a9e0bd46b18067059e03a407280f909e61c4c3e687c510621f8c37686f10d561e246ac8d5f0c22170c2ea8d47218e064a009c1cd00ce0d5c47f8f411e8e1fec009824091ff003400788fe9e6f0b3c17382e91a96354c0f983570fb709043ed91709c37) (ReplayFast.packedGroup 6 0x160457982411abe353c00b81ef03ea3ea422488031ab601e422e827a850f355c0348d45021e0094015803901da30340758d5b0a0614046af8fbd1ab1033601880cd050e3c742fb8d4e850f063406686a300620a1c33546a39aae01a4012802b006200e427584fd09f6358c6af82f5049e03ac19581290a9e152c5e4466d8c363572335cd5700d2351404881c7021e030c7a3857d0bff35742bf85e58c36357a066c18d1aae01a4012802b0072179417a80cd06ef13ac27786ea819b01a40c685e505ea0b643358d45038e02446ab80670186043c019801f004a00ac01880391806033476583771fa245c46af85770a1618442a78b57048d179672e8ce50cde1d1c09445df85d20bbc6a78d4d1e3a096c5c2452b80d23514012802b00723fc40868d531f160d5c6a544c7878a35320fbc1f71aa9125e12d8fb1000e08ea1f2c2e706ef00c451743559e8e0a1e1a8824a847f32d40fbd03d1ac103163f4882f101e1f943fd81f306ae3a1c11d82fd07c901a66ab80c503ee358c17a8d4b00d20bc46a681f30186007c06a82eb1a9e08fc612823c847f096c4674069818a07dc6b182f51a9601a408f8d4705e235340f982eb1a9e3c7411f80e90122030c08780330ff21fec79387e31e820a1c0c984f50d520dda0fbc0c503ee353c08f82e905ca0d521bbc5c3095a35620fbc1f706ee352a1efc8ff1ab50dde08f80c505e60bb41aac12107a1099613a8d6083ef2bcc78e82651abe13fc0fb43539e3a199c1aa89d883ef08fc034811f1a8e02440618f411e7e1f2c78480391aae199c0fb88cb002e0d44227857702e9099660f8f1d1e2e08fc034811f1a8e02440618f410072355c3338ae71196118c1a88fcb1ab908fe06280e901aa047c6a380c3004a00ac05e81cb0392357c6a98ebf00da3a641798d63196a353c6a5825b1aae31fc13240c59aae08fc6b183df0056009401c835301d603146a580c301da01b486a8297981e099465a423f87be00e414b8d53018a352c09181210186300c11f86a906ee1d3435d83ed1a9a0d440f98f050ff23c9c143437780720a5c1bb8d52847f0f7c015802500720d4c07580ed052e354c0628d4b0246047c0618033177e1c1c32f870d1aae358424b8d590bca129c257852b1cee356c1a884ef08ba144c7c4823e892f0f7c015802500720d4c07580ed018a352c06184f500da4354607879b19690f7e0158353018a352c1ddc5ff1ac10dde1ba83ec86a703146a5811f0242035c1dd835306ee2bcc6a78ed106190dde6ab83df1ab603146a583bb06a635342758069023e351c04880c3021e0ddc6b1850b0a12357c6ac81cb019a1f9c7b7437783e613ac08f8d470186007c0fb866710022e1442381cb06ee357c1fb85071ab10f7e1dd83531a9a13ac06b82971aa603146a5811f1a8e030c0158fc30a06355c6b18d5f0cce072c5c243bb81ae0a5c6a980c51a96047c0918c0d05b2356c28185010bbe0eec6a38c0d1ab614046ac85031abe17146b186731a96355c3338a70877722e465a8f071aa209846b0435389d60a5c6a980c51a96047c6a380c306a6072c6af850b0a0601b46b18d571ab632d43338c0f0f36097c6a88361076d0d4e27582971aa603146a58069023e351c04880c3003e300c06687cb1e821f9c4448f3f06a6358c1ef85011aae356c333837707e635541dd86a91f0635821ddc10f006600c414c83bb0326170c25586db098e1e121bbc4eb01ae1124459837687bf047c6a38091018613ac0628d4b00d203343f383531ac63d0479f80d7021e007c6ac8f6f1abe140c6ab8d5b0cce0fdc7bb844906ef32d4228808886a7043c1ef4297823e351c087829706a61f9c1bb83df8a16142435f8d5e86ef0d4c3f3829705b2047c6a381c907be03146a5809102460484061802b006200e460183770cbe355c6b085ff0cda353415684970d521af46af8d5909f61714466466d8392030c087803303e62e143fb819309ea1fe42e18d591e4e12b435482868bff00e412e82631a9e041465a4497855a1aec35e874d217e1bca1bbc02b004a00e407583530fce0a5c16c811f1a8e07240628d4b021e00cc1bb86a3092e35643368ec70b86064a24bc2970d46355c16c811f1a8e024406181c9018a352c0348121024600ac012803901d60ddc3e6885107ee1c2c034803918061aa424b85c30de61d3435d85fe8de7163430846a3852e0b6408f8d47018a352c01981230056009401c80eb06ee0d4c3f3810f1abe1a8c35fcf6f1ab11a8e6a3866d0bcb12b425385e50bb119b603486a90d7a17fe4058d4c86ef355c2778d5b0a661c221a9c29705b2047c6a381c9018a352c0348091018603346f88297023e351c0e48091018603146a5806905b203340158025007213ac37542d9804a00ac01c80ed181a03ac2828d5a852f047c6a381c907be03146a581210186009401580310072358c14b80ed181a03ac6ad85030a02355c6af8d590cce1e242e282d9115e213c37988bd0d520ab46a642d9981a356c2818d5f0a0235642e280c10bfd0a5e6b1811f1a8e07240628d4b00d202440618c1f1e823cfc14b85771aae26747a18d5508a2370467f8cb4852f047c6a38091018607240628d4b00d2307c3e588891e120a5c6af8c8f0f120f7c0628d4b0242047c061803100721bcc35482ad1a9a2bb41a88174852f03146a58069023e)) (q (ReplayFast.packedGroup 6 0x35246a6829d0e6e367c120c1cf03a2386a0b2c0391f1d049e120859b002600e46a7824b04ea354409390d706ca05ba093c013024e3ed46a241278f5620241268d530faa0734093835102ca15f46ab412781da03540938df121a9093606a91071a920d7c1278e8d03da0a046a6424b9a9e09d42cd838519a9090606a81f5220e35220fac03f01da01fc133883082ef004c01c85770afa35141b8817683e718c432d406f83e6208478e8d4f181a356c01c80730332355c23280ed00de3d346b186611f52004c0b8816f0eda163c74887470cde26620f9cc0d0c4a356a0b3c1671a8a20846068d5b007201cc0cc8d5708ca18743128d5f0b2e15fc46f8e911329059e60681671ab5066665a8f1d1a9e30346ad80c1002600e417582e705ca358c6a58d4d0cc6098c3fb8801108e355c2328f431df215dc0b881678c4a435a0b1c03901da30346ad88211e3a353c7a68d6301d6355c28080c507ee3562093c0651d1a1c0c6a68d4901260b6c01f8f02821b0b9c12383711a8a0d7c6a8817f1aae092432f83f308b201040868d63183e112442387b518ae0202086c65f00e200e46b0810d104201a46ad410d981a13bc3ba40c588ca42da061c03900e244346a687b3103a1eac4248065104203ac7c582f505e6353c6b18d531e3a09d438884f920a20c1c1f186ee80d304347a640139aae004c012c4fb09de0f7a009c025005600e40938d5f002601a46b1850b01d643546ab81631a96303c015802500d2358c0938d5f1c02353c061806d196a30946c240c380d2358c0b18d4b024e357c012802b00da380465a825b1a9d01a60b38013024e357c01280c51a8e01a46a78fb71ab607d40b18d4b0186355c333802b00da43d40848c0f196a141c6cc83151e8609546ac870d108a352444482a9204a1bb20b3c013024e357c01280c51a8e01a46a78fb71ab6355c0b18d4b0332030c036829680d3355c0b18d4b024e357c0098025005601b47d38cb514ba356a009c1f502c6352c6ab80691a8a030c0f981670482358c33380131aa60ba41778d4f1a9a2bcc44e87f71ab620044239105133a35647508d5482cf03a40fa81631a96049c6af8d5700d2351408780bd181a3c746ad8d4f0a560bac17281671ac635343ee86671d6d09060fa81631a9601a46a280c3021e0bdc1788d531a9a07341ab8f9c83e707d40b18d4b024e357c0628d4700d23514061810f0baa356404a81f30482358c17b8d53039a3e02120c1f3018a351c0938d5f0baa35642e181f502c6352c6ab80691a8a030c33380131f26354c35582ef1a9907ce07481f5024e357c0348d45021e02f46068f1d1ab6353c29582eb05ca059c6b18d4d0fae212c1204163824e357c6ab80691a8a07cc0368cb50496197c0348d4500ce058c1738d4f1e3a030c1768d4d01260bcc6a981cd1e823cfc6858d568497049c6af816305da353417a8d630126030c1738d4f1e3a01a46a2806705e6354c0e687cd10a20904074810f006200e47cb8354848303146a38d570b86175445e8d5883e715f4336416383ea07cc6ab80691a8a043c018806d196a117c547865f089a210c765824706a228040b18d5302fe30f20facd5700d235142be8d5d024e17920f9c1271abe00940158fa71ab50666012802b007203b460680eb0a06356a093c0310332352c09382f3145e06646a5812705e601a46a281cf1aae15fc0628d470186043c0f98f470126131a0f9c03103e9049e0cc8d4b0062354c0f981271e3a353c17381f5850e064e32f8248824f354c0938d57021e01a46a281f31fa21f7c4238f2b0332352c0e7857f018a351c0928067018600c47a38c5d0022353422782ed0cbe064c1278d63210a1e2449341279aae043c0348d4503e63f443ef88471e5606646a581cf0afe019c06181271e8e31745604127818a351c0938c031e3a353c173824d0cbe0a1a0f9c1991a960f946a78f1d06a201a46a281cf0bea03146a381270062092c1238d210de106660f98d4f018a351c01c8109033207aa0c9c0c51a8e00cc04980951a9a064c6ac41f39e2e3c740348d45039e355c2bf80c304b6033661280cc8327142435e81a10959033682991d1089d031606281f31ac60094015803905d60b647c281f31ac601a46a281c70122355c03380c309d6142428585050f9a35646af8d5b108e0fdc2bf8c0f088d03160348d45019a352c0c983571aa60d446a780c51f29064e6a780c51e3a19ac6ab8025005600e41bb40c59e3a07cc6b180cd1a9601a40c68e5d1a8a071c6ab80c3021e00e407482f705e2354c6a68357018a19ac0c984fb09de170c6af8d5b0c22152c7a441f3819a352c0348d45038e02446ab80c30cce13f40fa81f31a9e3c741a98241196a0d5c2ef8d5283e707d46ab80cd1a96199c0348d4505ca0ba46a68d5303e63cdc1ab87db0afa09046af8d5d181a18646ad41f59aae03346a5866700d235140878025005600e40fa80ed181a03ac6ad85030a02357c45b8d5883eb01a46a280cd1a9609041ab8d5303ea3e52120cd5709fa01a46a281c70186024403387cd108e1f2c78480cd1a96199c0878f2511960904579801703de353c2248d4908a201e47568cb483eb355c27e80cd1a96199c034818d1cba35140e3809100ce030c0878025005600e41a8832b06fe04a41c28537050e1f2c3e68f251e8e232c78488470afe) (ReplayFast.packedGroup 6 0x3c1426341f580de4354076806d196a020c6078d5682bf049c6a7800d0072351403780ed00da32d4032888d1e823c0c55b87ab0ff6001c041823d088a355a03ac0930122003e6a683c51a8d003603780d701aa033c1dd400380de20c4001806d196a0034133825b02be35240fc8d4a801b01bc076806d196a019401c8d451aa607340068f410ff622343d5800f1a960d5c3ff8497048201d411f400f800601b465a800f007e3524071c1f900de0354123400f800600e46a28d53039a01b465a806500de03b4006888d0f56035486a8dbd04963522006c0031aa600e46a2806f01aa03440098093012a003c6a68d59001a35240fd915d1aaa057c07187ab1e3607d46de8d4a83eb0d5c11d415f80de03540368cb504b6091c6a540e380de01b465a816721a9003600180391a8a354c0368cb504ce00346a5835711dd003653680039aa601bc0718d4b03ea07dc6aa90d50026024c6a68201012a356403780d122ba3524006800306a200e46a281cd01da01b465a81271a9e057c86b824b0f561f546ab8fd10bc9092e0368cb504ce08fe03780ed1a0601fa0afc15f1e2248c20fbc06f106201bc86a806d196a11ac0fb87b510c63e920fbc06d047d07d601c8d45039a01bc076806d196a019444687ab0482049c0fa81f71a9d090686a806e83eb00e46a281cd00da32d403780ed06a2034406780131806049c6a787d91aa20d6c1b381591a9200fc1338d031ee105660fc8c50824f042403740e386a200e46a28d53039a01bc076806d196a43540848d4f04b6355c22f80e30006003c7878fb0807301bc0848d571a9e049c6a582d300da32d412d82550aee00e43d5883d1e360564612823d002e112a0acc0390f56049c6a582550aee01b465a84631aba30942c3824b1abd00e6009803902de01b465a8d4f024e352c12d82550aee01bc07680d1019e004c60183510eda09046af858b0b0e357423181f500fe020c6a4804102b207fc6288d5484830b4c0368cb504b601bc27d90d5181e038424b800920362002066c06f01da0332093cd4f04aa15dc03780ed019e01b465a8065002600e40b7876d06e20d941b78d531aa20b541388d57024e1eac6268c3b1abe13ec12090d5181e3f5400180e0824f355c0368cb51a9e00e4009816f06ca354413883711aa60b5412a857700de03b4032883d1ac2119412781271aba3d846af84fb0482365a127c039002605bc1b282550aee01b465a865f049633547b08d5e849713ec41e806f00da32d4226845f21a901be0378d5682cf010423585d082b301b465a80130072062c0b7835d1aa101be03780c902cd030e1a88013007205646d0406f80da32d40378f1d0186352c169825b184a0d546b0415b802600e42bb815b20dd059e0b38d5b00de030c6a582d300da32d412d8f1d0496197c6b0835509f623fa125c1671ab601bc0618d4b00da32d46b086651206231447f416780de030c6a582d300da32d412d8f1d08be13bc612879a81c701944468f411ee23f543d587fb000e020c0ae823a8187059c17a8d6300de030c6ad889d1aad030e0b3806f00da32d4061826505ea358c7bd82cf05da35341798d5308a23c740368cb50026038c12587ab102e020c1f78d510c4a3ed486b424b81263c740368cb500ca22340e888fe81c70bd46b184ff11fd030e0b382ed1a9a0bd46b1806f1e3a01b465a8d6104ea1c440618d491032066435486ab103635643d78a3d207a3552061c06f02ce0bd46b18d610e2201b465a827505e60bb4038801303f2030c8ae8d5508e229541258db30c3a038a125ca551ae62ee452840c383f201bc0368cb504ea059c1768d4d05ea358c16780e901b601c40098d590d56030c81e8d5500c200dc2008d570d8e1194529416780e201bc0368cb50072092c6ad8f2f1ab2355c132824b1ab601c401c81671abe140c41080ea82cf01b465a8cff0496356c0388d6107ee01bc78e806d196a00e441080eb0a0a358c330871105ae275406287a1103a227c4238167060e1a9c3da8d5107564912125c07100de3c740368cb500ca00e46b0882104ea1c5c23b80eb09d6095c6ab881f1ac6092c2858509049e357c6ac8351048202541318d4506ca0dc46a88f7d1aa5098e2bf8ae32216001442387b501c1095e6b08d570cbe13ac0368cb508ee01bc40f8d630a1235647bb8f3f10c230620ccc2d1052d01be6a7806f1ac1059e84581cf1a890596172831482c7475c58182ca81c3117c2e8406f80da32d401c882100de197c1a980e11a9601c48888d491aae19846b180690331038603786651aad01be03780e102c501be0368cb50072300c03782630d4a352a037c30500de19cc173816380720b6a037c82102c6352c0b282e72222352403782571aad01be0368cb5002600e4601816700de3ed46a8891b02e2062c3b68d5d0b0a0816102824884af01b465a803f208e3564280819984ae356a0b1c3051ac620840368cb500720b840b180eb0332355c27e835482c70b840368cb501d213ac0b18d5706ab11943cd416380da32d4009803902ce058c4228f091fca05ba1a9c06d196a098c1378d4b22223522182c03905d60b6e60188ec85b3015475a4297853a0c12143c2d309de11743328c1910c23cfc3fd8fe6820b1424175810484ab004c841424d89de114c26c424b9ac6142c6af81ed00d6303427581f90402))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47d415b87288fb314248bd47d18cfe18ac92447cd958e00dc31f8f648f97007492047bd8a1212923d9c7910f2a2c823d2c7910f2a24ca294c60b0a511e863b686e511fa3b4c8464225844a19523cdc0330046054a3bac27d1ae51d9e8208adc8e6f075439b4225a0d2089432e44f78122171427b922a8eb314fc8534737a48e07aa38dc7950e131c244a9812f025a2bba384c9a9128e04d44bc47078ec21d9c590454b8216152a143c25d050d1c0e22e8d248dfb13cc8ab40dd80620372013c641004d006e320801a8d4b096c35246f989ea2402379c4b10389080e277820283331da40cc40c387b2030a082c09d02091bc6077921084b300ec12c46ef82fa44d2376c579223d09960dc82648dd7120492b46cb8d964002374c6c91c791b9629f924e8dc704044de402f805e3ffa370c31f17a50e8676d83a08d8f1db445046bf87b62b2235dc32b163d037600f80dc8d4f0cc48f546a585f240e2351c0f520651a6e3a98b828d071b246f044c38eae1d620cbc4c3032d0e464a783908cdb1a548a8466b81fa413a06fc0fd01bd19a602e8eec8ccf071c91e4649853e48fa308c5d51d8d17fe17886bd20b117de0e8878911d5179628f86d10df641822efc813054d161629f858e8b0318ac334454b8a0a00e2297c751215114ae2958bdd0dd22f82295c6e30dca2f6a27ccbdf17ca1b845f144d991f605ba263cb3d026a27d2213c4272361130e26385a30985131e26385a70b5a2d9a263c9930b3e2652256c6fd0e51125e2f7856c8927017c7cc44718a8223f42dc86031b7108161be837f05e60812227c31f19f507ce36581f2889713bc2894411808e104441d80a487df085c44888230a5e192212ac06b04a9095e31e8fde84a7095c12943e58f1a2a1a1f1c71b0f090f7e3a4832b065245248d843bb825a04c44f6436b8cfa46a21abc35706d6296a1d7c0f30076412c7bb4377804200c40a6437381aa3ff21b7c031006a41c421a843e86d729641ab8409149d0d7602f8fe886af292c52c4355826a424a1a9c4fb0af2111c183c4290b65030641f87ad088e030403e43058a021292176c1130fa10b8627b90d285b7017402c81c285a7103c910429d823a440214bcfad177e0f22140c31f1bc646f2138d0690446038a135c1190345099607e826380ae02d212bcce704c23382003c0070d36095c34a86891795095e34d825717a9094e6738ce104be094c67742578c821a6c46042558d0613f43d2424f8062007c116424b8d9e0a441ea82ca8483285413c423f8da63a5211ec6c91c7a46446b9423b8dea430211cc6f91fd90806855880483ef103c32341f58dea37220f7c143069906d618f8347210a08840b58036833318e433741938cae1e04807417b998a0f220bbc6d50e51059e28084c50951057e04e850721e5003e0078d751ad60a746b8415d8a463aba037cdb500de05746c0818719a105760c0817d1985056e3a78f1282b3039412441278daa1b6c29a407180e20562086c7531dc5038e36c865a81a30f6c83140cd8fa604e2065c59f22d5031e36782910d89030e1108149069901d63a4874106f501be0bd818303163302036c4f103a2223201cc2f71e3d009608c81b4802713c407984b30b8a06443f587e710a21ef424980090149003e0078e2505423762007c2a3053e374a003ccdb1dc233745bf40058e021c2428486c48007000c037806d196a04246a782d305aa352c6a98007001e099c0028d48800f000c03781091a9e0b546a982d11a9a0b4c6a580cb018e00e46a2806d196a355c00387ab1a6605dc2ff400780de43540368cb50212353c6ab845f00060b546a982d31a9600e46a280ed010630140bf8c9e8007000c0128d56800b01bc06a81f904921dac06880cf00da32d40098c0306be0dac6a88c5104e235540868d4e800701bc06880cf00da32d40098c030006001c6a58005001e0d7c1b583731aa209c41358d4f1a9207e40ac810d1aa9003e0368cb51df6318a002c0071a96000c01c8d4500da32d4002817f1aa20d7c79083af001b0c848dc4005800a07d43d9881d0f5620f440480391a8a071c6a38003000e352c0938d4f00de4354006836b06e6355c0078d49098e01bc07690b903321aa43868713217a358a007c06f21aa035406880cf0026300c0fc81591aaa064c126400d800a07d43d58809007235140e38d470006001c6a581271a9e0f146a6800d1df63522006c1f10501001600180071a9601d401c8d4500de03b40368cb500ca3c0c002803f1e4a35241a880e2800f01b465a80071a9207bc03780ed0006003400787ab1e3608ec0618809024e353c1408d4d047a00e46a28075078a08e40e38d468187001c6a481ef001a003c3d58f1b0476000c03780ed00da32d403280c300ea2232007c0071a9201b465a803f001a01bc076807f1a064352003c00d00de03440368cb50026057c86a800f0f56059c6aa800710021fec42380cd012602546a6895b1ab103360368cb500de435407680651e82056c6ab845f1fa60382003c00d00de00e46a2815f21aa003c3d580070476030c0ae80cd1aad001e0368cb5000e08fa007c00300da32d401c8d4502be003403780ed00ca3c6c03a888d0186071c782800e82bf049c6a7800d000600e46a2806f00da32d403a815f038e073c6a38d5f21aa07d43d58f1b1aae29746b18e7706a2) (ReplayFast.packedGroup 6 0x1b44840874f0c5e455462842bb8da21d3c5ed8b810bd6149c32a82bb0a121e1c6ca82b721390aee2938ebb057608fa32ac5270e9e1f6c11f422597ca2db454d874f104233248fa8061044a00cc1ff82811de9089666491f500c218bc3b586d10e9e208433a8c51151e090c5ed8b81044a153c37a86fb14062f42124c82114da2b5c32a40758c6a092403a4c518da246c47f586568cbb26046e0865c989b27ac319844e95371e3454d4b4b8cfa2d2a5e7c79520e52d2e3c68b5496632f6c36985271662089254bc41b152d1fde2f08784875b20843fb43ab875a0eac5204a8196961a2c520499d806a008c116499993321e3453d868b179d26663c6867d0d2e2a02336c66d133a19b44cc4c3d8e8e175a61dc6c90dea1c820b4c76b06f60df4122816922cd30e63a885410e992b763a889d515b9309628f853101d5307e2eb877b0e99303e3c08722981b0fa41f580ea9443288455e4c098ef21ca2017c023005d3016245906b1d69300e3c68bf18f2a29225f2c78d0f2a292434b8b508c731d1c31c8bbf0add255e2d185af12ad2f8e3698224977f05245df4be1858a08bc1644bdd80523db22ccc7470b312f6e3698eea97af04242998f79248d2f4e2568aa48eb31b942dc843d0eb12f3637d867297972ee4347879510312f2630191da977f050401b4bb98f262f5a5dac2431c512ec608b837e8d771aec6834b9987aa427a5c8c54916012e1e08c814c970b275424b495b92b632fa5c1cb771cc52e063698f868b2314fc2c84b7f8b721d622c8c8fd0b72164211ec76904792c660a38b191a292dde3c6879516552dd68eb86728b9b17ac2e6422f80b208ba5b9d0e307052d9e3a885e91cc92d8e36a852e96af0c6c1b5499993322dca4c2cb0f1db1232e4c283ad147515ce1ec8573119615142a18221043600da5a6cd3f02fe36fa59bc5f1028e23fc44e8d1500c245824dec3dd13792c860038e5a963f03fc18a4b1987b6051c3a59216928325cc4a04b0f834609ac127800c9607170465647f78daa210439447a58f4a1fda348c7a50d21153e3d2854e87271e941c9481d8f4a20723e6c7a50f9919a63d28668843b1e9410e454b8f4a152a256c7a50959095e3d2825687bf1e941ef42718f4a09c20afc7a502bd0dbe3d2836e836b1e940da429d8f4a0a72580c7a519790a063d2828084731e9411c4af38f4a3cba576c7a518a12b9e3d2915c80d31e9403440398f4a00e2571c7a517612b763d28b5695af1e948344ac98f4a452a563c7a51e592b163d28e008d7f1e9435f4ac18f4a3592370c7a50dc12afe3d28dce956f1e9459b444f8f4a113a54bc7a5152d0c8e3d2832295431e945504a8f8f4a2b1a53bc7a5233529c63d291b2886b1e9421a4a6d8f4a452252ec7a522b5296e3d28f90805f1e940174a598f4a43d2529c7a5219129463d28e9890831e944204a4f8f4a3dca525c7a520c928be3d29056942b1e947d34a018f4a3afa4fac7a51d8127ae3d28e9c93bb1e9474f40eb8f4a03aa4ecc7a51d2100de3d2803693ab1e9474748a98ea622a24bfc5ed07ae239c84e801a873b36ec1ce891e92e704d409789728b9b1b6c08643a593d617321c6c3a5071a25fa4dec6db01620b2a4cec6970cfa29424ccc68b149d265605081a892f30a447a580c692b7186c8484953841624ce095800c925b2dac5c08b768c7b1e9431e49278da63aba491c1d3035a07aa24bc41f092d0c963d281430649059608481649237045c0b8490b963205c2482c2230db22b5a481c6d30fc9232e465834c9203051c068874b249923fe0a380d10e9615ba46fc8df069907de2d6812f03ed23be17c80a1054d171e36f85c691d71a048d648df8e96345246dc5e12139233e2f19088919b0e0c3a5859491971d2c2b948c5828e2272460c0bd00f922f630e848a9143051c1ed924d0e960d223d2c7a5114122e636a810c916f17a46e348af8bd2189a450c8a1121522a61e9823e91431e34482488b80be48021e3c3c70e9919fe33f888b179a1a645bd488b8d1a1a045bb467f94ae29e433f8a7e8e071c0c69d888b1cf9227e6fe825f1a091c0e68487031a5d22762f885748d2302648244219843222a467b8b750d4229da10cc69116fe086454246918d2233dc3498a5691131e344ee47c7887e10ec36b91c889c712dc023845307e60934515841280231f1c00884e282f717540bd45d38ba6141c68e417b864e05ea428c4fd0899213e1ea83c890931aac379484594be2e643498b9286070bf41818ac4907713b425985111eaa029a418c5bf105f17a42ba481f8daa3e8240eccdf1cd110562ab804b0829153e3a683938a9e153401b438f871e2c6c51a83a9161d0e3e1c98a79071e2d3a1c9c39707262902201c4031bc5057636d815c90370f641a44301950a287c1808a4690332d344968b5c902f13cc7c6431382120c4a405c1d90c4d20162b28ebc878714b41e14803818e142482f48018a661c923ffce8d0d851fee1ea82911ee905ee0bd83d08b3f167c46d47f98a1242ba3fbc09b1c311fae0488f348af715ec33347e996c62e1c2068b908fcb1d447e446a78d4e28c4109821515291f7602a84408a572afc562867b157513e6766866689bf024c1688f4089af14ac27c42258bd6149c39484e501fe135a10ec6d9044a08748a441f7881e46940fb44d789ca135c26f47db8f02)) (q (ReplayFast.packedGroup 6 0x16b47a7875106ad0e26473879686af239c87240798f2a01e2065c0cb078101e65ad807907690cce199872f0eed032e4509153084625a203cd0e50f2a37541db80cb02ee0d5c601838f0da2197468b807916ed0d5e1db80cb06ae24143688a0286af0d5c06581770f2a0e443ae838f0eee230c411838b0712449a1c8c38f0f2a1d743bb88c310464104368839107aa14ba1c8d12b20ba0eec4c44389871225021c5c951144a0e2c4e4438f87220e5a1abcb6d01970edc0658485071e0d5c45281770eba1ddc46187ed07a60c8476484c911523b64095818d0f2a27bc5518995165d22961ab8177090a032c3ca86d507b21d741c787771186219c4f7898d0a5e2ce48528b450d7f178445c43578f2a05dc3ae8485071e1ddc461886701960edc1ab83c116720f6c917832109923b64095819d11762d121e0c3c1028e2284030902c86af0d5c06544858f2a032c3ae83b702ee0e5c3bb88c3112223741058ec8872f0e5c6f643578daa091a065c79502ee1d7424d87771186208c44883b70196121446e86bf029e0d5c4ef897115a604bc6c946bf82ee1d743bb88c31122208c5b3898a890b1afc4c64357842a44ac1dd8950819705dc3ae849b0eee230c44888231316032c24d8bcf0eba1ddc46188911046262c1ee86d5114a18b446e91230416101c242852f11ee16f41ab821516ee457c56948f791ee239a4c5c98b14822a8c1c48ad89317237424ec49d2386084c54640cb82ee1d7424d877711862294433882311222f3c36a83dd0c5a2374891820b080e121429780cb042a44ac51f813112a1032e56a8ad101962b4a43fc49110fe21aa4b2c78d166925068958965025a275a35fcad9071627ba218ce6f0db2195c3a484308cab25cc4a089e08863425435f43fba0f610c432a83fa84e30f648a6827101c61d24061467f81de262a2ccc7410b3119b6336867e902f03e440b47078eb61c1a324c0ef0c910dbe016836e886b108421a4545a2a615121c5c38b2259249e293892692f30f544bc480587fe2012189c2e90625037601980dc884318cc21041b587b206d24bac06521451b1e01986c685031d4c140493f863e25d227ec4fd127d266604b8ae29317011c804488583962212370c7470dc10ebe25983ae86df00841b742ed830e0bb2300c4fb0c01004e0e58012930b1b3c5d342719cde09c24b4cab7069d12164de84850be5243e3c687da85630ac483345a38b5e168a480c6d70cad1e1e02f84408ee71d347ac85651dbd1bee4748bd28d431e3435045a38b46262a350cb770b5e168c4d9468b8ea614fc47e86e502822c022ddd1531202179406843c187b60f022cfc1791b7d10b610583431d2e193220dc42d08362efc4ea890e8a6317c42dd44e785722be2124c59f173e16b44d741778f2e09240bb86d50d42139c5f24515885647ca1d6c42d00ba15d2123c7530f8505de12482470daa05dc01487c282ef09240bb852d0d41091e12486a1048e034c06b85310759091e34582470d4243a45f242478d4209240b487730d16147c07486d50df62f343939021048e14540b1477384922f940b483b7120a1e1c66491f5080e082c3b8849b0ee524161ec89048f0f1a8412486d50a5a1e1a4a2c67d135523fe53691b08b77051c2dd42498d42092447f852d08861b4466b8e5e91ff09244cc48f596962a02444cec9064226122f2c42d08360c8a124c2490d4214b44108be50da217947ad8a4a8a9300cc2a486ae869f0f6c80c834f02860c8a2fbc32506990d561ed832506460d22124c16910422f941aa86a1199210bc20e83230da247d410f824907a63b6408c83b70991066e0cd8a49072e2c4a27fc4ff0bed1fa61a38349049e25a23b9cc571e9d177e2078b34876b1e543c68b1286ab1a841da904d21d233248fa8407085e082c11481f911fe05a41aa8efd0bbe0e5c3b9878d15291dce3b9878d15651dce444831b0fd1177e3c68a9c86ab1b4435088f50ee60e5c3c6877106aa279c5758af115ea3e840508edd05f2177c43543558712209c414881310da0d545038edd14110d561aa8b8b11de3e823b9c1690f1a1dcc3b88b1713d20d5456648ff8ed2466247ac78d0ee61dc44e98a3106aa29aa1dac3b50f1a28821dac22b0d4205a447a878d0ee61dc447f869715fa08441da8de50b7e250c0a78d8691ff08ac3508169146229ec42a8217104e22541da8de50b7e05a41da8a31029e361c4a2862d1f8a456453548f582d21e3451c86971639215e42b84ba8b23180c2c847e98ee204d4890456f88121fa22a2c5f1028e374447f856f0a8a27aa38fc6db0fc911a647a871f1a3611a46944b0d961a34442328e4898bb392c2328d1298b7053c00146a198061a845bb4b6f8f222dba62bd13306aa464a628c11703c52f461ee815a884310846ef4add934e053254dc59b0912065a112c423044905a60b490e487cb1e4c1f246558c6618d45df43df81ca034c18840758e821d243a3874f040a045c0b880e503c201d2112c62f086e2b720b4c68b17ca1b441128fa115360c2c2968821043a397c1ef91f50bca49744d28655077200e40b4468b8f1a2fc434590ec95372f94368822514073e842968f5b1dc91f6e3ca8d89219519562de848a844b2f941128a9b0da23944410876b199247d431780610cea090c56e45298a7e16e4294422597ca089415d8a9b17ca) (ReplayFast.packedGroup 6 0x12ee19881690f1a12ec3a891270f2a1e5c86585e91cca2aa424b91e3025a264224bc40708162ddc2df849689770cc40b4878d224e1e547a784c7081e292410a91e0892f0ecc3cb4331980625f43ca8c030d2e125c1988215076237a224bc78d245e2b7a236c79500f223d440c898d147509c63ca83b522662d541388aa8873b04c41ce44378d021602218c5b917910eee47483ba862f178c18b43fb8aee1c1a1d1c543092d0e460e584f685c70b8c27f425588ae09521b0c63b0c710c0e2a28b36852f0ba453240ff81fe2662146c459192109c610b8b56818f031c40184a484c3098434786b284c3286c34e8ab8843b08545484205881e19320f9c52d0bc225ba03ac26100e906860b58204829b03cc41d40758f2e2db403a80570745030e2228d7c80eb1e5c03a80c30a2a17cc02b87a10d4101d6061878d029a1b442f980570a5e01d48f68d95018617a43a78e651392053426187771186214c20381a11282243c25d41a19b2a030c21b85e911b2068456b8bbc80eb0ee403a41a183420c5a0a6c0c30be6015c3d040c380ae0e8c49f89c900ae44cc7a780c3219501d632c80750721038e0c69202818704d439690e10eed015e0f9843100ae11b40f94057a1ca22a487291f503e60f641a38e6f069a48bc1b386d900ae0534061821d177a007c08b8741114a0e0c14483eb184a2d2414b88410e4d030e2cd80c323ea0f641a38367069a3d8c0cb80e30eda471c35f836107f5053687291f303e61b641ec834d00be229414483471cde439491780c31ec62e1c7118057231a0fac612814d022e1d3c1818747080e47d4095838513921b644e2830b13ea421c26187771186219c2af8f4e81870f641a686d91cde030c1388971051a22921fdcb7323110c0e02f8b871b5219720f9c1f319c60c0c1bbcbbd0f2d0c0e1ed87490c6618d42fb4261a3ea43920f9c303245e07cc8f990e483e73b24006837707a60c7c3a781f304c10d9e88a91fe83e7017c0f98b871b510c0e3c6800d0292338c1e9914d15ae0c0c32d86d121c90c0e006814919c60f4c8a68ad707f648bc764831f0e9e10ac6e0877306ce2fc45de830293a32de45248b791bd516b62d4806283ef07dc2d6872b074927266ca8176931b1b2437a8e5e8be7365403c43a98f222a221c9c13d063e1d4c10d832515da100c2f9430192b20ea44c642ff85fe0c02140c393050107ce318865d03e527163688fa085933eac76b82c8929f253c51949bd93a2297c0508a1e86070c3c65c42ff86062d7418182fe93670c841e983cf114e2c3a4d7c2db1c2d139e02c84e692fb0ea44be49ab8142124450749678f0e14941a642ff85fe2a9a440c8811d25060606183d9068e086c0c048ff843e2b5c47f469f8d3e259a4d3c523060926563a987ec925b2284496498b95622e240508a049313103c2fc4987880e3a0a02bc98500ae092a070c03f01c125c62118bbe8aa33d642a8495782922e145df49518c5241b249fc78d0f2a24fa4a0c78d0f2a2d1c4328491166924fe4c885ad167924de5bf8f4e900345fc400480b8a5a16fc2f4880a84d70f3c453826a922310948b1441981ca0a64453415d816210640ae4905a0b2240e1e483ed114f0f240ee83ce8493092445348ad8ad21642344c75315da0d2a2b7c8a1115a1a242b7459184ee1642405c80b03d515360ce85e70a9a128c2ee48f781d241da46fcb530f222f7a456c6890d2a2e92452cba1058922864508ba9081210345c948a1881610345c4489f8c4204323f6d09d0f2d1f964e2898e8d6f1adc1e745998b321f921a7c34f043608841aa46159ea6261a2cfcda50b3e34fa236c7491d9d10d675c861508da10d23f2c8ad172200da09dc1110276348a007c00f08f224da2e5c5cb156216ac4b64781806610fa397c62f00e9199650f8699157510be37a8b751ae51086481843c8317108472d4183969a062c0c18cd886931cbc67a432392ae10ba0c0c323069105fe0bf8e0d030236b20bfc18b02fe36ba331c7810cc6199472747819c0e1984709472f9c0e117c7054005800a1b0a381cd691dfd197602f8adc8b4b33b46fb845f1be5164602f843e84bf097c68f44999b9635b41508dfa890b1d4c75342778066008c0a64261864200347fa805f170d097e12f848504c2126212fc27704be227c71086ab1c3915d64d3893e800700f401d8002893333c467c446988d21c0a242cd351a0a1aac6a144358c2a4712217c95f0b4a29ba210d1c11a2d106e26987e487872c3468b8e5708be39321a4cbbf06910f061a3834900ba3ac21ddc523154a1b4c25643b38bd20f0c2ba43998a4e126455243178a820c5c1fe85dc872f224443386470e621572165c09b012e0b2a1c8c7830f0242821c7c2231cde0f644888347083a10bc191438b884227ac21a43579062106c10d88de862f150418b8cc680f321941da87951baa0e2c3ca8dd50f2a0d5c03c85af0b4e166c2f4838f1b6e2dda1c7cb250856429c3a391b121c90d5e3ca80790b5e169c1cc83570b3605dc3c690e516ee46ac0ec838f16320dcc5a48a4f16862dfc778859121ee2d1c3ed8b3509220edc6bb438f8f1a44cc5e78def15510d5e6ee8357071701e42d68f4e86af17a41ab88b921c90d5e6ee83b309360d5c03c817707161e542d6814f15a627b40968d92871717a43a88e6521c90d5e3ca8dd500f2))) (q (q (ReplayFast.packedGroup 6 0x260432c80c303421a3a0dac39b005e08b42f9821f12e2092c1c28345030606d4368852e836b0c3c17f86390d9606d42fb4159805e05642f983850e5e109c3cb415984960e141cd802f0be608b410f834502b2060c1a287530b8208fc11041598dae0c7c2f78e9b02b108b61cd83851d9106860d083a7133626c44df8947088a02846be41a18342263c5a98d2b1681030e52b8a7f14de26f419180c2829305245aa4221832e0c3c17f86391c8206d634f83a88343232c594418387b2088c807402f805e060c53c89bb074e2d3a0c1c3ab060105b63a787470c661db454781a1006d05763b6832a82931e545bb87db168611146bf414395821392017c02f027b092c48440af9e9e2194263918e805f0e6c18f87530c820e14057802f027a050c87c834e828742c40a185150ed60c7c3a98ccb045a3ebc8ee837b02da19e417b81ad1fe504f601780af07360e140a4813d07b2403c11082c304360a7418f83c1170e1d4c2cc91291da2184c1584149805e02bc1cd831f0c820e14218813d863e1a2a017c0af0ed60e6c1258641070a06d401791850a2a42c409e81430a8a082c10d812b006e0a043f981490cfa0e4c12286be8293257c5378a8314d229cc2d08b231a32103452f815d14ad00be0da824b029200bc1d4867d04961afc1c2839b063e0f641e082c304ee403c10589a5025619040c185250d1e2a6c68c418387b21d4c11f86db0c721a4c0c18272805f0e6c0a48385063e02bc1618753005e06020a4c39b063e19041c2814908610916263868e829302bc1cd831f0c820e1434b8eef201e125c0a48fae836b02bc3b5839b063e1d4c32083850c6e1aec1228243036a42c42a2832506fe1bfc52541b5815e0e141cd8753063e1dac31b8641036a097c16183d90ae9097e320839b063e02bc3b58385086206d631b8385187207d2057c39b0ea60e1405781b5230a14541ed90b1028604ac12f83890eda0e6c3a9824b0c82100c1d4865b0cfa1afc3208fd7047e14dc169868e84bf0e6c35981b5870a0e6c057825f036a19041cd8385063e10c61e987e8880729f4350425f8736097c201879684bf1a7405784310a520e141cd86410d2e2222057c39b0ea6092c1c2825f230a0f6c858812b0d6e16b43cb823f075219f4057868e8d7f26a41d38b3a815f3d3c05784ba8d6f0e6c12f86b38bda0f6c4ca425f849617cc34e85ad04960e6c095875304be0f643cb86d50d7e08fc29787f3075219f434782d31e9d097e125839b0ea619041c286a10d2e403c02e899d1de63ebc665823f075219f450c8d9919ae129c12f46a185fe0c3c2fb469d873619041c2869d0f2e1afc0fa4183913e060a34ec39b063e1d4c32083850d2e1fa42f487ec8d2f0f4c1cd45f387360e1426445ad8b5a196c2f943a98752291a347c99f074e2cca32dc6810cb5196632c8a1e8cfb2d641d389c08cb72d4c1d389be8cb32a9c1d3896c8c732d7454283a7138517de38085f6892f1dac24b45f789ae390a2f9c791148d09e636482788b5b2a243408bde8b032ac409a89da8a9b2a1c3c88a44843b153410e8a1c8a9b084c10b8a2c8a8b0c7c28a90b1028604f47d78d068a2b0c7c80c415982b22f145d88d0682b30df41bd81591235126e24d894b042a258a195c32b1ce913fe8b484aa89ef052c46744e18e8e1d2c35d44c7a45a07720b5c16b0f9912ee4798b40893b2e6c2078bb28937085c8a04497a3ba045c683446d8eae467221bc6410939100e36a83d90a5d0dfe3678403207506d63b683d9063e0d1c10d82c304ee0f040da8ef706fd10be07280e70e150ed654b8ac8876710bc336428d851a1a5c601428d80f21b340cd8d410f8509e611c872084e33d5c12c423b851a3262100c035220506a681b816f065e42ca0a2c95b033a153488e814514ee1ada0cdc78d033606a20fac3d3047506a63cb82710ea601e40d481f50f1a1e5460183b50b9a149c11f8c3b1552084c5aa83b30c5608dc447820104f2226c17c84370dbe303a1d9cb55149236c455441f58cfa1a5403c81a90f1a1e540fa8b7686630be45c041f583ea2d52138d0e504e206a403c85eb07aa0a44732891d0e7e240a138c1a900f2149c366878d04e21bd431b8725062f1a0c77242418a46109445b8e8310622f1c78084e0835319040d44231881a16b20d4c1a904621a3c34a869708d908c63cb8079046201d410586c9062e0f6435f852f0f2a1e3460183b5168e3d3c0cd921b081e16a43268b2b111e2264296898d1136201c1208b54862f01e4364823100ea216c4ce890f062e0f4c29743179e9e14942078d7a84d716fc1d94241846e090421b423b89922e74190826a84631e5424d878d00ea082c820822b00f20ed43cb831b04760dac5aa40ff9fb208c205dc7f5017600a446d40bb81fe26143a48023018d01d603a80bb179d092e3c689d081771e344e880ba83ef2dfc4a88f6483bb103c2ae40bb817606a63ca896481ff092c4c2907920b61fd407f801f03ba068c0d988030c0a128461e40bb866205a425d875303ee1e543c687972196125c60185e9098e219489188970fe20034732812b0176243c55489ff0352084c248818d1ace0c5c5a344c78bd2300c24b87970f1a1e5419881690d9222e44878aa9042644f425e88990a1e205415382f90e51130e050914683ef0cc40b487950f1a432c7a781f71321) (ReplayFast.packedGroup 6 0x362c48d81170b1a162c7ac86690886381a142c0cf01ae029c06a8a591bfe040c67a803b056238340858e0b095e12cc25b8e091c0a0ff48e69239050a384c27987131862040c67a82b11c1a033c629817f030e362c02f834f022e18f2142c4af014e042c70584b31c1212dc70291cd0d52033c06b80d514b237fc0818cf5092e0be46fd82d1053e0a141ba880c869f034c067805f022e0d3a260c5770405110e6ff8dcb01c23d5c6c142fb8aee442a158c61b014d053624b810b1c1603b470882590e2e4332053c10b1c16383c27884971c0e03f46b68103021233d46ff803b014e382425984c1029a0bec7e340a7820633d401d81091bfe029c0858e0b09e2125c07682b10a223f1c42f85830f7222c414d829f08850ac60848dff020633d4047806b0216382c278849701da035c06980cf18a612bc25b82f9119238146fd83fd22f60b4425386a905622034793880f0f5e1f148b780e1039636b40308dc3023e0d3a158c29f05a201ac14190b903da372c57383750562072c0e78dc3023e36b21bac7af04b10be625784b70ff20ff470240a79c26029c27041ff8e1e3842053c08f00d6042c70584f1092e03b406b80d318a60be416b881710c2217c42e87af0f72223403687eb020603840e78e031b8633d42608dad0076382408f80a7095e12dc0b78dab1c0a0dd42a381ff15cd139638b8e1081c333d42c180e11b9513860848dfe84b31a9412c44c781fa35b2260ccf5007601946ff808f0216382c278849701da12cc0a68511053e21746fd87eb00da370c1e28e0288e711cc70844978216382c7088477020633d2242ccf51c0e112e2328e10888b238c6e144438bfe37ea053c0a7053e10ce1e28dfa8807161c6d6439f98561e121c6c9cd145204b44aa412996920dcc3488fb302510e065478380863717c40a38572830b00bc19d416b831a17e2056c53f02d60e7a002c70105ea3a3400240a3815a028c0c28e628147122c4d286270f06028c7798ab4830b114480e83f8826b10bc40081ea815b189c2f68aa500ea02b45bb89a5091502b62288444814704d405680a30866061431385ed115e2b3c0a783b91b21061605188af127d04d631384330bda2a94051844500e902b645786270bda10cc05689e112e62b82056c65513ee04b44c940a38806082c21986270bc217b44578aa50146190449680ad063627f45c78b890a7604d42ae886f1056061419d431b815a22bc55284330146190449684030416189c2f68709071a0c6c0ee8731236e192a18dcb6b08862264415833b067200bc18d8b148887437c3e88baf0dea2eb21c6c86b10de2254415909a815b028c201820b0866189c2f088af154a2bdc5748aef15ca02b429d81dd098e21ac56d88950dea1f4457f40a3880610cc051844515c902b645786270bda1c22051c8af0806082c21986270bc217b455284430e12100c21988af08962a94457862708661214201820b0bda02b45b289fb029e0e3419d88290fe206ac04f832b014502b655288af0c4e17842198485092e100c20480ad10de22ec2d5899e892f2e8c5c7840916e1121620184330c4e17842f688af090a2e8c5058b71026a02b4437855f0b5626d2242c8af080610cc31385ed0e1202b44378e2b08972dac222c98107f102b6105882b06760ce4017831b0159110e4968a0d17862ea429d81350aba21bc415833b067200bc18d8b1a88072a9445786270bda10cc221839b0772100a221caa5115e10cc31385e10bda1dfc36f87291b2a47cc32b8407234218a487583f90fe62b945b289fb16d62dc45be813510fe1572219c6270efe3e840848c0487eb17548ba42e187ea12d417087a3014910c62b48e26884f158421f409381263fe2201c14f087201d449687091b1d0f062c08a92875708ac62783a795960e9c54c8b2715250e9e53c8a9915750e36017838d23bd0e565b78b248727117c00143898b4a33ac23a845b19d10e1691c8ea10c4d0dfe27785168007000c03e434f82e22afc0b7432b8da20cac39088c90a1246c48bd84430cae3d6c368874f0fee0adc772432b8da2140449886310d960cac8bd852d0a66425c8d18cc703a62bca195c09d0c620cac8d18a2e86571404365860722f50c8e035809509ea3d02180c76d11990bde017894f07290b4e21b91c315b2084455142798a3e09e2161c2171ff5060e3a78182853b0a7491a8928856303c426f429d89da12c445f428188a6112a139c7d5107a15fc27d8cf307cd097e79e89ae82e705cc0ba801f129909162608432845b1d4c7ac896681cb03940698314844f03a47bf4221847e10e20dac01f0f0106866e28eaa832712141fc41838dae3a520b6c06500d6343a0a4c74309c104f670384fb1c1d00be09e816d02920e6c1c2802f0c5e113c0c9416d870a0e6c0178149045a05660ac805d043e05b42274159863e1d4c1a5821f044e05b440e414982921dac017862f07360c7c3a9879723ea3324030821f0a9e0e147178805099105260a4802f16da1e5a0a4c24b029205641cd802f045a089c10585f302560e140c187970da223fc0a08659044206d40d0829284430d143a987f6836b1fcc1d486bf0d1e156c3f2886b074e204c4f988ef138906861d483a70fc905261c2839b005e060c1168159034205a442d878d0f2a05220d0c02f073608b41c2818302b206d442d81970b82)) (q (ReplayFast.packedGroup 6 0x4160098e0b0c3a022c67a80e102fe38340c38d8b202a28dc7a940e1802603663128e0a8117004c7059029014e022c70680131c163a8c7028ef31b16155c30e8e0f08a2384470385790dda210c43b87710b6101160a7814b023a15b200bc0131c163eac67a86251c1a05fc0c389191b15004e00b80a703d6004c7d58e0703aa36b40ec8e0f0afe005c009850f19ea0d240bf81791b16099478085cd029e16fc2dc8394802f004c0dc8d8b008a33d40c38e0d01ee06bc6e181bf0382381c277806b014e314c30d8e0f0f0a072c00b8e0500b60b0426e82bd016e03846ff82b50f5e137c6fd4017802606bc6e181b91b16011467a81871c1a186c70781cb02f236b40ea803d0a1e0d2408980911c0e036408280171c11041600981c118a606fc3c2804519ea03dc0dc8d8b035e370c08981a51c0e13bc03584cf1cd6097c6fd85831e320a5c70140d987e603dc277807f1ee23f1c4ba87b5059e12c48228863149e382428b85090dce384a033c04f023501167d58012802f171414e40139ada004c0e98dc303b2383c08280451b5a005c7028cf502fe05e46c58569022a075c701817b01b2053403380f3011e314c708816f02ba06940dd81bd1e320f8c0b28dfa82bb34f40a74105802e381405382d8802701146d6817b1ada05740098e0d02fe05f467a8d8b1e623844228810520ea380a082ce070afa20840a6806701e6023c0e681051c1e2b147098663200a3cfc42841059c0e03cc047816f020a38242598a2682df384c331870f05c5004e00b8e0502f601146d68d6d014e314c7598cf502f2362c02f829703d6248c0d281bb0c36370c7078115002638241fe8a7082bb314c14b8378808b05ec0ae81a919ea05bc28783491c0e40546c58d6d1b56370c0d381d502e200ac0a6804302ea029c7088169008a382417886630ce62dea0d4c1d502e2007c08d416f88a2381c0ae90151b1635b46d58dc3034e05ec0ea8171005605340218175014e38440b480451c120bc4331867311bd011625983af008a1a1c029415d82ba05ec0ea80a702de06a40f5416f83aa05bc01588f714a105760bd8c53052e35b400b8e0502f6071414c81a51b16010c0ae857703aa13641948e111042029c703845d137238245608ae700aa094c67a8fdb0cc60bc617585091f650a660ea80a703d5096667a803b00be15dc28783ff08020ff434d8e091c0e0d244bd8ed2838b005c702805f02ba05ec6b68c531c2220840b48259006a0ffc20083fd0d36382470381c51da6389c259845d076a107c5b2425980be0a5c1c0425188ee38420bdcdff09ca05ea0e2c117086105ee70880a7002e381416c8cf51bfe35b428788f902f611dc12c860d0f6a1c9c43182510c360712128c82102fe075452b823902ed05ee2288dff1ada33d447c803b0ba205ec3da861b10c6071609e8c1882f7143c245405381e62934052404580763f1a00bc0a7002e1144235808b19e9005e6b68c53002e011465b814d19ea12dc029829b20561f0443188be80a7314c14b8e03029a33d403284b701e6023c05391d9034a2edc3db87c11066218c289870d06220f7c16782e505d622340368dfb1c2607340e48e0f109236b46e18e09023e05ec81b4045802e33d46ff8d6d06ea12dc3dd884d10c222c46c186fd05360a7c6e58e131bf607ec2ff82f10532382435481c4802f35b425b80470236007400f80531b96384432282f91bfe09446c180450f76005c86242f99c0e12dc02383f309c6104c3318835158a20f470782030afe15dc103ce791b59053627984f11c262b14707411b814e3ad2076c4b70821029e07680a681fb12dc46a8bb681db03f40a687490e8a034c629810319ea0efc17c8e05019e035c06a8a591bfe034c5278d6d020633d40a687450e96125c0858e0b18a61bc43d5880901da12bc2598e0907fa0fd48fd8dc30d520d3c45a81a71b16046c02f80370cd2081c6e590b91bf50d3e0a680cf0546372c0308a7681db125c37887ad0f7200ec0a687450e9603b40678c5311ae360c052829b069e372c0d28dc300c23f5c0d38a7708460c843cd8d8a85f3033c06b80d514b237fc0698a4f1ada040c67a814d0e8a1d2c24b810b1c1603b462984b705f2370c1e38e8911ae069c14d82a31b16372c08d805d0cd23f5c1f88641235d0f1e069810319ea03f40a687490e8a314c1dfc90b0c3605fa17cc0d301aa035c5278d6d0216382c25b80cf14b237fc0818cf5029a125c1a788d70c360be40bf434f829a1d243a2874b18a60a7c1a7436d907a080c70340fd8216382c07e84ef1c0d0d3e1e38dfa81fb03f4158c61b1c1903f607e859b029a1d143a58595029a1d143a5836d02421aba07ec14d01ae03540678e0301fa35b40818a591bfe0b5415881c9039a370c6d682f9864e40da158ccf5007637fc047849701da1a947b842859d6638320a6c4c7056238340858e0b029a381414283bf1c0d0a160a68e05050a033c06b80a701aa29646ff810319ea0ac470684970216382c37888d70f561ed414d82a3053e20cc4318dcb1bf63ccc82c8e130d521af43798e08829b0a1406780d7014e035452c8dff020633d41588e0d092e042c70582f90de2235c3da829b05460a7c4318dcb1bf63ccc82c8e130d7a05342768e0885f30a1406780d7014e035452c810319ea0ac4706810b1c16034c629817f030e) (ReplayFast.packedGroup 6 0x4c8118ecb09de027400b8d8b014e199c4cb83e71b86380c707815f07ea280417484af1c263e8c6ff414d814e023208ec50f1c0e116c1428348815b005c6c581a702261eac3d687e10f7202b40c84119802e362c6e181a719ea03bc0098e051d120bb40418e0a815b005c6c581a7014e072c0e48e0f1c06141c52e8a510159045e1fe805508fa238208ac5c31d4103f6088857f0ad60f9a034c501013a029c31281d30d220b3c03481d1039e380c6d6811f181a3d42034ce0d011e140404e8017014e03f407780f119ea37fc0348a5b14a2384c70187890c0238141fe8ea1147a12fc84890e70fb903f62bc84fb00d63d049158f3f0b861bb47508e04810b005c6c581a700a2020e3128e0c80a3005c6c5811309f6004c2bc88850b863a8470280478dda482c7e740258c36383a00bce07002e38140a78e0d008e004c22a80250aa617a42b6811d00a236b42be921f10e620f43ea82732216199c70784451c11014601285e9002e053c2b6811d16fe154c70283f31c1a115400983530299009602380a700a2020c6b690bb004a36b408b85cd1229009602880a7029e383400b8e0508aa15f401283950a46488a012c14f1c1a15f40ab8051014e011c0418d6d21761b6c00b8e050026314c2cb86030c160f540128ea51b8605e4705408380a2053c70680171c0a11540418e0b0a4603f46d6857d105a0e52028c14f1c1a011c00980a704c635b40428e09023236b46668cf500a2045208cc0851c12029c02382631ada005c702814f1c1a1154009857d01160572042c0a7008e098c6b680831c1603f46d680850c3a04f207ec0831c16053c70680171c0a11540238013199a33d437887ab107a1bb40be4085808e053c70680171c0a1154009857d1fde210c7658877110e199c2db8dc300ea04644718d271c1e38440e785fd02ee170c36581f48107053c70680171c0a115402380a709de05bc07981510a2233d443080851e7e446c6d64017829e383402380131c0e005c70586e31ada054c70480fd19ea020c08a40fd802e03f20a9c0171c16381c0a78e0d1d4633d4231814f002e382c7518cf507fa12fc51e809d008e1b8c6b68e0700be383400986f10f561ec43ea887702ca154c2208d9502a6045c08c8dad1b8615f4333415393d6054a0b2c14f1c1a004c90f85b31b5a01462bb9014802f381c0a78e0d008e004c053845b002e21843d781651c1201446b686f102b901462658262802f381c00b81a9029e383422d84ef0a1e014467a80f70a2212bc2458ede8353011c13b4165829e383422d8f3f0106442a00bce07029e383422d84ef008e029c0b283fd074638248278d6d01e612cc2888861002e3cfc17d41658352005e2a98e07029e383422d84ef002605941ca85b3085621cc708883d002e11320d4c5650aa6381c0a78e0d08b613bc00985770b6621cc43a883d10c2442c7048db90c06141c8ba917d095e35b4079851082ff07fc709414f814e3c8c67a8e07029e1894705834909de03dc0a88e050ad205fc2578511001221820bfc1511c0a03dc0238013014e413c76f8d6d07fa1bc470487b5096630da0a7ce0701b216fc023814f04ee11440538f2319ea13bc07b81511c0a017c708800910c2144428b8c19095e1c343878dff0882384c175838f06210546023801302de25747b488be808f011c0dc8d6c815b37ec3248dfe808f3bcc67a803b008e381402f81a5002606b40dd8dc302fe36b408b8f53202a15dc0aa81a91c1609641a4817b095e12cc5828e09013a12ac91c80ad1b7205444ee87868353004c3128ea11c1a382408a8e0682ff004c0e3817f0c3a18947078e0d0af61f5c3f1923b0b8617147508e0882ff33d4705817f1c21061e3f090ce82ff071c01d80ef002611dc0bd86f1095e12cc3d587b51c121f84431923b0b8645ec3ec84eb04da384a07ecea31c15011e02380ef1de633d2023c1a5014e011c706817f0dd63cec7058e0708a213bc07e417f834a004c67a8e8901b1011e0d280a702fe36b40c3859b008e004c237817b1d1219fc2578e0b1c12140430e8f53202a1db42a3858e830f021467a417f82fe15f4703417f830e210c0bf8e06830f004c7658667035a370a0bfd11b0dda382c0bec61d1c1d05ee37880ef200d058628580ea823720f43ea8447002a0582041c57702c90146028811a8013384467a80131e7e1ebc378807d010635b40048aab04a622cc33182eb1e7105e627c820282df029c25784b704c635b20b2c5790afa383c6288dac82bb3c8c67a414d83c6383a0a5c4290b690456231808a820b118470840e188c615f4045ca610de1005e4a289b08027029c0458cf501c205fc0ea8e0d030e362c08b8f531246370c08290150eda005c6b680ef0026382c629861d1c1e07ac08a814b0a2a0cf45c6829719c637fc626854b21ba384c70282d70566381a0a5c0131c1603840458cf502fe38340c38d8b202a3d4c3b680a703aa045c0f581bb18a604540d2892302aa18747078dc3002e35b401d80ef2232389c70282e11c12091418241158c3a1612082c08b19ea03840bf8e0d030e362c7a980131c16029c28e8105022a02646064115822a37fc0458cf501c205fc0ea80131c161474053810514a637ec168861d1c1e38340c38d8b202a15dc7a980171ada03bc0328c531b8605541c88e090d8e269a08acc53052e)))) (q (q (q (ReplayFast.packedGroup 6 0x29c14d80890046013c02c91fb19ea372c354806502be0b3c1458dfb03e20a0c406879f07e6381a044c0851c0a174c28380171b1601a46e18113002235b47068013014e314c05a81a51f9e1f3c3f081c1011212a406e84050b8606440e381c91b5a380c7f18f5081130f7462989a0810b00446b680a718a6443c2e791cd209e01ee1ee89a080d300446b6809d002e029c03d8e0f0a0e077c0758069034a238c018801f0066049426480b50166184482d84cf05120f5450082e91cf62f82034c0691c1638340088d6d00f6383c28385d522fa381400b8d8b002602146d681111f9e1f3c41e911b1c0d021603d8e0f03be141c04e80a7023e400c1938c0d11f501ee0088d6d035e00446b6848d00d2382c03685f5199e1334313406d99ea03dc0294069802235b424680a718a6140426280691c1e01b40d28ccf016a34dc67a8053004603d42538dff0d9e405a036c06d002e424405380111ada13147068d8b00f61b8c71a8e0500ea155c502407b802206bc6b6406d98a6029c0088d6d00d2383c26285011c1a005c6c5801322fa12947028e0707e2155c22a835280d313142ea83f502ce43bc01181b7016e1b3c75240119c1a027400b8d8b002601b467a80ef1c0e118c37880111b86069c17680ad00160454702401180da12340348e0f0c3a123403680691c1e33d47068e0708c603bc705800b034a43f4008406d9c1a005c703807b1c0a045c705845b00d901ee7038e0d010a02246d6845500f63842044ce0d002e362c00980a703aa022400f805502e238142b89224810b381c70680171b16004c228806d022e3814708855700f636b430e8e0f0af21bb441f88431e1a21dc71685b51b8605a481b407b9c0e0fcc00b8d8b0aae01ac021808f0026029c088857d00f6383c0ec8085230e34e406486631a4604ec00c87a50fae1f7c18e8dfb106e21e40f8841506d616d2042c557060d01ee3778ecd0dd901b67038e0d002e362c705800b01e606940d38dc300da00466d6857d09de005c6c58013014e314c03d8e0f0baa057c4718617059e00cc00891751d8e07347e083bd1c0501ee2be84ef039e09cc07e88730f1a16da036c1d321fa047c0d9862680d333d407780539c1a382400b8d8b19ea00f400980691c1611d4278807d18621eac41e807b00da014a03dce090a1205fa036ce0d00d2382c67a847509e2004c00b8d8b007a01f43da88630a2212bc8bd85c319ea38347058475002e362c009803d00fa1eac44184f11862381c2bc878f0bf501a670680171b1633d400980690a4612fc9258e0508de155c4c940699c1a005c6c58cf5007a004c034807b0f5620f43ea88830dde36b4036805380a63812036ce0d19ea3a842e185f5013a005c6c5803d0026029c7088e07027a15e427e85fd1c2607447e18e0280d32aac12984e71c0e35b403480851b85014e3768e06802b13442f484388017005c6c580131c16033400a80530226370c04c806d00c2036467a800b1bfe384455584770e2e24844e78a5505360a7c8168dfb083a25a47ae400b81b20d2406c808d053633d400a806d00c2005c6c580530226370c04c81111b5a002c08780cd1c1603cc0218013014e05ec37884af09661ebc70483fd15820fd40fd8e0f1bf613c417883131c26380c0e8809280db005460e80cd00da023667a8013069222d2029c015019a382c00b8d8b0086004c0298e0d011a0ff423980d919ea05ec37888b5095e1eb478681390aa601b4030848b087501b614d809f014e01b40f4849881b3307400a408d80a6383400a8e0b002e362c0218013014e382425980d919ea03b4228808c81db005c6c580431c16382425980f3014a1f044318f9e81b311d40bd40539c16005c6c580430026014c67a80d91c1212cc128817a81b3014c67a80151c1603cc00b809f0026002470383930f561f543f0861b1c1e0f9c6d68dab1b86072c0c740539d6600567058e05002a114c70340159c1638145db87bb0fa63cfc00980171b16010c00a855501b204dc7038bb70f7620e479f87b7096e023c035805307e6080c12684130f321d8c107867b063a3c2a06cc0171b1604440898dad1b8636ac2608e06802b2edc3dd87d301e6010c07680150271033670580f3002e362c021801301b2383408e8e0508ce155c5db80ed0f760054066411d81b2005c6c580431c16381c2778e0d0e1a004c0538c3105b233d2029c4ef00a50366703870d1c16005c6c5804309de03647028053896e114c02940d981b2029c23f808c81b31c3470580f3002633d41a486f10f6a218c1bf8e0680db33d46e580131bfe160c2b140398072132c053904f002e38c402d84cb07fa110462980a70996443c36c8825209d00e6265805b07fa2c12004c3fd0aee027400980a7011e01b4228847f08f6381c67a816d1c16384407b86f109de00243d58861107a111c22680150cc6053c2848dad0b0e383c01c8fb280db0364036814d19e901b6079811d1c0e13bc00b8d8b00860ff42bb8013204601f43f387ab0f6a20f44318447002a053c6d685871c1e01b46e181cb034e063a036c57707fa381c08e80f30026005c6c5804300fa1ed443184ef0f5620f42238015029e36b40ed85871c1e01ac047809d014e054428480eb007300e4167806d1c05054670384ef0aee004c00b8d8b008603cc03e87ab107a11343318e10829f) (ReplayFast.packedGroup 6 0x1243688b6d026901260248b81009e01243188527062d013e15d80498da218c40248d791ce5012602486d10e52188c36886311b2a1d3c84e832b0d8a0824157801f0451012e4cf920d128d012619586310da237145d58e710dee012408480ea8093365436886310d8a0aa46e28f14808f07ec49740439516288c5098217146900f63538a7b157a084457e40118936004201cc7850e7e0f22012c3b906f5007e3a9919e80332f8c24f8b30802f1c2462d401381ea42e401f8f6a8017108471c400980121e4c005401192d625dc1088958801700245dc83b90736002c10e822b1bd1002e5e58009861e0bfc11583a70736375a001c3db03dd00060018e09002e362c0098e0709ea00040048011034a002c00c8ea31c0a40a4706889d0aae461c41f8e111e1a26a47e78169139500667038cf50896005c6c5803d001600440d280090006382470383f700d602540098c530116442c0608d6d108e3c340d787b51b860204596811301ea1e7409b8dff041a3d9c6e58059058d002e00c8011034a002c6b681bf038206bc22883490f4e021a00cc011034a002c6b68e0b0002007c07b8018803f000c70480091c0e442c42387b5002206940058d6d0002005c6c58013165a00663fe8cf480230a640004009801215dc0008017014e39e40158123024204a2004c5770002000c70480171b16004c0d2800919ea00f400880511b56370c30d86251c1e382c1a481cb0b8a03dc71f40119c1a15dc00081d5002e314c0088175029241fc0cb40119c0e38342bc8e0f117a00262bb89490003381c6d680090022000400b8d8b1b5a04440018e091c0e0fdc27a806b012a007c88580190fae212c3dc86f9092a170c35480251c1e17146e18039034a06bc6b68043014a03c4054879d1bfe0a6c0f6827f230637ea01cc1d308a2244c0d140259c0e000c7048dad0002007c885861d0c36382c22d8e0c8033000c7048e071b5a000400f910b08a20fdc27a8011002e362c088806b012a004c05383e70cce265c7078dc31c061f246e5804900321254426879f03e210ca00cc0a7013228040018018803f005c6c58111000638241fb84f50026029c41f884310963b2c24a83e70cce265c7078dc31c0602645008019878a450a008cdad1c0e000c70480171b16004c67a803d0022121400c910a802336b470380098afe383c2be82b08003005c6c58dad0222000c7048e0709ea004c25780011c16002470284b51ada00448a2803902f9006642188471d961ed44608d228023005c6c581110006382427a8013009e333c06f8ec3034a370c70681c708aa15f47e7811b0f9d00266d680011c16381c0048d6d0c3a383c0e7801119ea3acc706857d002e362c0018e090026348c3ef8847020a442a008c0031c12004c31280e11c1900266d680011c16000c7048e0709ea005c6c5801318a61b8c0d78dc3038e00246ff8ea319ea00f407a808308c615f403e811b0f550026371805b058e3d9a000c4af002e362c08880031c12381c1fb806b012a004c05384b3096235b4702805b0cd6443c06f81a51b86071c00480f701f233d46ff8eb305560ae47068dfb1b9615f400081f1003100260e380171b16044470380031c1200243eb8f2b0fc60c8c0c882cf0b8a383c0ec8a4f0a16384c16b82dd1bfe0aac6fd4009838e143c00b8d8b1c0e004c691857d1c1a3acc67a8349007a01f40c387aa800700443128e0b1c0e004c0048e05008e33d44ae87b510c61eac41e87af01ee019402580031ada004412680531b5a39e46d581d5003e370c048806703960092033c4ef0012381404e80a71e820b3c07585091c26024c37382d71bf60a046ff84af21f5014e008804b00a2004c0048e05008e33d44ae87ab0faa0f9c0124051802e362c0878111040d012e0048e050026012c3d5895d008e33d2025c57700120db470240478006019c6b640038012381400880470aee000c70390291c1603cc25b820309de114c7544003808e027c67a80ef19ea15dc0048e050022005c6c580131c0e451400187ab107a1f547f780c9027a348c2014047802e00440048d8b008e370c0d3800b20520462023c047002236ac6d6861b1c1e005c6c58111001238140098e0b1c0e114c277803987ce15fc3ef88471fdd002600880171b16004c01c8d6d0012381c0238e0b001603cc0d38dc31d6633d41a480030f5636ac6d682730049011e31280108073004402d80a7099602d488783fd0bda2f4492c4011802235b4028804f0096383c70680171b16029c7038579007202d425784c50996382c70282031456326a01cc04b1c1e38347038579027a005c6c580691b86044c0088d6d002606940238e050072132c44285c31c221f643318673135901460258e0f00d2370c0088d6d1c1a123467a805300da03d47058dff098a139c7038463010a069402840858af2005c6c580130dc601d4702855702961bb2025c085002235b402580b1014e07640f5404b802e362c0088d6d010a132c70284c51c16492c26784af00d2370c08980a718a645dc00b8d8b1c1a155c02584670026013c02c8cf51b9625743d688371e1a105c6d18217142d021628380171b1601a46e18113002235b47068013014e02147028089017202dc72a81a5004633d47e782ed094a1f3c05e85c31fb9022600b8d8b010a381402580691b86044c04880111ada)) (q (ReplayFast.packedGroup 6 0xf22037c74f0ea60eaa02bc1e500ae1d3c3a9806794fa182202bc05700521d3c3a9822b017e0ee41d381090e761ce439f8779061a404c6e2837b00f1017e01583a680af00a456140518132006a01bd01d078500d6544821317b100ce04e8bba80571e3401e4019802e439200ac79502d200bc3c6879700321d442f48e6500562d0c00a899080572aa43a8801716a205a4017876d0a7e23f43728b7f02563f5c20391e315be22a40a38074803305a40178019127e1dda00cc7950f1a1e5c00b8b510eaa1dbc2368019226646d40604019802e0c9c00183d3115208b45ca40158eb6169c3bb400f81920952006c0c91ee1002e6b98d950cd9000e5c180030c4a002a001d01d000611a2005d01d086a000e00a80030ed6002c006836523310036317876b063e1d4c7178f59024600341a590b1197627aa006c31f0ea63d642b2865d19c625a2005c0030ed60c7c3a9806f0016208401b80330d1200ac86e400b8f2e000c037876b002a0c7c1b28e290802002c02b80348017000c0058753002a0d9471487470802124c3b5808f0019002e001801506ca19cc71484010f2e01bc3b58dc1063e0fe438e8057006a32e47368aaf01e2003c38140038f2e000c3a9801700160f6c0a382208017370400a8017063e22b41fc8527202a1f2c7ec876d0065000e00b8dc1002a0c7c3a9805106d23d640058e39036a10fc21c834d00060f64293801900be0fe42c48550801700540288369063e23f43a98f591b56019c1ed80d10be20b6c00540679b82019c1fc85e9246e1cda033c7530ac2159c3a688b900be481c73c405f97c62f6c35c8b3080af018419f800a80a3370418f802f20fa206c1e185270c1d00ce3a98f59177e0d7200ac033063e1d4c00a876b00de3d64006805f0f8e034465d8bbe806b1d4c7ac83d924ba496c1ae8e59177e1b6c1654015806600d400a85690019005601a8033002a00342e0876d063e1d4c1a0835d03060e8201ac033002a370418f875307f200d41b1835f00a220b40cb806700ae020c32787e511be01c41a08ea680e303342cf40679b8219b46fa896106ba167a028c067234e0142033cce30e8e019c1a0805f02822b5c20087531cb2134c75340679cfe0d32028c75318721d34402800c806b37041fc8033002a0c7c1a880510682019c1c183010e8200d40648dc107f2334c03881971042020419283fd010619b470f8df51cc23a0469f8dbf1bf23a1416f896100ee07346c684f50465020e02b8d95177a237c38084d7019a3a2a040c59112023d8a038c0d110421b8c6e0875312ae01d40858ea716923fdc0938cb9018500d6016803501da0ddc20d8e5880cf0054028834100cd01460068033802a0d0c19f80330e861db402887970ea601c42e0823f16c6183a038cdc107f218745528d15087101463298015067e37040c9801500661db419f85c10ace3a6a019c31f0ea600cc328874d0ea600cc6718dc1002a0144329833f0dc2170475383f880a31944030821f063e1d4c67189d50e9900ce3a9831f002a43740308f59087a0cfc6e080331fae020420d83f880671d4c18f90dd00c23d640704015863e00543b591dd0486338c01980378ea63d641a5901900be2efc56e80370c5e06d2019c2430ed600bc6e0831f0ea601c401981b50106065c2e08c5d1cb500ce18f8225005500566e0831f005e03cc1be908506f20244030910703f20f0c06d80d501d200547d7805100660d541b940919b820d2c0488fe10cda062a079cdc1005e0f0c18f83d307d20fac5508796812315a42e040159b820f0c0488127002a0432028c38b00a103c64108361177e1e0c92d40ed80620084838838b087d038638f843c819b1a1434680cd0cd9037e60183a8801f003c03240dd96a2177c59e40d995d227940508a92819303243ca80c90f1a2432066c0170a9903264838791126900ae01580330302093a063c7470a82150c06340c182d200bc3bb83330e5644c205ecc2918461c4c61640b99ebe0b3205bc3d516c61e5a04ac12b025a41fc04a40b5806a1b3c31f828f01671b0c3de86c4810f005c3cb40118022250c0ca8213010d02c60ec8160815b1d841fd8bc0815307e411740a79f56234c16640a5881e48640ee409d8f222cfa04cc78d0f2a26442d38b42812b42445054093866a2b6a048c3d904460d1a047c0611fad023656d817711b9022e8a9831a8113149c37d4087871a04bc09889c6810b22441cb89530c99020e0ac862f089d01a62df80688027099c009408187fe109a03ec0a3033d01be31d8bb480db00bc1c3406b88a215ba034c3d906ad019e1ad836680cb11442e540598da60e62029c3b30431014600b8534809f2ffc64e804b88b2324a024c5eb09b5011e432918f09222d1a00bc6d1002e18947ad87290c42013c77282b702b5005e02786d10e9e005c30e8617095a1ca439083e3056e376a00bc6d1008e012400b804b1042152a025c6d1008e012400b804f17ae1c8c15b901280931b443a78ea6808f028c3904017809e1e0c313852d17ae1f240288521057e2a9402486d10e9e1f0c00f8e6506e607ac023869103aa0f444f8874b1daa01e468a806f0096005a028c04f067e0ee2027c051009e042402486d10a42195c3a4863516da20841b98a510d220ab41e840518da21c8402791f505d601243a7842f11d9013e368872323ea) (ReplayFast.packedGroup 6 0x302c0098be0804b0094005801d17de30fc137854c804b002c00e800d0e2a31c200ec65f001a00740128717192e11945c18487005200b60308234805309d400588e50e9e1df43bc8753189200fc8238ca11272305416682a304c20e9a012c01d04ea153200ec00d17f21c5c005877b0e9e1df43bc87530a9a09a45f581f9046a02a4115806109d22f9c5f08bf30027475c25b8169008500363128029001a1222002c73b0ef205a40bb80050ffd003601484510c4a003400e802d00e200e45fd80130076328a009c00b18e6312c3a7877d0ea21de41fe8939097e28f40128787059a305c03a80128077189401c8bfb001631cc00e8c4b007e326400686a30cbe01da01cc00d005a01c4410800b00fe00e4026803b00b628540408c748077007401d800d0052189407d81010e9e1d440268fb9007201fc01680711042010401f806f011e02443b2851d1f6502462818a4a811f1d443a98e2680831d443a98c450a3601ba01dc04d007201fc00e800d0052010402d808f188a301c01d806e811f1de4005877d059a1d3c3a88fb908a21d4c01f80830f5a1ee40378c1105463eec0d28a7500ea0f04613406f8e9e01bc351405b803a0034005874f18da30fc137803f00de411a026c523005100e603f802908a200740058039095e12fc26a8c4718de0134609403980fe00740068029005a01c422886251042002c3a78751007203ec49c805b192a311c6378441007e020c1f887ab107a03146538505149500e63a787511f7201fc00e800d005200b4038845100161df43bc8753059a023c53a8075012230fc6058c231316036401c83c08123007403a877900161df4166874f0ea602441d38c068123003413a801d00ea26f2009c6a90e9e1ce43a8875300260a8c1e0852b23223082047c041001606940128c4718de304c13490271eae3eea012c77b0efa023c012407f803a003401680710ef61df403f8bf7127212fc0128091011f2b1c44540718e761ce417a866f00e101fe0148625011e208403f8a4b01f501fe03f802917ea00745f5800b17de1144006874f17ce02440d28fbb0f763cfc037921c81232fac0058bef17ce0a8c3bc877d059a1d3c3a88fb90ea629d403a83c117d101fe0148bf507ee13d4312808f003a2fac0058bef005a114400684af09aa2f9c6c187bb0f6e3cfc41990b7243a1254600865f0d520bd438240298052003203bc071001901963a780558e761ce43378a7c805b00343a7873b0e72015a006c06508a201fc5ff801d08f600b40058c77189e020c3d5883d001a186464e847b19260fcc2288cb109f61124223865f0afe30d402a81e100ee0bcc1b883ec80ff01fc28e806480ff2ffc032800d003a024403f408384ce436a03fc451001631dc6278489193a099c07a803f00fe1eac41e921d194a28f4041810b14b9024603284890cbe0034291893d178a3f3403b408f97ea2fec39d87390e7e1de439e85010a0a140c28c8bf70d822ff42c78c1f013215e43214065803a18945ff8c4f195a2e0c005874f0efa1d443bc846f08c63234636843909aa0b3460882a300c90036312861d003a32c464581d117fe313c01f800b18ee099c16a80f5195a003464e40838106319a006c46309f60032041c6a90025020600580f5008231b413285790312308a026c26704e2360a020c00b01ea03bc605402d80822fcc0268bea803b0074016407798aa24aa038c74f14f900b60168625091101be32f8a7c80ab14147e6404f97c208aa016c02d170500a63a78218804b1d3c3a883fd097e110200ec06100161d3c3be87510ef21d4c1158201207e110426a80b880170094027800b003a2e0c3a7866d043200a437a81770cc9009600e802519f9013e012801d17061d3c5cb866d17fe46844f18ead1926327401e8455205232b2012c01d170600943a8804f193a118c581404f8ea200745c1802508f2119402a400b8e9e1d4c14d822b0015012e23c846f19250106020803f188500b6027802d0d6a2fd2016c45708ca2fca005c29b005a012c00540558b823262005c01d1706002c60d89e314cd002e00e8b830e9e1d4c10c8055001605dc1d38c071892278c2ed404b805a0a6c00e874f009601bc10c871d172d01be14d806e809700745c1874f0cda327460d89e3155e012c5ff402d853600b41728ee480df1d3c3a9802b989e00ac0374055803a1d3c39d8739043219b461d89250ce900f65c1877b0e9e1d443bc8ca917fe114c6498439036a0dbc02a8142805b00745c1802d007a01dc23291a100e101de63382a1189d01c65f682a117d500b601e802d003a2e0c22a80250ea201c415085c1189501c600e80250ea21704632403d988a0a84630402d98860a8462f401d807a025c00e809b005a40c46ed403d8ea60ee403881090ea60e6c643803d02ed01c6084874f0ea601dc03883a680ef042403b8071805201c418a40778ea61d3c11580be80af19d453e403d80ee1cec3bc8dc501d600f418a40438e9e211201ec0e701ae09e201cc217136d009601c8025007a00a43bc877d00ae1cec1748b1f02c6366a01cc025007a00a4113877900ae1cec0d0877b0e761df43bc803923ae410c89f403d80ee1d4c1d8839b0e9e08ac62082d3008641d401e83e118f101de5ee80e4804b1ce439f875300ee0ba4173802480ef3aac0148ee480e31cfc3be82e905ca))) (q (q (ReplayFast.packedGroup 6 0xbc032400f808a015c01b8061001e1d1c2a18541007e05a400a88c3112200f403a820b0c9a101c2058b8300b61b3c01080b30136275402e883080b700fc0b480151186224402b803d00ea082c46e8864807b00fc00a88c3112205a40308037001e015c02280c7007a1934203840b01162e0c0468677025620c201ec00f0e9600dc10580d1008a1d0c02b8541018e00f401f8169168e018402d84910772394a02dc00f006e011402d86d500ae031c286405b808a407c01b403f806e003c02b8045018e01e2007c04500ca00fc01b8169002a230c448800f00b6015c03a820b130e193202dc5f10b7610b48c2403f802a230c411889102d200dc02b807100ea00fc039812b00b64604203912300d2191a02dc06f00b600dc01f805700e201d4039813f08620054461889100c22b6c3df806a80e700fc037803700ae01c403a8015118622440b4924d080e448c56d82150f2a290a01fc03700ae01c403a85f1007e0112038c015118622440b4807100c101be0308169002a230c448806e80e3082c037c64d080e00dc205806b9d062e0a010c021006202d410d84f680d31ccc0494067919e2d1a01bc045006e019603c8001033500de8728f4f02d200544618891006e082c10280618f2a015c4b24037808a015c01b807480b708546014057800e011202ac5d7168d01466638b46808b0114028805502ee01e400d8015064e230c44881f7127d015602283d70bda0152028c04507ae17b40288055805a4392022d1d500aa066c00a88c302d20bdc1f780450022015a022c19b02d20bdc00a88c307de2244320807504161934203804500af003c89940458bd216fc1d68831206a011466583451a5901567a7878d0aa61e5455489d10f2e066c0b4801511860fbc8998085115219043c680dc809f10245c1404d8bda00a43cb404b8b3a2e0a024c5f10606051c46280692405010e10b833a801f000c007404193062d02000c00110e100fe000807a807b000427f403b80021fda01cc00112fd00de00088e68067000411f402d80024272015c0010f8500a60008e64804b0004476401d80023a9a009c0010f09004629180130db60042009c2410d9a004648884251f56121a007c78d001e005c5af400f8f2a2f3c0cd8079001e004446c83d7028a494a008c24b17062f3c7a785a900221a5414683a512c900463ab875d1625003e5c18bcf0d2a2d1c0078f4f0b5208c443688c70f1a2744589875d0eed003e5e78b830d2a066c00e8147076e0bdc146800f004a00a458587771186208c009840b05ee2c2c3bb88c311220042014c0010b721d642a4876912fe2c82012c5af1ba9003e0008bcf001e066a00ec001179e2e0c0cd8079076e0bdc146801d06060f6c06586cf0c3e00da00ecb83179e000447e8b0b03361a5403c887105ee168c146877711862244411801308160042009cb0915a2215454f4011886e1932007c87100f10036203840b04d62e0a005c003076d00262068b82800f0004024400580020f4c00b87f7048e26ca000c00d1de6001c002800100161dec3a7877d0ef21c8c5cb8a7d193a30d448b839e800f0004006800b0e9e1df43bc87530e46001c08380a70011001e3a981e50002002c3bc87230e9e019c3bd877d001a1d4c3a88ef31f560794000800b0ef21c8c002874f0e761ce48b286711b5609240b989a5038602f41b28c41059a0042002c00100161de4391800f0002002c0038005002632ba002c00d0e9e1cec3be87790ea611fc00e91ef000a08aa00ec00d08fe12040008025003a32ca012c00100c90076006800b18ee32a438987fd189e324c654800b18ee1dec3be877909d20b3460d84b705462ab2003c001001a01cc3a7801d13c62e5c0038c9d1302189401e401d8e9e0864656400f8002002c3bc8723001e0004657800b002731cc6568711001a269462582690a99003e30d800d001e40a439c873d1866164c6558cad000232bc64c8b970025003e007800100161de4392874f00aa3272007c00106b22e5c0078caf186632ac65680138afe1984019400f801a0d6457d847f03ca4954000800b191230bc6428c81190e31ec63482d7039e03e4007400583f60b22000d25503ca007464080011706321c22e8c7c8003321c228800b18d2007464080f9002600343a78717004a11fc63e8c7b09de0a1c28b800110c2269479f8c41049a191432f800517a900960058c69003a320438b8821002600343bd8627020602c417a800104ba153200ec0130e9e1cec39c8c8700ae003400e8c87104211f463d84811906002c63489a505ea31044ec82690c8a23c43a7875114c50076009874f0432321a009c74f0ea2004c29685271706321c21c8c7b00d6228437a8176801b00a40128dcd003a00342938b830e9e1d4421c804b047500a6312801c804b0034296801d801a004e0058c08801b0034009873b0e7219d2006c013001a002c3a78a7d17fe31dc6548c5904b61c642a6401380161d3c3be87790ea6004c53e911517fe31dc00e8c4f058a099c1f283a6803b002c3a7877d0ef21d4c0fc804e8027004c00e874f0ea608ac015401d80262ffc0098c9d003a004c32f800d00161df43bc8ca914ce2e0c243802d059a313c49c803f010632947cd8f76803b004c0058c7680270034005877b0e9e1df43bc8753003a31c401281f9005a02a41158c6b09d2) (ReplayFast.packedGroup 6 0x37c358803d23e202847a2805705fa005c007803500f6130c5b488110e6218ac316803100ea21a42ac808110ca263402540298bda0f6c014403381021dd44324029a26e004a013c0270052343404c8e448053027404a8d0e803b1e5c000c00100b200a2000c039031a00cc4328797003a021c00783d5009236cc13e800700e618b4892800111562d8c0358880809300e40c68087001e00cc4328797009a02dc0248007006201ac7a7807303ba3ba474940498e3601ba01cc797003a0f541e6827d07960c648c58087001e00cc432862d0002001c5b1808500d601cc248887a80671e5c00e804d07aa0a441e681d317321bdc680823910821fec148884f065e0f541e6897901a602ac919808914ed00ae1e983211db200ac20c923280630004053402b80620cb40fe81fb114e48ca013ce471a22026c7244023810e00ca00dc0350d6100667a7807f009e1562009c01b0bda0f5c01580270032004a00dc02b004e02a4007804d07ae008c1908ce3006a47c401c886500361b742cd807d015a14f404585a11e8a00340b58048807317b41eb8018804700ac013800f008a01b43cb80a9042e47c42f6804d07ae00b401c88650b36008c7a2807b01263672011c5ed005a2194006808b1b3a38dc09580830e6a20bc07185f8802717b4007804d07ae006c2cd801300d2018c02886dd00fa1d2c1908091011a47ec01191191c2d01f603485ed07ae35bc1e583cf05de079c5258aa100fa189a009c073002602b6007800100e9004e4328491001e013400d85ed01520f5c2bb90d910fa224c3c880130dba023c86f800d052501460108051011a429c03e9178804f013436680268153013403c406387ae018c00940a7802e003a021c2172262010a052c78b0d560a92051c045025a00f2041c021010501763168079011e01cc4d5919280ab017402a409f808644bc161409d88a62e0a04dc4591705026622f8b82812b11ac5c140918bb22d1a046c5dd168d02262518b4680fb18145a34069833a2d1a031c5e7168d01762f18b4680b317845a34047931a219201dc40b170500ce000800e805f085c6ce8043080e209c4938813013e0cc41534025873a022a000c797000200bc5c1864100ba00ec43290df112e21640198b4700c60164039804723ce143c0128f4f16fe02dc47e80791e62399c1c4919320aa03fa012c05d0002437c44b885923ce143c3168a0f00c621b44478ee7202238ac01285f5034e189c2f6919280b300ec4328033168e018c02e8001005e2e0c02c80691e9e2c8c2d5808a80d302dc78088fc80c70174000859b0b722c8c7a7403380ba000401d886521be223c4518155205e123435686df00c600cc4fc81b103a63ca2031c4711e9e40bc246860302aa178402e800110ca437c44b885900e612e428786270b363464045812f033a464a01dc05d000200bc5c186410d9200ec84785e1205e01cc25187591e9e018c2cd808b05ee0cdc00f913280c740bc2468603094205542f08b83248e189c348850f201a0a546b9808080bb00bc5c18407081a24da01dc001005e2e0c01d8f4f00c61b242dc8899102a022405b80790d9214bc2dc86e50bd22dfc017864100e60e1490387cb04ae0f4c015827d2266473c8c9403b968e000401d913301260172031d0ad047a020202ed1b71c56014e325886f0e66472a01dc553168e1b24000802f0c82000c06f80530c9a225c43680630b3600ec0408da7011210e470a823700b900ee37a86371ae6475c89f4001841600ec3cb808f00f20f540008033017500ee3cb820b011e01e401d9133042a037a01dc6d507aa00ec5a380b71e9e14ec0178b83081a219406f869912664882017c7970c8216f40f9852d168e02447a7853b077601cc0178081047a120c432807d20d6110431685f50b8e0662017c79701223d3c04685bd03e62d1c01783bb00e6037c04a852d08a215dc03485f50c4e17b48c98097825e022a02ec7b300b901a606f840f11d62264403888f1dce1a0490d853b05ee1c343d490110b92219424786c9048e464c099812f034e01a425e88751862218413d80f90a2d02567a7853b07763d3c0398077014a2634340808081231e5c01780df016e00445bf88fd0a6201e4039812b2326202c05080cf035617943f7868b112636c4040402f8f2e07cc5a385bd011a44cc04b83bb012202dc5bf802f00f2101c04082c3113220ac19d833913461cd43c8809481233d3c29d8090812f04ac47e80931e9d00be47e812b16fe101c29f823d0ed2219430a802f1b39025631582c3111e22648f4882b030a0172049c131011502467a78073081e46dc03b864b131a18ac040408d8f2e023403c808f8426037a046c20b0daa0f5416586d50a5a16f403e881f0c160c2c4fa40258a76262200ec01d03ae0c24012401d8daa0f54014801d0c2e18840518724801f003c71d4035801e00d2023c00f008d022e00787e4810b003c0564083801e0252040c00f11bd01fe0078de680f7003c24e4079801e481203bc00f015d01d600784ba80e7003c8c74071801e0bfa037c00f127501ae007922880d3003c2db4065801e2d72030c00f166501760078b1080b7003c5534057801e2d82022c00f160d00fe00789f2807b003c5084037801e291a013c00f004e44e471d40218a822d1a00cc02d0f2d00561878e32801f00645e78045001e)) (q (ReplayFast.packedGroup 4 0x4c0008797232601cc050803b0011004600e807880170074009805b001e000403080050046010402b875f007e028400580370f1e084c032800d0022219431690df00ba283c44c848d102a001c15285f504fa484c00b4011800a015c3c780650bd20f4c016400b8002003c030805b0ece001401f80a10f2e0034004c21701160bdc0968fbf013e367401940018f2e0004002801100120bdc00588a900e2086400a400980f2002443282f70116004c0078029007e1d9c096802480531e44004886505ee022c009800f008a1ac40518025805e1e5a004c079226600940048796804b003c17b808b0026001400880810cda18ac021812d232500665b482fd01bd005e86f888f1132234440a80a48013149c37a86370d063b944fc400780420152002c79700323d3c00e8023008214e402d80050ece001c00b800f0026085c03791b700a61572003c00500323d3c3b3803100ea14e400b800f0012103c0498061000e016c04783bb0b36156c17b891e80333d3c00e80052266001400b805f0062009403a4005803a22a406f8029002e003c7a7803500b600fc109803100ea14e4002809700ed001606f8029002e003c7a7803500c2016c01f840f006201d429c821301421b2400c8005010209f491388ea80331ba44c6848d10ae006201ac7910052) (ReplayFast.packedGroup 2 0x21c0058791002600f4007800123e2002c0028797001a000c00e86b10036028400c40038f2e000c007862b0c5a011c04040038f2e00142f48001003a004c004800306420f4c91782f7003e00b4307899d049e00ac4828067004203a47988ec50ada46ec0038619004d0026899800f0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29555 : (runProg 6 (evenMask 217) (s29555,get4 s29555 0) p29555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h64 h76 h80 h84 h93 h96 h99 h112 h116 h124 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u29 := (R u93 Z1447 93)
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
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29555 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),Z5015,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),Z6026,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2426 u48 48),(R Z7586 u116 116),(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨Z165,Z3739,Z165,Z165⟩,⟨(R Z1044 u29 29),(R (R Z5186 u84 84) u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1862,Z6550,Z1862,Z1862⟩,⟨Z2670,(R (R Z7828 u99 99) u116 116),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z364 71),(R Z4306 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1197,(R Z5413 u124 124),Z1197,Z1197⟩,⟨(R u71 Z2007 71),Z6818,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z2872 u127 127)⟩,⟨⟨Z555,(R Z4803 u76 76),Z555,Z555⟩,⟨Z1392,(R Z5706 u127 127),Z1392,Z1392⟩,⟨Z2209,Z7043,Z2209,Z2209⟩,(R u126 Z3208 126)⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3563,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,(R (R Z5072 u84 84) u127 127),Z907,Z907⟩,⟨Z1744,Z6122,Z1744,Z1744⟩,⟨(R u112 (R u80 Z2493 80) 112),(R Z7632 u116 116),(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩⟩,⟨⟨Z267,Z3800,Z267,Z267⟩,⟨Z1082,(R Z5239 u96 96),Z1082,Z1082⟩,⟨Z1911,Z6654,Z1911,Z1911⟩,Z2686⟩,⟨⟨(R u65 Z427 65),Z4602,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5508 u124 124) u127 127),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u112 Z2064 112),Z6859,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z2925 u116 116) u128 128)⟩,⟨⟨(R u93 Z644 93),(R Z4859 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1408,(R Z5759 u124 124),Z1408,Z1408⟩,⟨Z2246,Z7158,Z2246,Z2246⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,(R (R Z5121 u84 84) u96 96),Z943,Z943⟩,⟨Z1763,Z6362,Z1763,Z1763⟩,⟨Z2560,(R Z7728 u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z306 7),Z3858,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,(R Z5308 u124 124),Z1121,Z1121⟩,⟨Z1952,Z6731,Z1952,Z1952⟩,(R Z2766 u125 125)⟩,⟨⟨Z476,(R Z4739 u76 76),Z476,Z476⟩,⟨Z1326,(R (R Z5623 u96 96) u124 124),Z1326,Z1326⟩,⟨(R u121 Z2115 121),(R Z6881 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u80 Z693 80),(R (R Z4899 u76 76) u124 124),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u93 Z1484 93),(R (R Z5816 u124 124) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z7316,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z979,(R Z5148 u84 84),Z979,Z979⟩,⟨Z1826,(R Z6466 u99 99),Z1826,Z1826⟩,⟨Z2619,(R Z7792 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z328 71),(R Z4018 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),Z5353,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1972,Z6793,Z1972,Z1972⟩,Z2826⟩,⟨⟨Z515,(R (R (R Z4767 u76 76) u84 84) u127 127),Z515,Z515⟩,⟨Z1373,(R (R (R Z5652 u96 96) u124 124) u127 127),Z1373,Z1373⟩,⟨Z2164,(R Z6899 u116 116),Z2164,Z2164⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z748 71),Z4940,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1560,(R Z5869 u124 124),Z1560,Z1560⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7525,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3517,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z5028 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1723,Z6054,Z1723,Z1723⟩,⟨(R u112 Z2432 112),Z7591,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R Z190 u84 84),Z3756,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1051 93),(R (R (R Z5192 u84 84) u124 124) u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z1868 u99 99) u116 116),Z6566,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2674,(R Z7849 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4464 u96 96) u124 124),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1212,(R Z5432 u96 96),Z1212,Z1212⟩,⟨(R u71 Z2019 71),(R Z6832 u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z2876 u127 127)⟩,⟨⟨Z562,(R (R Z4828 u76 76) u96 96),Z562,Z562⟩,⟨Z1396,(R Z5715 u124 124),Z1396,Z1396⟩,⟨Z2225,Z7087,Z2225,Z2225⟩,Z3231⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3569,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z911 u84 84),(R Z5078 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1751,Z6150,Z1751,Z1751⟩,⟨Z2507,Z7648,Z2507,Z2507⟩⟩,⟨⟨Z272,Z3806,Z272,Z272⟩,⟨Z1103,(R (R Z5246 u96 96) u127 127),Z1103,Z1103⟩,⟨Z1921,(R Z6682 u116 116),Z1921,Z1921⟩,Z2719⟩,⟨⟨Z436,(R Z4686 u124 124),Z436,Z436⟩,⟨(R u121 Z1276 121),(R (R Z5596 u96 96) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 Z2071 112),(R Z6864 u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4866 u76 76) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1412,(R Z5777 u124 124),Z1412,Z1412⟩,⟨Z2256,Z7205,Z2256,Z2256⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5126 u84 84) u96 96) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1788,Z6382,Z1788,Z1788⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7749 u99 99),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),Z3864,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1126,(R Z5314 u96 96),Z1126,Z1126⟩,⟨Z1956,Z6743,Z1956,Z1956⟩,(R u126 Z2800 126)⟩,⟨⟨Z486,(R (R Z4750 u76 76) u127 127),Z486,Z486⟩,⟨Z1337,(R (R Z5631 u96 96) u127 127),Z1337,Z1337⟩,⟨(R u121 Z2123 121),Z6887,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z719 7),(R (R Z4908 u84 84) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5837 u124 124) u127 127),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7490,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3710,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z983,(R (R Z5155 u84 84) u124 124),Z983,Z983⟩,⟨Z1830,Z6494,Z1830,Z1830⟩,⟨Z2635,(R (R Z7801 u99 99) u116 116),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z332 71),Z4060,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R Z5371 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1976,(R Z6799 u99 99),Z1976,Z1976⟩,Z2836⟩,⟨⟨Z531,(R Z4774 u76 76),Z531,Z531⟩,⟨Z1377,Z5666,Z1377,Z1377⟩,⟨Z2177,Z6955,Z2177,Z2177⟩,(R u121 Z3058 121)⟩,⟨⟨(R u112 (R u80 Z799 80) 112),(R Z4965 u127 127),(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨(R u93 Z1590 93),Z5958,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z7529 u116 116),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3530,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z875,(R (R Z5056 u124 124) u127 127),Z875,Z875⟩,⟨Z1734,(R Z6074 u99 99),Z1734,Z1734⟩,⟨(R Z2453 u127 127),(R Z7595 u116 116),(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3776,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1058 93),Z5205,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1879,Z6614,Z1879,Z1879⟩,Z2678⟩,⟨⟨(R u1 Z389 1),Z4518,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1231 u84 84),(R (R Z5441 u96 96) u124 124),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2052 u48 48),Z6843,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z2885⟩,⟨⟨Z621,(R (R (R Z4837 u76 76) u96 96) u127 127),Z621,Z621⟩,⟨Z1400,Z5738,Z1400,Z1400⟩,⟨(R Z2237 u99 99),Z7133,(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z915,(R (R Z5087 u84 84) u127 127),Z915,Z915⟩,⟨Z1755,(R Z6206 u99 99),Z1755,Z1755⟩,⟨(R u121 Z2538 121),Z7693,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z293,Z3823,Z293,Z293⟩,⟨Z1109,(R Z5275 u124 124),Z1109,Z1109⟩,⟨Z1925,(R Z6702 u116 116),Z1925,Z1925⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨Z456,(R Z4726 u127 127),Z456,Z456⟩,⟨Z1288,(R Z5604 u96 96),Z1288,Z1288⟩,⟨Z2075,(R Z6868 u99 99),Z2075,Z2075⟩,(R u57 Z2945 57)⟩,⟨⟨(R u80 Z681 80),(R (R Z4874 u76 76) u124 124),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R Z5786 u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R Z2263 u48 48),(R Z7250 u99 99),(R Z2263 u48 48),(R Z2263 u48 48)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z971,(R Z5133 u84 84),Z971,Z971⟩,⟨Z1818,Z6398,Z1818,Z1818⟩,⟨Z2596,Z7755,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z319 71),Z3880,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R Z5341 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1961,Z6754,Z1961,Z1961⟩,(R u126 Z2809 126)⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4755 u76 76) u84 84) u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1341,(R (R Z5642 u96 96) u127 127),Z1341,Z1341⟩,⟨Z2131,Z6891,Z2131,Z2131⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z725 7),(R (R Z4919 u84 84) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5858 u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2330,Z7508,Z2330,Z2330⟩,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3719,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z987,(R Z5167 u84 84),Z987,Z987⟩,⟨Z1834,Z6514,Z1834,Z1834⟩,⟨(R Z2661 u116 116),Z7812,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4150 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R Z5381 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1986 7),Z6806,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2850⟩,⟨⟨(R Z541 u76 76),(R (R Z4786 u76 76) u96 96),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1384,(R Z5685 u124 124),Z1384,Z1384⟩,⟨Z2186,(R Z6980 u116 116),Z2186,Z2186⟩,(R u64 Z3088 64)⟩,⟨⟨(R u1 Z817 1),(R Z4987 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,Z5990,Z1659,Z1659⟩,⟨(R u126 Z2393 126),(R Z7547 u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,(R Z5065 u84 84),Z887,Z887⟩,⟨Z1739,Z6090,Z1739,Z1739⟩,⟨(R u112 Z2485 112),(R Z7614 u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3783,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1072,Z5216,Z1072,Z1072⟩,⟨Z1898,(R Z6638 u99 99),Z1898,Z1898⟩,Z2682⟩,⟨⟨(R u65 Z418 65),Z4570,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R Z5479 u124 124),Z1235,Z1235⟩,⟨Z2057,(R Z6849 u99 99),Z2057,Z2057⟩,(R u64 Z2898 64)⟩,⟨⟨(R u93 Z631 93),(R Z4844 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1404,(R Z5750 u124 124),Z1404,Z1404⟩,⟨(R Z2241 u99 99),(R Z7153 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3317⟩⟩,⟨⟨⟨Z35,Z3635,Z35,Z35⟩,⟨Z935,(R (R Z5101 u84 84) u127 127),Z935,Z935⟩,⟨Z1759,Z6254,Z1759,Z1759⟩,⟨(R u121 Z2547 121),Z7708,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z297,Z3833,Z297,Z297⟩,⟨Z1114,Z5300,Z1114,Z1114⟩,⟨(R (R Z1945 u46 46) u54 54),Z6719,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2757⟩,⟨⟨Z462,(R (R Z4733 u76 76) u84 84),Z462,Z462⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5611 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2086 57),Z6875,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u80 Z689 80),(R Z4891 u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R Z5806 u127 127),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u112 Z2269 112),(R Z7274 u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z975,(R Z5138 u84 84),Z975,Z975⟩,⟨Z1822,(R Z6442 u116 116),Z1822,Z1822⟩,⟨(R Z2610 u116 116),Z7763,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z3988 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R Z5346 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1966,(R Z6762 u116 116),Z1966,Z1966⟩,(R u126 Z2816 126)⟩,⟨⟨Z499,(R (R Z4762 u76 76) u84 84),Z499,Z499⟩,⟨Z1361,(R (R Z5648 u96 96) u124 124),Z1361,Z1361⟩,⟨(R (R Z2157 u46 46) u58 58),Z6895,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4927,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u126 Z1544 126),(R (R Z5862 u124 124) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2344 u125 125),(R Z7520 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3425⟩⟩,⟨⟨⟨Z161,Z3732,Z161,Z161⟩,⟨Z992,(R (R Z5181 u84 84) u124 124),Z992,Z992⟩,⟨Z1838,Z6534,Z1838,Z1838⟩,⟨(R Z2665 u99 99),(R Z7823 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 Z344 7),Z4206,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,Z5405,Z1182,Z1182⟩,⟨(R u7 Z1993 7),Z6812,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2855⟩,⟨⟨Z548,(R (R Z4797 u76 76) u124 124),Z548,Z548⟩,⟨Z1388,Z5699,Z1388,Z1388⟩,⟨Z2194,Z6997,Z2194,Z2194⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z840 65),Z4996,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1674 1),Z6010,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2413,(R Z7562 u116 116),Z2413,Z2413⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3508,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z5017,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),Z6030,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 Z2428 112),Z7588,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z166,Z3750,Z166,Z166⟩,⟨Z1046,(R (R Z5188 u84 84) u124 124),Z1046,Z1046⟩,⟨(R (R Z1865 u99 99) u116 116),Z6554,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨Z2671,(R (R Z7830 u99 99) u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4451 u96 96),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1200,(R Z5414 u127 127),Z1200,Z1200⟩,⟨(R u71 Z2012 71),(R Z6822 u99 99),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z2873 u127 127)⟩,⟨⟨Z556,(R (R Z4811 u76 76) u124 124),Z556,Z556⟩,⟨Z1393,(R (R Z5707 u124 124) u127 127),Z1393,Z1393⟩,⟨Z2212,(R Z7046 u99 99),Z2212,Z2212⟩,(R u126 Z3209 126)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3564,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,(R Z5073 u84 84),Z908,Z908⟩,⟨Z1746,Z6126,Z1746,Z1746⟩,⟨(R u112 (R u80 Z2495 80) 112),Z7639,(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩⟩,⟨⟨Z268,Z3801,Z268,Z268⟩,⟨Z1088,(R Z5241 u96 96),Z1088,Z1088⟩,⟨Z1914,Z6658,Z1914,Z1914⟩,Z2689⟩,⟨⟨(R u65 Z428 65),Z4610,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R Z5587 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2067 112),Z6860,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨Z647,(R Z4862 u76 76),Z647,Z647⟩,⟨Z1409,(R Z5766 u124 124),Z1409,Z1409⟩,⟨Z2250,(R Z7165 u116 116),Z2250,Z2250⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z958,(R (R Z5123 u84 84) u96 96),Z958,Z958⟩,⟨Z1764,Z6370,Z1764,Z1764⟩,⟨Z2563,(R Z7732 u116 116),Z2563,Z2563⟩⟩,⟨⟨(R u7 Z309 7),Z3859,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1123,(R Z5309 u127 127),Z1123,Z1123⟩,⟨Z1953,Z6738,Z1953,Z1953⟩,(R Z2767 u125 125)⟩,⟨⟨Z483,(R Z4745 u76 76),Z483,Z483⟩,⟨Z1328,(R (R Z5624 u96 96) u127 127),Z1328,Z1328⟩,⟨(R u121 Z2117 121),(R Z6883 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2956 121)⟩,⟨⟨Z703,(R (R Z4901 u76 76) u124 124),Z703,Z703⟩,⟨(R u93 Z1485 93),(R Z5826 u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2295,Z7322,Z2295,Z2295⟩,Z3382⟩⟩,⟨⟨⟨Z88,Z3696,Z88,Z88⟩,⟨Z980,(R Z5151 u84 84),Z980,Z980⟩,⟨Z1827,Z6474,Z1827,Z1827⟩,⟨Z2620,(R Z7798 u99 99),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z329 71),(R Z4038 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),Z5357,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1973,Z6794,Z1973,Z1973⟩,Z2827⟩,⟨⟨Z517,(R Z4768 u76 76),Z517,Z517⟩,⟨Z1374,Z5658,Z1374,Z1374⟩,⟨Z2166,Z6900,Z2166,Z2166⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z749 71),Z4946,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1563,(R (R Z5871 u124 124) u127 127),Z1563,Z1563⟩,⟨(R u126 Z2380 126),Z7526,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3519,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z864,(R Z5034 u124 124),Z864,Z864⟩,⟨Z1724,Z6058,Z1724,Z1724⟩,⟨(R u112 Z2434 112),Z7592,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3757,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1053,Z5193,Z1053,Z1053⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z6594 u116 116),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2675,(R Z7851 u116 116),Z2675,Z2675⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4466 u96 96) u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1224,(R Z5434 u96 96),Z1224,Z1224⟩,⟨(R u71 Z2023 71),(R Z6837 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z2877 u127 127)⟩,⟨⟨Z566,(R (R Z4829 u76 76) u96 96),Z566,Z566⟩,⟨Z1397,(R Z5716 u127 127),Z1397,Z1397⟩,⟨Z2228,Z7097,Z2228,Z2228⟩,(R Z3237 u61 61)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3570,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z912 u84 84),(R Z5082 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1752,(R Z6162 u116 116),Z1752,Z1752⟩,⟨(R u57 Z2509 57),(R Z7650 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z285,Z3808,Z285,Z285⟩,⟨Z1105,Z5248,Z1105,Z1105⟩,⟨Z1922,Z6690,Z1922,Z1922⟩,Z2735⟩,⟨⟨Z440,Z4694,Z440,Z440⟩,⟨(R u121 Z1277 121),(R (R Z5597 u96 96) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2072,(R Z6865 u99 99),Z2072,Z2072⟩,(R u57 Z2939 57)⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4870 u76 76),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1413,Z5780,Z1413,Z1413⟩,⟨Z2257,Z7211,Z2257,Z2257⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R Z5127 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1789,Z6386,Z1789,Z1789⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7750 u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z3866,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1127,Z5321,Z1127,Z1127⟩,⟨Z1957,Z6744,Z1957,Z1957⟩,(R u126 Z2803 126)⟩,⟨⟨(R Z487 u76 76),(R (R Z4751 u76 76) u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1338,(R Z5638 u96 96),Z1338,Z1338⟩,⟨(R u121 Z2125 121),Z6888,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z720 7),(R Z4909 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5854,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7491,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3712,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z984,(R (R Z5156 u84 84) u127 127),Z984,Z984⟩,⟨Z1831,Z6502,Z1831,Z1831⟩,⟨Z2652,Z7808,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z333 71),Z4084,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),(R Z5372 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1977,Z6801,Z1977,Z1977⟩,Z2838⟩,⟨⟨Z535,(R Z4778 u76 76),Z535,Z535⟩,⟨Z1378,(R Z5670 u124 124),Z1378,Z1378⟩,⟨Z2180,(R Z6957 u116 116),Z2180,Z2180⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R u80 (R Z805 u76 76) 80) u96 96),(R Z4980 u96 96),(R (R u80 (R Z805 u76 76) 80) u96 96),(R (R u80 (R Z805 u76 76) 80) u96 96)⟩,⟨(R u93 Z1591 93),Z5974,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z7530,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3531,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z877,(R Z5058 u84 84),Z877,Z877⟩,⟨Z1735,Z6078,Z1735,Z1735⟩,⟨(R u112 Z2481 112),Z7596,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3778,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1060 93),(R Z5206 u124 124),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1893,(R Z6622 u116 116),Z1893,Z1893⟩,Z2679⟩,⟨⟨(R u1 Z392 1),Z4554,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1232 u96 96),(R (R Z5442 u96 96) u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2053,Z6844,Z2053,Z2053⟩,Z2888⟩,⟨⟨(R Z625 u29 29),(R Z4839 u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1401,(R Z5741 u124 124),Z1401,Z1401⟩,⟨Z2238,(R Z7135 u116 116),Z2238,Z2238⟩,(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z916 u84 84),(R (R Z5089 u84 84) u96 96),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1756,Z6218,Z1756,Z1756⟩,⟨(R u121 Z2541 121),(R Z7695 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z294,Z3824,Z294,Z294⟩,⟨Z1110,(R Z5276 u127 127),Z1110,Z1110⟩,⟨Z1928,(R Z6710 u116 116),Z1928,Z1928⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z458,(R (R Z4730 u124 124) u127 127),Z458,Z458⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5606 u96 96) u124 124),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u112 Z2076 112),Z6870,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u80 Z682 80),(R (R Z4875 u76 76) u127 127),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R Z5788 u124 124) u127 127),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R Z2264 u48 48),Z7252,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z972,(R Z5134 u84 84),Z972,Z972⟩,⟨Z1819,Z6410,Z1819,Z1819⟩,⟨Z2605,(R Z7757 u116 116),Z2605,Z2605⟩⟩,⟨⟨(R u71 Z320 71),Z3881,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R Z5342 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1962,(R Z6757 u99 99),Z1962,Z1962⟩,(R u126 Z2812 126)⟩,⟨⟨Z491,(R (R Z4756 u76 76) u84 84),Z491,Z491⟩,⟨Z1346,(R (R Z5645 u96 96) u124 124),Z1346,Z1346⟩,⟨Z2136,Z6892,Z2136,Z2136⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4920 u84 84) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5859 u127 127),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2332,(R Z7510 u116 116),Z2332,Z2332⟩,Z3415⟩⟩,⟨⟨⟨Z141,Z3725,Z141,Z141⟩,⟨Z988,(R (R Z5170 u84 84) u124 124),Z988,Z988⟩,⟨Z1835,Z6518,Z1835,Z1835⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z7813 u116 116),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4152 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z5388 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1987 7),Z6807,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2851⟩,⟨⟨(R Z543 u76 76),(R Z4787 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1385,Z5693,Z1385,Z1385⟩,⟨Z2187,Z6988,Z2187,Z2187⟩,(R u64 Z3089 64)⟩,⟨⟨(R u1 Z823 1),(R (R Z4989 u96 96) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),Z5998,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2394 126),(R Z7548 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z895,(R Z5067 u84 84),Z895,Z895⟩,⟨Z1740,(R Z6094 u116 116),Z1740,Z1740⟩,⟨(R u112 (R u80 Z2487 80) 112),(R (R Z7616 u99 99) u116 116),(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3784,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z5220 u124 124),Z1076,Z1076⟩,⟨Z1899,(R Z6642 u99 99),Z1899,Z1899⟩,Z2683⟩,⟨⟨(R u65 Z421 65),(R Z4582 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R Z5497 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2059,(R Z6856 u99 99),Z2059,Z2059⟩,Z2908⟩,⟨⟨Z632,(R (R Z4847 u76 76) u124 124),Z632,Z632⟩,⟨Z1405,(R (R Z5752 u124 124) u127 127),Z1405,Z1405⟩,⟨Z2242,(R Z7154 u99 99),Z2242,Z2242⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z938,(R (R Z5115 u84 84) u96 96),Z938,Z938⟩,⟨Z1760,Z6350,Z1760,Z1760⟩,⟨(R u121 Z2548 121),(R Z7713 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z298,Z3837,Z298,Z298⟩,⟨Z1116,(R Z5301 u124 124),Z1116,Z1116⟩,⟨(R (R Z1949 u46 46) u54 54),Z6720,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2758⟩,⟨⟨Z464,(R Z4734 u76 76),Z464,Z464⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5615 u96 96) u124 124),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u57 Z2089 57),(R Z6876 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u80 Z690 80),(R (R Z4892 u76 76) u124 124),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u93 Z1475 93),(R Z5810 u127 127),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2270,(R (R Z7276 u99 99) u116 116),Z2270,Z2270⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3679,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z976,(R Z5142 u84 84),Z976,Z976⟩,⟨Z1823,Z6446,Z1823,Z1823⟩,⟨Z2611,(R Z7764 u116 116),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z325 71),(R Z4010 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R Z5348 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1968,(R Z6772 u99 99),Z1968,Z1968⟩,(R u126 Z2818 126)⟩,⟨⟨Z500,(R (R Z4763 u76 76) u84 84),Z500,Z500⟩,⟨Z1369,(R (R Z5649 u96 96) u127 127),Z1369,Z1369⟩,⟨(R (R Z2159 u46 46) u58 58),Z6896,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z742 71),(R Z4935 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1545 126),(R Z5864 u124 124),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2345 u125 125),Z7522,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3427⟩⟩,⟨⟨⟨Z162,Z3733,Z162,Z162⟩,⟨Z996,(R (R Z5182 u84 84) u127 127),Z996,Z996⟩,⟨Z1855,Z6538,Z1855,Z1855⟩,⟨Z2667,(R Z7824 u99 99),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z361 71),(R Z4246 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1183,(R Z5406 u124 124),Z1183,Z1183⟩,⟨(R u7 Z1995 7),Z6813,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2857⟩,⟨⟨Z549,(R (R Z4798 u76 76) u127 127),Z549,Z549⟩,⟨Z1389,(R Z5700 u124 124),Z1389,Z1389⟩,⟨Z2196,(R Z7014 u116 116),Z2196,Z2196⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z843 65),(R Z5000 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1675 1),Z6014,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2422 u48 48),Z7568,(R Z2422 u48 48),(R Z2422 u48 48)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3509,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z5019 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),Z6038,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u112 Z2429 112),Z7589,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3752,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1047 u29 29),(R (R Z5190 u84 84) u124 124),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z1866 u99 99),Z6558,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2672,(R Z7838 u116 116),Z2672,Z2672⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4462 u96 96) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1205,(R Z5415 u124 124),Z1205,Z1205⟩,⟨(R u71 Z2013 71),(R Z6827 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2874⟩,⟨⟨Z560,(R (R Z4826 u76 76) u96 96),Z560,Z560⟩,⟨Z1394,Z5711,Z1394,Z1394⟩,⟨Z2219,Z7049,Z2219,Z2219⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,(R (R Z5075 u84 84) u96 96),Z909,Z909⟩,⟨Z1749,Z6130,Z1749,Z1749⟩,⟨(R u112 (R u80 Z2498 80) 112),(R Z7641 u116 116),(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩⟩,⟨⟨Z269,Z3803,Z269,Z269⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5243 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1919,(R Z6666 u116 116),Z1919,Z1919⟩,Z2690⟩,⟨⟨(R u65 Z430 65),(R Z4614 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R Z5589 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2068,(R Z6861 u116 116),Z2068,Z2068⟩,(R Z2928 u128 128)⟩,⟨⟨Z652,(R Z4864 u76 76),Z652,Z652⟩,⟨Z1410,Z5774,Z1410,Z1410⟩,⟨Z2251,(R Z7168 u116 116),Z2251,Z2251⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z961,(R (R Z5124 u84 84) u96 96),Z961,Z961⟩,⟨Z1773,(R Z6374 u99 99),Z1773,Z1773⟩,⟨Z2576,(R Z7741 u99 99),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z312 7),Z3861,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1124,(R Z5310 u124 124),Z1124,Z1124⟩,⟨Z1954,Z6740,Z1954,Z1954⟩,(R Z2770 u125 125)⟩,⟨⟨Z484,(R Z4747 u76 76),Z484,Z484⟩,⟨Z1331,(R Z5626 u96 96),Z1331,Z1331⟩,⟨(R u121 Z2119 121),Z6884,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2957 121)⟩,⟨⟨Z705,(R (R (R Z4903 u76 76) u124 124) u127 127),Z705,Z705⟩,⟨(R u93 Z1487 93),(R Z5833 u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2310,Z7358,Z2310,Z2310⟩,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3707,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z981,(R Z5152 u84 84),Z981,Z981⟩,⟨Z1828,Z6478,Z1828,Z1828⟩,⟨Z2623,(R Z7799 u99 99),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4042 u76 76) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R Z5361 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1974,Z6795,Z1974,Z1974⟩,Z2830⟩,⟨⟨Z518,(R (R Z4771 u76 76) u96 96),Z518,Z518⟩,⟨Z1375,(R Z5661 u124 124),Z1375,Z1375⟩,⟨Z2171,Z6949,Z2171,Z2171⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z751 71),(R Z4950 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1574 u29 29),(R (R Z5872 u124 124) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 Z2382 126),Z7527,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3521,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z866,(R Z5045 u124 124),Z866,Z866⟩,⟨Z1726,Z6062,Z1726,Z1726⟩,⟨Z2438,Z7593,Z2438,Z2438⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3763,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u93 Z1054 93),(R Z5195 u96 96),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1871,(R Z6602 u99 99),Z1871,Z1871⟩,Z2676⟩,⟨⟨(R u71 Z370 71),(R (R Z4467 u96 96) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5435 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2024 u99 99),Z6840,(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z2878⟩,⟨⟨Z599,(R (R Z4832 u76 76) u96 96),Z599,Z599⟩,⟨Z1398,(R Z5723 u124 124),Z1398,Z1398⟩,⟨Z2234,(R Z7121 u99 99),Z2234,Z2234⟩,(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3610,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z913 u84 84),(R Z5085 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1753,Z6166,Z1753,Z1753⟩,⟨(R u57 Z2512 57),(R Z7690 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z288,Z3818,Z288,Z288⟩,⟨Z1106,Z5265,Z1106,Z1106⟩,⟨Z1923,(R Z6694 u116 116),Z1923,Z1923⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z452,(R Z4707 u127 127),Z452,Z452⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5600 u96 96),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u112 Z2073 112),(R Z6866 u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u80 Z679 80),(R Z4871 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1414,(R Z5781 u124 124),Z1414,Z1414⟩,⟨Z2258,Z7217,Z2258,Z2258⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z968 u84 84),(R Z5128 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1790,Z6390,Z1790,Z1790⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7752 u99 99) u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z3868,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1128,(R Z5326 u127 127),Z1128,Z1128⟩,⟨Z1959,Z6745,Z1959,Z1959⟩,(R u126 Z2806 126)⟩,⟨⟨(R Z488 u76 76),(R (R Z4752 u76 76) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1339,(R Z5640 u96 96),Z1339,Z1339⟩,⟨(R u121 Z2126 121),Z6889,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z722 7),(R Z4911 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5855 u124 124),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7499 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3713,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z985,(R Z5159 u84 84),Z985,Z985⟩,⟨Z1832,(R Z6506 u99 99),Z1832,Z1832⟩,⟨Z2657,Z7809,Z2657,Z2657⟩⟩,⟨⟨Z334,Z4102,Z334,Z334⟩,⟨(R u71 Z1167 71),Z5376,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1981 7),Z6802,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2848⟩,⟨⟨Z538,(R (R Z4782 u76 76) u124 124),Z538,Z538⟩,⟨Z1379,(R Z5678 u124 124),Z1379,Z1379⟩,⟨Z2183,Z6961,Z2183,Z2183⟩,(R u121 Z3060 121)⟩,⟨⟨Z811,(R Z4981 u96 96),Z811,Z811⟩,⟨(R (R Z1604 u96 96) u127 127),Z5982,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7540,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3534,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z879,(R (R Z5060 u84 84) u96 96),Z879,Z879⟩,⟨Z1736,Z6082,Z1736,Z1736⟩,⟨(R u112 Z2482 112),(R Z7610 u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3780,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1064 93),(R Z5207 u127 127),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1894,(R Z6630 u99 99),Z1894,Z1894⟩,Z2680⟩,⟨⟨(R u1 Z398 1),Z4566,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5471 u124 124),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R Z2054 u48 48),Z6845,(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R u64 Z2895 64)⟩,⟨⟨Z626,(R Z4840 u76 76),Z626,Z626⟩,⟨Z1402,(R Z5748 u124 124),Z1402,Z1402⟩,⟨(R Z2239 u99 99),(R Z7145 u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3632,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z921,(R Z5096 u84 84),Z921,Z921⟩,⟨Z1757,(R Z6226 u116 116),Z1757,Z1757⟩,⟨(R u121 Z2542 121),(R Z7705 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z295,Z3825,Z295,Z295⟩,⟨Z1112,(R Z5283 u124 124),Z1112,Z1112⟩,⟨Z1931,Z6713,Z1931,Z1931⟩,Z2749⟩,⟨⟨Z459,(R (R Z4731 u124 124) u127 127),Z459,Z459⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5607 u96 96) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2079,(R Z6872 u116 116),Z2079,Z2079⟩,(R u57 Z2947 57)⟩,⟨⟨Z683,(R (R Z4881 u76 76) u124 124),Z683,Z683⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z5792,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2266,Z7253,Z2266,Z2266⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3674,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,(R Z5135 u84 84),Z973,Z973⟩,⟨Z1820,(R Z6422 u99 99),Z1820,Z1820⟩,⟨(R Z2607 u116 116),Z7759,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3895 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R Z5343 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1963,Z6759,Z1963,Z1963⟩,(R u126 Z2813 126)⟩,⟨⟨(R Z492 u76 76),(R (R Z4758 u76 76) u84 84),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1355,(R (R Z5646 u96 96) u127 127),Z1355,Z1355⟩,⟨Z2145,Z6893,Z2145,Z2145⟩,Z3018⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4921,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5860 u124 124),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2336,Z7512,Z2336,Z2336⟩,Z3422⟩⟩,⟨⟨⟨Z156,Z3727,Z156,Z156⟩,⟨Z989,(R Z5178 u84 84),Z989,Z989⟩,⟨Z1836,Z6522,Z1836,Z1836⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z7819 u99 99),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4154 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R Z5389 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1990 7),Z6808,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2852⟩,⟨⟨(R Z544 u76 76),(R Z4788 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1386,Z5695,Z1386,Z1386⟩,⟨Z2188,(R Z6990 u116 116),Z2188,Z2188⟩,Z3091⟩,⟨⟨(R u1 Z825 1),(R (R Z4990 u96 96) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1666 1),(R Z6002 u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,Z7553,Z2401,Z2401⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,(R Z5070 u84 84),Z897,Z897⟩,⟨Z1741,Z6098,Z1741,Z1741⟩,⟨(R u112 (R u80 Z2489 80) 112),(R Z7621 u116 116),(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3795,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R Z5221 u127 127),Z1077,Z1077⟩,⟨Z1902,(R (R Z6646 u99 99) u116 116),Z1902,Z1902⟩,Z2684⟩,⟨⟨(R u65 Z422 65),(R Z4584 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),(R Z5498 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u112 Z2061 112),Z6857,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2914⟩,⟨⟨(R u93 Z635 93),(R Z4853 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1406,Z5755,Z1406,Z1406⟩,⟨Z2244,(R Z7155 u99 99),Z2244,Z2244⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R (R Z5116 u84 84) u96 96),Z940,Z940⟩,⟨Z1761,Z6354,Z1761,Z1761⟩,⟨(R u121 Z2550 121),(R Z7714 u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3840,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,(R Z5302 u127 127),Z1118,Z1118⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6724 u99 99),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2761⟩,⟨⟨Z472,(R Z4736 u76 76),Z472,Z472⟩,⟨Z1322,(R (R Z5616 u96 96) u127 127),Z1322,Z1322⟩,⟨(R u57 Z2095 57),Z6878,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u80 Z691 80),(R Z4895 u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u93 Z1476 93),(R Z5812 u124 124),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u112 Z2273 112),(R Z7285 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z977,(R Z5143 u84 84),Z977,Z977⟩,⟨Z1824,Z6454,Z1824,Z1824⟩,⟨(R Z2612 u116 116),Z7765,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4012 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R (R Z5350 u96 96) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1969,Z6775,Z1969,Z1969⟩,Z2821⟩,⟨⟨Z503,(R (R Z4765 u76 76) u84 84),Z503,Z503⟩,⟨Z1370,(R (R Z5650 u96 96) u124 124),Z1370,Z1370⟩,⟨(R (R Z2161 u46 46) u58 58),Z6897,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z745 71),(R Z4936 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1546 126),(R Z5866 u124 124),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2346 u125 125),Z7523,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3428⟩⟩,⟨⟨⟨Z163,Z3737,Z163,Z163⟩,⟨Z1023,(R Z5184 u84 84),Z1023,Z1023⟩,⟨Z1857,(R Z6542 u99 99),Z1857,Z1857⟩,⟨Z2668,(R (R Z7825 u99 99) u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4276,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1193,(R Z5407 u127 127),Z1193,Z1193⟩,⟨(R u7 Z1996 7),(R Z6816 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2858⟩,⟨⟨Z550,(R (R Z4800 u76 76) u96 96),Z550,Z550⟩,⟨Z1390,(R Z5703 u124 124),Z1390,Z1390⟩,⟨Z2198,(R Z7018 u99 99),Z2198,Z2198⟩,(R u126 Z3206 126)⟩,⟨⟨(R u65 Z845 65),(R Z5010 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),Z6018,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2423 u48 48),(R Z7576 u116 116),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3515,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z5020 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,Z6046,Z1712,Z1712⟩,⟨(R u112 Z2431 112),(R Z7590 u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R Z189 u76 76),Z3754,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1049 u29 29),(R (R Z5191 u84 84) u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z6562 u116 116),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2673,(R Z7844 u116 116),Z2673,Z2673⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4463 u96 96) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1207,(R (R Z5417 u124 124) u127 127),Z1207,Z1207⟩,⟨(R u71 Z2018 71),Z6829,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z2875 u127 127)⟩,⟨⟨Z561,(R (R Z4827 u76 76) u96 96),Z561,Z561⟩,⟨Z1395,Z5712,Z1395,Z1395⟩,⟨Z2222,Z7085,Z2222,Z2222⟩,(R u64 Z3219 64)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3568,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z910,(R Z5076 u84 84),Z910,Z910⟩,⟨Z1750,(R Z6142 u99 99),Z1750,Z1750⟩,⟨(R (R u112 Z2501 112) u128 128),Z7646,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩⟩,⟨⟨Z270,Z3805,Z270,Z270⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5245 u96 96) u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1920,Z6670,Z1920,Z1920⟩,Z2691⟩,⟨⟨(R u65 Z431 65),(R Z4619 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5595 u96 96),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u112 Z2070 112),(R Z6863 u99 99),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨Z657,(R Z4865 u76 76),Z657,Z657⟩,⟨Z1411,Z5776,Z1411,Z1411⟩,⟨Z2252,(R Z7170 u116 116),Z2252,Z2252⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5125 u84 84) u96 96) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1787,Z6378,Z1787,Z1787⟩,⟨(R (R Z2581 u54 54) u58 58),Z7743,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),Z3863,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1125,(R (R Z5312 u124 124) u127 127),Z1125,Z1125⟩,⟨Z1955,(R Z6741 u99 99),Z1955,Z1955⟩,(R Z2771 u125 125)⟩,⟨⟨Z485,(R (R Z4749 u76 76) u124 124),Z485,Z485⟩,⟨Z1336,(R (R Z5630 u96 96) u124 124),Z1336,Z1336⟩,⟨(R u121 Z2121 121),Z6885,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z716 7),(R Z4905 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1490 93),(R Z5834 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7378 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3708,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R Z5154 u84 84),Z982,Z982⟩,⟨Z1829,(R Z6486 u116 116),Z1829,Z1829⟩,⟨Z2632,(R Z7800 u99 99),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4046 u76 76) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),Z5367,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1975,Z6796,Z1975,Z1975⟩,Z2832⟩,⟨⟨Z519,(R Z4772 u76 76),Z519,Z519⟩,⟨Z1376,Z5663,Z1376,Z1376⟩,⟨Z2173,Z6951,Z2173,Z2173⟩,(R u57 Z3034 57)⟩,⟨⟨(R u112 (R u80 Z788 80) 112),(R Z4951 u127 127),(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨(R Z1579 u29 29),Z5954,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u126 Z2384 126),Z7528,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3524,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z873,(R Z5053 u127 127),Z873,Z873⟩,⟨Z1729,Z6066,Z1729,Z1729⟩,⟨Z2440,Z7594,Z2440,Z2440⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3775,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,Z5198,Z1056,Z1056⟩,⟨Z1873,Z6610,Z1873,Z1873⟩,Z2677⟩,⟨⟨Z387,(R (R Z4468 u96 96) u127 127),Z387,Z387⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5437 u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2030,(R Z6841 u99 99),Z2030,Z2030⟩,Z2884⟩,⟨⟨(R Z620 u29 29),(R (R (R Z4836 u76 76) u96 96) u124 124),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1399,(R Z5730 u124 124),Z1399,Z1399⟩,⟨(R Z2236 u99 99),Z7129,(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3611,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z914 u84 84),(R (R Z5086 u84 84) u124 124),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1754,Z6194,Z1754,Z1754⟩,⟨(R u121 Z2535 121),Z7691,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z289,Z3822,Z289,Z289⟩,⟨Z1107,(R Z5266 u124 124),Z1107,Z1107⟩,⟨Z1924,Z6698,Z1924,Z1924⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z453,(R Z4722 u124 124),Z453,Z453⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5602 u96 96),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u112 Z2074 112),(R (R Z6867 u99 99) u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u80 Z680 80),(R Z4873 u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5784 u124 124),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2262,Z7223,Z2262,Z2262⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3666,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,(R Z5132 u84 84),Z969,Z969⟩,⟨Z1791,(R Z6394 u116 116),Z1791,Z1791⟩,⟨Z2592,(R Z7753 u99 99),Z2592,Z2592⟩⟩,⟨⟨(R u71 Z318 71),Z3875,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1129,(R Z5340 u96 96),Z1129,Z1129⟩,⟨Z1960,(R Z6746 u116 116),Z1960,Z1960⟩,(R u126 Z2807 126)⟩,⟨⟨(R Z489 u76 76),(R (R Z4753 u76 76) u84 84),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1340,(R (R Z5641 u96 96) u124 124),Z1340,Z1340⟩,⟨(R u121 Z2128 121),Z6890,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z723 7),(R Z4918 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5856 u127 127),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2323,Z7502,Z2323,Z2323⟩,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3715,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z986,(R (R Z5163 u84 84) u124 124),Z986,Z986⟩,⟨Z1833,Z6510,Z1833,Z1833⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z7810 u116 116),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4131 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R Z5380 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1984 7),(R Z6804 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2849⟩,⟨⟨(R Z540 u76 76),(R Z4784 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1381,(R Z5679 u127 127),Z1381,Z1381⟩,⟨Z2185,Z6978,Z2185,Z2185⟩,(R u64 Z3077 64)⟩,⟨⟨(R u1 Z814 1),(R Z4985 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1611,Z5986,Z1611,Z1611⟩,⟨(R u126 Z2391 126),Z7543,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3545,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,(R Z5063 u84 84),Z882,Z882⟩,⟨Z1738,Z6086,Z1738,Z1738⟩,⟨(R u112 (R u80 Z2484 80) 112),(R Z7613 u99 99),(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3782,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1067 93),(R Z5209 u96 96),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1897,(R Z6634 u99 99),Z1897,Z1897⟩,Z2681⟩,⟨⟨(R u65 Z415 65),Z4568,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5472 u127 127),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R Z2055 u48 48),(R Z6846 u116 116),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z2897⟩,⟨⟨(R u93 Z628 93),(R Z4843 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1403,(R Z5749 u127 127),Z1403,Z1403⟩,⟨(R Z2240 u99 99),Z7148,(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,(R (R Z5100 u84 84) u124 124),Z926,Z926⟩,⟨Z1758,Z6238,Z1758,Z1758⟩,⟨(R u121 Z2544 121),Z7706,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z296,Z3830,Z296,Z296⟩,⟨Z1113,(R Z5290 u124 124),Z1113,Z1113⟩,⟨Z1937,Z6717,Z1937,Z1937⟩,Z2755⟩,⟨⟨Z461,(R (R Z4732 u124 124) u127 127),Z461,Z461⟩,⟨(R Z1312 u58 58),(R Z5608 u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2083,Z6874,Z2083,Z2083⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z686,(R Z4889 u76 76),Z686,Z686⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R Z5794 u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R Z2267 u48 48),(R Z7273 u99 99),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z974,(R (R Z5136 u84 84) u124 124),Z974,Z974⟩,⟨Z1821,Z6430,Z1821,Z1821⟩,⟨(R Z2608 u116 116),(R Z7761 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z3976 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R Z5344 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1965,Z6760,Z1965,Z1965⟩,(R u126 Z2815 126)⟩,⟨⟨Z493,(R (R Z4759 u76 76) u84 84),Z493,Z493⟩,⟨Z1358,(R Z5647 u96 96),Z1358,Z1358⟩,⟨Z2151,(R Z6894 u99 99),Z2151,Z2151⟩,(R u57 Z3019 57)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4924 u96 96),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5861 u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2342 u125 125),Z7518,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3424⟩⟩,⟨⟨⟨Z159,Z3729,Z159,Z159⟩,⟨Z990,(R Z5180 u84 84),Z990,Z990⟩,⟨Z1837,(R Z6526 u116 116),Z1837,Z1837⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R Z7821 u99 99) u116 116),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4204 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R Z5395 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1992 7),(R Z6811 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2854⟩,⟨⟨Z545,(R Z4793 u76 76),Z545,Z545⟩,⟨Z1387,(R Z5696 u124 124),Z1387,Z1387⟩,⟨Z2189,Z6995,Z2189,Z2189⟩,(R Z3095 u58 58)⟩,⟨⟨(R u1 Z827 1),Z4992,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1672 1),Z6006,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2412,Z7557,Z2412,Z2412⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3551,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z899,(R (R Z5071 u84 84) u124 124),Z899,Z899⟩,⟨Z1743,Z6114,Z1743,Z1743⟩,⟨(R u112 Z2491 112),(R Z7628 u116 116),(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨Z247,Z3799,Z247,Z247⟩,⟨Z1079,(R Z5236 u96 96),Z1079,Z1079⟩,⟨Z1905,(R Z6650 u99 99),Z1905,Z1905⟩,Z2685⟩,⟨⟨(R u65 Z424 65),Z4590,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),(R Z5504 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2062,Z6858,Z2062,Z2062⟩,Z2920⟩,⟨⟨(R u93 Z641 93),(R (R Z4857 u76 76) u124 124),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1407,Z5758,Z1407,Z1407⟩,⟨Z2245,(R (R Z7156 u99 99) u116 116),Z2245,Z2245⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z942,(R (R Z5117 u84 84) u96 96),Z942,Z942⟩,⟨Z1762,Z6358,Z1762,Z1762⟩,⟨(R u121 Z2551 121),(R (R Z7716 u99 99) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3854,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1119,(R Z5305 u124 124),Z1119,Z1119⟩,⟨Z1951,(R Z6729 u116 116),Z1951,Z1951⟩,Z2764⟩,⟨⟨Z473,(R (R Z4738 u76 76) u96 96),Z473,Z473⟩,⟨Z1325,(R Z5620 u96 96),Z1325,Z1325⟩,⟨(R u121 Z2112 121),(R Z6879 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u80 Z692 80),(R (R Z4896 u76 76) u124 124),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u93 Z1481 93),(R Z5814 u124 124),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u112 Z2279 112),(R Z7288 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z978,(R (R Z5146 u84 84) u124 124),Z978,Z978⟩,⟨Z1825,Z6462,Z1825,Z1825⟩,⟨Z2613,(R Z7768 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z327 71),(R Z4014 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R (R Z5351 u96 96) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1971,Z6776,Z1971,Z1971⟩,Z2825⟩,⟨⟨Z514,(R (R (R Z4766 u76 76) u84 84) u124 124),Z514,Z514⟩,⟨Z1372,(R (R Z5651 u96 96) u127 127),Z1372,Z1372⟩,⟨(R (R Z2162 u46 46) u58 58),Z6898,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z746 71),(R Z4939 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1553,(R (R Z5868 u124 124) u127 127),Z1553,Z1553⟩,⟨(R Z2347 u125 125),(R Z7524 u99 99),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3430⟩⟩,⟨⟨⟨Z164,Z3738,Z164,Z164⟩,⟨Z1030,(R (R Z5185 u84 84) u124 124),Z1030,Z1030⟩,⟨Z1859,Z6546,Z1859,Z1859⟩,⟨Z2669,(R Z7827 u99 99),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z363 71),Z4294,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1195,(R Z5410 u124 124),Z1195,Z1195⟩,⟨(R u7 Z1997 7),Z6817,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2863⟩,⟨⟨Z554,(R Z4801 u76 76),Z554,Z554⟩,⟨Z1391,(R Z5705 u124 124),Z1391,Z1391⟩,⟨Z2207,(R (R Z7020 u99 99) u116 116),Z2207,Z2207⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z847 65),(R Z5011 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),(R Z6022 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2425 u48 48),Z7578,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29555 ok29555)
