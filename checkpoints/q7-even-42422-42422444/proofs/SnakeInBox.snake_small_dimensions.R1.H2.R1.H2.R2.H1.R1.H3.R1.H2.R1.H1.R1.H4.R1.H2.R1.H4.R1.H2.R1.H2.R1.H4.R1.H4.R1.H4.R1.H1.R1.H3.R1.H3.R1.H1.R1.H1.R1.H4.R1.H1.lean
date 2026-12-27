import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s31160 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 963872580610555962) (lf 1368227) (lf 1368227)) (node (lf 48933166948361) (lf 1130511271360757822) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411962059) (lf 7010591501604692099110) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 81000833945388945089052676) (lf 819740898383806492) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 125352782102592) (lf 4228243495) (lf 4228243495)) (node (lf 130856783569098) (lf 882780299661443080) (lf 130856783569098) (lf 130856783569098)) (node (lf 2056419) (lf 1044942872669519940) (lf 2056419) (lf 2056419))) (node (node (lf 7748434236364146507923) (lf 12482773050) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 1035947769519194202) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224275482) (lf 6051207677487115059220) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162383)) (node (node (lf 981886983952621714) (lf 918833285130879028) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362543153) (lf 137998776188950) (lf 4362543153) (lf 4362543153)) (node (lf 7181492323) (lf 8781505945485701529622) (lf 7181492323) (lf 7181492323)) (lf 3342661))) (node (node (node (lf 1597573) (lf 1105984) (lf 1597573) (lf 1597573)) (node (lf 810742502000967812) (lf 8265123232001670463546) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829979607107) (lf 138002265931850) (lf 58829979607107) (lf 58829979607107)) (node (lf 1957999) (lf 7231952435987167510576) (lf 1957999) (lf 1957999))) (node (node (lf 385035) (lf 8486421093999130017820) (lf 385035) (lf 385035)) (node (lf 11215908654132681342992) (lf 963880279876485192) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916739) (lf 5682263784414951669772) (lf 14295916739) (lf 14295916739)) (lf 16577781975)) (node (node (lf 14295670933) (lf 119860189937736) (lf 14295670933) (lf 14295670933)) (node (lf 172627486793778) (lf 1130480481410842632) (lf 172627486793778) (lf 172627486793778)) (node (lf 14832853197) (lf 738671707447132180) (lf 14832853197) (lf 14832853197)) (lf 3326231)) (node (node (lf 103914654638221) (lf 8855446060660679245876) (lf 103914654638221) (lf 103914654638221)) (node (lf 55530505183301) (lf 137999044771866) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132933) (lf 6789149501329412243482) (lf 130307766132933) (lf 130307766132933)) (lf 3178833))) (node (node (node (lf 2483200005) (lf 109960223064128) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 1053952271081603136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173263995074) (lf 5903624711100845686792) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 132507192090831) (lf 882806686732550200) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 927837191354318982) (lf 1053928083168247836) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12282405043) (lf 8486511192379956658252) (lf 12282405043) (lf 12282405043)) (node (lf 120960574963908) (lf 675616915288408076) (lf 120960574963908) (lf 120960574963908)) (lf 1810621)) (node (node (lf 10134659209) (lf 123159932829786) (lf 10134659209) (lf 10134659209)) (node (lf 12685058221) (lf 1130484879725854732) (lf 12685058221) (lf 12685058221)) (node (lf 105784551419033653416149022) (lf 7453367392674450538516) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195173)) (node (node (lf 4228112407) (lf 8855274924974350483510) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 1130500274499485732) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608643239) (lf 792721500045443104) (lf 128108608643239) (lf 128108608643239)) (lf 3342681))) (node (node (node (lf 581639) (lf 126452293746699) (lf 581639) (lf 581639)) (node (lf 11879686309) (lf 1080981565829988416) (lf 11879686309) (lf 11879686309)) (node (lf 8707854107422429315212) (lf 6789149491433807593480) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454063665) (lf 882809986475393086) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456905) (lf 125356405981236) (lf 11879456905) (lf 11879456905)) (node (lf 828761849185206420) (lf 8412724221582542372950) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135254830145746) (lf 6789194529629104635916) (lf 135254830145746) (lf 135254830145746)) (lf 3260675)) (node (node (lf 50029725442067) (lf 94566456229932) (lf 50029725442067) (lf 50029725442067)) (node (lf 96111964126363120197550110) (lf 1130493676355878932) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690018385) (lf 738672806958759958) (lf 53332690018385) (lf 53332690018385)) (lf 3522869)) (node (node (lf 53330676293661) (lf 8486421108292781178934) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768159698950) (lf 1130531060959739942) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608659657) (lf 1071944679627096096) (lf 128108608659657) (lf 128108608659657)) (lf 3506533)))) (node (node (node (node (lf 548869) (lf 3506547) (lf 548869) (lf 548869)) (node (lf 1859747) (lf 1035930175722225722) (lf 1859747) (lf 1859747)) (node (lf 57729796874249) (lf 138001460691006) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234498250) (lf 828753596270444582) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 112710479126669) (lf 837755301054070812) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702695) (lf 1080992560946430016) (lf 11879702695) (lf 11879702695)) (node (lf 62127843418185) (lf 74772696842248) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859763) (lf 122052099571782) (lf 1859763) (lf 1859763))) (node (node (lf 10182836931262867980292) (lf 13690830912) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 8486529217773582450784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 675621313871790100) (lf 121510733439179) (lf 121510733439179)) (lf 3293455)) (node (node (lf 15944730714125) (lf 1026919677798383668) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 1130525562327777302) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 82469278236694) (lf 15369789603) (lf 15369789603)) (lf 3260743))) (node (node (node (lf 1335443) (lf 14362402902) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 1026922978078392378) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410416455883) (lf 16845045840) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856929839) (lf 855780690921766960) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 647215) (lf 963856090620674076) (lf 647215) (lf 647215)) (node (lf 132503030849709) (lf 8486511190180933402696) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 6493920523659648335884) (lf 14430134419) (lf 14430134419)) (lf 2015464)) (node (node (lf 10256632915856606773254) (lf 131954818023496) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819341499) (lf 1130491476527284232) (lf 12819341499) (lf 12819341499)) (node (lf 15101304989) (lf 6789149498030877360148) (lf 15101304989) (lf 15101304989)) (lf 3277083)) (node (node (lf 8117414157133615939732) (lf 1053941277307781172) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 112713432342723) (lf 1130493677161185312) (lf 112713432342723) (lf 112713432342723)) (node (lf 1062977070778040484) (lf 855768596293861402) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3293521))) (node (node (node (lf 11074084997) (lf 9060728896) (lf 11074084997) (lf 11074084997)) (node (lf 12550774947) (lf 1053954470104891456) (lf 12550774947) (lf 12550774947)) (node (lf 44535388921869) (lf 666607517547266056) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080995317913796814) (lf 101160439038008) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3288473613) (lf 11543248940) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 1035940072937799756) (lf 12550856883) (lf 12550856883)) (node (lf 120960574849172) (lf 693631313126834188) (lf 120960574849172) (lf 120960574849172)) (lf 69826438225983)) (node (node (lf 12416376969) (lf 125359358771296) (lf 12416376969) (lf 12416376969)) (node (lf 1564735) (lf 1130493675819008012) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 81369766608916) (lf 123710025195727) (lf 123710025195727)) (lf 3227943)) (node (node (lf 10805829783) (lf 954863182198341686) (lf 10805829783) (lf 10805829783)) (node (lf 8412634141899923931268) (lf 137999715794980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941351) (lf 828750297735561248) (lf 135805726941351) (lf 135805726941351)) (lf 3490139))) (node (node (node (lf 1122313) (lf 100066027552796) (lf 1122313) (lf 1122313)) (node (lf 11611185293) (lf 1035947767908483136) (lf 11611185293) (lf 11611185293)) (node (lf 5436465223) (lf 792708305905909768) (lf 5436465223) (lf 5436465223)) (node (lf 132507124990184) (lf 1071961172301365310) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1543675923) (lf 102266795671606) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930791) (lf 1008923972731666518) (lf 34638441930791) (lf 34638441930791)) (node (lf 135254830145686) (lf 828739301948194828) (lf 135254830145686) (lf 135254830145686)) (lf 3178761)) (node (node (lf 85232590831888008332066826) (lf 8486511174787770613804) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015844192430) (lf 1130514567077117972) (lf 105015844192430) (lf 105015844192430)) (node (lf 6510338081) (lf 747680006884605974) (lf 6510338081) (lf 6510338081)) (lf 3440955)) (node (node (lf 10625756967207516225552) (lf 963870384271835190) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57729259987013) (lf 138000521019440) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145189) (lf 828752496758816804) (lf 16175145189) (lf 16175145189)) (lf 3178857)))) (node (node (node (node (lf 548875) (lf 3219847) (lf 548875) (lf 548875)) (node (lf 10773348923200854310916) (lf 900822188511789114) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490487432) (lf 138001863278660) (lf 13490487432) (lf 13490487432)) (node (lf 15906726061) (lf 8781478932684030279718) (lf 15906726061) (lf 15906726061))) (node (node (lf 918820095555379332) (lf 1026906483658850332) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1564847) (lf 8043699260418551283784) (lf 1564847) (lf 1564847)) (node (lf 101553901350691461298487312) (lf 74772696924168) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523800679) (lf 1071978764487606342) (lf 8523800679) (lf 8523800679))) (node (node (lf 12147925139) (lf 15033172032) (lf 12147925139) (lf 12147925139)) (node (lf 9076653868811560468630) (lf 1053965466563592288) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 693635711173345300) (lf 122610245001371) (lf 122610245001371)) (lf 3227925)) (node (node (lf 1279039888305586188) (lf 7527172400960118521908) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161584323) (lf 1130494776270176282) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 1044917583902081046) (lf 15772442819) (lf 15772442819)) (lf 3195211))) (node (node (node (lf 1089541) (lf 16107233392) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 8855491099955487916090) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314784459) (lf 138004682096728) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826438324327) (lf 96762392526896) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433745) (lf 8486511165991677591580) (lf 1433745) (lf 1433745)) (node (lf 1080961229026328720) (lf 1026930674659786824) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48933972369429) (lf 666609715362562060) (lf 48933972369429) (lf 48933972369429)) (lf 2056427)) (node (node (lf 84023517546408279781031942) (lf 123158993305676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685107355) (lf 1130507969201946632) (lf 12685107355) (lf 12685107355)) (node (lf 8265136760400524181660) (lf 7010555462912068419604) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3490077)) (node (node (lf 1302559) (lf 7527109351664846848054) (lf 1302559) (lf 1302559)) (node (lf 125907840311491) (lf 1130507970812559392) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 84668301574170) (lf 1892455) (lf 1892455)) (lf 3473749))) (node (node (node (lf 13221601413) (lf 963886877550231636) (lf 13221601413) (lf 13221601413)) (node (lf 15772115107) (lf 1008922871206674496) (lf 15772115107) (lf 15772115107)) (node (lf 1495237412451287052) (lf 5903651732698609958920) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1080995317645164718) (lf 1071957873766481976) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5435957257) (lf 126455380754476) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 981901275455766612) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 7010483400919983849484) (lf 52232775721031) (lf 52232775721031)) (lf 925793)) (node (node (lf 12416458889) (lf 128658296356966) (lf 12416458889) (lf 12416458889)) (node (lf 35738356211759) (lf 137998105100300) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245099679) (lf 999880487445594132) (lf 122610245099679) (lf 122610245099679)) (lf 3178801)) (node (node (lf 12819095707) (lf 1026920777310011446) (lf 12819095707) (lf 12819095707)) (node (lf 43435608825923) (lf 1130504672680280102) (lf 43435608825923) (lf 43435608825923)) (node (lf 1108016365787996326) (lf 855771896036704288) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3244383))) (node (node (node (lf 1188989885118226438) (lf 125354795368476) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 97318390243469) (lf 1026943867054456896) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 828737103596027912) (lf 6375989323) (lf 6375989323)) (node (lf 132506990739632) (lf 1071961172301512766) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 10403094675) (lf 117659958689846) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 8412724223781565628506) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348809) (lf 855760900383555596) (lf 53332287348809) (lf 53332287348809)) (lf 3293449)) (node (node (lf 120407060603027) (lf 819754092523339828) (lf 120407060603027) (lf 120407060603027)) (node (lf 860289795624386718) (lf 1130534358286712852) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101313244) (lf 792716003158392854) (lf 15101313244) (lf 15101313244)) (lf 3244351)) (node (node (lf 15100813457) (lf 1026920779055136822) (lf 15100813457) (lf 15100813457)) (node (lf 44535120453641) (lf 1130534360165761072) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080992019110461640) (lf 7453367401470543560740) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3441003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10470088732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 918836587021303866) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 16844980294) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 91264834388006) (lf 15906676941) (lf 15906676941))) (node (node (lf 253969) (lf 8412616103305648078876) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 918844283602698312) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 999873890375893000) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 130849266401360) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147990677) (lf 16107044928) (lf 12147990677) (lf 12147990677)) (node (lf 12416639157) (lf 1080989263351119972) (lf 12416639157) (lf 12416639157)) (node (lf 9224362949183415074970) (lf 7010483405318030360596) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211543)) (node (node (lf 121506840682651) (lf 8265096207105371308084) (lf 121506840682651) (lf 121506840682651)) (node (lf 1017928978064244931) (lf 1130511268944838682) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1603338648727339044) (lf 720660607472500762) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3440973))) (node (node (node (lf 4630585349) (lf 102263641604154) (lf 4630585349) (lf 4630585349)) (node (lf 819750800901554310) (lf 963880277192015936) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478226456770) (lf 5903588682303826657288) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 110620845065368920025317422) (lf 855785088968278072) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695879) (lf 1026906485403975708) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 8043744298613848326220) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 8191020978444014092300) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2056413)) (node (node (lf 14429708439) (lf 125358553464916) (lf 14429708439) (lf 14429708439)) (node (lf 9224227824150620029082) (lf 137997836812296) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701911) (lf 855765297758978068) (lf 69825498701911) (lf 69825498701911)) (lf 3244321)) (node (node (lf 6375612447) (lf 8264979114614571089974) (lf 6375612447) (lf 6375612447)) (node (lf 125908377215173) (lf 1130525562998865952) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029808136231) (lf 6789149504627947126816) (lf 61029808136231) (lf 61029808136231)) (lf 3490135))) (node (node (node (lf 1105927) (lf 1035945568885194763) (lf 1105927) (lf 1105927)) (node (lf 128655344107682) (lf 116556688949312) (lf 128655344107682) (lf 128655344107682)) (node (lf 121509793800333) (lf 720650711867850760) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211025) (lf 1071957873766563896) (lf 7584211025) (lf 7584211025))) (node (node (lf 9731940489) (lf 112162266251316) (lf 9731940489) (lf 9731940489)) (node (lf 1387137825643986964) (lf 1053958869493825620) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 738667310608580620) (lf 52232641372183) (lf 52232641372183)) (lf 3187075)) (node (node (lf 101165808402568) (lf 15704506474) (lf 101165808402568) (lf 101165808402568)) (node (lf 69823216705591) (lf 1130534357749841932) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926708908190) (lf 7010456384819777716246) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375413)) (node (node (lf 14966841503) (lf 100064014368822) (lf 14966841503) (lf 14966841503)) (node (lf 56630687883331) (lf 1130514568285077542) (lf 56630687883331) (lf 56630687883331)) (node (lf 13282160193960349040712) (lf 882793493800976416) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3514795))) (node (node (node (lf 614411) (lf 774704906270769180) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 123153758814272) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 855758701360300040) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 1044942872669372484) (lf 2056439) (lf 2056439))) (node (node (lf 12013723795) (lf 126456051843126) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 8634103167064992415834) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549291054346977352) (lf 76971183226892) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3244301)) (node (node (lf 837756402579759250) (lf 837768491032854580) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738356162593) (lf 1130494776001740822) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101296800) (lf 8191183113528157863958) (lf 15101296800) (lf 15101296800)) (lf 3178821)) (node (node (lf 11208532131) (lf 1080963974583681078) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852101) (lf 138001057972280) (lf 48933703852101) (lf 48933703852101)) (node (lf 199018987479114) (lf 90165859713060) (lf 199018987479114) (lf 199018987479114)) (lf 3244399))))) (node (node (node (node (node (lf 90117) (lf 3359091) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 981886979388473402) (lf 12013854883) (lf 12013854883)) (node (lf 57729259970569) (lf 138001460543550) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943843) (lf 7231952430489609371686) (lf 16040943843) (lf 16040943843))) (node (node (lf 81000834017446539126980612) (lf 7527091322972686172188) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 1053968763756265536) (lf 7449468967) (lf 7449468967)) (node (lf 44535523156041) (lf 8191237149027105013768) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056403) (lf 111056043720774) (lf 2056403) (lf 2056403))) (node (node (lf 1220629) (lf 123157785346106) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 8855491117547673960538) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558295504352788506) (lf 7010438369321756573716) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211535)) (node (node (lf 1286173) (lf 954862082686713908) (lf 1286173) (lf 1286173)) (node (lf 4362477601) (lf 1130514567211335702) (lf 4362477601) (lf 4362477601)) (node (lf 15504023779) (lf 882787995034877974) (lf 15504023779) (lf 15504023779)) (lf 3162439))) (node (node (node (lf 1204359) (lf 524299) (lf 1204359) (lf 1204359)) (node (lf 1026919682631049378) (lf 8486484160886587736122) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 99739700883462732043010058) (lf 138002265997386) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929895) (lf 828759093157494832) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385031) (lf 918820094346887196) (lf 385031) (lf 385031)) (node (lf 11216124826914795126800) (lf 8634058121173113978952) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916691) (lf 5903624713299868942348) (lf 14295916691) (lf 14295916691)) (lf 16577781943)) (node (node (lf 99516339626117) (lf 123158724870216) (lf 99516339626117) (lf 99516339626117)) (node (lf 1414164371814629402) (lf 1130484879457419272) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853149) (lf 738671708118220820) (lf 14832853149) (lf 14832853149)) (lf 3162395)) (node (node (lf 121506840682637) (lf 1008905281033994292) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042054213) (lf 1130525562596212762) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307766132901) (lf 7010510430214329516058) (lf 130307766132901) (lf 130307766132901)) (lf 3211601))) (node (node (node (lf 4630683653) (lf 123151745286151) (lf 4630683653) (lf 4630683653)) (node (lf 11745468579) (lf 1080973869248479296) (lf 11745468579) (lf 11745468579)) (node (lf 1053962173398212802) (lf 7010429355525432049672) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132507192090799) (lf 882806687403638840) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187857) (lf 1080949680932519964) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 1008918475173527628) (lf 12550840499) (lf 12550840499)) (node (lf 120960574963860) (lf 675616915825278988) (lf 120960574963860) (lf 120960574963860)) (lf 137454792966332)) (node (node (lf 12416376981) (lf 126458467762266) (lf 12416376981) (lf 12416376981)) (node (lf 12685058205) (lf 1130485979237498892) (lf 12685058205) (lf 12685058205)) (node (lf 105785658228184424664121374) (lf 882786896194338836) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3227941)) (node (node (lf 6375596055) (lf 837769594705231926) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 1130507971080994852) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726957799) (lf 792721500716531744) (lf 135805726957799) (lf 135805726957799)) (lf 3359067))) (node (node (node (lf 1122439) (lf 131950456062064) (lf 1122439) (lf 1122439)) (node (lf 12685025453) (lf 117656200593472) (lf 12685025453) (lf 12685025453)) (node (lf 1062970472097415308) (lf 747672309632122888) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192107241) (lf 104458973921342) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11879587985) (lf 126455917625396) (lf 11879587985) (lf 11879587985)) (node (lf 846776247694688404) (lf 8486511197877514797142) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122060220809366) (lf 792710504929165324) (lf 122060220809366) (lf 122060220809366)) (lf 3285391)) (node (node (lf 50031738724379) (lf 8265060173910305767468) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251527134608588390430) (lf 1130494775867523092) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690018337) (lf 6789149499130388987926) (lf 53332690018337) (lf 53332690018337)) (lf 3359031)) (node (node (lf 10625612834976808796176) (lf 8633995060882726027318) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1646665) (lf 1130534359494672422) (lf 1646665) (lf 1646665)) (node (lf 16175145191) (lf 6789149506826970382372) (lf 16175145191) (lf 16175145191)) (lf 3539301)))) (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 1053944574500143162) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 1130525565012131902) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175177963) (lf 828753596807315494) (lf 16175177963) (lf 16175177963))) (node (node (lf 112710479093893) (lf 900805692213428252) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819243183) (lf 128651317035072) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192777) (lf 999873890375745544) (lf 62128917192777) (lf 62128917192777)) (node (lf 1728691) (lf 127550328799302) (lf 1728691) (lf 1728691))) (node (node (lf 10182981046450943836164) (lf 14227767360) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 8634103170363527299168) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733373595) (lf 8191029990041315360788) (lf 121510733373595) (lf 121510733373595)) (lf 3326223)) (node (node (lf 18143888187405) (lf 1053941275965259828) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 1130534358420930582) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 1044917583901933590) (lf 15772475619) (lf 15772475619)) (lf 3293511))) (node (node (node (lf 1597587) (lf 14630838362) (lf 1597587) (lf 1597587)) (node (lf 1026919682631049348) (lf 8634112156672061128762) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 129206509478091) (lf 138003608223824) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826572574823) (lf 855780692129726512) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81605370723245044590002182) (lf 8486484144393913319452) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030833297) (lf 8634085142770878251080) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 6789068428839538032652) (lf 14698569923) (lf 14698569923)) (lf 2015416)) (node (node (lf 10256777031044682629126) (lf 13422805064) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105016045559963) (lf 1130493675550572552) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832804045) (lf 747678906701889556) (lf 14832804045) (lf 14832804045)) (lf 3326235)) (node (node (lf 8117414157133615939724) (lf 1080962875072053300) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 117111478853827) (lf 1130494776672829472) (lf 117111478853827) (lf 117111478853827)) (node (lf 1044961022799544484) (lf 855768596964950042) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3342673))) (node (node (node (lf 13221568645) (lf 8456241163) (lf 13221568645) (lf 13221568645)) (node (lf 15772000419) (lf 112158642372672) (lf 15772000419) (lf 15772000419)) (node (lf 42336231399437) (lf 675614715594063880) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080995317913796782) (lf 101160975908920) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5435957261) (lf 112161729380396) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 1053954471447314508) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 693631313797922828) (lf 1761367) (lf 1761367)) (lf 1040497)) (node (node (lf 10805747849) (lf 126458870415456) (lf 10805747849) (lf 10805747849)) (node (lf 35738356244535) (lf 1130494775330652172) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025162959) (lf 999880487445512212) (lf 123710025162959) (lf 123710025162959)) (lf 3260711)) (node (node (lf 12819112095) (lf 963870381587300406) (lf 12819112095) (lf 12819112095)) (node (lf 8412670170696942895236) (lf 1130525563267301412) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365787996386) (lf 828750298272432160) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3539291))) (node (node (node (lf 1188959098322862084) (lf 10469507100) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15906218149) (lf 1053962166686400576) (lf 15906218149) (lf 15906218149)) (node (lf 6376005711) (lf 792708307113869320) (lf 6376005711) (lf 6376005711)) (node (lf 1085498367919587504) (lf 104459510874174) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1812111379) (lf 12214337590) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930775) (lf 1026938371241181270) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108007568553951382) (lf 828739302619283468) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211529)) (node (node (lf 85232590957989897410068490) (lf 1008900882987483180) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015844192414) (lf 137998642053140) (lf 105015844192414) (lf 105015844192414)) (node (lf 6510288977) (lf 747680007421476886) (lf 6510288977) (lf 6510288977)) (lf 3473723)) (node (node (lf 15100813471) (lf 8486484158687564480566) (lf 15100813471) (lf 15100813471)) (node (lf 40136939708425) (lf 1130514568956166192) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789388489) (lf 828752497295687716) (lf 132506789388489) (lf 132506789388489)) (lf 3228009)))) (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 8043699252721969889338) (lf 99517413499043) (lf 99517413499043)) (node (lf 127556839309448) (lf 1130525565414785092) (lf 127556839309448) (lf 127556839309448)) (node (lf 16175177957) (lf 855775193363628070) (lf 16175177957) (lf 16175177957))) (node (node (lf 918828891648401540) (lf 1053928081825726492) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1958063) (lf 8265060189303468556360) (lf 1958063) (lf 1958063)) (node (lf 101553901350691461298454544) (lf 999873890375827464) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523800663) (lf 999910174259609674) (lf 8523800663) (lf 8523800663))) (node (node (lf 14295408787) (lf 15301640256) (lf 14295408787) (lf 14295408787)) (node (lf 1515577) (lf 1080987064327864416) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 693635711844433940) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277077)) (node (node (lf 88521223397525) (lf 8412616116499787612212) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 1130500273828397082) (lf 15235326147) (lf 15235326147)) (node (lf 8634112179769926238370) (lf 1071939182068957206) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244363))) (node (node (node (lf 872488965) (lf 1106046) (lf 872488965) (lf 872488965)) (node (lf 10847144912192639614982) (lf 1053944575842664506) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410416439491) (lf 1130534363252768862) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076833839) (lf 96762929397808) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695889) (lf 8634085118581622439964) (lf 1695889) (lf 1695889)) (node (lf 1080961229026328720) (lf 1035937873914544200) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48933972254741) (lf 7453151215494289850380) (lf 48933972254741) (lf 48933972254741)) (lf 2056411)) (node (node (lf 12282159251) (lf 125358016593996) (lf 12282159251) (lf 12282159251)) (node (lf 12819325107) (lf 137997836664840) (lf 12819325107) (lf 12819325107)) (node (lf 1826911) (lf 792714902975676436) (lf 1826911) (lf 1826911)) (lf 3522845)) (node (node (lf 2214846491) (lf 7822257256844736544822) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182403) (lf 137999447277600) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616135) (lf 738678304516898848) (lf 61029942616135) (lf 61029942616135)) (lf 3490133))) (node (node (node (lf 11074183301) (lf 981901276059746388) (lf 11074183301) (lf 11074183301)) (node (lf 102266259734690) (lf 1035944469373550656) (lf 102266259734690) (lf 102266259734690)) (node (lf 121509793849541) (lf 7010456377123196321800) (lf 121509793849541) (lf 121509793849541)) (node (lf 1076488969238724782) (lf 101160975990840) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3288604689) (lf 128654404042796) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 8855446078252865290324) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 720652910891106316) (lf 52232775720983) (lf 52232775720983)) (lf 925761)) (node (node (lf 87970997764232) (lf 131956831289446) (lf 87970997764232) (lf 87970997764232)) (node (lf 69823350956087) (lf 1130514566540247052) (lf 69823350956087) (lf 69823350956087)) (node (lf 1008928926708973774) (lf 1044916484390387732) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3244337)) (node (node (lf 14966579355) (lf 1035927976698970166) (lf 14966579355) (lf 14966579355)) (node (lf 47834058006599) (lf 1130507971215212582) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365720846502) (lf 8191210140623480274976) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3277151))) (node (node (node (lf 900799099506311300) (lf 126454307012636) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915728511117) (lf 1035951066443415616) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731147) (lf 828737104132898824) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 107757508804676) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 119858981978166) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 8634085152666482901082) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332425) (lf 855760900920426508) (lf 53332287332425) (lf 53332287332425)) (lf 3326217)) (node (node (lf 120409073885339) (lf 7379517383576880857140) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356228145) (lf 1130488178931875862) (lf 35738356228145) (lf 35738356228145)) (node (lf 123709958095008) (lf 792716003695263766) (lf 123709958095008) (lf 123709958095008)) (lf 3277119)) (node (node (lf 1008894837821505680) (lf 8634112154473037873206) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57730333745223) (lf 1130507972423172152) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925227) (lf 90165322760228) (lf 1925227) (lf 1925227)) (lf 3457387)))) (node (node (node (node (lf 1106053) (lf 954848891969896476) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 954865384040333370) (lf 125906229502117) (lf 125906229502117)) (node (lf 50032947060803) (lf 16845045830) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676909) (lf 91265371258918) (lf 15906676909) (lf 15906676909))) (node (node (lf 385041) (lf 8633977032190565351452) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 8412670170690432434248) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1044909887320686600) (lf 6107619411) (lf 6107619411)) (lf 2023655)) (node (node (lf 14295474325) (lf 1032256) (lf 14295474325) (lf 14295474325)) (node (lf 1515703) (lf 1053968765098475622) (lf 1515703) (lf 1515703)) (node (lf 9224371956382669815962) (lf 720657308937617428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227927)) (node (node (lf 86322065875085) (lf 8265123228703135580212) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 137999044624410) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 720660608143589402) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457357))) (node (node (node (lf 1409392645) (lf 102258876825611) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 981894675969933376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982156300482) (lf 630578719320277000) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 110621361578709332567638062) (lf 855785089639366712) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1433759) (lf 8634112140179386712092) (lf 1433759) (lf 1433759)) (node (lf 3691421747) (lf 8265105227498765598796) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522401300) (lf 8559955859918876213260) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2056381)) (node (node (lf 14429905047) (lf 14228111444) (lf 14429905047) (lf 14429905047)) (node (lf 12685107381) (lf 1130525561388253192) (lf 12685107381) (lf 12685107381)) (node (lf 53332690001951) (lf 855765298430066708) (lf 53332690001951) (lf 53332690001951)) (lf 3277089)) (node (node (lf 2080595991) (lf 8412553067204515938358) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853765) (lf 1130531060557086752) (lf 117111478853765) (lf 117111478853765)) (node (lf 108203214782563847118798918) (lf 747685503771656224) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178841))) (node (node (node (lf 73735) (lf 1035947770123173978) (lf 73735) (lf 73735)) (node (lf 128655344124066) (lf 981902372551442496) (lf 128655344124066) (lf 128655344124066)) (node (lf 130305886822541) (lf 720650712538939400) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210993) (lf 1044936275599753272) (lf 7584210993) (lf 7584210993))) (node (node (lf 10805715085) (lf 116560312827956) (lf 10805715085) (lf 10805715085)) (node (lf 1387139475112755220) (lf 1080980467258097748) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 103367511432038939215151174) (lf 6789149493632830849036) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195139)) (node (node (lf 101165808386184) (lf 16107159664) (lf 101165808386184) (lf 101165808386184)) (node (lf 69823216705583) (lf 1130485979774369812) (lf 69823216705583) (lf 69823216705583)) (node (lf 1008928926440472734) (lf 720658408449245206) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3424565)) (node (node (lf 8191210140627843104918) (lf 900819989488533558) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98530627489893313900199942) (lf 137999850012710) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1621357445551800392) (lf 87966299504672) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3375461))) (node (node (node (lf 1155085) (lf 810733699129049116) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 1035953265466703936) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 855758701897170952) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 107758045757508) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 128655075131446) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841255) (lf 1026940570264436826) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 76971720097804) (lf 1794139) (lf 1794139)) (lf 3260685)) (node (node (lf 981871590655615122) (lf 8264979113515059462196) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362592305) (lf 1130500273559961622) (lf 4362592305) (lf 4362592305)) (node (lf 1859683) (lf 855766397270605846) (lf 1859683) (lf 1859683)) (lf 3195205)) (node (node (lf 1351843) (lf 900822184887844922) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 138001058037816) (lf 57729796874309) (lf 57729796874309)) (node (lf 199018786078794) (lf 1071946878650351652) (lf 199018786078794) (lf 199018786078794)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 1008908577555349562) (lf 15235080355) (lf 15235080355)) (node (lf 57730333810761) (lf 1130514569895690302) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943819) (lf 828753595599355942) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000834017453136398098442) (lf 819740902544556060) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449600047) (lf 1080990361923141696) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192783) (lf 909801896486158344) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056371) (lf 111056580591686) (lf 2056371) (lf 2056371))) (node (node (lf 29139004465157) (lf 12483280954) (lf 29139004465157) (lf 29139004465157)) (node (lf 135801968320663) (lf 1053962168028708954) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610379350219) (lf 675621312663830548) (lf 122610379350219) (lf 122610379350219)) (lf 3244303)) (node (node (lf 18143888236565) (lf 981883680853590068) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 137998776270870) (lf 1597507) (lf 1597507)) (node (lf 15772459235) (lf 882787995705966614) (lf 15772459235) (lf 15772459235)) (lf 3211591))) (node (node (node (lf 1335431) (lf 13422878792) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 981886981804605498) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 1130525565817438282) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574827) (lf 828759093828583472) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 385055) (lf 8265096193911231774748) (lf 385055) (lf 385055)) (node (lf 91882494649641645491191824) (lf 981894678385999944) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698602707) (lf 6051198665889813790732) (lf 14698602707) (lf 14698602707)) (lf 16577650871)) (node (node (lf 7822230220957683957892) (lf 125357748158536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 172627486793754) (lf 1130485978969063432) (lf 172627486793754) (lf 172627486793754)) (node (lf 15101305045) (lf 738671708655091732) (lf 15101305045) (lf 15101305045)) (lf 3195163)) (node (node (lf 6936696433977169445004) (lf 1026919679543509044) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 55531042086981) (lf 1130531060154433562) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474179749) (lf 792718202718519322) (lf 128108474179749) (lf 128108474179749)) (lf 3244369))) (node (node (node (lf 9463472261) (lf 123154362794048) (lf 9463472261) (lf 9463472261)) (node (lf 12550791341) (lf 109959619084352) (lf 12550791341) (lf 12550791341)) (node (lf 1679437) (lf 666607516339306504) (lf 1679437) (lf 1679437)) (node (lf 132507192058063) (lf 882806687940509752) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1140957193) (lf 98967589650476) (lf 1140957193) (lf 1140957193)) (node (lf 12148170915) (lf 8634103159368411021388) (lf 12148170915) (lf 12148170915)) (node (lf 117112082825364) (lf 6051225687487578062860) (lf 117112082825364) (lf 117112082825364)) (lf 8523735103)) (node (node (lf 10805764233) (lf 128657491050586) (lf 10805764233) (lf 10805764233)) (node (lf 12684992669) (lf 1130488178260787212) (lf 12684992669) (lf 12684992669)) (node (lf 105785658228184424395685918) (lf 882786896731209748) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3309861)) (node (node (lf 6375858207) (lf 900819985864589366) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172896167502018) (lf 137999715713060) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407277777063) (lf 792721501253402656) (lf 131407277777063) (lf 131407277777063)) (lf 3440987))) (node (node (node (lf 1237127) (lf 94568469331996) (lf 1237127) (lf 1237127)) (node (lf 11879686285) (lf 1008926169741606976) (lf 11879686285) (lf 11879686285)) (node (lf 1695823) (lf 747672310303211528) (lf 1695823) (lf 1695823)) (node (lf 132507192074417) (lf 104459510792254) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 792721505079361672) (lf 131953475846196) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 846777897163456660) (lf 8634085150467459645526) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1108007568553951382) (lf 792710505600253964) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3318163)) (node (node (lf 50031738740763) (lf 918828890439909420) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911309471) (lf 1130500273425743892) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510338129) (lf 7010510428015306260502) (lf 6510338129) (lf 6510338129)) (lf 3277113)) (node (node (lf 10625756950164884652048) (lf 918834387998048310) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535120453701) (lf 1130504673351368752) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789404873) (lf 747687704002871332) (lf 132506789404873) (lf 132506789404873)) (lf 3408231)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 1080966172667019322) (lf 55528894341157) (lf 55528894341157)) (node (lf 128106595131529) (lf 1130531062570352702) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726117) (lf 8191183122324250886182) (lf 15906726117) (lf 15906726117))) (node (node (lf 112711552966797) (lf 918820090991345692) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 131949851967552) (lf 16040468655) (lf 16040468655)) (node (lf 101553310987325458780586000) (lf 1044909887320539144) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1126035161941164210) (lf 122052099637318) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10182981059645083369476) (lf 14362001472) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076626847213796245654) (lf 1026943868799320160) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 6051225691885624573972) (lf 122610245066955) (lf 122610245066955)) (lf 3178773)) (node (node (lf 1279039888305635348) (lf 1080962874132135988) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5570617411) (lf 1130491477735243802) (lf 5570617411) (lf 5570617411)) (node (lf 15504007363) (lf 82469278318614) (lf 15504007363) (lf 15504007363)) (lf 3342663))) (node (node (node (lf 1597603) (lf 15436144742) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 8855473085556978401338) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 138004279394384) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856897071) (lf 882802289357127728) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1187975) (lf 981870489130188828) (lf 1187975) (lf 1187975)) (node (lf 97318457409680) (lf 1008916276150272072) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569875) (lf 7010429357724455305228) (lf 14698569875) (lf 14698569875)) (lf 16510681272)) (node (node (lf 10256777044238822162438) (lf 116561923440716) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12685107379) (lf 1130494775062216712) (lf 12685107379) (lf 12685107379)) (node (lf 14832803997) (lf 747678907372978196) (lf 14832803997) (lf 14832803997)) (lf 3375389)) (node (node (lf 8117414155484147122316) (lf 837769590544482358) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907571876035) (lf 1130500274231050272) (lf 125907571876035) (lf 125907571876035)) (node (lf 1062975421309026468) (lf 855768597501820954) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375445))) (node (node (node (lf 10000375941) (lf 1008916274136809483) (lf 10000375941) (lf 10000375941)) (node (lf 15772115117) (lf 963886874261880896) (lf 15772115117) (lf 15772115117)) (node (lf 44535388872717) (lf 675614716265152520) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855513644349823500462) (lf 999900278654812216) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214731785) (lf 116559775957036) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 8855401042256591503444) (lf 12282388627) (lf 12282388627)) (node (lf 48934106587207) (lf 693631314334793740) (lf 48934106587207) (lf 48934106587207)) (lf 1040481)) (node (node (lf 12416458901) (lf 15033417824) (lf 12416458901) (lf 12416458901)) (node (lf 35738356244527) (lf 1130500272888872972) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025162911) (lf 909808493958610964) (lf 123710025162911) (lf 123710025162911)) (lf 3309863)) (node (node (lf 14966595743) (lf 981884780365217846) (lf 14966595743) (lf 14966595743)) (node (lf 8412670172895966150788) (lf 1130534359360454692) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071984270166999206) (lf 855771894828744736) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3162463))) (node (node (node (lf 9740205138888510980100) (lf 109961632350236) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12684992653) (lf 1080983764853276736) (lf 12684992653) (lf 12684992653)) (node (lf 7449747535) (lf 7231952413996934955016) (lf 7449747535) (lf 7449747535)) (node (lf 132507124990128) (lf 999903577189777470) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1812127763) (lf 112162400469046) (lf 1812127763) (lf 1812127763)) (node (lf 31339772698647) (lf 1035945570495938646) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 828739303156154380) (lf 53332287348821) (lf 53332287348821)) (lf 3227913)) (node (node (lf 120407194837147) (lf 1026915281496997932) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015844126878) (lf 137998642118676) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332287299617) (lf 8191102048734865047574) (lf 53332287299617) (lf 53332287299617)) (lf 3506491)) (node (node (lf 10805813393) (lf 981884782781349942) (lf 10805813393) (lf 10805813393)) (node (lf 48933703852103) (lf 138000521101360) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241481) (lf 855774093852000292) (lf 15638241481) (lf 15638241481)) (lf 3309929)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 8486421110491804434490) (lf 125905692565667) (lf 125905692565667)) (node (lf 15570903176) (lf 1130534361507938372) (lf 15570903176) (lf 15570903176)) (node (lf 16175177933) (lf 855775194571587622) (lf 16175177933) (lf 16175177933))) (node (node (lf 918828892453732493) (lf 1080949679992602652) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819226791) (lf 8412634141893413404744) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 1044909887320621064) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 122052099637328) (lf 7986798679) (lf 7986798679))) (node (node (lf 99516339626131) (lf 15435874368) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558581) (lf 1035953267077333092) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029675162) (lf 693635712381304852) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326229)) (node (node (lf 88521223397517) (lf 900818889976905780) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 1130504671874973722) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 6051252716781923729434) (lf 1876069) (lf 1876069)) (lf 3342667))) (node (node (node (lf 1409359877) (lf 1032203) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 1080966173606936634) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314800843) (lf 5460866824533992112136) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826438324303) (lf 96762929479728) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302663) (lf 8855446047466539712540) (lf 1302663) (lf 1302663)) (node (lf 131953275027600) (lf 1053952272424058952) (lf 131953275027600) (lf 131953275027600)) (node (lf 1531272257522516036) (lf 666609716033650700) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2056379)) (node (node (lf 14429642899) (lf 13691240524) (lf 14429642899) (lf 14429642899)) (node (lf 105015911276699) (lf 1130514566271811592) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034775) (lf 792714903646765076) (lf 53332690034775) (lf 53332690034775)) (lf 3178785)) (node (node (lf 2214846487) (lf 7896044233139708969014) (lf 2214846487) (lf 2214846487)) (node (lf 117111747322053) (lf 1130514567882424352) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029942616103) (lf 738678305187987488) (lf 61029942616103) (lf 61029942616103)) (lf 3539285))) (node (node (node (lf 13221666949) (lf 981902375571374166) (lf 13221666949) (lf 13221666949)) (node (lf 128654538801314) (lf 1053958868151468096) (lf 128654538801314) (lf 128654538801314)) (node (lf 112713566560397) (lf 693629114103578632) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 999900278654894136) (lf 1974385) (lf 1974385))) (node (node (lf 5436088337) (lf 11543756844) (lf 5436088337) (lf 5436088337)) (node (lf 1387139475112869924) (lf 1008922873220038740) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 48934106488855) (lf 720652911562194956) (lf 48934106488855) (lf 48934106488855)) (lf 794689)) (node (node (lf 101165808402580) (lf 15436071014) (lf 101165808402580) (lf 101165808402580)) (node (lf 69823350956063) (lf 137998105182220) (lf 69823350956063) (lf 69823350956063)) (node (lf 8265145767599913156766) (lf 999880487445659668) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3260721)) (node (node (lf 12819095703) (lf 1053942375476887606) (lf 12819095703) (lf 12819095703)) (node (lf 56630151028807) (lf 1130511269750145062) (lf 56630151028807) (lf 56630151028807)) (node (lf 1908841) (lf 882793492593016864) (lf 1908841) (lf 1908841)) (lf 3318163))) (node (node (node (lf 106507) (lf 10470015004) (lf 106507) (lf 106507)) (node (lf 130303739076749) (lf 1053965465221333056) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 7231979435594699227144) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 107758045675588) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 123157516910646) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 8855446081551400173658) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691792317210438565960) (lf 882782498147827724) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3178765)) (node (node (lf 120409073901723) (lf 8264961099116549947444) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356228129) (lf 1130491477466808342) (lf 35738356228129) (lf 35738356228129)) (node (lf 123709958095008) (lf 828744800177422358) (lf 123709958095008) (lf 123709958095008)) (lf 3350935)) (node (node (lf 1335331) (lf 1035927978309894198) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 138001057890360) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545429098570) (lf 90165859631140) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506539)))) (node (node (node (node (lf 1204357) (lf 963856091224653852) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 8043744288718243676218) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 138003608223814) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906480301) (lf 91265371340838) (lf 15906480301) (lf 15906480301))) (node (node (lf 647185) (lf 900805695837372444) (lf 647185) (lf 647185)) (node (lf 62126769446959) (lf 8634031099575349706824) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430150867) (lf 1071931485487562760) (lf 14430150867) (lf 14430150867)) (lf 2023639)) (node (node (lf 12147925125) (lf 112163608428616) (lf 12147925125) (lf 12147925125)) (node (lf 1515701) (lf 1080990362862747750) (lf 1515701) (lf 1515701)) (node (lf 15101305051) (lf 720657309608706068) (lf 15101305051) (lf 15101305051)) (lf 3277079)) (node (node (lf 121506572230805) (lf 8412724202890844700724) (lf 121506572230805) (lf 121506572230805)) (node (lf 42336097181763) (lf 1130514567479771162) (lf 42336097181763) (lf 42336097181763)) (node (lf 1603338648727093284) (lf 720660608680460314) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3490125))) (node (node (node (lf 2483134469) (lf 954865384644313146) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 1008916274136809536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1053955576194228418) (lf 630578720528236552) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 110621361578709332299202606) (lf 855785090176237624) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1695903) (lf 8855473069064303984668) (lf 1695903) (lf 1695903)) (node (lf 3959857203) (lf 8634058123372137234508) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 8781316788803793485836) (lf 117112149942421) (lf 117112149942421)) (lf 1941725)) (node (node (lf 7896026205551422750854) (lf 123159664394326) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685107373) (lf 1130531058946473992) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451415) (lf 855765298966937620) (lf 69825364451415) (lf 69825364451415)) (lf 3293473)) (node (node (lf 4228112411) (lf 8486340043499488362550) (lf 4228112411) (lf 4228112411)) (node (lf 125907571875973) (lf 1130534359092019232) (lf 125907571875973) (lf 125907571875973)) (node (lf 108203214755541699262988326) (lf 747685504442744864) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3227993))) (node (node (node (lf 188423) (lf 119855828156506) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 1008923970718318656) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464516) (lf 720650713075810312) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856716849) (lf 882809985267433534) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456909) (lf 117659824472116) (lf 11879456909) (lf 11879456909)) (node (lf 846777897163571364) (lf 8634058128869695373398) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122609976631447) (lf 747674509326467084) (lf 122609976631447) (lf 122609976631447)) (lf 3227907)) (node (node (lf 1269787) (lf 1008900880973955116) (lf 1269787) (lf 1269787)) (node (lf 69823216705567) (lf 1130488178797658132) (lf 69823216705567) (lf 69823216705567)) (node (lf 1004422578034032798) (lf 720658409120333846) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3473717)) (node (node (lf 1318945) (lf 7896125297933001785398) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 137999850078246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404901) (lf 87966836375584) (lf 132506789404901) (lf 132506789404901)) (lf 3424613))) (node (node (node (lf 42334217805837) (lf 8264952078723155656732) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259887) (lf 1053967664244621376) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 882780298453483528) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 999906875724660804) (lf 2023635) (lf 2023635))) (node (node (lf 12013756563) (lf 131953610063926) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 8634112174264247173210) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 76971720179724) (lf 52232909840411) (lf 52232909840411)) (lf 3293453)) (node (node (lf 981886983952629915) (lf 837768495193604148) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362592289) (lf 1130504671606538262) (lf 4362592289) (lf 4362592289)) (node (lf 6913040483) (lf 855766398478565398) (lf 6913040483) (lf 6913040483)) (lf 3227973)) (node (node (lf 12013838499) (lf 918836583665762362) (lf 12013838499) (lf 12013838499)) (node (lf 44535120437257) (lf 1130525564609478712) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545429098570) (lf 6789194543922755797030) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3309935))))) (node (node (node (node (node (lf 286725) (lf 3424627) (lf 286725) (lf 286725)) (node (lf 1466531) (lf 1026922976333267002) (lf 1466531) (lf 1466531)) (node (lf 48933703852041) (lf 138001460625470) (lf 48933703852041) (lf 48933703852041)) (node (lf 15772442827) (lf 7453313359374526644262) (lf 15772442827) (lf 15772442827))) (node (node (lf 81000834017453136196747268) (lf 837755296893321244) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1450159) (lf 126452293746752) (lf 1450159) (lf 1450159)) (node (lf 53331750395977) (lf 74772159971336) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859795) (lf 5906235462) (lf 1859795) (lf 1859795))) (node (node (lf 46732801187861) (lf 13422362688) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 1080983765792981082) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350171) (lf 675621313334919188) (lf 122610379350171) (lf 122610379350171)) (lf 3260687)) (node (node (lf 18143888236557) (lf 1008905279020466228) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 137998776336406) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 82468741365782) (lf 15369789635) (lf 15369789635)) (lf 3227975))) (node (node (node (lf 1597575) (lf 13691314252) (lf 1597575) (lf 1597575)) (node (lf 1026919682161262724) (lf 1008908579568877626) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99740291233317385788735498) (lf 1130534361910591562) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929871) (lf 828759094365454384) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 647199) (lf 8265105201110486532124) (lf 647199) (lf 647199)) (node (lf 11216124835161333678096) (lf 8412724213885960978504) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14430134467) (lf 6124985642184786214924) (lf 14430134467) (lf 14430134467)) (lf 16577798329)) (node (node (lf 1237015) (lf 128656283091016) (lf 1237015) (lf 1237015)) (node (lf 172627285393434) (lf 1130488177992351752) (lf 172627285393434) (lf 172627285393434)) (node (lf 15101305037) (lf 8191093040436098662420) (lf 15101305037) (lf 15101305037)) (lf 3244315)) (node (node (lf 8117288054694580748428) (lf 1035926878798266420) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 97926090784102505085681668) (lf 1130534358689366042) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1062977070778040516) (lf 8191183115727181119514) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3260753))) (node (node (node (lf 10000343173) (lf 126450682822667) (lf 10000343173) (lf 10000343173)) (node (lf 15772016813) (lf 1008918473160097856) (lf 15772016813) (lf 15772016813)) (node (lf 44535388921925) (lf 666607517010395144) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411994831) (lf 909828284765225016) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 2214731789) (lf 100067101294636) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 1026932873683042380) (lf 12148170899) (lf 12148170899)) (node (lf 990909030104334484) (lf 7010456379322219577356) (lf 990909030104334484) (lf 990909030104334484)) (lf 8523604031)) (node (node (lf 12416458903) (lf 14630764634) (lf 12416458903) (lf 12416458903)) (node (lf 851282596235411612) (lf 1130491476795719692) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 123710025195735) (lf 81369229738004) (lf 123710025195735) (lf 123710025195735)) (lf 3162407)) (node (node (lf 10805829787) (lf 918834384642506806) (lf 10805829787) (lf 10805829787)) (node (lf 7822338331541218279556) (lf 1130514568150859812) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143526567) (lf 828750297064472608) (lf 131407143526567) (lf 131407143526567)) (lf 3473755))) (node (node (node (lf 1368199) (lf 98966515908636) (lf 1368199) (lf 1368199)) (node (lf 15906250925) (lf 1026940568519524416) (lf 15906250925) (lf 15906250925)) (node (lf 5436465227) (lf 747672310840082440) (lf 5436465227) (lf 5436465227)) (node (lf 132507057856689) (lf 999903577189695550) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1204243) (lf 12080627764) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 8855446079352376918102) (lf 1499191) (lf 1499191)) (node (lf 135254360342678) (lf 792710506137124876) (lf 135254360342678) (lf 135254360342678)) (lf 3350935)) (node (node (lf 85231410240267290920763402) (lf 8412724198492798189612) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 860289795624386718) (lf 1130507970007253012) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332689952801) (lf 747680006213517334) (lf 53332689952801) (lf 53332689952801)) (lf 3359035)) (node (node (lf 87046201075363972919820304) (lf 954863185017077814) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933166964805) (lf 1130507971886301232) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257865) (lf 828752496087728164) (lf 15638257865) (lf 15638257865)) (lf 3424615)))) (node (node (node (node (lf 286731) (lf 3187075) (lf 286731) (lf 286731)) (node (lf 10773132750418740527108) (lf 102263037624378) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15570903236) (lf 1130534361105285182) (lf 15570903236) (lf 15570903236)) (node (lf 15906726093) (lf 8560118003799113007142) (lf 15906726093) (lf 15906726093))) (node (node (lf 774704907479523460) (lf 1008892084880932892) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1433767) (lf 7822338331533634011208) (lf 1433767) (lf 1433767)) (node (lf 101553901283135817486237712) (lf 909801897425715208) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023543) (lf 127550328864838) (lf 2023543) (lf 2023543))) (node (node (lf 10537312403) (lf 14630469696) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 1035951068054077536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066907) (lf 7010456383720266088468) (lf 122610245066907) (lf 122610245066907)) (lf 3195157)) (node (node (lf 1279038238836817932) (lf 98964502741044) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 1130493676758532122) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 1071939182068891670) (lf 15504007331) (lf 15504007331)) (lf 3162443))) (node (node (node (lf 873787397950718084) (lf 15704580202) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10846928735012479320070) (lf 1035930177333149754) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129206375243971) (lf 138004682096720) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826572574767) (lf 882802289893998640) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1302673) (lf 8412724189696705167388) (lf 1302673) (lf 1302673)) (node (lf 131953275027628) (lf 8634103157169387765832) (lf 131953275027628) (lf 131953275027628)) (node (lf 1744981) (lf 7231790286609372577804) (lf 1744981) (lf 1744981)) (lf 1900728)) (node (node (lf 10256777044239291965446) (lf 119860458373196) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 103916399648923) (lf 1130500272620437512) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832738461) (lf 747678907909849108) (lf 14832738461) (lf 14832738461)) (lf 3440925)) (node (node (lf 8117414157133615890572) (lf 7379535399074901999670) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 117111747289283) (lf 1130504672277626912) (lf 117111747289283) (lf 117111747289283)) (node (lf 1062977070777794724) (lf 8560145018799807512602) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3424597))) (node (node (node (lf 11074117765) (lf 109960223506504) (lf 11074117765) (lf 11074117765)) (node (lf 15772115119) (lf 981901273039798336) (lf 15772115119) (lf 15772115119)) (node (lf 1495239061920104516) (lf 675614716802023432) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1080995317913600174) (lf 1044936275599605816) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 3288473609) (lf 123156845821996) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 963886876946251860) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587159) (lf 6051252709085342334988) (lf 48934106587159) (lf 48934106587159)) (lf 1040449)) (node (node (lf 12416360585) (lf 15301853284) (lf 12416360585) (lf 12416360585)) (node (lf 69823350956091) (lf 1130507969470382092) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245099727) (lf 81369766690836) (lf 122610245099727) (lf 122610245099727)) (lf 3326247)) (node (node (lf 10671579287) (lf 1008906378532094006) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172896167501956) (lf 1130500274633703462) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108013067185963174) (lf 855771895499833376) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3211615))) (node (node (node (lf 9740205138888510980100) (lf 123155772080156) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915728511141) (lf 119855223881792) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214727) (lf 828737102924939272) (lf 5302214727) (lf 5302214727)) (node (lf 132507124957360) (lf 999903577189843006) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10134659219) (lf 116560447045686) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 1080981566769725526) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 855760899712466956) (lf 48934106603593) (lf 48934106603593)) (lf 3260681)) (node (node (lf 102814874558611) (lf 1053936879261270060) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015575691422) (lf 1130525562193559572) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025212065) (lf 7010555464011580047382) (lf 123710025212065) (lf 123710025212065)) (lf 3522875)) (node (node (lf 15100813469) (lf 1008906380545622070) (lf 15100813469) (lf 15100813469)) (node (lf 57729796874311) (lf 1130525564072607792) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175145161) (lf 855774095059959844) (lf 16175145161) (lf 16175145161)) (lf 3359083)))) (node (node (node (node (lf 548899) (lf 1105931) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 8633995063081749282874) (lf 125906229436579) (lf 125906229436579)) (node (lf 127556839309448) (lf 138002265882694) (lf 127556839309448) (lf 127556839309448)) (node (lf 16175177901) (lf 8191210143922015158310) (lf 16175177901) (lf 16175177901))) (node (node (lf 918828892453707908) (lf 85770363207708) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16040452263) (lf 8633995070778330677320) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 1071931485487497224) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 127550328864848) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312389) (lf 15704342592) (lf 10537312389) (lf 10537312389)) (node (lf 171527639580724) (lf 1053967665586847844) (lf 171527639580724) (lf 171527639580724)) (node (lf 9224371956933029609626) (lf 6051252713483388846100) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162391)) (node (node (lf 103914654638235) (lf 918833288486420532) (lf 103914654638235) (lf 103914654638235)) (node (lf 15235375299) (lf 1130507970409906202) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727339076) (lf 7010483408616565243930) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3375437))) (node (node (node (lf 2483101701) (lf 100059853537291) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 954873077803057216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314768067) (lf 5682227753418909384712) (lf 129207314768067) (lf 129207314768067)) (node (lf 110621361578709332567834702) (lf 1071953475720118320) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1433735) (lf 1008892086894460956) (lf 1433735) (lf 1433735)) (node (lf 131953275011216) (lf 1080973870188331080) (lf 131953275011216) (lf 131953275011216)) (node (lf 1531272257522515988) (lf 666609716570521612) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2056429)) (node (node (lf 12282224791) (lf 123159530176596) (lf 12282224791) (lf 12282224791)) (node (lf 12819325083) (lf 137997836746760) (lf 12819325083) (lf 12819325083)) (node (lf 69825498701915) (lf 792714904183635988) (lf 69825498701915) (lf 69825498701915)) (lf 3211553)) (node (node (lf 4228128799) (lf 8043618185729653817398) (lf 4228128799) (lf 4228128799)) (node (lf 125907840344261) (lf 137999447359520) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273252903) (lf 738678305724858400) (lf 57731273252903) (lf 57731273252903)) (lf 3359063))) (node (node (node (lf 13221798021) (lf 1008923970718318603) (lf 13221798021) (lf 13221798021)) (node (lf 128655344124076) (lf 1080980466318344256) (lf 128655344124076) (lf 128655344124076)) (node (lf 121509793849485) (lf 693629115311538184) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856913489) (lf 1044936275599687736) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5436219409) (lf 12080119860) (lf 5436219409) (lf 5436219409)) (node (lf 1387139475112869908) (lf 1026937271729553492) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 47834326425623) (lf 720652912099065868) (lf 47834326425623) (lf 47834326425623)) (lf 3162371)) (node (node (lf 101165137297544) (lf 131957099724906) (lf 101165137297544) (lf 101165137297544)) (node (lf 34638576148527) (lf 1130525561656688652) (lf 34638576148527) (lf 34638576148527)) (node (lf 1008928926708973726) (lf 6789095455934860443670) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3309873)) (node (node (lf 14966579351) (lf 1080963973643763766) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 137999849930790) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498697) (lf 882793493264105504) (lf 57731273498697) (lf 57731273498697)) (lf 3342687))) (node (node (node (lf 221195) (lf 8486276978811053899804) (lf 221195) (lf 221195)) (node (lf 8707709976289488437388) (lf 1080987063388209216) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 855758700689211400) (lf 7449731143) (lf 7449731143)) (node (lf 1666396739890462770) (lf 999906875724578884) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10403111059) (lf 125356540198966) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 1008926171754922074) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549291054346977364) (lf 882782498684698636) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3195149)) (node (node (lf 120409073868947) (lf 819754096684089396) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362592313) (lf 1130493676490096662) (lf 4362592313) (lf 4362592313)) (node (lf 15101313184) (lf 828744800714293270) (lf 15101313184) (lf 15101313184)) (lf 3547567)) (node (node (lf 2617548835) (lf 1053942376819408950) (lf 2617548835) (lf 2617548835)) (node (lf 57729259986953) (lf 1130514569493037112) (lf 57729259986953) (lf 57729259986953)) (node (lf 199018987479138) (lf 8191264186018032074788) (lf 199018987479138) (lf 199018987479138)) (lf 3162479)))) (node (node (node (node (lf 1335429) (lf 12214919222) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 963872583295090746) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979639883) (lf 138004682096710) (lf 58829979639883) (lf 58829979639883)) (node (lf 8855504637150434525356) (lf 1071947978161979430) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 253963) (lf 8265060165114212745244) (lf 253963) (lf 253963)) (node (lf 62126769446957) (lf 8265105225299742343240) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698586323) (lf 5534689831825006821388) (lf 14698586323) (lf 14698586323)) (lf 2023607)) (node (node (lf 14295408773) (lf 116561655005256) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 1080992561886003306) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 720657310145576980) (lf 14832853205) (lf 14832853205)) (lf 3293463)) (node (node (lf 88521223348365) (lf 8634085131775761973300) (lf 88521223348365) (lf 88521223348365)) (node (lf 46734412161093) (lf 137999044706330) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474425541) (lf 738675005982015514) (lf 128108474425541) (lf 128108474425541)) (lf 3539277))) (node (node (node (lf 4630618117) (lf 963872583899070522) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652230) (lf 1035937872303685696) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1053962173398221003) (lf 5682263782215928414216) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 132507192090855) (lf 8191210153817619808312) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695919) (lf 1035913684658733084) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 981896877409255500) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 675616914617319436) (lf 121510330671253) (lf 121510330671253)) (lf 1941693)) (node (node (lf 10805764245) (lf 14362329174) (lf 10805764245) (lf 10805764245)) (node (lf 12685107357) (lf 1130534357481406472) (lf 12685107357) (lf 12685107357)) (node (lf 105785658228184424664186958) (lf 882786895523250196) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3326241)) (node (node (lf 6375596059) (lf 8633913996089433210934) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 1130494776941264932) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777123) (lf 747685504979615776) (lf 131407277777123) (lf 131407277777123)) (lf 3277145))) (node (node (node (lf 319495) (lf 123154363039840) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 1053959967663112256) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097464460) (lf 738665110377365512) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584161873) (lf 882809985938522174) (lf 7584161873) (lf 7584161873))) (node (node (lf 10805715081) (lf 123157382692916) (lf 10805715081) (lf 10805715081)) (node (lf 846777897163571348) (lf 981902374967394390) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 135804653068439) (lf 747674509863337996) (lf 135804653068439) (lf 135804653068439)) (lf 3252619)) (node (node (lf 50029859676187) (lf 1053936877918748716) (lf 50029859676187) (lf 50029859676187)) (node (lf 69823216672815) (lf 1130491477332590612) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843297) (lf 720658409657204758) (lf 1843297) (lf 1843297)) (lf 3506485)) (node (node (lf 35736342749213) (lf 8043699250522946633782) (lf 35736342749213) (lf 35736342749213)) (node (lf 98531217821735768226848774) (lf 1130525563401519142) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257893) (lf 87966836457504) (lf 15638257893) (lf 15638257893)) (lf 3457381))) (node (node (node (lf 80999653353768227677749252) (lf 6863008536317934354460) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 1080989262411497536) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 882780299124572168) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 1044942872669454404) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 12214845494) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 8855473103149164445786) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275530) (lf 1071933684510818316) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326221)) (node (node (lf 981886983818403986) (lf 900818886352961588) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35737953509409) (lf 1130507970141470742) (lf 35737953509409) (lf 35737953509409)) (node (lf 7181475939) (lf 8191210135125922136086) (lf 7181475939) (lf 7181475939)) (lf 3260741)) (node (node (lf 15235063971) (lf 954865381221597242) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745221) (lf 1130534360702631992) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407546245323) (lf 792724799788285990) (lf 131407546245323) (lf 131407546245323)) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p31160 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x275635889f7069e275258fc6d3163d40361a989bea01719543255009980a11cc60750058d621ad4802500783a20dc2802c25904ae00a405d836aa00707d412c5001838e3dc279ac1cf1e693ff635986b51ff93ffe35986b5006600d45a78b671ffb03c40cd817e8e1f1c3c40886ea8aaf155c5934ffb871600627fcc47517ad3fde06c8fba9feb02bc7914b5d9fea2d745a0818516892d760c5818716b93fd65af8b8d03122d1a7a6c2991e993fce5da81b517053fc609480ed01d22d727f7c0d3176d3fb623b8feb88da30627f4c80b0e913f9e06780c916413f9639c8fe390161bb27f0c05f1edd3f6e0698fdb17553f7e0c181e29fbb01740558f8702613f6e0678fd982a22cb27ebc6b3099613642ae8bde9fab035c0554767902a1d9a7e9c0bd06e13f4606980cf16513f3e3588a831f1218ac5454fcd97b216e460b4fcb90221bda795cf2b05453f265c88fc78b722e6a79ec6771e7a1f6a7e2c62b0c462c127e1c04f011d3e167c287489f8318945804fbf8366061c05580811f7b1c0440786f49f7701140474a2b8d6a1ac4517862514553ee635a86b315fe28b40b188bc9f6f011402381ac8db300cc372806f04621ba400b86d90f060f727dac47308ee305a7c0c78d0dcf02ac373870a8dcb1d1c3a686d90dca1ba43c58f809f671c1405546df81561c0438286d90dbe1ba43c38f819f0201ba7d8c38701560f743828faf90161e1a7d6c26904ad3eae3a687d50f153ea602f806117ad3e9e0fa825a9f4b2fa42dc8fa387160f827d0c38b09b20f827cfc02904b53e7602f86b50d6208bc0fa829104b53e6e35a8f769f333dc45d64f9788ee2fa27cac05d0dc53e4e02e80cf01561c0438286d90dbe1ba438d8f9180d6001409442a5854a02aa7c7c05d02513e367c380aa8dc71b8c0554f8b90161c6a7c4c6b1151a2a243188a849f0f1c6c7c2c80b0e091b8e37187069f0703445f642a58e120a943abc6e50ead3e0600483dc9eff035c0678b369efb203c38b4f7b80d63c9e0558f270dd13d2e14a8f4a8e531fec3944f4b8d6a1ac47a54f798d6a1ac479882951e97080412d4f318d6a3cc40d88f3385220db2798cf4b17e23ccc1328f308dc71b8c38e81289e973de45e68be303ee1ad4358829104b600a47a58ba700ee3df47bd80d31e9e2ef27bec6b505221ac412d80251ece119479080c103b230ca7bdc27b00be1ad405587050dbe0da43a482e7045d3de679882691e653dde17383689eeb08e417381289e873d0c3a34f73837604a27b8c1951ea13dbe01a806a9edb203c3a34f6b90221c92798cb591e663da47ad8bbd018e3cc4145807504ba1ad435986b104c2096c5e68029005a00f47a58ba7030e01fc37a86d90e460db405e81d903aa110c6198b8b184e03b427e81689ed31aec35b86b50d6209dc1488f629ecf1ad478d4f6584ee3d8e0fd825a9ec3309c7aec467185d3ace22286b308aa307c60a8c2f00c211a41c383e51eba30cc23d85590aba157c2658eb29ebf203c3c14f5d88d201840df80ab0e021c1436c86df0f421e1c246853507b53d6e0e58f598d6a3d5e145836c9eab1b647a9c73503c93d4635a86b302f93d3e35a81cb06d93d3635a836c9e9707441b54f498e3a1fec3a54f47825201ac7a2c7171e87203c3744f418e6e3cfe408870e9e7b20544014f338d6a1ac47994f3b8dca1d3279cc6cf11913cde3a680ab0dca1c2279ac6b50d663cba799c29104ad08ae7928c2e8447088c00f822a9e6306c435a86b3036606d45d38b8b1e5f03dc0c04f2d85423cae0558f298ea23c9e40787009e4b035c15087510db21c040558469183d3c8e026808e9e4311d460f4f1f8d6a02bc05883709e3b07e411c4f1b815e02c41b64f1987e230ba78bc021005a08821b5c6b50d6606021b4c36b01760da278ac3b51e0314ac26042059e021d9a101c203040a1a32789c16303193c46081815289b71a541eb84da9e1f07f40174f0d809e0892785c33f02323c2a3b1c8150ec53c2e1618f09863a0b7a783c5ef0cd13c1624e8f038a5a046c2614f01902a1d6277fc499096d201e40386769dfb1cbc3d7c80d0f5d3bee35f866c9df314041918ef78f921f643b64ef58f5a1f0e40a87c29de7178c3544ef181c60ab2777c5ef0d511ede26d87ad102a1eda776c6b506720b3c12a4eeb8e5e1d6e406875a9dd30a441294ee7851e0952772c52b0c320efc22e4ee38c1e1484218845c9dc313bc76fc49709693b7600e802b078d3b6e19c81fb1db30a4412a4ed79dae32441f78c889daf323464a83f3190d3b563a3880f0ea13b4e05780b30ab1323620283ed191900060048005000211a41f684d507b604ac768c7891d9f1fec38e4ecd86760b0c16e4ecb839a15620ffc0b9005d07f60fe81ff0d193b2623d84429d8f1a742a94ec58cd219c41468d5588fe03026a5c52708bd342e6aa8d0b09aa352a761c69b0d593b0623384908f9b203c3e64ebf8a4e118a75ec961067a283a75dc0bb03e53ae635886b514653ade031840d00e53ad607182b49d670f6c758c48d1d5f1e0c274c80f0f41138e274867d09c5155e59a84fd1675154e2ab80bd0aa53ab610f8217005d3aae2978ea9868a1b0a753c52f0d853a9614982569d47149c3614ea1883a140a74fc0ff02f518a625084a3005d189e313862901553a76100828f04813a6e29a849b09fd) (ReplayFast.packedGroup 6 0x301413d84671e590d360668127045a06c4057805b0d6a0d34173836920020bbc5cb80770dda41f46039025006200cc01b8039169e2f0c60080911f8611548298c0504f6119c038cf2700e140961168b9701da077409381db019a06c402d86b90d6601b4374880f0e2e04ac26590248ddb1ad4173836905de03340d8818320f6079439c880b0dda41e483ecc0707e2300a83dc6b505ce0da41778c090ada301a83cc0cd20ef016c03847258d661c9c392880b10221c6c39b812b03ca41d6265855f0aa5400635a834d05ce0da406681dd045a06c402d86bb0d722e445e9807701da0d2c1a99001030606a40b3811b0e4e1c9450d8bdd1016204438d8737025613b40f2500183ba1ae435a888903c215e4513434d819a08b40d8805b069a27545c890370e2e203c374900120e32efc837c03700d5400606680af00b601ac0188033169609a40474f91806640024eac22d036241cc4ea8b931f2240f45c74f91819a08b40d880bd0176016c35881f71e8e3e4414187d5174e1d3483749d5836241cc4ea80cd00b640dc38b880f0dd241c45a6803300d541ce066827b1e8d41c602d81b1206e1c743fd874b0e2e203c37480cd017a02ec3588f4700d60a0c00380371ede41be11990638b62194a81fc0bb0d621ad47d35001830e01fa7b7d03d17990d361a686bb0d72077411681ab13ab016c0d889d5206e1c5c40786e9019a06c405d805b1e8e01ac13d803720922f024eac0cd045a06c405d8f4704f641245c9434d8d761ae40ee822d0356060c0668127036202f402d86b30d622e4403b80ed206e1c5c38e871b101e1fec40586e90e0e1c9c0b38169069a2f6421f845517ae2f6c5ea83f1007201b21a6c07703621a1433c84fd17be07641888bd313aa0d3420f80aa845b06c405e80bb0d661a1433c86b10d6a3cd40e881d3038e08b47b7906f205e0c448008bd317be2eac830900504b60974014802d02fe110c0c18bd900f240fc1bc9065179e418c82487fb16961bec03f503fa0c240040f1902d0e7640fc3fd8b630df63ff403f8b4aa0df08b40e9906f205e2f7a837c22d038e07440d880bd0176016c35986b10d6a40bc8008bd317563fe4830900504b60974014802d02fe110c0c18bd900f241bc40886f700fe2d2c8248bcf06f209f4796506f8e061cdc055835103c54186019803516963ff45b1505f86f20a9a7b7c22d1e6a40bc5bc49f78ace124a41dc0af01761b2431e88378caa0ad2116c1c703a6074479a81b10176016c41d89f716ea2dfc5c480cd0502416c116905f01561c144058749201d08b679a81d113ee2dfc14081c716ea033441d86850cf208b4188805b16f60de441b8f6e93ef071c03489f720c203347e88baca0c320ec0d8906120db0a047a3500f8176403a7a3c05b1f221f543a6822f0026001c7a349f7907606c405d805b0d621ad4830828120da3e443ea874d13ed3e4602d86f10e3e3e42836c1c7017603340629049168d41ae23c8f209f0b3e1411a50698ca6193c833c6650b9d418641d8f3503a21a1433c822d0622071c0e981b100b61acc35a8fff1762302c066806b0dd21bb4377880f10161fec38b873920c604a409789ed01ce14e48304bbb977619945de50658d661ad44f6834f136d418e39d871d0362016c35986b5025204bc073853520c305fc0c181e48ee71fec3b94ba9a07a2ea282bc0cd16b703445db483ba0ae071c0e88f3500b61ad45ba8b7f019a0a045ad905306f23dbc41d835910953dbe79a81c716ea07445bf837903a62e2482d81b112de3cb25adcf3516b62d0c01981d31712416c0e88b7f0502071c5ba80cd0362016c05d905f1ef52d6e79a81d31712416c0e88b7f0502071c5ba80cd0362016c05d905f01561c0440786e91ffa3dbc5ad505f80ea41768248b42a0b711d45c05057838e074405d805b0d661ac435a82ef1ffe2ec4066806b0dd21bac40788110e021c5c37b9057014209ec5f390052092096c12e8b4f005201fc0c1817ea0af07440e98c0b0362016c82b8b6701d204ac26c8c02a0b311c4055505783a2071c5d880cd03a6302c0d8805b1ffa2d3c03a80ab20ab11ac23a8c18a0a72f9c1778b7a9ec73e2c3934bc18d621ad47b18bc0a0a30a34329503d83f640f23bec80b0ef9413e3328eb4a09b1dd43c6504b8cca0ad2824c6b10d6a099412b50478cca193a7decfbd015541160278269208707ec11050418e0602aa274c0ab092613a43805001819a03145d59001169540fe07580e917223cd45bc4ff18d661ad47f8812901ce05fa81ec6b10d6a098412c503b80b6031481d4b61806600d45b08b411f862d9281dc07f00da40e67f186f8a06f03b40944f1d80ce3c7281ac36b01e206ba819c31905bd25be12e900492bf25bc367895ea0631aec35b86b10d6a09dc4d4c28704b5262e4d486cf131540be35886b5204140b602d80cd036a078c094902b9f161ce2814c7ab204f1dd437f50258af2154a811c6cb15153f0e06e82711f851b9e37387aaa0430804147825aa03f0a2411c501d803a01140d7817e9e3b0a2478e501b83de15e280cc6d51621405e18986aa922f1ac448b8958a02b1c240555013972e3cd45bf49178d9e245a806c2bd05ad3ae615e832293ab1ac435a89d5201a3ae2505c6b10d6a2754505501180be403e35886b513ef3e9c11749d58d6227541a583591515)) (q (ReplayFast.packedGroup 6 0x2f7c13e8bcf209206ac5a5857517b6212e0c3856710dd0d3637e81d5069a1d1e3a38283050a2f4a3a3cbe30502303a1a6c7470c4e08b40d880bb00b61ac435a834d174e30cc790807701561c0440786e904b607ec1ab8bcc869b1d1c313834d17be08b45d18077036202f405d805b0d661ac435a825b005a07d42218c2508e6204c2dc8c1c869b1d1c37e81c903aa1acc5d4884b1f363cdc5d58bd317b22f3c364834c9e6f40fc79b434d86f20d3279bc4790362016c03b80ab0e0a202c3a481d50392204c11785b905ce300c3648f371e9e2ed427e87249e6f1b247a783791e6e1c927a7c07708f21acc5378fcf1e6f13f45f5484b8dfa07540e48479045a06c405d86b10d6a2e445cb8b8d17261b241bc825b109607d47e74ba988f21d1c1168ba9172208b40d880bb00b61ac435a825b209207d45a280751f8e204a5d4c4790e8e1bf40e481b100b601dc0558701101e1ba479b835717513cde23c87470362016c03b80ab1f361c0440786e90dea1bf40ea80bb0d621ad47a786c91e6e13f412b904904ba3e445a94f4f80ee02ec35886b504ae412412e8f91169d3cde3a386fd039208b405d86bb0d721acc824903d035622b40c383571691289660c892f8b722f6a3a3c6fd0392415a37ec62703b608b40d880bb00b62dcc5bc8b8900ee40fc82d874717160a0c37e8813019e031482e8b7a8e8f076c1168b730c4e2e2405e86b30d621ad405d825b005a110c5c184fd16f2416c81f80770362016c35c86530b621d1c409828116fe3d3c5ba8b850aea159c4a048139e6e08c23a3c0d117091c2605e80bb0d62411a313c1db03ae2de40ec8b7f039a2dd433c80bd01761a04358862706f22dec497903f045a2dcc03b8281019a06c402d87470e9a1f5438487719fda02aa3a3c2810d6a08bc1a583531209189e0ed81d716f240fc0ec8b7f050202f405d805b0d62189c11885b10ca62e2c37ec5b91701189e02d81db03ae07645bf822d16e62de40e68b75019a1dc403b82810d0a19e418881b1017a02ec358874d0e8e1f5440787090ea21bf482982a714161954313864f17151bf60ed874d0faa1bf4409492fa0d22e2a409c22d03ae2dcc03b81cd16ea033405d86b10d6a095c824825d1f222d0a3b8c077050206c405e80bb0d661ac435a900f0e9a1f5438480ab04b600b42218b8308ce2e1238ec1b10e9a1d243ea880b0e3e1dc409883630a7a1bb237dc4771765076e0ed86fb125e204c14082ef0e3a28927bbc25d04ad2896140822d036202f405d86b113aa40443a687470e921f54407880b0e121bc43a8877106c61b245d3864f0caa28945c980cf054d289605e86b10176193c11681b100b619945cf8ba501a211ac20480ab000601ba409c22d144a2e5c0ed86fb207e049c3428679062202ec8128f77125e016c7fa8813181e400482980cf1da9400605e86b10176193c32986810cf2419a409c22d172e01dc81f8127036202ec02d828308f23f3c829881304621d343ea8709015603148248b4e9f9f0a0c02d80cf01561c04382880f10161d443a482a70462195431185b11f9d3b5613d80bd01761ac4329864f0b6219541188ed5054d289605d81db204a3ddc1168f4f20022e32497c1db045a02ec5129025125e2e5c7a78b8ca04b07340ec8bb0925f02ec09381db144a3ddc37d80bd0d721acc34286790d6e1ac435a900106223fd4812827b20a6096c824802d169e110c603845f180a112427e892ea04b40fc03b81b1017a02ec02d86b1180e034423580ab0e0a202c3a482310b62194c60788138b72300a402c813100a19da7fad03f0362016c8128ff5045d409605e80bb0d721acc35b86b10d6a09ec5f3825b209200b45a78443180e117c602844911d9400637d81db01761ae435986b70d6a3d3c1b482e71f362ed427e871d04f62eb48248b47176e117c224892e9feb1d343ea871f206d3e6e05e80bb0d661ac435a87549eef302c7a78bb8944b1bec09386850cf20d24177831111d31ad447f874b869e23a238ec1b100b640dc38e87fb0e96403a4eacba3039a2e3237dc1db024e08b405e80bb0d661a1433c86b10d6a2e445d58f4f039a0c445e98bdf0df61c9427e8bd90eab110c016825a8e4b1acc35a906506960d4c51246fb83b62eac0e68bdf0176049c7a78bd30d0a19e4188822d172202f435986b10d6a096c016844317b213f4376c6b30d6a2734537835914050d3627e8a6e83b71ad40ed8f77069a076c37681d917be08b45c880cd0362016c81b8717101e1cd40f4856717b51bb67cd89d486af016c83741db869a033411681b100b6076c1ab90730dda2e5c5f380ed206e40b438b8183030e203c83e8b4f0dd201b47e1803717851bb61ab81b103b60334836435783b608b41a680cd01762e445e980ed0df640b43928b4a83b70774093822d03b60d3406680bb0dda2e445e986fb16960d5c392c183030a2d8c7fa825d00b641241348bcf177e09f401b82a100d63f8c3a943578df62d2c1168b91069a03340d880bb00b61ac435a81e30e4a1cec1ab87fb0eaa095c824825d05422f3a37dc22d172201dc1a680cd036202ec35886b5030e078c39d87fb0df6095c12e803300fd1c9607680770e4a059a376c6ed045a0bbc5cb8077019a049c0d880af00b641f46039025006200cc01b8039169e2f0c600808f01223f0c12e845520a6) (ReplayFast.packedGroup 6 0x3eb25e3c05b0b72204a5a4c70310221b6c380880f0dea01dc02d8bc716920e2c0198fad9f8e01fa78cc6df20de309c7ae902f06921d1c0de807700b602ac3808705101e202c3748787183e2f361c58f1903b6016c35986b10d6a0f6c03784cb006600dc2ae8b59179a02fc7d650918e02203c37483571edd41be817906521164234837508f85de3d1a846d08d182e119c60c508d88de11a4610508b84fa0a045e7506f88fe06f403b805b0d6202ac382880b0f0e1d248379089a0da421e02d86b10d6a2f5c149825b03ea08c2837c6b303b611fc2ae84cb00b61ac47f5838b07c241b62d890698526194a832c47f18271a0433c86b1051a41a2518c0ed05de3f7245dc6b70d621ad432e866d146a18c451846df982622ec6198c1d08ee01dc8178bdf050616e4832905b181606f436f50659176419236fd06d0dbe3072836cc1d07e230aa832c0d1185541261439048a0b7076c35a8f328837421403f841b1f8f058400c4fb981660ad27c1c0cd019e03446038bed1d673d6c5db4c0183b61ad41b68bd2944b0b9c1b848bfa0b6110a45dd02f18263acc6078fc720d606fc03b86b30d6222ec05f827905220a1c2218c0317a62f9c1c785b9019e41bc60048bb98263acc6078fc703b61ad483688bb06da1d1a45dc6b30d621ad412d802d0882111412b825d0cf21a042e9906b037e01dc02d86b701561c0440786f50f42421483284552092023433688bf0a6e22ec7dc8491144922ee35886250c5628ac0b188ba981f3de46074eb3a05e3f1c35986b11d6602fc221802d04f21ad41438259210e033c7c15087982619e435886b31f8e1a042e98443071e10fc83581bf00ee016c0558701101e1ba460a86c9117f1ae435b86b10d6a118c336808d117e058c5198a2f0c4628d245fc6b1117d305602d8c1f182a00e41f5806e9d6741b48178eb2a0db033c06280d117da41245aa4eb398260d243a386790d621acc7e386810ba641ac0df807700b61adc35a80ab0e02203c37a8eb30d92095c12d825d005a1104222906d02c628cc5178623146a19b48249065210b00cc041506d888a097402d80ab0e02203c37a86790d02174c35b86b1010a4194824808d0cda22fe46188c10c4622fa832cb5516962d441f8905d8b721b7a759c07703b61acc35886b504ae096c12e802d03f611045e684451d6600dc0418b589f8f304c27e8fc720d601dc0df8c2101a2016c13c80ab0e02203c3a88c2705220a1c6028beb0cba41b27e3c4fd184203446098c2720d606fc03b805b0d621ad4817825b17b207d41418fcd1025304e35986b120ca417423e843f088630742228385071e304c01c83eb185601dc02d80d108d2420c13c8299181606f47e3508388d20344358864f0ca619542d8848f1d5e420282ec29320b941fe233805b071641fa840c05b20ff0fc41ee505da0ca309461581db0d6a41748328c1d07e2119c0688077037a41f602d86b10d6a40bc12d8bdf03f60a047e78bcaa0f7033c0628b4c9f8f3f1c05550738f42123a837c3eb0dbd41b61bd82a6a0cb0a4c832906c98230fc41f58c10a0db13f480781db20cf1ad41b68c04a0cb13f40df8077201e30842358feb182d41761b68c0aa0b7009c060505785320db2823c025016e096a7a6c1db1e993fee03b86b10d6a40bc149900f04b62f7c61281f503f60a045e580371856016c068846701561c0c40886db1ff63072816c1db06d9409660b900f8d6a1ac4149825b005a1acc23e84429ff30a4c0604feb80b61ac435a8c21205e0a4c0688fea9feb11f4221802d1fdb0a4c12d4feb84b60fc45ec81fb05022f1c7e7c0ab006e3f1e3828fe300dd3e6e61984d917153e4636a8a6e9ec30024036470b8e1602aa7a7cb8909fa2e0a79bcfeb183d3c8640586dc83b740bc0ed4be180b604aa5ddc0af01760ab25d9c47708d230ba425c56709d11c268128c0b03962ee237ecfe30f491b7e02d86de8c4f3ed47b0434d9816075c5bf422d8e0202aa0edc22d036202f405d805b0d621ad431386fd03aa07241a6864f0caa212c0ed8b9117562f4c5ef8ff900ee03343848bcf06f22d6e7bb82a48e131bf40e481db175603341168b9100ee212c0d8805b0c4e2f7c7fc80ab0e02203c3d080bd0d6202ec1a6864f0caa1c245f08bdb0ace102424941db81761ac41a686fd0392189c02d86b503b62d6c5dc80cd20022eec5f74b5b909602f405d86b1069a194c2d886fd039208b40d8805b0d661ad45ad8b8d019a2ea412d802d03ea110c409807917392ea623a8b9a96b7212c05e80bb0d620d3432985b10dfa07240d8805b00ee2ea481f8b5b102611d45d94ba9817a02ec358834d0ca61a0433c8ba90baa173a5d4c0cd00ee076c42580bd0d6202ec1a6864f0caa06c402d90011e422ea405583791e533ca41534f2181761ac435a847517d22eee1bc8fa71da92ea6116834d1e4201dc37e81c90c4202f435880bb0c9e2eec42581b100b61b9c5d44f2197261c245d24bbb97762eb25d4c0bd0d6202ec1a6864f0caa40045f48bed0ace0fc424941db909602f405d86b1069a194c2d886fd0392075431381db0362016c8098bb1207e302c03b80cd20aa204a425c0bb0dfa07240ea862703b608b435d86b917520a0413d90131762302c5f3904903562d3c2ba884b180d2ea605d86fd03920754313822d0d761ae45c88bab17a6))) (q (q (ReplayFast.packedGroup 6 0x16e40558b0115fa1c043828625101e202c3d08787092614e45b14b718536304c3a383f108d201dc0ed805b0d661ac40de80ab0e0a202c3c38b6316e2038c5d98443004e300614380c097671c1440587870e0620443c886790d02174c234841b00ee2ecc8408c011f9a16e42118c31889230368248b4a980330cc2688c3097671acc1c583d9184a309c3648b0096e311a41f88c130e0a202c3c3870310221e44380880f0f421ba420d86b30d6242445b8843f088611141c2848f1f8a42025b8c3f108d2106c03b8f6121023f342dc842717be2eac31189f696c70f6c1ef8385071642647e68c2685370fc4234841b00ee016c35986810cf21ac414d8c0b17a606fc5b18c0f0e8e174c2dc80ab16022bf438087050c4a203c40587a10f0e124c29c83de96c702fc234841b00ee1ac423e8c0507162d8483f85b10b6e192c3328c0c96c31e144088791084611243c6d049169d0a6e1f88469053601dc02d81bd0f1a1d1c05587010e0a203c40586e90f0e30042658eb316c204fc0368009006a42045b885b916c52d8605c815d03b6016c35d86b90d0a19e45d9813d0612050c03681a9006e2d82759c077037a02fc35886b51f3641f412d84d903ea2f1c5bc4c018e0a202c3c38701101e1ba41f884691177016c45d478d837a11a403b805b0f1a3004055828117be13445ee4c018f1a11f40de80bf07e211a420d805b00d21acc35887010e0a203c40586e90f421e1c21c90810b62192c32a8665092601b420a8005154a14e47fd478d88fa06f405f83f108d201dc02d86b10d6a300405582811fd60e2c824825707b62d2c12e878d0892409c8424c0180b61c14405878708720f6a5d9c0bf0d621ad47cf4439837a01dc1c58fea88372ecc7c184390836306221cc4391e96300221cc41b03b62ecc21c8c0f18023d6435b866d0d0219e43588be90ba619744a94c0188362ecc601495781563e1c09544399766106c7a68c0288372ecc21c841b1e96301a45dc06d00120f6a36fc6b70d623c6220dc43912ae106c5d986df00ee016c45d8c0f08ee24bc50b878710161c1405581650cf21a042e986b717b619b42dc8a2c917710e40ed8bb30d6a415c6034439a05e0fc423489570d661b7c0ed841b0ab2157c2ae84cb176601dc02d8a33181e285c45d816501563cdc21c48bb8cf21a042e988bb205928ce1f8805b052628ca4abd02f12ad28ce23486b10c9e194c32a85b11801255e20d8bb30dbe01dc02d8c13181e11dc4ab8a33125e1e1c4058705015606cc7ad8eb317613d6e7ad8c06925f11dc35981db0aba132c02d892f070a0e2c84c8fcd1f8e0f7a84cc6b30d62110a519c28317b524be23b86b303b61574265805b125e0f824abcbb30836304c60789572132016c20d86df0d66076c2ae84cb0ab2157c5d98c13181e0fc44ab843908ee19e434085d300ee28cc81650998d661ac435a8fcd20cf110c01689a8a05b11dc5158c0187be3abc249443988ee1acc35887010e0a203c40587a10f0e12341ed83df088a0e1421c8fcc92af0fc45d9841b1826303c23b86790d02174c35986df03b615642af855d099601dc02d838b07b61e0c3c3880f10161e843828493091a10744ab8a3382ca02ac13c82831801255e32a86b10d6a28cc3158a2c92a7254c4ab863112b5106e20d8bb3205a300a20dc41b1766301c816c6b5017e40b279bc70510161e1c380880f0f420fc402d86b3071641fc1ed85b909962f3c2a9865d1e6d106e81786df08fe1adc20d866d1766303c23d8465017e1a0433c86b10d6a174c12b825d1f5a059451688bb8b7222ec5e74a2d8d6a28ac5164fad942e01dc02d8fad17d6286632e8f2a942f09fc1418bce883740bc5d986df08fe303c23d80bf03b61a0433c85d32132419c50a904917662d3c20d8f5b03662d1a50ac6b90d6e01ec224845f0d621ad450b8a190c62285284cc6df08ca01dc0b2816321364264824841b97661b7c23f8c0f08f6119420d8b4aa1372ecc36f847f181e11ec2328bd908370a0c20d509980660e2c22480810df21bdc40588110f0e1e8c5e24bb39766425e06280d1019e424c5f6509580ce0a240605093a0922d5283ad04916b141c61fe848c946306f403b8a309f8f0fc46104fb5816602fc1564f6180b63d8279bc55f09253c6614b864f0ca617143384c2987ea30a25eac47f185d2f1602d86b307e20f6c83a848c976706f436f80771e322f148078bb31e6d2f1635981db08f6157426586b108860e3c1c2802d0692016c35a902f201e096c3a3828701561c04382880f10161ba43c38c15178a016c1ed83e107d616e45ea4f199e323ed48178f19050a06f436f841b1f8e06f403b828500b602ac5e2c701101e1d4437486b10d6a2fa4838825d04b207ec1ab8bc4a0e30a14151865d18313f1e1428077037a016c055870510161d24380880f0dd23eb45ec8fcd0462001c0354fad80ee016c055870510161e1c0ed86b307162d247d680bf0aba132c1ed83f117b53eb6380880f0dd2016c35886b504b607ec8384b498716016c055870510161e1c0ed86b30d621ad42dc83e10996157405f825b03ea204a20dc07700b602ac35886b5050e40f4824825704b609740fa8b49182e1c0c40886db0e02203c37a807700b62f145a8803708352d2603b805b01561c0c40886db0e02203c37a8b49006e2f1c5ec8b4b0716) (ReplayFast.packedGroup 6 0xa340ed86b30d621ad45e0829b08fe2dc42329097051a1ac45c88281128616c42db864b0cca2e92210d097051a0a6c0ed86bb0d721acc35a8783172e301c7a88181004603c4614829b20262e5c7ff891700b6119423e847f180a302c2108c02985b3d440c0802301e230a661480c08f0740bc3c14c2981ba038c0d744218842306e1f884d9182b01b41ed8bc79ebe1ba2581c29b03b61acc35886b517822e5a3c1cc1316060a3414d847d08fe2f1c5e68bc516e20a043c14b03818a0344849478380f21194146829b00b602ac382880b0f0e2c0c5cf8b050f063cd47d08b84979b0a6c0ed86b30d621ad45e08b9a978f0a6c0ed86b30d621ad45e08b90978b0a6c0ed86b30d621ad45ce8bc19f3e0602581c917083a2c0a5b8c1c1038a2e2479a8ba2960701e41f8805b0d62250c05585b10e02192c407865520e5250e02d80791f0241fa42ecf6b0f090a6e84b829a8ddb1c94376429b92860a6a21cc3790dd90a6e14d843910b925167cb8bf092870a6c20dd00f21190a6e20d829b16063de47a586b30d0219e43588947128a18c42e9894296073d3414dd02f053610e460c4aff81561c0440787510d621ad4497881305ce07d4392825904ba0a8214dc43916060a6c20d86790d02174c35986b70d622f6c3368c2f0b722dc457f4b03960610e435886b517b6301c140829304b6095c0de81f504ba2f12581c43905362fb221cc43908da11a42339025183d29a612e9002887340bc581829b0d6e29a4336843908362f025e2c07700b602ac382880b0e92106c796822f05ce1c925e0c6810cf2307c2e98a3296070a6c21c8be894d33d34817843914d210e4601807700b610e4581827d01561c14405874917821ac48444bc180ee016c35886b5017e11fc5118bd718060a04055870510161d2484385b10c9619545b1cf771e552c0e14d8be888730a6c20d86b30d0219e435b86b1087219b45b18f4b1e62174c5198b03179e16e45b8cfc115f92d8e817829b0d6e10e4336841b00ee016c34086790e8e174c5b180ab037a303c5198be696c70fc4380880f0dd241da519c65d1605120636485b9160110e6240829b0d6e1ac421c82990c9e194c2f1867088730a6c24086df03b61acc21c8a230aba1564265855f146510e614d8b630872422c13d8bd28873120403b805b0d6202ac807829320c610e25b1c29b17ce403c149906f16c62fba240d02f0901285e5f784d916f512061f8829b08361a0433c86b716e219b42e98a17090206f46078b030cba2f045f34b038d661ac45838b030c622bfa5e0c05b179e2f142dc86e489030a6c5b88481142f1d1c50b8f3089031adc35d829b0d6202fc35a8b7104ae096c0fd827704ba00b403b805b01561c04382880f10161ba43d0878717822f1c2408fad179a309a5e3c3f10d661ac4220844508aa123c32e8c1497832f3c5e08bf103ee2f1a5b8c0bf03b61ad423f8b7106da288a5b8c6b5017e076c1b68b70979316c48054bc583b602fc35a837105ce3e745e74b7188fe02fc1f8807716e241f46054b7188fa02fc1f8829b00ee016c35886b504b607ec5b18bd317ce2f0c13d8fce96c70fc414d807700b61ac484580ab0e0210e440785b10f42192c32a8b618aca124a582c47f185529a60de8c02853740bc14d4a23837a06fc60544398e0a202c3c3907f210210e4602429b83b61ad47ab829a925f3e14055485b8ace07a214dc29b180e0a6c42d84651826217660c8477185d216e42d829b10ba06f403b805b18261d1c055870510161e1c617892f1831217620d86b30d0219e435a847f17aa30645ed85d30b72288c580834f14d1216e14d8bdb037a01dc02d8b0518261d1c055841b03b61acc34086790d62174c42e90910b72216c57e8b010c4a3d6457f4b05837a0a6c03b805b160a1d1c0558701101e1ba481e835717912c1605f81bd053601dc02d847d18422f6c60c838b050202ac382880b0f0e1e0c61483dc8f071ac42d885b70c961994616429b96e22c145e9829b0836076c3598b610aba156460984cb0abe303c60186b30d0219e435883f116c616e42e9878316022bf440786250f42124a5b0c41b00ee11fc23d8c03181e30142dc838b16c241fa5d9c7850f2320443c84b05960a2dc6232846908da304c60f4b0585362c1460987470d66076c2ae84cb182601dc0de805b01561c14405878716c61c0440787a10ab2157c3588c1b080e12342228b71087e305a5b1c05b07e22d8a582c1bd053601dc02d847f08f61d1c05587010e0a203c40587a10f0e2c145eb8bd9071630c45e24b0580ee06f402d80ab0e0620443c88701101e1bd423d80bf08361ac435a8b0507e22ecc60b4b0580ee06f402d80ab0e0620443c88701101e1ba423f847b08362c1460b8b711ec2108a582c077037a016c055905d21210a6e14d8c031d660a6c20d81db1826217635986810cf21ac460e8c1f0ba61b245808b0510ba188c5838f59850e3cda037c05b01561c0440786e900de001c4094f378d621ad412b8f1985560302759c29b18060a6c20d805b1d66106c3598c1d183e1b244a34eb3837a119405f80770d621ad423e8c1717ae0a0405587010e06203c40886f50f222ece5b884230012412412b8b5104ba020a5b8c44920922d4214dc41b00ee016c35986810cf21ac423483f10536304c3a385d316e2302c5e98c0f037e)) (q (ReplayFast.packedGroup 6 0x22c243fc6b5110a21fc1a7888093bb13ac35a86b1050e096c5a484818cf21a042e9806f0d662cb459f8b330aae120459d44eb8d6a1ac4143825b209201bc35c86850cf21adc341845f16a611fc5158ba317362e5c5ce8b2717222e7c5a28b4908920c445b984eb05de13644ee4a2b96a611fc35b86b92092117c35a86b1050e096c03786b30cf21a0c5158b31180a301c3c68c0b18062d2422484fd16fe13ac26c8ab896a71ad4358828704b6009479b864e945701dc51586b1050e1ad412b825d04b6412481e8fa920ca42345818b4916ee2f645c18c1718422d4c612828105de03b426c80cb1fb92dde83286790d0a0c447d4807720921ad4358828704b607d412b825d207a277c5acc0ed16b213f43764b59985630745e58b5714270e2c01e84490196020c00c8f210df1277e35b86b908be1acc35a8f4f170a2d0c2248a13157e0d644ef4b0380de2c0c59a4b498052009434286790d06052418484e102792c0e0378b2d166e2cac5908281007a11240658adf9f7a020a515ca2b172e41945b84a2ba0ca288a50ec4fd1e9e0bbc5ef4a1790fe0d4c44349438d8a27d242ccb7905d22df23c1c5790ab11d365f182e917fd1c4e0378b2901aa2cda1adcbd905d22fda14dc7fb0e2501be82d806e83b7119c5cf406f8536076c35986b10d6a01bc5cb818100560d6c6028443017e2c0a1adc06f06b61b7e8178bd28843016c055805b0e0a202c38d8f7486b701e414d806f20262e5c35986b503b606040788b671ea2060c1ad8bcd1ffe3f8437588110dee10840da8bb1180e3dc45a78449010110861ad806f17ce0a6c8098b970d661ad40ed818101e22d9c5e68fe10dd2203c38b870104f601e4073805b015604ac232847109961574605406fa05e01ba1aec65d091d01be359835d0536076c02d806f0132029c5b8847b0aba426460d84cb070a0e3c79a8b991736304401c8c1480df0d6c845829b00de2fa45cd8bd7019e3cd45e0406f86b60d7435886b303b61ad4037818100562874221406fa116403c14d805b174e2e4c5c88fc908ee033c2109099071e2e641f5806f0dca003c118442185362e9c23b8fc90dbe2e421aed02f06ba2b7c79a842103822e02210c35b08420d743a38adf179a3cd461484210e8e0d6c1ae8adf1e6a1a1433c83110e9a11cc7ae474da00a01e435986b503b606040738bcd1e6a016c05587010e0a203c40586e90e362d643a6878320c201aa3c1c07900b602ac382880b0e921c0440787510dea097448b82a31e5a188c3928813046a107400381f705de020c5bb826916851d3602d8b7b0f062f3a1aed02f06b91b661bc81e286bb10841ad874706ba3cd436c8a1d18351b661ad84210e8e0d7435986b503b6060401486791e6a1a0c3a6894308421d1c1ad835d1e6a2f3435986b503b6060401480e70e9a189c02d885901561c14405871b178a10841ad874706ba3cd442c86b30d6a076c0c080e7179a189c50b900504ba1b6242cc6830cf213ac34085d300f2309c5c18c251f9a136442c46d98cf21a042e9805b0db23cb479585b914560d2c4974a1797d6414c5bd8a1700f23f723a6c6b10d6a02fc12d435d8cf21a042e9862705361adc5d38b93173a2e442dc874d0cda2e7c516865d06ba2c723a6c5b900f20a6c5c980cf16922e8c36489548dbf016c35886b5017e096c0fa82310dca0fc45d2442186b6108436f835b08421d3456f8f35179a422c5eb8c1b1783423c5c0474d8e9a0a4c5e04c2997b2423c5c14c1b8536076c35986790d06250c5b84bcd83b603340678f9920f52f165bc8fd702552f0635986b503b6060401486b104b5250e273855c8e9b10841ad829b173a1b7c149838b0536245c35986810cf21ac4329864f0b9e17945cf83f121061074490442186b6076c35986b10d6a02fc5e0829b08fe2dc484b8465017e016c3588b93173a2e7c5d18b9b04fa01e44a183f1015616c4380864b101e19543d084930ac22e821adc35b050e2c0a1add02f06b610840ed8bcd15bd0d6e21086b30d621ad483384210d66076c5e2855d09960d6c3a386790d061d3479a84e68e9b189c14d805b174e2e445ce85b9071640f41f08b8f0f1607dc3ea874d04612f1633c835b0d02174c3a384210536076c02d86b30d622dc45e2844300560e141c7836b17322e9c5d18fc907d611dc36483dd10c21e1c4058705212e02aa5e2c42103b6306c5e68bc48db31acc35a81db0302039c79a829b16e22e2c7cd8be305de3f7406680c50db1306e1ad829b16e21d1c21081db18362f361438bcc98370344313829b174e2e445ce85b912852f3635d86b90d661ad46164bc585362e7a210c421174b02fc14d81db0d661ac435a8bc1173d108621080bf17992d6602d8b8b0f062f8a56fc29b1735108605f835b03b61acc35886b51782108250ec6b5017e1ac435981db17811e0e17781288db32ef47b88b58884340bc14d8ba7050a0fc40688465172216e414d805b20921b645a2435b8536076c35d86b90d661ad4146909706b62e5c6038f510302008c0788c290536404c5cb8fff00b6119423e847f180a302c601838b18350d6e1ad902f18250d6e21090970536076c35986790d6a1a0c232847d08fe2dc45e28783173e2c146108f35030201e45c284eb01ce136456f8a1d06b62e925e2c28d17992e961ac8fdc8f0740bc23e828d178a) (ReplayFast.packedGroup 6 0x1ad483586c9015629bc507870102c6203c39a81e28aaf0d3420d908b037a01dc35c86b30e3a10e42ab8bab177a1e0c02f86fb0d621ad405f8257176e097406b8a188d8b1b144ec4557a1160de42ab8be30d0219e435b866d17b61a0e2e986828aaf034c1bc81bd00ee1acc02f855708e602ac380880f0e6a1c9436d85588e4b017c35886b5017e095c12e8f2c8aaf017c0698379037a01dc35985570ab21b6c39d87fb0e0e3d7405546db8abe07a22abc05f0d621ad405f8bd504ae097479244398836155c39284390db62f7a392c6850cf221fc5dc443988721b6c1bc86810cf2174c60e85b90d8a2a1a21cc6850cf230cc27e84388aaf01bc3598b3f1652155c59d83790d9229ba38ed08b037a01dc0378b2f179e2eb44a28bf10db62fbc38e804501b2017c0378b2f00c62fb45f484eb071616e4382880b0f0e01cc1f183dc8e3b017c0de80770d662d3406380ab0e0a202c3c38709017e15742658fa48e131aec35b86b10d6a3d9412b46db8d0a19e443f46838cba3e22272c6cd112d106e1a6908b037a01dc03786b10d6a0a4c12b825d09ca1b6c20d8683166a2fac6108fa902a2035c4a18bf68db71adc35d834d0d620a4c35a825704b607ec13b84e501b607d4012908b0d0a19e405e81c90ca6193c18885b1136207340e4806f165a155c59d8b2500be1c9411880ed05de1c72341c6b70d760d3435882930d6a095c12d81fb04ee139406d802504ba422c0de80770836030423f8fa90e121a0c0a886db09fa2c145fe80d712870dcc79646838d6a0a4c358825704ba01bc59685571efe2bfc5e48f2a89cb1ad414986b104ae09741a6908b037a01dc2728bd917d62ed402f837901a6106c79644e5869a1adc35882930d6a096c0fa8025003e139405780bd0ca6193c341894300de2cb45948fd100be0de476a4683804a007c03786b712862cba272c6b70d761ac414986b504ae096c0fd827703ea009412e908b037a01dc037841b09ca11fc06080d913aa2cba272d08b037a01dc35c86b3137e27542ba8fa90d062f6c5d584e517bd1a0e03b81bd21161a0c382880b0e921a1433c89dd06221bb450e822e93bb01dc0de908b0d061c1440587490e02203c3a886b1046216c4325865513ba13f40a486da93bb2ee4069905e93ab01bc5968b291fa2017c1bc8f2c937f1ae435986b5175a2fbc27e857517da159c5328a21069e2bda4dbc045115526c602289438ce222ae2f280729143035c23580aa8e1301bc597870917dd227e38380aa91071a1433c8bef10ff13f436d887f0dd910e621c86db10ff0524188478d88ce3f52384c4fd02a21b6e342867906121bb2341c4eb17da2edc61580d320b113ae23380ab01ae03545d644e586f213f42b38a64869b1a1433c86b10d6a1a0c27580bb03620d345cb8b9d172201e402f828120022e9c81e904904ae11cc5c78b4504ba00f436d8adf018e27545c685330d9207241888b731742139417784d313d11b6e2248b9e8c4f23a447544818d661ac435a89bf136e10744d8434d80ee13ac0d880bd1f52304c3138747090230145e98c0f180640fc1c585b9069a2dfc076878d207a2f0c01e80190db62044381878501563e840638708869b2f4c05e8c13181e300c2dc86790d02174c35d86b90d66049c0e4834d176213f43c69049030e06ac45544818cf213ac05e8c130d02174c34286b509022f646138fcd10fe0c445c182ef137a27d41a789d290ff308435c81c903ae2ed42ba8c250ace1b24587448189d602f460987470cf21a14240831110fe073482486790d02174c3138fa90d761ae435b845f0356227c4508bdb16962eac2248a15030e220c1ac88a291431adc35c845f13d627cc4f0487f8d0a19e4240831109d63ea403b80bb0d621ad481e904904ae096c4ef825d03ea2d62240c4eb017a304c3a386271f5201dc34286790392075c240903d02920c2437684fd179630ac5dc904910fe2d5a44fc077185e41d47b78bbd10ff1124065803d1f7d13ae43f84eb174e2e445ce8b9720921ae434286810cf21adc2e98b9b0b72227c1888b7305de117c4f0489f8cf213ac34085d310fe2e9c5c8806f164e2e745cb90490d721a1435b814906122e5422f82e913c521fe43f878d207a2f0c01e8bd300be13ac8048c0500ee1d1c35a86b1050e096c0fa8c030716227c5bf80ed0376006436d88110e0602ac0658c06913f2f4c2758c0f180616e433c86810ba601bc598878d180a412435d86b90d6e117c6038141028a11240d68b5d114121fe0de807709d61d1c34286810cf2174c43f8311113e2f645c18c271f9a0bbc4a1489f8d6e1ae4824845f207a0a1c35886b504ae097412d8077037a227c33c86810ba6189c7d481f513ba278c4f58b79181a2f6c5df82eb0892032c01e8bd11f7e05445d549eb8d6e1ae422f82ef170a2d0c5c08449142a16e41ac8ac893c7412435889e113e630344f18bda93c31acc35889e113d527ce35885b918322d444f1c44913c618c44f249e193e610744f049dd80ee2e2c61790751ede307c0768a12913f189c7d48b0290ff19e427586810ba6189c7d486b50d620a1c12d8029004a095c12e9049207a1aec35c86850d6e277422f8b0301c205240608309027a05040a2854b035a2d7443f874d145630345ee8bdb175615b444f844906b528ae1748bf5175e2fe45fd85b90ada)))) (q (q (q (ReplayFast.packedGroup 6 0x107c0f181c1025202bc0618627015504a60b281db1e6a1a1433c83110dda245c20f8439029e155c031841d00e60f8c79a8377211601e40f181c109d61c04382880f10161e8438d862703a619240c1812901d22d945b58b6d16de158424680d316bd19260e08f3506ee1acc35a817f1fe2039c177812b17ba134c5ef46279e6a0ddc35986b51ea206040c180e7025113ae03c84eb01563fbc5f6412983821c04382880f10161cd438d812905de2f3c5d58fdb0db1078e79a8b7516f606dc069837901561c04407873503d2078c5c3856303062e240e98f5088731bb448b841f00f2422c79a837700de1acc35a8b2d165e3f445928b2905de07041bc80ab0e021c14407880b0e6a1c6c20d8b2301e23f7c0bf441b81d204a20edd02f02ca1acc35a81db038e060401486b10d6a26a21bdc4390dd90dae20d885883b705940ed806f166219e435d86b90d661ac435a9049050e096c014817f035e053c355435b8da607a21a6c36b0dd9076e0b28f350d0a19e4188834d0aae0dec3a380e100c6245c35d86b90d661ac435a807307c64014824828704b60974014817f035e053c15a865501c2018c35c86b70cd2117c45581db06b5155e023855686b72ed46138bf706b63f341ba89d28aaf1aec35c86b30d6a40721bdc28d02ca3cd4342867906220d3448b86bb0d721acc35b86b10d6a412412d845f005205fc0d7814f0dda155c1b5c41d06f6106c1b5455786b6189a0edc07903b512067fe8154887310741b5441b85d60bbc5e8436b8872271a0edc1db0dda0ddc20f841d06f60704055836b0e0200144078adf0f42123c5aa437b96f22dd45be837505d2271a1bbc05d00be2de21b5c0ab0e021c14407880b0f421c6c247812905de2f6a1a6c9171e6a01bc35986b10d6a2cb459a8b29164a017c1408079036e0bbc1a68b3f08e6401481e9049050e096c12e8b2b164200a4063803d15be0dac20e81d313da1b2459d434d80f2017c03786b10d6a0a3459b871308ce02ac382880b0e920d347d38236869b0a3403786b10b62192c3328b3d0b6e2cca0b2d02f02c90c260e480c0854b00b41e6425795ee1b3c532422b81c20a2415a41db83b62edc0658b4683b703540638b5482cb1a1433c86b7069a05945cb8b9d1726076c12b8ba70cda08ac1848b9506e6155a12bcb93173e01bc5938b9100be01e45cb908b04ae1e340e0814516e5095e0378b270e0a202c3a4815117222e5c5ca82e905264042115c06f02a22c9a0edc165173a0d345cb908b17262e341bc822b03b62e9c5c986810cf21adc3368683173d076e5cb8b9103b6034c0db805f00f202ac382880b0f0e095c06981b700be0de435886b5054a0974752425788fe1acc35886550c9e192405d85b10aba0ddc5cd422b869a05945cb8b9121162e4c5c680d3173a01e40db805f17462ea40558701101e1cd41bc8ba3171a034c42d8b9e82cb0d3403786b700ee08ac5988c0517a62f9c02f827b04ae0dec603866d02ca1e3420d870509022fca0b2cc0f17a61a0433c85d3180628cc2dc816514590dee5e98be704f6017c0378b3100ee1b141bd81bb0db50dee359847f039a15642af8c0701ae119c0378b3101be1e343808705101e202c3d0878706f63cac24881ef04ba112432d46c597ce2f4c20d86c517e51b6e0a28b7e8d8b302c511806f166209ec02f8077180e2284382848190161c6c0a28b7f01da0bb4094441b80de0544598425784560d346028077176206cc12b900909022f9c5d880d317a6017c13d8c0f0d621ad4603865d16c602ec05f841a8903301460584fd1816303c5d88be70d721acc35b866d180e15d42b3865d15e9095e24082568c6b018c31a465b9f762d3a31ac04900e5120623f806f1662018c35b86b1083602ec05786530c9e19c44db870888371ae4359878286f7119c23f86b30d6219543278649017616c42ae8c0306ef132c7d1425797622f9c60584fd0d721acc60385750ace0e0c532422b80ee0d3403781bd2116106c12b822b166a2f645f58c271842017c23680d701561c14405871b028a05445c1835b206d08ae20d834d0d6e095c33686850cf208ac1bb848106120dec2abc6350cba155c5ed46358d6a2834546835913ad155e505865d0c4a2fe417489d88903095c0378fd900ee06f41a6908b0836095c35b866d045611cc1bb863502a201bc34286790d6a2cdc32e814706222c9417789c1069e27e21bbc6850cf22f3c2ab830917ca0ba41bb86c4887312041a789e48457422c0de80770d621ad45f88be3185e017c23380d701561c14405874908721d345ff8373045629a4117463582a201bc5968f7f166e017c055865d1e51155e0378151165d10e60378151167d095e20d834d211606f403b86850cf21ac435a85570176095c5ec8beb184e2ed402f837901a61bec61281d706222e0c50582ef13b218d43128b5a84af155c05d834d08361a1433c86b10d6a10e40eb831104ae196c5d58bbd16ea0bbc47486c48cb70974342867906221bb484581bd00ee1b6c1bc80d31416107c38e870716f2017432d82a48e3b2f8c383c05f1e591b6e342867906222f3c5f8905306fa1b1221cc34d00de10e44418b2e8aaf0d3420d908b037a01dc359855717b22fac6138bb500be0de406986fb184a1c742ac86db0e761fec38387708e3b119439246fb976a309c0de80770d66) (ReplayFast.packedGroup 6 0x3b125afc49d09852d761df85ac840b081480645f98c4a17e25adc7af0ed12d662c2860896af148c5aac1730a292d4e2c4802e96a31f143d784b6969f16242c3802e969b0aa478c4b4b867a1b0a0c7c107031d2d262c285a8864f0af41934b4783f60952430c57f0bf5211e42386cf10c1140e24c8502968b0a4419b90069687017c3c58faf1e763ecc007823088e701e4239822c967f00741104b3d8a42146259dc05101212ce621f8443071e3afa59bcfcb0f092cd602e84d90f823b440984b339efa1bd2598c039019e100c0364b2f8b161822596c529035d2cae01c83eb16530f74593cbc700d92c9602280909647153c25285129643073c07b817893bb01fc4ee81e4960b0384581c04b1d6d2bfe0e082ef1f1d2bd607881c7032605e256fc4050bb52ae60bc817d01fe144a534c6bf0cd128ce29686c284e709cc3614a3184de0ab2516c34305b928ae7a18230944706843614a218f8a13fa50ec1f706ae3d0c1174a1985ea0dba50ac46b0459284e81c808094173df47a949f98b0a169a4fbc28d05590c260328308938307644e049f3893a3c524f5c56d091927961c383da93c71904060474f8e761d3a4f0c0ef0279277e0f2808113bb3f2c39b49d78fe60f2a4eac231002e0f724e3c47f1021270614c8d54937f1c4437c49b79e7e042a4d8c12902d10c8615e8320935319542f8496f889a02024a2c03300d5250e0168226925f15b40f2491782563d2411b401982563b3c00c48f3816202bc1b748e98f8e3a6a455c02d07912286116870b0dd2413445d4883880e41da0fec1fd044921fe2b184d303ca40ac095485b82563df4386485989b204c241dc22d1ea520561169072902712cc085481185321942407cfe300d91fb606784070fd92036370875890170e1c1ee48099fd21e92403c7a10919200e0d0808e90030a641b747ff8b4a0f2a3bac7750ced1ff607681b30df21bd47c581291f1e059c173831f06cd0c3e03f830f0df10a8615186d305411fee0d081a30d851fde29381f28fe70e4c1c8868c84eb013c13a845b01251fbe0358f450dd91fb632e846d091d0c3e7f1806a860f0c1c33f830e8fd73eac1ee442180ce10823f3c47910751f7e03a8ade8fbb017c40947d980be24ba372c0610dc91f5e06890708fab11ac4fb47d384fa417a3e4c28114611f062388fa08f7f01d481d47bd8baa3b5a3dcc6b51db5106e0da841a8f6706d45f047ab88d242023cec07521091e6e2038c8c80d7016c035406d80b601b20b3c07702cd08be02f822e810701d4041408780ea021a0b4c07702d105ae03b816a87bb01841ee407f80ea01fa212c07908490f6e03083da87c301841f043df80c20f7a119c05f046508de02f82368463017c118423580be08d2098c05d026104ae02e812a825b0174096412f80ba04ba211c0790845020603a8080810b01d4042442780f2109a3cac80d100d1e3e40687e68f1b20343ee46dd90161b723c3c80b0fd51e0e40587bc8e87202c3a1471190161c42116c80f04591b5e40786d68f03203c3fb4777901e1e3a3b7c7770edd1d863bb87608e671ddc399477b8fb21f223bac7d90f711dc63ec87b28ecb1f643ce47318fb21cc23a6c8010fe51d26400879a8e8b20043ef46e1902a1b823a0c8150fdd1cee3ba87fe8e4b1dd43eb47238eea1f0238ec7750f551c6e3ba87808e2f1f543fe47138faa1fb2384c7d50e891c1e3fd87d28e0b1fec3df47038ff61d92380c7fb0e751bee408877a8def20443a04677901219da370c8030ced006637080188dbb1b7400c46d78dae0062376c0ed00ba3dca20fc1b3083d1b7e033901e8db71a7435546c580ae3ada11cc067047109060338240847b019c11e423b80ce08ea11fc067047d0ce635a83388a2b1acc28a45178d66145a28cc6b30a31144e3598512827b019409e46098d621822039c06300e5146e359851a8d7706f45b846838d363bca32dc0671d39192e0378b3e8c9301bc59c462780de2cda2abc06f166513ae0378b22890301bc590443980de2cc220fc07701d606140b3437b8c1e1b0a1bbc0cf1fc1069e3058670834b069c36081a486d71a74354434d839a15720f1c5590ab6129428c41db83760bb47a341658eea1e52094c80f0e4502ae81786850cf2059479a80ab0616076c0948b8317d630145fb837306222f62094d02f069a2f4c055834d17e605940ae901305da1acc0f181c71ee21a1433c8f350616245c09488f3083a23b21a6d02f02ca1a1433c8f3501560c2c48b81e3038e3dc435c86b706d6117c1bd41e382ca076c05581e30d0a19e479a830b02ba404c5d88bf317ce0dfc36f831185da23aa0f1c1650156078c34286791e6a0c2c48b902f0699078e0b280ab1e6a1204094c6b90d6e117a055c1db02ca01bc0558151166a2cc403c81c71ea2064c0c18f711e6a01bc5978b251fce2c84591827d00ba070401d896f00fe1bdc40887030f1a2cda055d02f03b6059479a815d00de0ddc0559013166230145e98bb117ce06d40a7807901a609ec5b380e9181204a47a881d3181641542698956825330245d88bd304f606d41bb8183180e034c03c878d0ada3d5438040ab82ca3cd41bb81db00de02ac59a8bd917d63fcc5da8b83029e0bbc069837916d2106c38b8c23101e1cd40f4856d184102ae0b28f350d0a19e418881db0dda422c48b837700f2)) (q (ReplayFast.packedGroup 6 0x30ec136808e9eff00ec0c4810a8343018c0328c4b01d2060c0d0810b007630ea0b3c063016e02d47bb8c5506da1afc0318065189603a42ab80ad00360c7c19e8d97187600ec0c4816702161c443934f77816a008c7bb4f7980c6019462580b5004607040dd8c7718aa3dde0cb832b02f13dd67ae80630aae040c05c80b50d863ca45b4855c9ebb009c00d85251eb93d660318065189606d4074806718c602dc05a80591eb2079439c87371f163dac20d8aff05ce31dc1b3831f0656107c62a4f5980c6062c61d80b5015a018c011801b030606147ac808e93bf062c4ef49bf8076031c4df4f738d0e131a75ac6671d691b9e12f808284e702dc05682730559124637384909ee302d40118181067e05ea7b7c0cf04f608b44ab86e9000a01aa7b2c0630c921b0a7b0c0631eb61ef47b083ed19293d6e1fa8f5a9ec3018c3de8c9a9eb70fc41fb8e96988b0f8c62288491eb63d941f883eb07ea3dbc7b08e7a9edf3d6c7b283f507e231144248f631ca53d9662288491eb60f8c7b78401080e39cc7b28e489edf0f8c7258e8707fa3d9473a4f5b909231141f180631eb63dbc6448c8707f23d9463e4f6f9eb6018c1f18f6f19220f947b28c809edf3d6c03183e307da0f9c63f8f659ec23d8e0a685789ec3009c00d84bf1ebb149c1e34f5b80c631bc63983ed18e13d6662a833d02f13d5e0da81e89e53009c00d83cb0c320f1a70cc0671c363ca470c4df39bea101c6f9440b8816101c2048e8e88173a1c2058e8a988b3d5c0318c451a8e101c6a44f579eae0fd41f88d4e9eaf018c62483ed188d3d563c48faf1d9e3ecc006812a9ea70a0484745d18b7238722e6c5d10cf617326ccc52b16bd1ffe013801b0ffd26fe0c589be999333246cc818919a533260c5818519913d4621886089e9f0bbc1408b9a98a3187404684629883009c00d86150c260f2261fc38b08452f960dd8be498730dbc63d4c37986e310461a8187187d30de61b8c390312314261bc18b030a30da7a6c20d0b3926fe04089bf02153d2e2be84da9653005c0038b289e87160426d4f378c26169a79ac57d0b2d2cde59b80809e63018c64c83f11d193cae34f831b0d552cae1c38b2a9e53019c03183ed080e318a792c0b500ca363474382ef0b7239ac4008e989e431274273485f8b7220b2427c69f0d55210642786cf10812126790885f0daa2122790c6cd0d9e21125cbc345172d3c6619d86c29dfb09841564ef38a461b0a5b9cc0520191dd65b982dc89b71a543ba84da91771bbc3c483f111753b6e13d87dc8dcb1b941184ed784b609541648ed5867a0ce2762c38707ce0f6a75bc28304613ace246880f901e1e92753c0b30162194a752c4551d3b0e3c21d4e3f81d606240b4450f8a1e060270bc373054d365e04780931ad70cfc7534d5589fa05aa690c1bb01da04c268cc0db032a023a253c4a71a030e5c3464cd181b201ca300c47d0c020e5c21e4cc79a42349426a8d00991b1a943464c33874630c62bf85969763072c5d84c2f8d7e1af40d581a9009a024a230c43108c130b62eb857d0b2e113c3b287e096f316a42d3805716f12dfe2bf8b7f0be930ae1d683bd005d30a60c88efd0971309e028809696eb2dd43f14c258d36179c3564a2b945601b2611ce3f1afe0bb470b4c21890e0e7c73e4c1f8cee30763b884b498371dc433b4c198c261b0a60bc52f08bd30560ee818c9807300c3af4c138e8a1d72608c2bb05ad303e2928b5e981b345c0c38ca4981715fc2cc45f78afe17da604c49d0d3a139a603c2d7180b1d843da4bfb8bd21aa22dfc5bf0d192fe65fd8bf91a3206246684bfb97f6365a601c771096d2ffe6d68dd1030e33ca3cec03300da40e43ce4bfd831606146654bfb9a1e062c6634bf9830a061c6564bf78312335a5fac28f17e7080411d4bf19e8a3e3a5f7c28917d124e60288092925b24e449683a1123d2fb61038beb84121a325f4c1f9047517861c8849d079a17841e34be78b720f7a5f2c0ed12ad2f8e03c847104592f8614081c51f65083e0fb820e97bf04741724bdd81ba09940494bdb83a20cdc0bc4bd981c6072c0604bd781c62f560e680c097a70a1c1308bcf83f6094a5e6c4a516a92f2e2bf859a9793015c4eb4bc58892111c6574b27964e0f6a5e1c0db19692f0623483f1164e0f7a5dfc033089202025dec3f107bd2ee627e842282cf06ec0768166976f1bf42474bb581a2119c4ab48138086204a5d8c29101812ebe068840700d91c3e20084b30e1e01b25d6c0e901da3282387c70f02152eae07e818092af01744ab4ba981d206240dd81671ec604aa5d3c057005d2e962c686a30d192e8e05980b10c9d2e8623b85b307b92e7e32e82a6973b073c07b813c973706d47c6812e97330cdc77443198d3e0c6435542b781ba024a157c2b701620aba5cbc52f011a06ba1b8c28b06e12e5629285789727382c1758d6a9723125c27684b6971f14a42b94b8d82320b7a5c5c69f0bd21ab25c4c4a50a292e1e0788178970b0a441b74b83893e13025c0c60b0d852dfe2cb8b7d8f1a1fc21e7c6130ce10f161e28021079d2dee028845516f30e3c1e34b778d5219ec2d44b498bd22d225bac76105a92dce34485ac96e3151c2b84b6f863a1aaa5b6c5e90b4e2dae33d86a896d3147c24f84c296cf127c2634b658bd6169a262c49d09892d8e0718571039a) (ReplayFast.packedGroup 6 0x2f362918bcc9693184c5a4441b80ba106a5acc60d16b1143e0e9850e8e8717043a14c65808a334262acc4518a9318e12a8293050e19ba5aac43f087a00b41ca8b5504b1315e2dc86e498ab024c627c01f0042313621e80bf04a9312e35e8570988b02c40598255005a10f2620c47f1ff130f60fc8238987719f43544c39851208fa594c029003a089a401c0db100508ce594823297ef1a242e74ba98b0a18342d44b25819e1b9257fc6e900d92b26161833b06712a6e4f0815a944711f414986050c991b9659486e4943b11fc0ec855893bf014c09249a9874a2f2a013c02717ee36724c9c52509851ef607185768817102c3de489981c20ad2438c2610f711e6e2058c950f36326a433c9931536041c44c440b9eb6102a432c3a510bf0e8c48e485b95660e84564430f80660c3a287c0ff0a1d21567a4812e90a70364592485184c2169441fc1fb044920f624f85148fbf032c23687de8b1f163c017482f8712111c211482b84023b9a413c28105d21f62187c0c5061d2076066806a903711ec28885588b23183c2c8842f0c1120664328871041a219a3ffc065060a0bf4101868d072e00ba3fbc1d506dd1d0e33d86810d0e080c37bc289047513a613e80d70cc213a2371c051011d192603b806109a206fc7c08ec4808316e475b401b80ca010400d864907ea0fc46c6464980ca018c62783ed1899155e29781ae88b7062c40d42118df21d0c1084403893212d21bbc03b13bd09ce0fb8eda834313ec2aa410d8a2205ea037c2210b5901661738b4480373114074804102060f8c033806500c6006c1fa803507d60fc44248f611c3a39ec7ae815303de016471a80cf06ee09ec37486eb1eda3cfc0868df9143a07dc1738f250461016603780b7016a008c75a82730d863bc467e833d02f236c40c48818804f062c0c28ccc80372124020805907ce0fb40318c7f1ec2311426a810307c620a4033806318ca02e405b80270036303c1e585e90bbe194442f8c9680b33114081806500c6054c0208c4507c6018c7b08c9107ca11a4640840310923d7422d864900b207042ab8c7a80b303a403180591f1e1b8c38c807500f2000c79f8c3d191e11540d0464980c6192405b80cb01ae30f46358eb504e5155e1f18063008232441f28c8110923d746228103017202d40e181bb1e62315c7bb8f651e522da45af855c88b7018c0338c67016e02d417382ef1871100e033806318ce02dc13d828318d6413c64e42758386065e26c812a8083065c0208c4504ea100c71984071c61100e1f18403032e3114020803500c6155c05680270036033c40e80e90fee102c70c827b06ee1ba437586f11eda3cfc37b8757021a37cc0fb82310b62068422c845b0ffe0f2c2ca821104ba288c04747ff834202b400d84af077e042c0c1808f04ba26a415141a1815a009c00d8091078e060c0d047f78816207407480cf006a0f8c70c83770dd21bac7be8fcb1e7e1bdc0868df30fee33e42038cfa8fef07dc013801b0fee097c22282110b2a0f223fbc0250102020c0c486e704ba1fdc5cc8d9e821b006c01287ff0b4a089c25782d3021920760328d89080e361a40dc25f00fd1fde0328d611bda03a457f44038fee0102159c3a309de39d213ac27507c602dc75a82b310360ff42018e8a903739cc2048e78856702dc056802700363104159861d0c360f2213ac10304ea102c05b904f07c602e4013801b0fee0f1c1e48b690b3e10ec304882f104e20ac20e8e83080e3a123fbc7f7080e100473947f79cea0ff4743427580c6155c05b82750d86098c7784275816a02b429787f6834312bc0854197834231120b3c52108bd010662281670081021e0c580c7010101060318c8900c60f8c05a80ad004e006c02084af096631f41e3819703421fdc04341a180c6019478840879e52018c2ab86c300c602d40118f79010e31541988178810f018c0328c4b01d204ac38c8f3f1f96009c00d83c7088a02b47c180e900762ea40c4808702120c7c12e82d3068d065e1f18041095e009c00d8063096631f41e384451e5213cc0328c4b01d2040c05b81830a5e068461d803b04ea065c62a81ad03760d1409587191f960204064885084eb018c61d810318b206bc0638f58832f018c2ab81970d8506861f1802700360f1c2978f2900ce018c63180651896155c5bd808d190a321c03c846704e631a413d80d712ae06d40dd8c591a323152020c06300ca040c05a80230342216c61d804118aa05ec0ca81528083018c08181a110b630ec2ab80ad00360104048808f0c3a09d440d881d10aa058c5a5883e903b18746cc885302c62d2c41e481b80c6116464383f918f909d640e8d99103501060318065189603a40dd812b0e323cfc42d8c3b0206060c0858043008231f462f827502a51fee2968b5e84eb02b413a80630aae1fea42dc06300ca312c0748d9718aa06ec42d8f7e9b2f00ec0318065189603a40338c63016a008c0bd81810306042c3868f7d15fe0cdc63b48519de231a20d0c06516d2214427185471091059e622806300ca312c074806718c6155c08183e3016a02b401380230036132c4248c871912134c27783f9191631f47ae85791eea1afc0b38c7715fe1c6479f81a11f0a31547b8817916d2144419e8d971a960f1a7c2c06300ca312c074806718c62bfc38c8f3f034202b400d8f7f1f07))) (q (q (ReplayFast.packedGroup 6 0x21843f887f50f5e1d942b58593116e1b3c44745938d06041c20c8a5710c21fc43ad82490b26091448883658d9e32744f74245849209141648ed706ca2b4a2c9c3970b2515ae36a86cd112e292c08383a5097615ac2274b0f8bd219c41308b078b5218043344ad58b0617742d44acf8a3a192a53fc4ad02ee1452536c487185929562f18ad4946b0e9453f499f9cd639941f28e609187148c6b0476d94de3a6c531464b8d6a2d2a2fdc0b30885120634c899e864f18c4567426d817a0dba131c38f0981090e13682630a5e0d1404683270c961aec0c081ab03de29dc6348242864f14bc1a286b50d85098e1318a5504c617ec20c876d09021b4c3658a6f112e0c9c507448189021b3c5068a6d064e2252240c8c3160e0c9c51a42638bf6098c24087551499120624085d5083217bc3aa8a6594ae29d419087df92461d1e36a89068bf717ec19e86b51d4629322fdc33d0d6a17ec361852714ed17ee19e82450e8e17ec3aac5270ae117ee53a84190eaa1f7c36786d515ee2ba445b8499020e1a0c58785810d2a17ec3f887af0f2a12dc15d84ef13de2ab434f8eee8fbf346424b87df14f2299429e84ff0f8e1d343418a518bfa29ca3efc6cd112e29bc0838b188eab1e6c09c84e28e8f1ad47518b5a8d7700a4015825b017e110a325c0bb017a1d52121c08d068a14bc36184810bde192c05f8243088640c4348c021044d192e12d801f005a0f2c62844eb8b021a44528432782c6140c77b832689033fd433444398ee21f82131c263017e0a1c6f6426396fa17ac810844504ba096c00f8029005a08240fd8125088616b405980bd08fa114c22a80730cda098c361836d09d6189c3258fa90e8e10e424086bb00761f7a5becb7d04b602fc2218ccd872e0e3c2d34c698bd22df412d8c1b850e38725bec20903f616a256dc4990b021a442fe87f10fea1e543bd82b915b6140a58ec1cf01ee05ea58cce9b1dea2e4256dc15d1da92b3e29e8ace95b31a742704ad58d36172a569c6b50d1a3b5434f836e959f0f5c7484a9b8eb60b6a47ec919062a23f2546c31511fd25ce4bf835312e52a2e35a869b0ba61a3416486de951300bc1688a1989521a323cdc69d0d56138c270868b1d3e286476a43218afe0c84619440b88161e6a542c8e114ff15fc190859694e311f4336426d8d661484754826c94c32a6c0ac4a5794ae1b3c36a8b0c94af2a043668a7086432df42fd426d9b2e0c841368a5594aa29643658a5694ab1b3c3698ada94a3267c2fe4a4d949a1b3c36a8ad4949b29443668a588d8f29343678ace864b2b643678a5486430c946cb90210a42145425686870cfa12545c48429085a1acc20c8a8918d209b46668a7f15a62a2c0fd85ad07360edc2e9825d0d862a3436786cb148628345308321150a13bc15e86c71e852a365468b1d0da629145438b191d792c7651a8ab7163a2c6615e8ee10b021a5460d4a8d94c61b4c57745fd8b0218c42fe4a7f84ba1b0c53f86d30d9e28d45778b19057a174c2bf8b1d0bf61a544cf4a7f951a1b2c5068a6114fe0af4349857f0f2a1fc42fd4a8d95023af4531857f057a17ec2e987f1150e1a543ca4a7794ee1b4c36a8e8294ef2a3436686cb14ed2a3654686d114f1346653186cd14b931a63b6826d8a4210a421686b30d86098c1368c6896b738c44d186cf130d0c865068a4306422d6c7704b1f87463b824d0c6d30daa26824c6c9870da22632544cd970a4210a421686b30d8609b41318c6915121b3c58f4a89a0462a2253aca750d9e4062545c25b016e00ba53aca8b14e931a66f684630cda31a414983cb003e096a64ec31518212c4e02b846295171b345454ad3878608742d649ab8bd60edc2094325864a14842b8499f8f2a1fc23b6c76d0d961b4c4c7476d93561b3c4c6476b852619b22fcc1c701810c9668c8c9d02ba148421486b30832365c6ce8e171aaa37cc75986c304c60c946f6899f1d6a0c9c3b4876b0eda1d6c3a6873115a617e47424ad3857a22d45698b1314ee041c1a782d7031a0dfc6984eb5944e1b3c502499f96221b3c53a432592f6261c4cf841913460d3c192876b0e9a17e46f689a09d67385c35985210d86098c2908429085a118c1e58c691d061b2c742c6d314f13a0e58986cf14ed2e6e02e8b9a9a33365c70b8d189c631b54366898e9c3b0a4c3354e198da21b3436a8a8c9c2f007c00e825b017605e26cec0b1015e096c01481789a33148421486b31b3a1b0c1318d189be703c40924d199a3237b633686710526367e2ee86529b3b327429084630d661b0c1318429085a0f2c68c8c6998d219b42f290689b2f14846b0c6b3169532762908c9c9a33333468c4d5585222f6c0e880230181346636686d10daa19b45464cd18d661b0a666c2930c9d3276359826d0d85326e0e381f2992f034475949dd818e277243fc1b910fd192623a864888b7034c22d4377818e0dda45dc0d11175325613e8e16985b0e846164b9f81ae2e7a5f0c05f17c1323e06681e4978303445e04b3583862cd2373c03d0dcd32160df8d5488c314842304b8f83de2e3a107c037041d2f9e23b8be692df032c4b74bd985162f62634c6150ce11f5606a87d48fa7034c3e947c180c21f023dfc0330f7d214602b8850905f119c417481b83a6206a633c1d302192e361a18b8c810f00ec0434c518a5e3142400c1d91001) (ReplayFast.packedGroup 6 0x14dc61046e195f22bcc55e8afd14da2a8a2facb1716222b2c58d8a6d1569166603e86b50b3217d4293864b040d17d603e8599048a1ad420c843f08fa2d2c10386690baa192c294888d146a1ee22ccc24500fa106437085e5048634042b588af0afe166431085f50fe21fd43d7877b0eca1b344474765916e22b43b28e9b0bde0dac4544599915e15fc3348f070baa20642cc87e10ee21d9436688b08ecb22dc456889d093213cc1d184b48dc301f420c843f08fa2d2c33485ef0dc11d8657b8abf154a29b458046e18cd2175453246df88fa2d2a2f2c6b51ad50b664d189a5132e269c5368994848b0b64122807d0d6a29d4103c989040e10fa16cc07d048610fc23e8b4b00fa060c1218441005610fc05f80bd08fa05ec1cb8395048a19a4569879b14aa17bc15c89590d9e29ac53e8a4114be2a0c24c84ef0a7a3d2a122c24500fa0b642b5cb0f1312110a16cc6df048a15ac083807d0d6a106437086cf0d9a081c52b895d041a179416c8d5505761a7c4e746e18dbe09142b5807d0d6a060c4c48443005a00ac0108229024a081c0838a570dc208346938d230aca2532370c9610daa25aa36fc24500fa0c864c4843e848b15ac0c1807d0832090c21f8441017e02f423e8a71005a00ac0108395072e0e3c334817b024a175413085ad048a1b3c569879b151617bc15c83330dbe0c8451c8a3f092e13aa36fca6715b629ea122c183087e02fc220802b017a17540bd838f072e0e54016847d020e10643cd8245151617bc36f886106421fc44ed879914891b7e5638aeb162a2ac41eb839f1a7d15ae03e86b50ad6090c5ad82079312081a2b5c07d083210fc23e86690baa26042f488c3074a2a12284c47d0cd1081e2218b390a4e15d43618021100501f6103807d06c912de18986ae86cb312c526407d840e185430b8419096e0d9444986150d7a262c284856b00fa2b2c3678a488ad7184c58b86cd18962c2a284c61712bd0d9610386170c2a12dc20c83650a121b843b0820d074a26a436f87e10eca1dc42b586cf0d9a312c447456b8c2a312c2b588b6908b17bc35747b991721b3c448476b980e12ea3b0c2070c261af458c46e1840e1b8436786cd0c2a312c52346e18c2a312c56186d514951b7e08387e31795164e2c987e08a13081c1b286170c2a12dc34186130c2e106436f86e10ec221dc28488788ec3185c35e8419020e1d84366876b0fb61d042fe857112d11dae1d2857f0c2e165c2ea876b0fe217f4468476b8eb61ebc25c86750d5e0c4c16b47618c2e258430b86bd0daa31a2370c6150c2e25943668c4b12c51b7e309861712da1b3462589668cef007c36f45098bfa1fc43c68b7c896f1af40ff4365840e312c5ad432f8b5e16a41e18b52840f081c3b585210ae2293216ac2bb05a90b6e60982da840f1dac29084290a12081c197802509ca15d41b284b68b0741443384025867e148421481730a2a1a1c34587b9067216b4148845504aa06ac6228025176115ee34487b8865f1dac2908571065d12de2f48b4b13ee19c21b2c0b101c619c46cf866c865f1ad4284876b0a4229fc1038183135610b420c8b5b14ea1b0c08385e906ca19dc3668845096e129434e8b890d5a0cbc189868d0b12160c0178a73078617f42d787f104162a6a25bc6cd147a17a468c8b8b092e1a4c27789cf096e0aec3d687b50dc21d842bd467786ca17a45ad810706d629e42f48d191716125c5c889d90f6a1dc415d86990ec219dc2bdc2d90af6082c2d443658bd22d6c1b586cf0daa2ab40838ae91716125c2778c0306c92e2e18d8b8a97f71a745fd49ab876e118c7fb89aa840f1dac2908207193a15c4272cd0109ca223a680c6cf0daa22da458c57f0baa178c2cc88b10fb61d042fe4c9d8d6a313e19f86c2988b02240f681aa840f1dac1038c44982b1cc460a4c458a4215c453a42078a121dac62285210832313c1038c9d1a0208342b881070832179416c82bb13b21b344e74c9d8d9e1b54634820d0ae21b54367857f020e0d943ae87450e9a2f2c2fa83a30c423c1c55642078afe041c20c8c9d1a02083434f8d550eba1d143a682070b3117962bf875d0e9a17d4310874517960e8c69886cd0bfa29cc2f28a3c9aab405c16d4d3194f215fc3ae875f0e8a1dc42cc8b910baa0dac68c4d018d6a0c7c3618ebd0d9a15c44ae4c9d8d9e1b542b8894c98d315c44b54c4f8a422c62626c5e30d593116290857116b517962f2866896eb0aec18a82d4914708342be82bb062a2dd42cd47998eb6327203ec3a500fa1e62219c57f0e8a1d34219489391821b3c449488d91461b3c4464c2d8a3a1b0a5aac3951a012d2e2f48668963315c452b479f836a255a3ccc10708a21e643cf87af0e6612e40c7849502ba1452587c02d00422c3a4c4c0bf01662d2a4c0c9970d9e2602461c9890d9e2692219c597040f230c2fa41ff9632313c62a882b16aa0cfc0b981ab017e02f421981ff0a2a06b477682070cfa04fc0a6830d06dd22ce36688b296fb20644d448af91721b34457499d934a1b344ce476b8a1231145be843d005a0954143876a96fb02fc5a5c2ad14e12c66014802b18992c3e1cb838f00dd2b3e02780908fc71f843f187610ee20b6433a84b8918718842ea86688b271dc425d45098a122b3c52645099b2e230c19e86b50d862b3c284850b161e29d420c8b5b14ae)) (q (ReplayFast.packedGroup 6 0x4641724893869e0d4c4da48919c7a389c1bc8dca911b0dcc1ba8dc490f327fc1ac89c881e703cc07a868c90ef184435886c28b9f1a6c2e74849839a156a40cc5230a2520364738a8d1235200e25685148f8f0a3415a47c58a521b0a3dcc28705611e5612f830e8e9b14a42bc46c78296104233ac47d117d187e24c849714b5167655b86cf1485166e294901a8b3302cc2ae458f8a5a130a2c6c1fb1e1915fe2c6858e8ad700b4112454f8cea1402227c61508c50ffe814848c84af1f0c3f842438c2a17920ffc69b189905ce0b98ae883c7301425c41738d962b9a08bc20d11a900960128a57004a0ffc2a78f0b02e6045c53a8a7704ae2d6c2c0869303c614b412141e38ad629dc53a8a4d078a12641d2841d17961f6c3e184ff0a6601f41d2841d044637c20b9cf0b0a9e0ffc012833f0d6a05cc29686c30c3e07fc53a856b04ae154c5ad841d00fa088c0f1842d8d9e25320f1ca5d14f217d429e8df682e73c2c2a783ff03fe29d4526856b04ae126420e8f2b0afe2d6c12b81730d9e29744e7853d03c505ce0b98a7887ff009419f86b50d9a1b541ff852d0d8610b430f81ff14de292c53a8961083a3c2c4c7820d089e090e36d83130485113e36686d512c2263c1068a6f1a32154c29a807d044637da216c3ff0a5a0cfc35a842c87ff1b54366854f149a16647858a6f1496263c53a8a7712c2113c1d2841d0afe0834522859b0b020ffc3ed459983fe153e19f86b50a5e10b61b28a7683ff045c0ff41e38d8e28820b9caf712d615fc4f78ae91346083415d849b0d3220345ba4117979a212419f84a502e61a742cc82c90a9e148c2a886b503c6200c0588bcd0a9e0cfc25281730d3a16642918117087a139c01081a90126167208bc52302e60cfc216811705a11b1e15d86990f29160634e8eee848710cc5af839b0206090a1b2c6150d8507fe2918173067e160433e868b0902007c41581a903fe0d942ad84db01660c6c049830d0b3b04fc0d545998d6a2fac24041ff8a4605cc0ff85168b03148c0b9833f16ae14641b2879a822f045c04581ac88070e8c201448788f61552201c4030fe10b5610682d4887310e42ce4025804a0c9c2c0833f0d6a29d453b8a4d1832148c12b84990ad610742cc8f0b14ee17a4309833f0f72121a2ccc15d1d421f1c3a686830d8e25322b5ca470d9e2b0a167c315122100962c08a4d1e160c9c01286d50d9a29d453b8599149615ac20e844f148a1f1468c855309da14d4749406f8166156a012c33f02e61ee4291802506ca3cac26d868b0cfe0b3c28c847b087a156c010838f0352139c09f881900dd216e23f85548f8b17b41b547af9e7e1e12201c7c50f5e100a26dcb850671121e26d84870b51206619f83650d6a06ac61780b318aa078a401c36f1dd91fd623d843c804b05cc29180250a2d1ec63098b648e9307ec3b244b58c262b52243c0572085113e24c841d09e60e7c24384b5089e1d243d847f1893214020d4c1a9035a036c04947e1803e00b41e347b98d121624240479b88f6156a3ccc2d106711e3e3c78e6d0ada374a3c7c5630ac2373a3c6cdd11cd6159c73742d1859e0b44017477b80f22ed23b2c28704a91d861c7843c8bfb1ad416785890d191606296833f0d6a1b0c3098a768af7177c76144db8b4e15ec2d74433893a13021b2c0bb03b23bb2193c6190bc9009629181ff0c32009216cc38f0881098e24e8ad880fb01f4192826314e90ae630b864a84c701f4192807d08321dec3c7843f088211f41ca839706ca295456c876504c61af433485d50bde0b6419386cd0572252c2bf85fd0fe21e342cb83a112450c9e1b286690bde0b643b0894d0daa160442d8aed086623a216cc32715d62ac416c8b0d09e2136a131c77b00fa1e3c13184408b0329145368a4a864f1b345538ae116120c9c57844db95f62bac58a8ab113e22c3429a849b0b020aec26d478f8c2a14ac3c7844304c70e54131477b80fa127c28f877b04c610f423e83650f32091215ccabb15820ae454947998bde2da4357814f08291e3e32589888ef7185403e851f093e145435a83310d851db628f8b828d8f1b3c5284693841a233a2ddc3bf098113ae02680dd011d120676c833887ff1f0c3b643258a4a15c216dc40507fe0fcc73942b98d2615fc31885fd07ae175c3f8878f0b75091628f849f09822da41c780550791090e16d8bca840f147c24f805700a6131a03ec245064a090c15c824500fa1ad430a82071499090e15c861504850ae603e843f08fa0ae41b2c61316950ae603e843f08820e541cb802b048a0ae41b2898885731d9423e8a55017a02fc20c86170c9629342948ad902f62b4c36382b909021b3c5278a53093613aa240cad115ae279c24d857f090221823b2c6b505921a7c34646df8dbe30c2370c3a318661b7e60e87e08ad7184c2b545f5841a2322122c07d048a1854220843f0c2e02fc01682548b333e4457b43218bde103a122c07d06421ad410383210b320914325852911250c8603e83210ad6090c36f843e864301f42cc82450dc217d445985e5064117d620c88c10bca10fc220847d072e19a452a85ef0be91b8603e85990832090c21f8441016611f40108395072e0e3c3348a550bde01cc2fa86e10eca1dec3cc853d0a6e2b6457247999cfa39dc64183f1124d1dee1d283a3152d1d965858ac5155e) (ReplayFast.packedGroup 6 0x203c2494aa5a052123a546c95714ea298e00a83da94770c4c5468c22946f07ac2bb4a3189322d4427f49b9869e0d4c4dc4a1f8d9e22ba4f4c89d12b31b54366891a913b10b448847c586a6256231fc9e714360d2c52c461f943e27a41a58a628beb235c2fa8912896f1b3c4894245896e182c35886710cd2306c32086a90cfa1a745eb861f0c7e1b042bc8ec70ab602bc0e9851915b609145188ba88c7f1b0c5a585251d8d187e358860b191e1b0c60d86690c7e1abc354867d162a1a7434f867f18ae19042998801191a14743e2855d03a60ce430f86cf1566276c508889d154a0d2c0b18c451b5d187e52289c5146e27ec4458a3b06b20afc30f8c9582c63be2647c4b70c1619a43208c1b0ce22f5c62b86c10af21f7a646c7df18af182c3388c5708160384039804b191a0fcc1f483ef1cf532366468e7f07ce3a5a646c3e507da3a0262bc40b18ae3a2c305867101c232346348e78991b0fe47474c578c1619c42058c5719070384634c04b00e5315e16d8e7507f70fec7434c5596f20f12626c4530a0a2c3258cc01f005a0f2a25bc841096e006a013c0271631312e30e8eaa8d1319fc34485ca988b36a42db8da2981b30346864c33999e36540c48d168fd733243f54bf78cfe2fda618c55b0a3a1462617c18703c930867d783dc90bb1a6c35447c18f822174642432f8c320cba2d3c6190b4d307629583bf1ee629f2603c277208e3002601c02f02ee1e622c4c589042a29f25f5cecd132e014c5ae4be58ae21af43344bcd84ca3fda4a4c0e90259250e02b894307951a4e3498948976b03340364b9f9f16041c39c878e97232f1c55e4b8b9e7a165a5c4c1f7170709ec1184b7d9f96021a5bacf5f0ef12cde0658abd08922cda4b4c1c112d129ae0688a6a8aeb07ac2ba4b6594a219a25b1c67116c615e2558c04315612d76126825104492d5e1a28a3296a70e5428684429157007c45545bb8a5616ea528c47f14a10ce60e983388d4b12743524b4b8d66147c3614b3f8a3a14a40bd4a47808a291a59cc267055d2a1e4b3838f01551ede76f84970f6d28263328a228543097c0648fe90ea60a822d7c6190b5d274e5438a0906b2274a593c47718ad2c96062806c964706dc06a870a963714ac26447eb8fd632c258cccb71a2a061c68f47eb9a36061c6884211995e329c658847703ee0e1c1f387ea807b00f412f82110dcd2c5e01b806c962b08fc11d82f904052c46076812a961f11ec2888e9c9573074419b8ab8961b11ec74e4b0b8402171411d4b0989f605ea1c9c39307912c0638081e895fb135427a4a9b953607a257dc0fb02792bde00e8af695f30afc19148bd831622f257bc02b07912bce26a8e70925f24bc70282ef1c7124be17682eb1c251c6e38d86fe8f1f0354497478d8f1e1e32578c20115db0a3c11c4aeb96860f744f5c011002e1f722d5c3ed13d50e5e1cb85190a2a16ac572c38f0fe92b8635f867095b710c459e42a5820e3042114c057054a08a256cc467091d1ab634e86ac95af0b14017811105bd2b5619d82e2872f1a1c28a8519072e1fd2569c47b08751f3e2a081691ed61f3a568c05712d92b2e77b8500958f09ec592435d81ae0d72562c19b02f5290601a80eb030a03340b48a4100d92b0e0e184d312d12b0623a8ec4957f11a426a8ec4957b11bc1c583da957703ac0d98168956f158c0dc8c8e956b03dc633470f806a1c3a42cc1c310b12ac61c383e709660e9a20dc0871666106a41ec51f10792abe1778e3c954f0d2c75c4aa38c0a10f254dcfe500d92a4e03380651b0235942dc8d7a87730ee43d84a8d85d60ba46b64a8b85262fb476b42c1844e08941a082c12065116e01d845a917711a445d4a8584fe2e7a454c34311512a0e293857894fb18645ae46e781921b9a230c60f08c1200e2918802946b186c51a49978676265a3f3c2850fcd29ee02f8f4e94eb01747aa4a7384fa40543ab8c948fd716e43f5804094db06d44b44a6b87fa00e403647b391760fc476787b3002a00145934a6780ee2f92532c9b50049297e083900c94b70d043614a5380aa0f1a528c28d17ad160e2c18668949711c427e8c3e949319f433f8100948f03640494a4392da1462446c88d1c560dfc6e848198a462062520cf6b0dd528fe2e4868c9033206428c8b2303a6030251ec49f0946060251ac589042a16a2510c1c703011a96352813b09cd2866017816f0f3127de13b82a904b5276656481cb09b526d635a833f0f890ece1d984a1098d26be1a1811903da06ba19cc1d90671200e0b888029357129464649a98d8640d40d549a79bd633b412f8e2691a316142d488d1134b015c2d3496f807e25ba4d1c1fb04b1265e16182de931307440c0498180522cfa4b6c38f005d25ae095800d045925a6074812a919f03744674967a13202aa4b2c3950875166605785988f371e6c28c4963832a066c0ad49618532194a4afc4d917c9257621b8b5882db05b428a48bf8d4622fc3464959869e26ba4a5c03500d922ce47f89050696246a3a5c8b30e9623aa474c25911d22d62491c0fb0d1924063528a1891d3190c1294115822a00ba468c585208616a2162c2c5058e00ba45fc2cb117d233e753866c9187075c0ac48c18626056a2bac54d0ae922fe166802e9173194c33748b386a60d6448048b180be3dba457c6cd122122b60468c169153))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe1c23487a51f5e15941ee4295996a2c14657838705ce0a5468b80e1025a328c0da80630f260f9465983dd0f123b3c0978f8f09b22eb411582ad1972074c23d8b4c825b04b465d8cb505d632c2096c0df19620d7465e812d19521cee146904a825b1cec0968d00922f037c581423786f207a2009c1c100ba0bbc0078fb31fba3fa40098236801f003400789169b3f0a543a98ca69b3b06d40db8d97993e0bfc6564d958cc232d2491c2ff027a03e44914d81852a2d0401480fd1b021a3448086a10481360601482950b8e08ea646cf5f1efa196c17382ff025e327a32dc65b196216c42e283df07ee32ea425c46b109530a60ec8605186215725f0c5f304b525ae3d287a11f1625aa5a5c79319612cb62d885b70ca2199465d438d80c6038406042f5956a1444596833f1e5d07b665c853b19722a047af8ba701860f6c0f68011001232ac03682f705ea3f8c6538be1195907b609d8ba71ebe07b41898b4a83db07745e181ed03e20fc465b856109a2229c45d8ec507b61c141c68c2909e9230603480e311812f1e0db827d04592f165e39076974f32d42348cb097471fcc5d347939a4e03540ee838b00c2119c03c8063178a32a45858d810f261e947d981b1036e06e40da81b3195a32e464f8ca11746311465b4ba388ce195432e8cbd13822e8c2f9842709f62c747978a1d067e2cb25e2c0d50716119c03180e1160a2f146468cb91b2a06dc0da81b3195a327c6508cb7138216ac65e87a51f5e2af41ee84cb0b722e7417f8ca69b2b2c1465780e101aa0e2c030846700f236541ee8faf0f4a3ecc5598279106d36565828bc501c232dc06a838b00c2119c03c85ab0f461e843c8822d084a09e4319904b197932365828bc501aa119c2b3848d0f4a3ebc6464d819f5e2af46c0853b19713606233838b1f5e0f7455e84cb00c636040db81b5036632b464f8ca1173a0bfc65385b9197a270419b8f1a9b032c2c030807908ce035411687a107163ebc1ee85b101aa119c65b85ab188a2f1432a865d081a31a465e8d6d816202cc3284b0b84f209ec13f8ca7161632f26b0c3dd0b6e32ea646cabd0a77134465b43098a76124a096cc8d194e037c5818cb7195e0c2413d82ed196a2afc3c4878b1d9e3cec0968013045d32361ae8677997a17145fa435d8e76051464f867719521d4c6538cb708ee037c5818caf07ce3b143c48faf1d9e1e941ae8c3985ce2bc21aec063025e06c40e081c3195a32e414a80c1196a11ec646835c8cef1cec23b8b05195e32dc1f38ec50f121e2c7d78ecf1e761e940a88cab0cee329c14185b905da08dc009812c8cef2c1465780df1ac20b9c61c85e70ced358606f812f036202640e19095197211ec1158cb3196a19545594adf80c6300239dcd0109d3135465b43d981a201b2175c2eb196d0c260a88caa85d7037c693806308d201846b08011071632cc56f830908fa1cec2db83d9194e0a5c06081b1039a072c65c8cad0ac213a465482eb1ad71c8439184f88e77349c234873a95bf349c2348cbd0b662b7c39dc73b07bd2b7e32b85b315bd3596173812c9ac3349c6b08cbd0b662e8432b8adf8f161c4c56f4d619a4e11a418483db0e771354680430981be349c03184690f123ebc76787a51ac20bac654873b1aa90bae06f806302a20a345288bd9195603041848cb9195a071c64f8bad05d621626b0c7890e0a349c23f8cb909a2158427c4d5581ae1984249473b8ac232e40e68ff88acb16c45fa453b87e211dc3d5907f07be1594659853b0e7632e233bc67700e5353661e8ca49a63093403e8b5388f62d4a3eec6ed1941005e02f870b0fba059400b8426950b0b9c3fccb4519411d4e65a863d8cba0a0c2dc84771a4e01043a987f9150a1b3c31e40418b7211dc7d78fe907ba005c0204d2787da32da68dc0d7050634661f88b269a2f11a465a4d0d81ae32d2680c145193d33b62368cb49457000c0078a2a902b423c64f4557836207740da81b3193e328407b8511156a060419f85568e9f06c43a78cad037a07046508c9f0a222ad407b85e503011d3e23d860512c11cee234873b0ff21e047d787a107ba0d741c28017070e11143a78cae8e7709fc32e80d708d218e42f9881507ba3ebc3d284930abe206c65081bd037632b439d8c9e902b06c41c28ec90a2232840de81bb195a327c14a82ff06dd1d3e13f865d08d22c343fa85110be632840de81bb195a327c39d8ca70b7218e43a782308e770bfc5784565802209fc32e80d708d2018438588150e3a1cec24985650c72333e2d885b919932fd46534565888a0e2c65983850be61fd42b28cb88f0f197413f80d70b660fbc23487870f4a1fe424986cd0c791e1e32e85b307de1e1c2ed4c918f42035465b8c450caa2262640ccb707da32d25c3c149186a2a061fa8cb6945f05246554205840a3ae2514c329068a3ba22dfc5c30b7d281e2618f03170d27d64fa8c8107e239ea4fac3e507d632424f8c08f08c5274e4e98a2f069627d24e8c9f115020d2c51449bb937627441ac8a0693770d4c1a789ba937b274c1a9834f137928164e78359140905b6291816c912322344484c9d978a350a647cc8d1a9a112c65a4c8d889a111c6594c57836a13540974c4588d215b41f6849296a303a47ca4b4b80d2056a3cec0c50f392c56026812495b301540924ab3888e2b62407c0d1080e) (ReplayFast.packedGroup 6 0x2c5a133c0290471028e0508279005208e4658802b0046007405080a3197a40841688285195a0cdc17f8101095a0ca413f8ca910560984171827904ce32cc2218d311f71099e0158023003a02840518cbd20420b441428cad066e0bfc08084a9095a00a43148c9f05ce328413f8ca91056099c05280e708320c1465c85531a9632d431984e902631e14098463387c60f9476e8cae860b13f426c8b350c662b72051c0a104f2039c01480a308fe11f465a8cb1197232cc393824105ce349c1828c9f09b221643c2ced115790c1601480a104f21c9c1208b4101ee03ec18282ff15151c9e0518cb108fa32cc1c5847f197232d405080a901ce00ac00e8023168216c42e28cbb07de0f743c28f6b0e4e0c7c1688c850dba03fc650472784f23e7a051c2790052096c13c8023014200ac00e802916820b44051823b0dbb171c51f40a380560c7c13c80e7026e03ec25680ff0952327c2218ca11966194c2d88cb10f82157465c40a184f2008c0148137194e0a0c13d8cbd195202840518255169a193a051cca7050232b405183370056008c00e82d101420a0c65e8029026e2d0430186dd19721c9c2548a8909be0402393cc29095a157236ecca7050632f43028cb30be60a0465680a3066e328418f80a901ce13f4642872b02ca1b26213838b1961028e653813705023ccc65640a1994e0a046568279026e0db41418cbd08fa32cc658838b08fe32e40118cb504f632a41408cad0152028c05080e70056007418f82d1066e0ca465084fd190a1c9c3958faf02ca109c41785f3195e21c465281f70dba00dc61a8b051a4e358232fccaf058232c4208806109a204b47628ca31f5e06e47d945658372212a23cc1c10cbe11e43748f5f1efa3e3c00a8cb10aca1eaa23cc2c108f201b232fc1c10012001401b8f8f194a1c845f7904d0b621eac6584649910632da156c567037232c423483e30c9216e46538cb70cbe0ab431587d48c93159c0dc81dd0a6632c41c3846907c60b0409b83dd0f123ebc38387a50faa195c65d8cb70aee134432f85410c5e1b2427d87130c9232b442b8ca109c60cdc797471f826e11ec38f806301c2300238fc71f197a32c46578c35199e11a41608b2a8e3f11ec6588caf026e0a341c684130cca04dc23d828d071a30d423482c1144616c45954713858201840968b05194632bc0dc83e51f611bb609b812d19461e4c659847b212a0e34653828d0b7232f231bc6051d4d176653a83da8b1704dc13c827f071a32a223cc407196d0b0606880d5058104de09b8cb085f31814329419780da00241ee4137826e065a0d8c3e513c9065e65a8197193e072465181d71972159c65b857707da134409c8a9e826f32d42348197193e073c6508077036204dc653805f0392328c06a81d5195a0a047d98faf03ae32e405e80bb07c6212c32a8cb709a20f7c5f385b10ca232f20cbccb7196a11a409b8ca709aa065c651812d038e072c61a8ca1195a03443e44197996a06c406a856d032e1c847c5871d0e720d6c6224197826e329c62b819705f110865f6825a85f30bbc65642f38d7a19c2160cca3025a30d20cbc1b103aa07440ec8c9f175a065c65c413795e204dc1798c9f186a0be41608c9e85f3328c0e58cad039a32e40e38ca10176080411d82390e2616c41738cbd0dda11e4142871f08421c5c067863685830b0465e82010e250b0661a8ced05f200dc1608ca485f330e406681b105f201ac0068bf085f3016c0d880cd18721fbc7bd8ca1050a074465642f3825a055465b8c9f194632c426a82f31972138c2b18a3712790bce6588af105f20bcc05d81d304022fd476b87130b62162c65e85d90b951dce390904d07bd17660578b03195e0b9c0968ca3196a11dc1c380d507ca17641ee8cad0f1207440ec8ecf175a216465c4713817608ec2e28cbb196208e417385b1036232dc1f98137193e13540978721209a345c1ef465f89a22b042a287070f1118de3f38ca88bff13641ef45d983620a1423b85d909b232e40e98ca1175a01dc7ca45d994ea2e6c287c0110aca0f82160c50f197630d406680bb03f230f45f48cb10b62171465e8477165632bc02b85a50581143e61c8c35019a32c41fb850f20ee32e437481d31efa1f72287c0cd09b211d43d98cb4884303b403b81b101761082228c2e7047110960ea813c86c30b9c034846901a210943748f5f1eda0d8466483f70b6e08ca212c3f101a241da1b0c469186a16c41f883df06c20d8e2748c9e86c330d41f880d10b621eac004806d0de61c7483f8cb3070a11a41ef8b2b195e17540a38cb7082a328c2d584d1188a111465c86570fea2c3465e858b0bfe2da462a435d88f632e2144cc9f01c20a2417382b5196e19540968ca3196a32c406a8c57188a1c7439042fd996a2c14657830505fa2d043a1868d05ee32ac0968ca305fe32b41ba8d9d05ce03545fa835d07ca32c21aec5b10b8a32c465e806108d20e1c14283dd0f123ebc3b98fb306c60d8403b86c9063e32842878cb885d711a401b840907b21bcc38e86f10e261ba43c08f5f01a20bac65e86570b662e84249848f0bb22f0483f83871966114423d879719721d0429c88610c6d0bae234803708120f64379871d01a211fc65c865f16c108ae2338389084908460968ca301aa0f8c2068cb7195e08441568c450caa19741158ca8855b)) (q (ReplayFast.packedGroup 6 0x4047d98faf0a760f6a080c1b9194604b429d8c35178a2af207fc1b9194503f60e181c51b2d03e600781370996135464f82ff0279026e64f81c11029017e2c285ac804706dc11b40178c2209da009c1b917c5003e6588d17196a003c07f8ca2801f0b8c658812d1a4e30d45e28cb101fa329c693802301f232f40078cb914a232a40968c35158e16dc65d85b1002e327c04d805d047a004c17181971142070465689c70cc611fc02f8ca100562af465985110e9e10ea07fc01301f232f40cb82e3047a005c64f809b01ce1e7a07cccb5196203f465385b905c608f400b8c9f013604040da8ca3025a03e2009c23d01fa329c6588017193e026c1718293197a16e40098cad0516367c65440fd851e003c65c805f194203fc07e8017193e026c0738023005204dc5a082e3047a096c65e86dd032e11fc12080c105ce3f740e08cad1b0205dc2cc425b847a32d46588017193e039c014825b186a0fc414a85b107be1e247678d650471096e02f8ca101fe32c400b802b003a008c0148b41047208ec45f85c119760a243c38ca8847b32c400b836282ef05dc1b641658b6208ea007ccb101ce005c64f816510b21c84826800f194e070c26c809b05c6143c7ee4165801e329c173802915d9003e00b8c9f001e0bbc11e8cac801f32c40b28cbd0b72005c64f81c309b2026c07382e3001e3f7211ec05f150905960b28ca9002e327c0e18cb109b2026c073828d05c6255c0cbc05f194200ac0148079032e32ca11ac6051fd905966868017193e070c65884d900be328404d802b005204042dc8cbd02ca01e46598293032f11f4302825b02ee110a0b2c017193e026c0e18cb109b2039c4ab4101968627ac1f040f788ea257a02fc0f7197a017c6538017193e06ec03b8cb10136039c1718cb508d2257c7ca8cb905ce059207bc05f194e32c40cb80f700be329c00b8c9f051632b417782e3020103de17180f6832f1d4c65440f7802e327c02f8ca702020bbc65680f702d704dc1b74101832e32c207bccb108ee005c64f81bb00ee026c07382e705c63e5202fc02901ee017c68686f71951017e0ae80f7020200a402f816a820332c400b8023005204dc232847708ea32f465c8297048203041668101095a12a42cc40f785c603dc65d85c5187232c465e819788ee05ae00b8c9f00ee06ec073809b1f2903de6588d17002e05742ea816b052e0b8c2e38c9f037601dc658805d0136039c015801d004600a409b8b41113e3b3c07b88591a4232e4265847f0aba12b445f823882d7292434485cb0d0e04020b2c2ef100232b2099ca2b0fb103de014845080bf0b9c11e4017802e017c051c2931979017e00b805f050e32a202fc01700be0a3c653405f8ea632c200bccb1002e32f4011813700be030406180a3194e03dc650809b0b7211dc0998ca303660592099c0c3025a2f0c07ccd27164e30d200bc0fb01f22d040b58607026e005c0998cac82d7008c09b805f0182030c00b8cad0146329c07d80f901ee026c0158b4112c2193c2d885bf0caa32c465d816b19660c1421e8445100232d4173846907de123c404823482d7008c09b805f0182030c0518ca701ee328404d846f02ca06cc651812d1786349c3728c3482cb3204575413386060dba02fc2e300bd0286365854280bf11940518ca701ee328404d805f037e06cc65c8ca308fe04b465e8cb1196a30d42dc8d270dc9017e23280b3002e32b40518ca700be03dc650807701362d0444f90151f661c2c39487171f5e05940508cbd026632c465a85b9032e0e1c6578753195205ac2f988370c7105ae073802b0052096c12a831f065205ac27d84410c3a114c361419788ca349c1ee413381ee328403b809b08ca028c653805f113e1ca43858165014232f47d98faf196632c42dc838b19020f72050c46501ce00a423f847d196232e465984fd190a0e2c05040178146329c02f80f7194201dc07c809b00520d240de819705c6005c232847f08fa1c2c6588cb91966059427e838b04ce109a00bc19705c603dc65081bd0692028c653807701f603e404d8029026e2d0427485b1196204cc2ff85f30c0a32e4659847509fa005a2ffc1330c06181434686a1186217fa274c19701ee0d2407c802909d232cc302813289d3065c2748cb105c603dc6508077013606f40518ca700be03e407d8ba70e1605941c58653026e2d042f9842709f617fc303c6030d1917fe26f855c89d3065c17180f7194201dc04d81bd0146329c02f802b01f203ec5d3870b02ca0d240148cb909d232cc27e81330be61b22274c605060b110c21e85210a29065e0cb82e3858232d2133c5f30265065e65e80a3194e03dc6508077037a33b465885b9032e209c65541978146329c2dc805f01ee328403b809b037a3ecc7f18faf02922e1c0cb8c348267096c76a8254814704cc13340a1884e0c7c5f0409b84f200a40508239013632f465880a3014202a4073813716820b9c16682e30b6217142e386470dba32ec48080fb095a327c2ae8cb910b21c8482685ff07de32d2171c0a104f20a56014823a8137028c05082790052188413f8ca9013608ec597860b1671026e0508279005208e4051860704fe32a41428cad0c4232c405080a9014a026c13c80e700520b9c17f8301193e08ec2d885cb05c60a5461a42e396563e3c6578ecf10a21bbc65a8ca507e2) (ReplayFast.packedGroup 6 0x2cc058813081fb00c4658800f026e04f45d382e7016602c407e8ca7020204c62dc8b2d1979040601880c3008230d414080e3194606dc65a83f1026503f60188041186a003c09b813d05ee23046554031806232c204dc6e90c9101c60da8ca2806332d404d8031194e09ec0208c351a1a04dc68d810107e211a465e86e50b6216dc65d82930182019464f80fd102e01c207ec1c1195a0a640078137168206ec0e181b5194232e465189c70182198c7bb86c30332028e283817a80e3016c0384031851e32d4033809b1a1a010461a805b026e00c465d86610812030423280a319621e1c65e820108fe11f41208cb919660b9c07e80790262327c17b82ff195629cc656413189b204c455e8005209a1bcc0b540a3997632c42d88041186a102404d8d0d0f0e32f423e80a28063026c6588bf30b62171465e827f0cba07146868041186a05ac0188009007200dc3d58caf194a1e2c2d281f90eae089412e82a2838b19742348041186a0fc468686e90de63d7c38e8308813732a404d8177850e0ad204dc1c5026e42546538cb1013632ec3328cbd02ee32d2108c2871df90716658809b197602fc39d82b5197a32d40bb8ca70e8629545fa41778506010461a82c11a3105ae1f883d8825b1c24378409b813616c4664809b0b6e32c204dc12d105a04b404d86a300ce17545fb8065061a32c40208c3506c232d204dc12d013602dc0b5409b808230d40338ca700ca0b8c6568281013504b60968cbd026e05dc65381c5180105de0bb812d0baa04dc84a8cb10d1232d40208c3507ee003c5a08211194a3c740fc86a3174632bc0cb8039209a1bcc1ec417782ee332211bc203047508460208c3505d632d20bbc12d197a010461a828305c632c423b8176838b0a0c0208c3508ca0b8c658817787ee1b92096c041186a04dc1468cb5025a0302051ccb320fe413437980a2825b11f46598cb120fe413437984090582028e02090771869010609b8063042232f4145812d008232a414682890c8a0302020ccb5025a0a2c2d88cb1042232f40208cbb00c604dc23483ef01460a5c060847d02ee32cc3d2838b184104b61458211197a08dc65385c90b8e010465d80e1195232d43308cb107de11a42d8812d194604dc5a08295193e07146aa87a50f523ebc3ab83df0fa6132c4918cac852b08dc6538041197603846548cb519620fbc234828b0b62018c00782951aaa1e947d783dd032e0e2c6578cb3009608044b642958516084465e8237194e171c65a80e11952030c05985b11962010465d812d194604dc5a0855f0ace32e414a827d195a2bc450e82fb1356156a14ac1b507de11a403082951ebe08b400883dc852b19841f787e90bb508de6588041046e32ea145ccb1008232ec5fa8ca7051608de0708ca9196a071411b428b9962010465d8bf5194e16dc1088cbd025a328c03181370516028c654828d04b632d40608cb308d20fbc23f838b19720f7475787d48147018c09b80a30182040465a40a38422028a145c041197619541448d9519510a2610887c7197908460208cbb042216cc6584211842232d2133c27f1f65084665b8267108e32c40208cbb07de195c160847700c204b46518c450f4a1c747d783dd07be0e2c26584d109aa32cc65c8c9f042211ec2c5870a84cf32c40208cbb0f0e32a407083ef0cae0b0423b8621025a328c09b85cd212a32dc62287a51f5e0f741ef838b09a20d74659423784f611a41f785b71aaa1e947d78fe913a90106658812d1946010464f8cb5058208dc6548b0b196e08f623481b507da135411e8011151908f61f6823c846f099c11b8cbc84cf32d40968ca3026e096c1444237960a32bc1458267196232d465b83f9099611b4160812d1946010464f81b50f260e1c2ec823709c50a2e5828caf196a04b46518cb1055a1e4c65c871f1965099e5828caf0082327c65b826709aa32c2133ccb5196e0fe40968ca30ada11b41608041193e06d454f857719621e4c1c385d9046f32cc23d858a808332d411b812d1946003c09b8b41008206e40db81b3197232b465084df19621e4c659847b0aae144421d8181066a129a020c137008232a4070828b04ce32e423d8ade851704b46518289969632ca133c041195204dc12d8cbd08d614cc0208ca9160a32bc0e282c1046e132c0968ca319620f941c383db0f123ebc38387a50a8a124c156862b0c5e1c4c2bb884c84b711f4146838c846f04b46518ba7196e32c465a81c50f260fb46598211008232a45828caf070e08dc65c857709a2215c1ed8a9f1ebe197c13c8c90846f003c09b813d196a04b46588ca30f2632cc108804119520bf46538b05195e03841608ba70dda11ec0cb838d04f22d0a108cca3026e06e40d98cb9194211ec17a85110aa901066588a2f1a4e01020e2c12d194615b465b4041808232bc20681c480830f940968ca30f2632cc2348b0b058232dc2b6814919560dfc10881e9194e1ce439e80410eae2bac1538cbd0b6219545114211961604b46518cb70f2632cc1c383e508d20b040e2823d193e08dc65282110ced08f60da84d50bb108de0078063009207e4017839516821ffc57841c5825a328c1bf8906832f11a41f2880a82ef04b4651846908fa11fc6598cb90f26349c2b38d55197504066588ca704f6018416084650c7a32f423e847f196632e403c838b1a4e))) (q (q (ReplayFast.packedGroup 6 0x279a283cd151a7a12ec1a7834b02c627b20afc17d02be15542ab888112e227344e481070a0d155e1ac81619b5a39ac63d8d7d06ba3b3c45d8e6482bf05f44ff8887107225e45018107018234546248d091a9e28c413c816102be1dea2aaca6f131e296417f85068aa312ec50b453b9f160d7225dc4bb0a76225a2a7cedd15b114ee1ac88808a1f03144a2418d831a1cbc396875b0f86153c16b450796e63bfa27ec0c7010513a61a58af889770d3c1a588848953222c279888e81f30cf41a083450db60c4c3608b710952129424384bb16b622bc5228a7914b2283c44b84f301f229dc1d18bfb14ad12ee36786d5129912a63608b710b0229da253c101152d123e18986da890f1a7423ccb5f05830b0436d447793762742232c34f1d71108633f86850d161082230c113023e00ba1b0c1b306c1114e0d98a40851700e41454133850204ca11ec0d50479114606a8c44884f11bc61f422b888e08aa053c063014d06c623481b0881309a42c643f780662c921f0c4d1158108e60c28aba833f067c11c423b832608ea1dbc60d13f10e7e0e78f2e872f0cfc50c43958c2e27da1c9c0bd03e50db606d8b3a826f144409b436380a63c3a1b0c0c7185d0d760dd8b10833b01740e090148147074c078819d01450d5e2888ec8866b0a4c3028b46820304044fa83f507da0f9c63f410182020cd420083f9190d0cd6739840718f904060808e748653185c5ab430d9e2a19f4777430b8c3a1792184c5251e560c0e57d89e109850b2e30e864a8203040474342c98d160b24165817914850c06083818c848b09142c142ff94b2041c44b416d903210d4060855102d90bf61db87b085f72d9433842f7863a1b6a17ac5a10be10bae16e82e38cfe1aaa160c14309cd0ab601f83a70e360202153c31b0db506be29681af034a0cfc51e42a388d21eca04dc1b503c9017e30c805f08c207ec027826901350a661db85ae852f0a5c499892d052e0e7c492429790ca24b214ac05113ad029e06f8bb0813b13d43dd87831ebe1ce41ed80a7013a0792147c34b06b22912145c401156e3f945da42898f1e3d04409428381d61c3a133c47117710906078817a847703c40e3817a8473036c026c04d012108ce44989ca8463183c7a8422580520074112422f8c2a3a8a101c5e90c162d2402b89f884031ac45c041f98c86278a0f6c3a50b2d0716360857482cb11ec5ea413b8a6e2b9a09bc1d3090d04c633e868b061504064fa83fd191103f63058b590726182207cc10716e612ea056c711021502a65d48396814b18341288c2b13f1027e0ec855a8137023c0588ee304a901c619f86b5146501ae30e88ac80b3115416c404181e22b12018c0d304cd005e06a8a14801f01444b6400581fa01040a980050062038c654827d195a09fc65e827b194e02a40528041186a32c400786e9191a03e465b400f820200c2002cba70009001e1618ad4800b03f464f800500e200140f686e91ebe03f464f81bb194204c40038ca700b2026c007806b05f60c04658809f04020cdc5ed8b99204228a400b409f80622f0c05880ad001e2d040fc813b195e05940cb406b800a03f464f81bb19422d1409840058262001c653805901fa327c01880c3008230d402d8f7b000a00dc7ca8ca505ce071202cc0fd193e00c406180b1008230d409b8077013e000c0068ca100d60cdc3748f7d144a3e3a003c13101fa327c01880b1026e016400381bb19420cdc1b641ed806203f464f81b5194604060808bc2800f07b465480fd193e00c40618041186a016c1168fb31ef622c43748fe9000e41dc11883d71961016607e8c9f0062030c0208c3500ee027c65080591e8d07b609880fd193e00c40618041186a038c65181b51e8e0b9c04d80770ff1026e07e8c9f0062038c65181b5196a030c0208c3500b608b404d41318062030c0208c3501fa327c65681c102623d4c65341c583f200c40ccc0b1047104ce177822e82632bc46568131194e04cc0cc8caf001e080403c8cb3006202b45688ca5001a0b9c07e8c9f0382030c0208c351f1e3d141ab41998266003400182e701fa327c0e080310186010461a8cb507fa2fc40364133996a03f464f81c1008230d417381331f2632a209dc1f9174504ce0208c3501fa327c1738478826303f464f8cad038200c406180411ea630d207fc5670a8903f607e8133194d03f665881311ebe03fc65a80fd0996010461a83f108d22f9c55e83df197a32cc2d885b7141232ea099c1311ebe32d407e84cb008230d45fa85b119622e9c5de41318dd200c465a8101818601043248c3481ff32c407e84cb02021ba47af8c81157a32cc65480ff194e09ec0208c350062030c5938cbd196a11a456385b10c6d04060208c350062030c540907681ff32c407e813b0062030c0588041186a03fc37483571a9903fe018804101fe051c07240ff9ebe03f409d8ca90996010461a8101197211d407f827f0cb632f207fc031016203fc2d8823e81ff11d47af80310186010461a805b07be0f841f88011178603fc116410181fa132c01880b100822d0426e84df02b6080c5e18d27048211a42d883de81fb03f4658800f026e04f401880c30166010461a8cb501ca0fc40f890770dd2156c0f640fd9962003c09b813d174e0b9c01880c3008230d465a83f101fa32b417f8ca720ee1ba47b682330062) (ReplayFast.packedGroup 6 0x130a2edc0b11d750e1e492891d124e0e1c49044c78a5a406a00dc01b098d176600d8c408957006c255436380360d8a230c01b08c1063600d818c8593006c164416d803605b217dc01b05f5029600d80a482cb006c0b2457f803615fa0fcc01b03f1003e00d800e8b97006c45f45c980362d3a2e3c01b15ad0e5e00d83968b8b006c4b642c580360b12168c01b05a1170600d8798865f006c19745af80362ec22d0c01b1801164e00d8bd68b1b006c5ec458b80362702256c01b1d59030600d80c0805f006c017441d803618a21e1c61d14b50e5624b86950afa307a1c3c41d16fd017e1c3867d00bd0e1e00d825115b60e1c771833107860ec46014387866e2b6a02fc01b0c1a10ac2c28387072a017a215c33f1de50e561e18251065a12aa1c3c52106f50aae30c8ebe8553185475f4115875e3c02035c01b02460452003c01b011a019c15482ab0a5e2e5c0d685f900d610ac23d8429070e0e54003807c870f00a41248a2082ef038c0bb4201870e0e9a05cc2010049019628f8b6680c711a41ed401b80ca0c4c00d8063108102de2568d7e80cf0d14046861d04ed018e03380630bde105205ac119132d01967958821016e02d435780b906de207c03385e300ca0d4c419406580ca209441683d70db620a2033c8210d9e1632032c06700ca162a2c6c8210da6218a05cc6af0bce17bc41886db106602dc05c8651016a0dbc410881f06a620b4414862b15262bcc734458b925e35ea2bac5f10ae71a6c35545698c2e296a2abc92f1af60ba46b34555895a35f22a8c49f1d3d108614884208a97037c63484c88a9317a45bb4545808e01ca29dc69311bd0fee1fd8c0c8a3314640c481871a391466002818519a90fee619818b030a3312064c0c919d6035c67040c98192032c71243e987d20fea28bce811d1e0f9474b450d8c2a19b2008ca8d00221762283c1b50382373a281c50d08f62592280c773025513fe30b866c8603159c180408388ce112424690290105131e31484c689fb38ac26a8e2881ef01dc07b44ad895a13642698e64895b399c26a8e6e89571acc34684ad095600ba274c46d0cba124a25dc51d16e112e62bc81cd0ae112a63638578890f277c56c85ac88cb116459d440387ae1faa191c47d154504ce0e082ef10aa04ca188c4d306b90c0623380d50026201a17fc55109762222153c37f062106660cc8072822f045c473423180960f320d4c60b0cd905760ae81a901be072c0f980a7086a0a9a0d4c15d0a46037c03180a7086a145c28c89c10d0e08c430486bf0c223edc0a581a8854f14742a4851684af3b441ae41ed884e2ecc55e41df874a164c0f6419189a2134c6bd418f88be1b8c22e418d8d821afc5b1410588fa3a7207cc5bb0d0e29f201fc18d0daa03e40828345067a0634180825d12821b04243890310de24dc0b184cb0932041c247819114be077c3ac875f0f861d9c39887710a061404232818f097211c4225803f09fa15143e686f4831b041448880f9121e06343608487020a29320c6c301020a0d141a0833d04ae139436081071dfe1eb43da87c30e6606340b18f130ad21fc212bc6d1060204141a2833d09e61a7436d86a906260a9c12b89fb0bde2832153c4a90bde225212bc1630322297c2b182570eb10636153848f110e063417f8c051dfd0c060828341060226341a08301020a2682180c10501f20d041a2833d0646100c18086d510f90c061a08345067a03e41918403020a0c0436a897a86030d041a2833d01f20c8c201810502c60c02201c98510f6058c4bc4323820a03e41a0840311be13a4191898489d31b5446f44038b02041407c8341067a1b045fd8487133a100c4c3897b09d2266a201c6d5130a25fc4c184f30805121e24e848689d3266424c85010f961dbc27482a712e913de0e9817c86fb1a0c53b43238a6e263a180c6d513350b5e0a9807301c238d215fc7c514210af606f8634831b040c4438979020e2d7c4ff4105854e041407c834506820cf43608301057e270c36d831313da22144bb8163057a40340c6875f182a15ca15ec103181e15520c6c53312ee0af444289ed02c61b6c189900d031a1d643b3837d06450afe180810501f20d141a084f711ce0afc36d831310ea251c0b18aa70ed21d6c16b8a5f0206303c49d44f786020cf448244b18d8215c2180c6cf020907160158021024904163608105181e3d8c36d41058d8204142b8419182c6297c775830082bf14ec39c41058a6603e41a28341067a1b042bc81dd020a123c0e24105867a0a9c360857903ba14cc07c834506821afc36d8313029a051c0a88105110e25e450189ff05fe041c24c87590ebe1f0c398877109fe064425c841900f6112c6a589fc820b0d041a280f902be1b042bc81dd0db60c4c19e854d06d205f4299855f09960414435416195962be2082c16110f2293c4c184f70a0e058c38281051b56314c3778bae82c312c44b889cd020e0582258c2bf06b2141c2588107192a2612283cd0f1a76340c621835d080e35aa17fc9ad054a25e20e2c897141e263c53782ff02c3058c0c6415f854e1b042bc81f10ae2152c299833d01f20d140e2817d09960d041b4848f0db605340a38151181e057c0b085071a2a31246848d4f06ba3b3c45d8d488a0f1b3c4be8889020e286a0b0c4cb0a0e1b3c2aa834b02c115564bb8885020e)) (q (ReplayFast.packedGroup 6 0x9162888ad284431cdc7b587391f1603b41ae81690996087627d8552842b183c0c742078bf228e2101c3f1040d06360c6837c83ef14ec2fa418d893a127c192867d1e561a1c1a68af10ba502a63098ccd01521104371843a815302a41e74175843a085401740a983ee2f4c10181f70152142c0c6881b0c26333453f8175095a01f421a8585050e0e3420a8b78840f16ac036420383ee02a4285818d1036081c1018a7f0b923cdc1dc8c8308161f7a101cbd303ef184c58340a98c26080c2d482030c2607dc53480a908fa20f41108b788487052420a4221983609bc5dd838d0829080e3098ccd0d0e16143fa830483ef184c6668f3700ae17045e940a98d66144428185050152184c60c866904de0cd20c6c6130cd2180423e8f371d3a063433141a98c2617a412241a781de1fcc1b1408b83ee0a845c1407189ce138c2528ed280d7069c45c406583f601c40328615011620fc17e85eb0b0a318a032c0710bde019441f804900ae105c038406580e2184c2f58065136a094a032c0710bd606a41db81fb00ca0b145e982590cdd01960d480710bd6184c0fd83b7075a015c5cc86690c8219c4032858d034a01ac11041a9804a268a038c1a90c2617a4129824314ca01c41db8203078e3c2c78b41a98352088a129c1fb04a62f4c4d186430c1619aa0d4c71b03f6084478582531346190c0d4471b81623c2c5e74197889a3ac40cb471788ce111c3eb47139e0a366459d42759efa3d7c26c847514c609d205dc0bb0e2513f657486cf14b9064627e8d6e816f064405b4713815e0ad2385c74b11651b5636a891a8e131b4c4ad40a38a3a028c2bb823b13b102fe05f8fb88b6b241c367892a890300742da425584aa05ec240465b8a46196a2e9c47f0ba51bde70284751c19146628c8d9b0a322ff4689432f946a00bc10e832e8b433ed42d046f18c7e41a212cc25911d11bb6297861913511b9610886708dc7182c32086688dbb1b74370c95b0d9e246236ec6cb0da31b4c48d453b8daa14ea183c98b041a234a098c69f02620c1a364c49709de1b822fbc5f70cd91b1e295845c8d47012c1e5408b8a5e022c589442f885e00ba349c6931aae070c6d34693837606fc6bc45918b221a4a348c02d0d210e5e128839689430ed42544157981e055a08ac4a10229017e358805e8acb03542b2454b8296152a350cc131e9910d621a807c8107032c041469384a200ba346c6c10af11a262d6840d0b51121e092815a877b127c28f83bc81e703cc24343bd8c1a196a162c3bd075a0e5a152c3450589078e08381e305490a3e119828f07ae0b7a33bc6c104ed18fe0f581f103f1187e0a584148bcb044408e802e84e317946054065809e09c200dc065003505ae01b816a8a2f233c047434b869626e4502425581760952255c5231755028e19c80a309b5100e4618a6086ff3734714837f1c710fbe17f828f0466100c16f43e9933e0fa472f83ed1cb90fa61f383f91cc509b605f826c873319f433d83988697289c53c834b13dd08ce119861e86b300840168b5509561ac421f42598c0a0962119c23306b2224c50042db87d20b6c31f8e7f07da39e21f4c51707d239ec1f78e748c7f0fe41f38e8a8a13072c319434f8c7e21e41a7835313650c1628a851b0d7a1424182437b8d620dea331c6b31859197e7358c7b07e2399232dc79b0a29048e091821304320762301c6b90d661adc35880ab150e180a329cd751c760bbc704464f8af215dc2a68b3e8b6f323c64e8d408b6b00ac1e545b385b202ac7b48f1f159d083e10785b50b6e3942107ce050b663842096c12d041d192602a83ca8ad716942b546478c8e19245578d768c930bb41748d7c8c8f2e4c70a46459476308c6bc82ef1c1915ae2b583ca8c07118c21f45cb84c21d222d5c035006600122c4c8b50d9622da21cc0bf1fa50ece1d18439163d0b1635982c4803730741df852b0c320ecc231804f0036162404780b308863b92254c525095213222bfcba50afe172a162c61b1de5055e29281570992103416243c18b120f042dd42c58a4a055c2a5857882af264c0ad8157094607ac09e4065877e019214cc5eb053105de16282dc80cf05dc03345a79d9201f22b4c6b30a3a15a22c3c6150c0510ae35a842a800f0d1400344e981ae13a207fc46b01fd0cce06a85aa85470334151432f86660cba210c03710390cce2c385a6859b0ccc21042a184f60a82164c2cd059118f602e896a8c7306fc3e7416d894a05b231bc0d3178d005e0dc801681ff06e407f460d947a281a2d5c4690b550ade30688d084e309c415b463382b2182421242f1899e0bc2314c8cd053e242a308c14b0af118260ad80ef02b102e635a80b885bf26f44e94123868628b41728123058907661a1806b058a0b7a0eac1d903aa138a303c1070ed5180e295845e8bff11845af45f98d9e2a822d3c3b10b4d17de292847f0ae1179e3fa807c8727306c12a423781660e4a04bc09701c904c6098823680df02bc037441d8d1a1ae426143af8a560f0426184c1075e11821e0c52b0942107423083c109910a5622e829508bd0bce3de82f30ae114b635e85788787175430a875505f62a0a19fc0f102fd0ca628e85788357023429781aa857f149c1e1428f857e271415f828f13f50afe15f834b0f8a276a05cc3290a5a0cfc05c45e58fb61d042fb45e3883a) (ReplayFast.packedGroup 6 0x3f2c380871d06c236840428e0302de1114224813682df09c470480c3015e021c040848d1a52119c0d6408580123184705803304e22ed4379871d0dd63f2c704856d000602bc226896f0e2e021c12a40099c0a036466d807501be36e40708dfd1c16000c70480c302de380c00484450892381c1c78b0d048a13ec6d081870366021411c81691a5203b40b8408588d201842b6872b0e5204a438e889f0e6a114414e81e68013382423480df1b72036466d8e0b000609c419987a50f463ebc3c88fcb010e34a4042800907b6065e26a81718282358a042c0d919b6037c6dc80871a52030c0578081010a060c0c384fb048236820b7c0df1b72036466d8e09089a0ccc3d28faf0efa2afc5588d63028234a20b5cda1026f2c3c7034085818602bc0438081084e0952018c0dd1bfa03646308e091c0a11a413880c3016602c401c8085165601b42d886e90de63f8c3bb871d0062195432e8e110c9a01de2f9822b0c0a381a018ce091ebe06c426580db1b7203746fe846900c209c40618bd11566124c703855f026e368403b81b30c6e00c470081711c21021606c8c611c0a0e6c06e8dfd1c1211a41388e0f08262cc4379871d0e8e3552001ce091c1a000c2b08e0a802709c470480c31c1e0fdc3308bb680073834702800319b602146dc80df002609dc703401381be318401980131c1211ac1388c9702de3822050c13f1ac50216009807500c2382423582710186021400b87a1091a02362228449089a05ac7034085802638242358271011a31840708dfd04fa380405087a50f463ebc3c88fcb010a381c1c58449157a099c21184d91b4213ec6b18337073d021670480c3016218140b786e71bc607ec5a3823504ba0cdc150808482df1114226816b86460e3c70140a184e2382406180b3091a124c6aa84450892195470782c51c0d02360dc8e0908d609c406180b302d61e943e8848d09261114224844d1c0e380c74e84fb0141004e704846b04e2030c70880131bfa0384630808d1c0e11240cb848c811b38440098dfd01c231840718db900c209c4704808d02de1f540cbc16b0f4905be0098dfd01c636e40dc80e118c238242358271018602cc316862f032e380c0b587a50fa212342a1844509f63a720b5c271041502366308db900ea382413880170dd20fda009c07500c23824138827f0cba13a42b287a51b723f8c06f808c8007381470680031c0e036c6dc80dd1bfa036463080611c1238342358271018605ac7018013088a022422c848d06021e8c13e87911c02292c55c8da082d711ac01c8447192d004e0288e0701b636e406e8dfd01b209c470480b1002605ac13481fb184e2d1c41f80650b4a383c15b866112520eb40ec416b98c205ac6f1401383720184704846b04e2030c37486ef0de6004c380871d02de124a001c0dd1bfa382423582710186000c37486f31ebe1c74152848d09d20e1422283231c21000e06e8dfd1c1211ac13880c30166000c24684931aaa13a422286551c1e3844162c6010646288c2e18358857b00245da42a584e2382406e8dfd09d2384423580c30926195406c8c610f5616c46b6400381b636e406c8c611c1209c406187a51f5e000c06e8dfd01b2318470480b304fe384430282a5087a0e1483687aa854b03646308e0908aa29ac70142a1830e3682001c05b0f4a1e847f18017000601b213bcc610066382423582710892325a138ce0904b3382c1f68e0484ab34a40d6c10d1c0d06ae0c58a0b14d905c630282cd16a616fc753416f853a07a2086c183030e3684078810c821f319c6d0408d87ee3182033c31511b5001e1a2808d000e2e5c0d580f10616312c15286ed131202f430140078a5e0d141bd808d0a5e0d1430d8c51182e0ec408781ad000e05d40b781710d75001e0038066821f31441d8810f065e17a462883b1021e05d4033421f8b4a0f120fcc1f904b216d20fcc1f90ae21b0419287550aee0f8c10f825504df0af40a5815105c9087e1f181f90ae21b0435e8577043e09bc2f4840a84df037c63481510ee9087e0fc83e3064a15dc15e821b043e102c2b5810084ab0f8c1e2810084173f8c1fb41f984b215c429483250eaa15dc31081f904160af416282770baa17a4137886704e20954150863f15390a86083863f113509be12c81f90aee1d541928571057a0b1413b8529054226441378a8e858b04041e285a5081509be2b8825903f214a4192875504de09dc150c5e9078a2ca434889df08120c8c2db42778ae21af417986e484df15dc2b886bd04b207e415e851d0a520c943aa826f04ee153c1e285a517f61abc2058207028e2a64548853d1a1509de0808b6d152909be42f8595078a082c3f18bcb057a18fc25341f984de07e212ac63f131507e612c8755064a0f142b8851d0a521af42bb81f918360bcc33886a90d5e0dac34f81471de205440808207146e18fc0a6836f0cea02dc132827704aa21b4083891e84ef25cc4ca42558b6e24720fcc2590aee15c40fc85d50eaa0c9428e86210c7e0a5c1c340b7816e15520fcc5770ae2096433285d50eaa0c941e2851d0a521b0435e810101be214c0398277146e0544795801f003a07e435586db0cfe09541b483e9046611dc1a786c9060e0eca137c5710d7a152212cc5770ae21af412c8665082a054435742598bde19c2129c4d107ce0f843c4870509f1)))) (q (q (q (ReplayFast.packedGroup 6 0x3b3c1ae8da10a22381c0f681ad088a082a011ce0b00aa3824000856d0c3e36e2000ce09006604fc6b180231c16000426a8e04800300cc0018e05000206ec042410d8892336a042c1131b4100067058e0900aa0f8c00080770dd202141ec8c60810b052c019c0131c06382c704805507c636e4019840d028238147078d6309aa11a411e81b504f201dc3d084511aaa195444c8dfc80ef3d7c7be83db002a04aa019ce091b7203540048e0d0026380c02a83e318c201dc0508cdb07ee00cc0ac86f303ae1c740868e0708ce0212050c0d500063c8c026844508aa381c233848d0f4a3f8c58b82691bc501de6308e091b7203540048e0d0026380c705805507c6060c0198cdb033636840d9878f0e021bbc58b80771bc500ce06a803307ee1bac3778fcb0e0202045df8361088a05aa03bc0131c06015420a85a5081100267058e090012060c03b8d63028231840508db901fe134470240a180ee028207fcab70e0222ec70240779c12382c02a80ff00ee318207fc0090306382402a83e31c0a079c0b840099c12382c02a80091b7204fc6b1819f00ef0f8c70280d10386000413a8afe8013382402a80091c16358c269856107c6381403ac2750f7613e2004c1b91c1203542358e0b0ac2004c701805507c6000c0a08c6100b601dc3ea848d0caa111459d8cdb00ea00cc1fb80090dd2005c13c829d056a37f203bc0d50f4a3f8c83b40139c16382402a83e3002638342b0846b044236e403b8d6302823184535828b0de6060c38e81d90fad01de0dc80d508d61584269823501fe150427d80771b4203b4188887f0e42060c38e81d9091901de078807703b205ec24681d10f4a18f47008f8b06be04ba03bc183033601dc66d423581aa1c1c39287a70e7e123411a809a844338240098e0d08d6382c2b0813f1ac6134c11081c31b4208ec27d854102961f446308fe314d508860098e0d1c16382409f8d6306223b3c3778a6b033f052c6304013844236e40a582211b7204fc6b18e0918c229ac3748f7d0eee004c6d0835d0996067a110c39b00aa08846b18141082108867048e0b0442076412a87a50666381212ace091c163ebc129cabf1c0908860da8e091c16060c3c787371f9625bc66d819b0442368211ac18303b1085612b81b083cf03542b382750e6a026a0ecc003088a113407ec04d19b5015602a8e03000603f436d8e090a8a067e2a984fb18c229ac3748777105e381c23d88491186156a07ece0d0db6382c02a8e03033e03f46dc419f829604fc6308d630802134c10340fd80aa380c2b182531c09015600180551c0a03f4705819f1c1a13440f3419f81fa382c7028e0907da081c0cb84d51ac604fc427840281fb132c7028e0b046a318407e8445042a3b3c704819f1b72000c0898254833f11a41fa83330f4a3ebc7f182bd07b503f670283f501fa000c529838f1c0e076455e8cdb0f12067c59d819b0e0236e40c18da103661e3c704423580aa000c0394215917638220f3c20707ea079a0c9cc6902b1044e0c98c9a81fb38147058e0901fa044c2b6813f1b7103f660480fc806322ec0188ecf1b720d7411d8da0822703f42658e0b1c120fb425784f502821c1445d8c6081fb382c70483ed046a000c5e8820709a213547068d63023e044c08d813f03ae27846dc856d0aa61db428f849f059215fc554855b077a2ab423d847f1c2218c43158aab0b3a03f41268214846b382c11a8e050822065c70282351c060f8c7058e09095e06c420887890e0a13d42b68170846b08d41f18e0b1c1212bc00183b5097a0eac2068c611c0a099c66d8f030099099e1fb86ef0de61c0438e826709a213547068d63027e36e42b683610666368422482451c0d099e45d81d91d9e1c1470384f50ada15846dc8e0d048a09566d0813f06ba358a11ac6ad1c1638247028415029605046dc8d630ada135449e420b833e336a0f3c07318c107661fa81ad97220fda0d3ca671ac505c60a58db881070974041416f81962a94040408d889a0ab2042c4490919000e171800280ef11341ff896e806f11241c78e06806313541514013847613ec288882f1c0d00262b68a9a800709c470480c31c160024630801319b6037406d8dfd1b7215b4011803700062ed470086ef06f206dc580402388d23812001c0230026336c0188e0300a2382c0048c6101b636e4704856d01ba37f4001827101862f4401b8bb5101e1bcc32a865d0cc21c747088e0f091a271c22285e10b7d00de01184cb0062380c0098cdb01b636e40048c61000638245e88035006e34a46f18e050546358c26f84dd034d008e0098cdb0012318406d8db904e241e4704801319b6382c06d8db90ada03746fe800301861bbc38080770046380203bc0b30b320ca404f40318026336c01880028027004c701808d0166000c05880851b72164c6fe800918c2382c1388e0907ee1e7437486f304ba097c3bb871d1bc61fb45a380771c21004e04680b3000602c40428db90b2637f40048c611c1609c470483f70f3a1bcc12e825f0e3a378c3f68057107e2d1c70885a50c0a004c09bc4671c0d02360598003016202146dc85931bfa002463080331c1609c47048445089211347038e0315ca17cc0468e1108da09fc32e83f70dd21e0431d86cd101d02360468e08810b002463080331c16000c1388e090ada2ed437586ef0de6) (ReplayFast.packedGroup 6 0x5402b80011a5202040748d6301d636840e7807b1c1200ec00186c51c1e01cc0a283e31b72382c2b680370cae19847088dfd04b60a347038083056100de704808d0006005402b8081000234a40748d6300e638142348e0b028a36e41f1803b01ee00dc0b7401580f6000c6f1801504ba097c3dc8dfc802b382406580011a5200ec03f86f91f5e0284707808d00b2012c04080e91ac600540018073028a0f8c6dc8e0b1c0a15b44ee846907ba06dc0dc820f1c02162c70640a180b202340018b0280b301ec02c8c6100661efa040c08d00f60004694803b01420e3c076808118c2008c1fb87bf088a1bac12e8f3f0216042425782d300b2015c11483c70b4a105202cc25d00061ee402c40819c12023470580a101da0004694803b1c0a020422280a902161c3438a81290e4603d470684d10ac213d207ac38f000234a41228b0d0fea368427d82391c7e36e40de815d1c0102a604084451c123814046804b1c1602841c78003095e0f1c2068e0f0152134426a8e0d1ac611ec0eb80c1050e37f433080f7015b05146dc40a99c12032c03d80a1011a0e3c70284690102111402584af078e10340548e0f015a195c3308e111bfa0a3444c40ad9c123814234808d1c1603b406584930f4a1e0c27c40a9888a382c001856d0ac213b46dc8e0d02ca091413c8da1028a069a040ce091c0a11a40468e0b014203b406580011a5200ec001808102de1be437f8faf0e221c74085848d066612bc2b084ed1b7238341ef8165015210347078661041e0a346fe40a981ea081a050ce0b011a382406580011a5200ec0018e070892020437c87110216028463080a907c631a2054c0011a5200ec7048e0b1c0e112406580810dfe1c74233848d09da2cdc70240a1880e008a046ce091c0602341fc8e0a811b382470180011a52382c4b786f90e22032c2598813002a023203dce0901960004694803b1c1601ec70183f9096625bc04686f9002a02b203dce0b0caa382406580011a5200ec03d8e0507da11a40b784450892381c1c780f71b7203f462682450a062c343fa8da1098613ec0548c610142080a054c38f0096057411883c70bd602a207ece091c0a11a470583ed0caa38342b0880f092631843d08275028a358a07bc469000234a401d83ed02de11247038445019615b422887a70e0207941b081b91b420914706405998c2378c3ca8dfc801f11540018b3b00021fec00180011c1203dc70584551676060c1c789390246014426583cd0c36003c0d18523189a36e402c8e0d01fe161463090450d11003e001800101ee014422a838f079a2cec49c80fd021e0164271824b026a003a087c61b00021294401851502ea17240ca868902b503f6001845512720e3c59d8b0d0fea091c0b640f788aa2cec3fd8b7a81eb2dec66d80cb04b20e3c7028469000234a402583c7088a382c07a81451b72021c814833281eb132c70280010006358c271815508f6059413c8011038216bc70040ef87da382a076c3e3000631a401940a1800234a40c480eb0dd204a40b48003037e06f47068e0108f616ba03bc0d30db101561f087af102501062688e0a807329ac37e871680030004702403180722ed2000c0311c06382c02a80010abe0f9c02084af0a4a130407a80771ac6135457e87bb1ebe3df413a8abd06ba38340878e0680ef000402080310eda12bc7018e0b07ce01542af8003027e2c746dc8da10282318401c80cd00da1bac37786fb0e0208041b0844501f9010602a800100062f44050807719b63c8c0208d6301de0afc58a40418142000c02a807719b63c8c30e80010a4e382c0188e0307ce135402082071c12117420882151b42052c0788c670aed010670584d5024e01dc66d80311c06000427185470a9a01046d082151c1102860018055009a336c03bc0771c11026e0af836080ef382c0188e0307ce0154000855f08d20764065809b091a31843d281411f5e2afc6b140319c160154000855f0006028423285270a3a336c70282710062381c62681051c1238342bb86f71c22032c268823b027e36843498d6301ee03b403b85010f4218b4249410d9c160fb4704403180aa000c050846519b6000428e8e0b0abe11bc1c5810d18c205046b1814b09aa36e41ed81b5018e00c43c48a75030e3b3c3808da118ae3d5c120835103a23802086c46f00aa000c050846519b60fdc379871d025e3822050ce091c0a382c02a800308d20fb408687a50f423f8c0508e070226336c1fb8c610282052c6b18db909aa06d403b411388aa0132086ce05021a382c1f684690002157c0958c6101a2044c097848d19b6381c22283f70dde1c0438284f909a213547068d63048a04fc6d083611b71043670583ed08d20154001838f1c0e02843d2812f18c231a40a583a91b722cec0868332825f00042af80d10226043424640a19c160fb402a80010abe3ebc7f18abd09aa065c6b18c61027e0fdc6dc80a119b504ae3088000822701547048003009a382c000855f01a2101c042409b80aa00042af81d914d61bf43eb4085888a115409b848c80ab00043a681ef000100ce7048c61080e382a018c1b50136135403b873480470fdc0628a12802709e4060400983960562000ce091c1600042b68db9027e358c7048e0b000215b46dc80091c1a004c701805507c6381426a8023081a318401888bb09f6)) (q (ReplayFast.packedGroup 6 0x154c00a865b032a336a018c00b1b720514008ce051ac600446b1800d1c0e3814018810d157900c60008d290f123b3c4a4835d12d20b9c6d08b451c01005e0058db9039a0034703846f14d6034437486f316561ddc38e822b105e2acc31184fb10b63842008c4d51c15002e001800b0372382404080d50ace336c01b8e030022111459d818303ca00cc39c40118102336c018801700b6004200bc00b1c12159c06a800d1c0e11c40dc80790082005c248873506b5010602080339c123814077800d1c0e0e2c7d78e090066018a020c08119b600dc7018051001638242b380d50372003470380030e721e940f281e91d82060c14e807f011d00de018808119b6002c7048567001a381c01c8010806338141f1808119b6002c704856701aa06e40068e0700060e2c01b8e031c16134403187891f5e1c043d280310f1d00de0068e070716002c704856701aa11c4223848d0f4a00cc7d7806280670104005c00d1c0e002c2338e088017002c7088e0d03ba000400185d903ae0552005c00b0102336a005c2710016380c0198e01050a382c70280611c1206dc0068e0700f2000c06a856d164620ec38e80318306021459d400b8066380414281b71c1600347038079000234a4259803118c200dc02e800b1ac6016466d80450086111c7044043801a381c1c480011a52010c1d387790efe1ddc14d8423021613ec0c18185163a368202cc44b137d00de0068e0700f2382c0198e01036e0a140188c61000234a401b804519b6031c2258b7d208101161f18c64806f382c0198e01006e03547044037801a381c03c81b7050a00c46308389000234a425980431f6611cc3be8735074e11142258cdb008a214c0c1807717ba37f2018c05b0802033479380308067382c706800d1c0e000469480031c12020406a856d19b6162c708803318c200d401c8407176a203c70186f30cba014438e8dfd010a2f72019ce0b1c12003470380011a5238140198e03088e00dc03a40339c1638240018e0d0b16384412c8e05001a381c1c580591c1e10340194075888e2ac202cc65700b22e82019c081006501667d787a508a101563e986370ea100ce6328cda80233194630400f89f6110a006c01119b600cc02280591c1a382c0008d2900063814268800d0122111422a8e091c0606c45ba8ab0801b01647068e0b1c0a134437b8033000234a40068da101d6004466d818300aa380c00784551c1203b42b082070c72103427d8e0f020a083c2e68b8f15c500ce02c8e0d083200cc7044059800234a40088cdb1c16016422284551c12380c03a8c6114d61bac37d8ab11c0901d602c801119b611547018e09088a382c0008d291c0a2ac43bc877d1ebe1e9455f8333015a358a02cc47b000234a40068da101d6004466d8e0b000601ec7018059012a024c523818300423184409828308761c3404c84fb136101660008d2900f6380c23d800d1b42004466d8e0b00060164010804508761fd463084fb0802114c6dc824702c9016603d8e0308f60004694800d1b4203ac0088cdb1c16000c048818310261c3409480831b72068c03a843f09f605a404c81bb0e1e0162041c0011a52382c0068da101d606cc1448e0880f7004466d8003127231345728b3b00eb0d1443b40599ac6004e0a28c60801b004466d8003001a383428881d30026060c633817d003a00ac047824d06ad004e7048e0b0022336c0068e0d08f614447528e03000234a40098d6301d2204c3868f5f04a5004e0068e0d0022336c55a89630022336c0068e0d156a06546dc8511073e11ec7528e0303a6000c0608e091c16004c2228059049e0d5a02cc3f9000234a42598043070a0e9c70280378efa1e9419940138022336c0068e0d0a220e7c23d8a47049a10fa006ce090022336c7058419000234a42b0803300b2020c0ca8db9037201d406a81e50e721cfc7c5871d1586358c0e7800d1c06115407687d5006e000c060807b0879003606a85610372079439f871d0e721c4439a8419000234a400183f910261f54005800d006e004c00b408380b2004466d84191c1200cc70585610a660004694885308aa115c7018b1b096615c445240598022336c20c8e090066382c2b0846b0306214c22284551c060fe4041848d0f4a3ebc02c40839c12004466d8183083200cc7fb80d700ff09946fe403398c20344019407b848e291a03ac563000234a41c2838f1c06381425983e709a20272008c0011a52004403f8db88023000469480111b42062400a4011883201d403d8e0d0a2231847058e0507ea11ec0628e09002a060c55a8ecb0022358a03ace0b1c0a38241f68e051c1600046948e09002a032c0c181891b4205146b18011010638342b080748107144423d8eca8023135423480030abe01d4706851102ca319c2b784f704f200ac0088ad31d9207041bd832b1c0101d626a807481030004694807f8316005203dcc61018a00ce7058e07000234a463080351c12101c2b0846b00da203c3748f5f006e00cc701805987c2381201bce0708fa196470840339c1638242b08c61080e11ac0008d29006a01b4379871d091a111474e84fb18c2382c7048407000234a401a806d0dd21f342b0846b101e381426886cb0a7d008e29283c4802b00dc019803718c2023400a8057000234a404080e71c1200ec01184491c0e07ec2e24037811a) (ReplayFast.packedGroup 6 0x59e0a38f2082cb1d8c178415f8bae16d2069c49f0219033606980cc82bb144c086415b907a04320a2c4ef0b6904de25e8648820316d42928b950a960402097c2d300a221d40f18499092e043425d893e825b06344c9412b820210442da4129820216d2093c6bd0ced048e369890c80472a0c01185788243058c102411f89420c3453b4117807e12740fe40098782002208ac39b074212a42da4113891216d2087c3a30b6904364a386cf121d042e014801f049616441a3410994da2ccc043410587f216d207fc6cf121503f63198ac881f71f942de407580ea363a019c609090d00562f480150c262ddc35486af0cf60c740199042811f1b544a6404386fe023c1b983751b8100562f480150c36010c2d440f7852629c417c40f58d9e0142066c1b704fa016438080cc81e31fac61b802701270fd42da40558126015200cc093003103be0498b5081db024c0ce40eb812609ca073c09314f5035e049849081ab024c7ca40d181262e6a067c09312ad0336049889e8197024c11640c581263cb2060ce430b4a37a205dc0b31ece180a05ac0a30af102b60578b8d016a12ac4d740ab81560d040bb82130b8d02ae1a0821917bd02a617182e0813f09b404f407780ee3b32053c6cf12e102965b781210cfa19fc26186c11e11028618e86ae813b393c72b8e5b01330fb42da409584d620fa049c8230d9e20d2048c31d0d1a0baa02bc5ef0af20bec02b404f8b72022a026c713098900fe01f84c50822053c36d403f8d3a1274026803f17d901361d585ff075612fc0488135181100fe4f986a5007e127435a86b10d6e19e434086850d661ae420e843305b202ac21c8f1f1e0a013c02681d5180d013e35886b305b202ac35a804f03aa0dc2048c4c5077600ba047ce231c720de46e3408d84920092042c4c90096178a041c6950d3223e2040c6a105a901fe2d28bc880cb019457b407b9d0e174474c401b83e22e52004c52b022a006c1df8619023e1db40044079815e31a203bcbd317d6172a03acd690b72361a036c8cb053e2422034c5750d5d019601483af0901018e2f7805a80bf1b4c370405b8d961b82008c0110bcd01660db807680af07e45f240519e562032027c6b30b65011602b856a8087098433840419e5623d416788de80730c4c2ab4037863a22a2008c0110b4d00d629382ca806726942d44031a0d219b200ac5e916d5004e35a8f188017002c47f40118022004c30a80310d66148478c822300be005430a85a50bba113c0278516806314843598c4e802b07ec1c940138026017c2908013064e12d400880150026185429086b3053212d478c8429035201f200ec5f50d9e045c4a740158c2a117c467818e8027004c19680150862148430a801d16a600c400884290d6600cc14387650b262eec5f6869d1506156a019c6b3086210a45a9850d0b7e41a2018c011002a10c430a83930852160c10480111056173a00ec6b31e3201f200ac61502ce148400886150856063c30a85210d661b0c1988b3d093e19f419680dd15c217bc14a40138c2a148466840118a421acc19e83648013118c04785fb0d8d000e08c800315e20c4c004870b002231ec0a581410026374432388eb10d2078408888f5002a05e419f80bb0ad22eea00acbcd17fd00460018af1062600243858e15003a38ac0678015111a3744475891b0c8e2c846d681b300621bbc3808010806301a432f9078803b0c4c0018af1003a04fc32388eb0d9e23fa00ec31300121c2c00182d315e238546e8801d19e6143c37787030062191c18b403186261c2c0018cf316422ffc18786db04ba2eec4f0401d9f8613ac6f7825d025a108200ac0cf04f604fc57a8d7d03b636b2009c00315e20c4c0a58141111a191c47540118d9a07a2004c00306263b344cb8ac903f6014c078802f001208442e58261015e2d74157806502f6257433286ae80130c4c4cb800315e200247158dff05d20a0447588ff11220d540a5813f18d635cc7a380d11c69002e36688f480130e04189899700062b2457888eb0c8e073c36d89e08007002418983691d9a000c48d8709062623cc36d86af0bde18d40058b848007005418988f304da16bc0ac801d062623cc1b480091d9a09b42d781590c6a265c0888211184a2044008800317d617b4052401195e2387c6f08d93054e38da001c00312a5002618988f30012004c008801d8d5e1b6c2f78073003a011c2128154802f238c48a831511f1005614887f68027002413680a68023203400886cb11c9004636588fc80130a44189836f0fee0022006c8c5118e0c54464400b9e560c4c28440038c5618944a8400184e2002c6dc8e090022000406880128003003470380031c0a2af482686f3001636e400880011a52252c00940038022002c6dc8015002e000c0e481f2802f38147058015001636e4008800d1c0e11bc2af8e0907da004c0058db9001a381c0008d29006a034401c806d1c061bcc38e848d088a11241b68cda802b00c463081830996002c6dc8e051c160fd42688e0d006607bc702801519b6382402880171c0500ce7028e0b09a238340188c610996002c6dc81ef1c0a382c1fa800b1b7200440e48033002203ec0008d29006a060c0058db9001a381c702838b00c201e400a8cdb032a368470480eb01a2005c0368e030dd20e4436b81f5005d00ce0c1800b1b72))) (q (q (ReplayFast.packedGroup 6 0xc02d805080af013c7958003002a21140ff848f121a1abc48a88d7122623ac04185d50afa068c15d8057033e0514020890b172a055c09f8d87099e0bb440280fa80af243448a81a31d0d013e01085731ca639240498c7118ca394c0d68e57012631c40d48e43160a3894064804f002a1b6c35580651606245c34f80b1015e02cc6e4802311e608fc2ad813d1c7639546ba865304fa11d426980d0809f390c6758c691cae390c5828e251ada17c472c80c1009e2fd400040538a6e00d201bc05314ed00d6047801b806a253c00d89350072239c2cd807e806b00dc48d401b806a006c36886e1055231940954035923600d448d852700ae017a01ac61500bd006e79580390736006c2cd812e80370e6c01c88e71e5623fc0288527007e047c00d84c7077e24fc0328c6910ea253c048808111aa00d448283690e16025408180731821025601f8993031212e424a816302fe0c240b08dad09a63562039c01b023e0ebc00f807302021d743a2891b0736024479a89550da61a0c37040918baa05a203fc87505a60144048807f12760e94083812f0c0e1a7c33986a90baa077a048c2d3012224ec1d28f2b025d0246292803f127e246c36986e1022a1a0c4aa8f2b0d2a15f448d82d300a223fc15d88a311aa0ae430b870b00ae057c2cb8b8b02ca1f6a03fc525007e24fc48d8f2b11fe1b4c37081150d06255445188d50572185c1b4870b00ae068c7324077834e31ba034c8e700cf1b3c46b40538d361aac0e38579029a04b2023c06711dd011607f893a80730c740014037802a017a018c59f01e5004e29e8537114d000e4ac8003122210b4001c003063200dc35785ed0d5619fc01889970676014c04a80a3002500c618c870b006100de018831900161c2a018c31900061abc010800b00560da401b85a5006200e463b81b31cc900e60d481bf18f500de010802b0d560c6400583690cf21abc0528003006e0afc0228128806f0f1414b80319cc231d40d38e5e8007000c010c8450db9000e18c8ecd06d200ac36d88a90152024405286ab023a04fc0f882eb0d1e1a6c35f86c1068200c4299812b073600dc0018039002a0f2c01083c480730c647668369055e1b840918191028a18a2001c0031c7900de119834f051e05143db403189620baa015c31d18ca00ac1a18037023209bc31a80ad034900ae015863500e6011c054402b8db6037c05980af005601bc0cb817b0af100ae06f857700560504018831900160da40ca40318632002c1b481ba8057037c2bb80af18ca0c64005836902aa2c8409e802b058e02ac1708225002a15ec1f7819517f21622005c0a10632002c18e80b480170cec16186b5014a0c747848f0b023a044416e800b0436085c25685a50b4600c40ac8b470d861aac1cc8187085e066a018c33b05863c2435a831901461b0a005c33b05863c2418c80310146029435a833b063a01a411783c505863c240058579029604e2018c31d0d560cec1618f09063a0b7478581fb0bca2fac08e809500ee1a6c2ba81d701e200c2005c33b05861ad418982dd01fa01fc0528f0b202e002c14b857517d608bc0ac81db168d002e189899705860cec16e83190b46004c05182c306760c4c16e89970632000c07e807f03522bc40ee800b0c6a23cc01c40fd86260c6405ac2f7132e050409f8b9d01f901fe03f817502560b0c19d8313132e0c6413780b482eb01fc18989970632000c161833b05ba2bc40ee8635015e02cc47986ab06260c6434e800b0ab6191401c84d1013205d472f41dd80fe04aa0acc0b10bb618d40ac41db862602ac126807700fe15d430b81d78cda1a6c8348a71073101fe1898f0b014a0b0c19d82dd0d6a01fc2d28045043e1a6c12682bf0c3a15d407882610061002e18c800a838f071c292808e838f149450f41bb869602dc27e41958e161e320c9c01514ed05f60a7812a82cf3a2474a80931925034e06981d6827304e40ed414798ba316c04c8c58827304e463681bd1c8104e60e481bb18dd04d60bd82b8822f071c58440f1816608dc0c9404d855e039201fc49d0d3a077405281e1181e2d7c36d84c50b1e366435c817d009a00fc2c083bb022e309c27381350272051c58481f707f63864437404d83c22d7c0be8c0f0d3a3c8409c804d032a098a026c1dd03c21b6c34e8f2102722d7c0be849d0b1e36642628af7161205240b38c0f0166013407884e480f739ac03d82de83c31a7424e82c083bb127434e8479002a149453b41db9c8631c40df8e48831f0ce40cb4021831e00841c789f083b30514087839483af05f40ae41d58d9e24320c4c0d302fa130a03ec18900f907461e985b4839f0f542da41cd87a216d20e5c39d0b6907261f285b48387120c2da41bf87d616d20dec3f10b6906ee1fe85b4836710042da41b1880a16d20d6c3f30b6906ae24585b483530f9c2da41a7880e16d20d1c3d70b69067e27885b4833b13cc2da419b89f614c20cbc4fb0ab9065627d8558830313ec0c0417f89f605fa086c51b02190626218810c830f10dc08641858a8e04320c1c523021905f628f810c82f714740864177894a0432063c0c7035505ae00a816a826f0e4409b401980ba00620bac90d127e0d4c478412f927623fc09788e682e316d4119828f069e0acc23b416f91e20c5446e416d881e0b6c2da416b9dde22aa0b4c40b0b69) (ReplayFast.packedGroup 6 0x1ec67d803d1be9020669b8e2b19ce35cc0c58087168a1ff46d2407b88d201ec67f8cd919be330c2dc81b501d501ee01e8dfb1bca34942dc865d11790176008800b000e0364070807303ea00b402e8ddd1b8a335c0e48dd90d461f842d28595088a00f46db405d83ea00b408280991baa370466986a30fc216942ca8445007a36ca018c029015e01cc003800f005a007c16880590022002c0fa803100ba041404c8dd500fe01ea02ec0110016001c06c80e100e6030c0168ddd1b8a357c66b8061039211a413e81c11bb2032c35187e10b4a1bd422286e71b6d00c600380e101b200a40578073001e00b400f82d100b20d2402f800b00560494008802700ba0724061803100fe008a02ecd8919f63524719805d03160de40668895090a223a013c105013215b401340598af21b0459f84da804f06dc1a4802b0052007c0318b5b149a017c09280270102016403f8d3e80bf00b400f805e810329340db802700b234cc695837905de273a02cc1b7018e041c4b48ce320560162013cd83197e34143f0844506ed008e0118d09198636240138d72804701740408dff1a5e337c0118e1a810306dc14082ef010233ec6a4841b038603ba040c2ef050206dc0e48469006203b407380ef01023cec0d18cc7171234da03ec07b1bba371468f8d5f1b7e11a413e81c101d20bbc06a407b8132018c6ad81331b75006600380d900e6030c0fa806500e2377c6ae8dbd19aa376c031850701d20a0401d80cf039a0062038c00701b203840268cdd19fa339466082ef06f2242c0ce89ce809b019400f8073031601340318e8705ae074403080cc80c70514526404d8076062c0db800701c207d402684450fc2014c4b480e900323e2c0e5873900b238b2029cd8d1b0e06a46c2404d836e04241bb8d8d1ae206741bc890a806700cc02680531b9a02646e8405382120ddc2b68d7c809b34f404c8d38806733bc04c8cf2802705c400d400f815e02c41b380110016001c06c80e100e600b4014800f029e004c2ef86a30013006c1a7808b006206740a2834b0466166c327800905fd00c673d8d451cea38bc6ec8cf7004f0184011c4690316033200dc01b1cca39ac0e48e608037006c73181a91cbd004e003801f001e052400886a70052002c03985f10b92004c541852d0fc207ec2d6401b820a026472e4013816208fc0598651015e0d9c038855b00621e341a7828f033a01ec74685671bb9003e003801f0016036405d802b00e602cc05780290db61aac09e869b02aa04942cd855b001d0046005807302da1f845418a76801f02c478d8131032a00c2005c1c700e615e453b4009804e1fac04c8518800f004c1288007007e003c009800b016600b40528073015e00a400f80330012005400d80b900223a9c2ad80d316123bec2e040098026001c0e38073001215e40464009803e008c0098249000e003c0398009012d008e052802280673cac4794007800e005404840238be205a2003c169014a17c409581690fc20e6c0078013001601cc0578029003e03940038b1508b215e401983130d4e17f424a831b02a604f426e806302ee014c050400f802604ac0078b19002a0924157400f816600b409580dd02d2004c00586b500e602bc01f81c70af2008c00a80b90cce19942ad86c31156117c085800f00f9008e0e380a5025605a400982f50c960aba009cf2b0025001e00a800701120132009c013002a29dc0398b9500e62a0c3f0812a802700e40578029002605e40c081830c1a0242009c0730026006e011812a802702bc05180b30ab600a409e807314c2054c1898103003604ac05080a71632159c08d815b129a3ad41a58b5b0242004a052c0a510ba0c6c2ef86830ae90296052885d0bbe01cc057812b163204dc01f81c70606054a053c147034e06f46ee40a58d3602cc01688f312ce2fb2051c03f01232c64095407381be05a406f807303e204ac0c98b1880e7037c09580910b4a03e40f88015007e037c09580b310920284039818902b6034c57a82510ec102860b380a11916026464c40a1834e06f47464073812a243436980728123024406f812b01b6038c05980b1005a007c2f883c90c2a161c17c866c812b14d429e894c80af015c486409181be04ac06d80bb0d36177c58c818d17d9023e0d586e080c72d6c52688f503c621ba018c369069602dc0b9401b8036013c01c8063029e189c0488095014205a4353808f038a00c432440a18036013c0a6852d13d102562cd89e88123013c00d814d038e15e44f4408f809e05f400d408b869e043c23b4063811600d403184148117006c0a7804e8037019400d85ef0db9006e00d8065009e353c04582431a0d022e26a8d468037019400d8581121a020e367803480371b8470c836b127a1b2c00d407382762bba032c04f00ca354c6a780731a8e024c623891718ca2c0c0a48d1d000a02bc0598d0709aa020c01f81c70312130c5ca81af094606845848d511a26158c04d4083809e01946a98d4f1a8e024c62380730292341c48b8d1d036a2c0c0618c65000a0c6c5828d350056018403f8d2d04f60204691825f0116073c1c180c4810316944a1407f960602c40258199047e177c58c40739a9e350c0d48d4680cb351c0d68d4e80bf0e5c0464051814e0d4c46b404f80a2013c00180f480af3cac0b740479e56011a028c057009e)) (q (ReplayFast.packedGroup 6 0x43c01a8697057615f4367890d1716002c24a849909c2061450f400780d20aec0ec4005808a001c0028011004900160028415000a05a2003cc3b000b002c00989e9001a131c00381c705723cac01f8b95001207c40f581891326001434584db0d7e16842fb81970649003600780370be1001e79589590e16006c1b48017001a001a00dcb951139006679586cf11d50006486849b092e242c0c4800100323a3c2678d8a8033135c2668d90802f071c00484c30cfa004e77786dc8007000c0f1400182860002008c14f000100360a8800080171a9c0004009829a0002002c001038e130c25184c9031200fc18d8b9d022e154403c815280070c4c000c573009e002436d803500060084427800100ae002c00b81a3000a00440208015033e14e4111800d003e37d4732820d00a1001601080030db6000402b884f002e068c004800b006a013c35786ab0cfa00140d38145002604045ca8067122e006400a85bb0dc2044c0154019844600341068c5e800b005c0d1800b000a088c0068067041a37d2002c01500b5000600480030042013c01a801918ca001400d8015055e00044d38f388003013c010801b002a1b840898009055e006400086af18ca0264082801d122e388c541806c803b00543708009055e0aac0368e208037013c010801900060024002801d0035000636d8001005a009a002c6351e2e26040248005005d006e6f580991bcd002642786db006a000c2b9802300ae006c00b86dd002a2114355800d034619fc01480090026051408780311cea14cc3aa83c480131b743558003006a1b6c2b9802300362114357867f005219f40e384c1057215e448b800880633a3401883690e163992018c33d031e04d2014c01700ae068c020819f0a723a3400f855b1cca074c76a870a80371b7400d826d00061b6c01180570052005442286af05721aac00685d5038e19fc0098ed5049a05140878497173a1b7c32388fa803709b4059870b006202fc422800718d2006a018c0230e16000c13680bd0db6015c01a803108fe11f402780b7173a2bec086853d1cde399c04c884500b500c627f86dc8057242446c831511d900960e384c2804700842b98023004a1abc00785f0804b013c0158025005b320c016402b8006005401886db00560002018c63500920014113402b8c2e19b40fc847f18ca049c37885788053213c5784013808e242a006c91311c20c5447b400b9e560032000c027004631940008013009e06c404c809d005631a448b80b300de00140058ce91c9a15b44988113089200a45738e47038e021404a8761030e1182015c027005a013a009c0270026026402740138046004c0138e41020a013a009c02718d2013c06f800500160ebc2b68063127900060118c65004e195434186af0d56013c064869f013200b45818917016201bc4798e4d0016010c015823f002611ac2b081b9088a0004140884301ad00ae01186af004e013c0168b0300de012c355867d002a0f144558af70056071c2e2815c805b02640828e40805708740138023009e0264355869f0d5e2c0c48b88f31c9a010c2b089108053018c566819d15cd009e53b8655108a1abc355869f004a389c0278e4b08d2006403081c91c8a2c0c48b88f31b96015471e4025908a013c00c8c831c8a072472540238032013a00fc09f1d19006600c80771c95006604c81bd18e5004e71c80991c7900460478040801f005436e400986d21c2c003c009000e069c04c8c76801331e473180931cd5001e63d81bd1cc900160fa802d0052007c05880af0166030c03980070056038406c8005002a1a0c0358f2b11e608fc007814f02920044351800900360b4402c801900fa009c0114011800e001434180b301c202c4035800f0d4e053c06c81c7099200440b5400f800a1a0c00380e1002a0364355867d001e071c26088ab0023161c30a80f70cd9003e00380050d0601cc01480af1e561b6c09e815511e600b400a86a30066004a002cf2b0009002e6e580991b8d0016008800b000e038403981f5005a0014012800f1bbe376c6e181a91bae1a8c3f085a50b2a111401e8db4801f001c005800f006600140328025003e02c4057807300be00a401682d100b201340c580311cd60b5c6c681fb168a37e46d887fd08b500c601280070016003c019800500ca062c01d801f002202c4057807300be00a401682d100b202cc031803100a606d40748a6d018e1c640ce89b68063062c01686a30fc201fc2ef8445064e0944084864d00ea21ca012c007000a03640398cd5001e0c7c005803300ca00a4057802d003e0b4402c8cfd00c6017c6608a6d0e323dac20f8ccb002233e40d48cf500fe01c45a28cf0800b02bc039800701b2003c005803300be00a4016801f05a201640158031004a001402e809900c632fc5ad8a4d036a2e7c536405f805204f434e81490d5500ce01480af00e6001c016801f05a20164015812511e6017a018c025005202bc0398007001e00b400f82d100b2002c018805d0ada018c04c810501b201ec35187e1088a0c9c0198d05031621ba019c1b5013604240198b451a2101ee6c18d3f036a031a012c031004a23cc00d40258062017401480af00e6001c007802d003e0b4402c801100160364070802b018602cc05881f50d461f842d285950bbe111403f82510c9a092401281250102) (ReplayFast.packedGroup 2 0x3901061b74341891500021b7401a8015096d00060028035003200d400380690dba160400080090006125c0ea400380061b3c435859b115d00261d286cf12120f0c457400180020e6c19040018d2e0aec2be8b8b0b0217bc3678000800f01a4003803500120dac0ea400982be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31160 : (runProg 6 (evenMask 217) (s31160,get4 s31160 0) p31160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h85 h96 h99 h104 h108 h124 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u21 := (R u85 Z1023 85)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s31160 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 (R u65 Z849 65) 85),(R Z5512 u96 96),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1833,Z6572,Z1833,Z1833⟩,⟨Z2757,Z7588,Z2757,Z2757⟩⟩,⟨⟨Z269,(R Z4953 u96 96),Z269,Z269⟩,⟨(R u7 Z1146 7),(R (R Z5642 u96 96) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6859 u108 108),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2958 121),(R Z7813 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z436,(R (R (R Z5102 u20 20) u84 84) u96 96),Z436,Z436⟩,⟨Z1385,(R Z5831 u127 127),Z1385,Z1385⟩,⟨(R (R Z2318 u46 46) u61 61),Z7039,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3382⟩,⟨⟨(R Z651 u69 69),(R Z5341 u96 96),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u64 Z1624 64),(R Z6208 u99 99),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u57 Z2518 57),Z7264,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4138 u20 20) u84 84) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z911 u84 84),Z5559,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1888,(R Z6656 u104 104),Z1888,Z1888⟩,⟨Z2825,Z7689,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z309 7),Z5007,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1203 u20 20),(R Z5679 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2117 121),Z6885,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u76 Z482 76),(R (R Z5130 u20 20) u84 84),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),Z5956,(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨(R u126 Z2382 126),(R Z7088 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3430⟩,⟨⟨Z692,Z5400,Z692,Z692⟩,⟨Z1724,(R Z6280 u108 108),Z1724,Z1724⟩,⟨Z2598,Z7322,Z2598,Z2598⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4422 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R Z5594 u96 96),Z969,Z969⟩,⟨(R Z1922 u69 69),Z6733,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2854,(R Z7741 u99 99),Z2854,Z2854⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5053 u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u121 Z1265 121),Z5733,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6912 u104 104),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u76 Z574 76),(R (R Z5165 u20 20) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u126 Z1544 126),Z6032,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2423,Z7146,Z2423,Z2423⟩,Z3489⟩,⟨⟨(R u7 Z722 7),Z5428,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,Z6360,Z1756,Z1756⟩,⟨Z2643,(R Z7437 u99 99),Z2643,Z2643⟩,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4707 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u85 Z1103 85),(R Z5622 u96 96),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1975,Z6808,Z1975,Z1975⟩,⟨Z2897,(R Z7772 u108 108),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5082 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1338 u122 122),Z5796,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6982,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3323⟩,⟨⟨Z606,(R (R Z5246 u96 96) u127 127),Z606,Z606⟩,⟨Z1574,Z6116,Z1574,Z1574⟩,⟨Z2459,(R Z7208 u99 99),Z2459,Z2459⟩,Z3570⟩,⟨⟨Z774,Z5459,Z774,Z774⟩,⟨Z1791,Z6444,Z1791,Z1791⟩,⟨Z2695,(R Z7485 u108 108),Z2695,Z2695⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3840,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 (R u65 Z856 65) 85),(R Z5516 u96 96),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1837,(R Z6588 u108 108),Z1837,Z1837⟩,⟨Z2766,(R Z7592 u104 104),Z2766,Z2766⟩⟩,⟨⟨Z288,(R Z4978 u127 127),Z288,Z288⟩,⟨(R u71 Z1161 71),(R Z5647 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2042,(R (R Z6865 u99 99) u108 108),Z2042,Z2042⟩,⟨(R u121 Z2962 121),(R (R Z7824 u99 99) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5116 u20 20) u84 84) u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1389,Z5838,Z1389,Z1389⟩,⟨Z2326,(R Z7049 u108 108),Z2326,Z2326⟩,Z3388⟩,⟨⟨Z657,(R Z5346 u96 96),Z657,Z657⟩,⟨(R u1 Z1666 1),Z6224,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),(R (R Z7274 u99 99) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4154 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z915,(R Z5576 u127 127),Z915,Z915⟩,⟨Z1899,(R (R Z6676 u104 104) u108 108),Z1899,Z1899⟩,⟨Z2829,(R Z7698 u99 99),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z316 7),(R Z5028 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1212,Z5688,Z1212,Z1212⟩,⟨(R u121 Z2125 121),Z6890,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u124 (R (R Z3118 u108 108) u122 122) 124) u128 128)⟩,⟨⟨(R Z514 u12 12),(R (R Z5135 u20 20) u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u85 Z1475 85),Z5972,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u126 Z2390 126),Z7097,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3446⟩,⟨⟨Z701,(R Z5414 u127 127),Z701,Z701⟩,⟨Z1739,Z6296,Z1739,Z1739⟩,⟨(R Z2608 u122 122),(R Z7363 u99 99),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4466 u96 96) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1054 85),(R Z5604 u96 96),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨Z1928,(R Z6744 u108 108),Z1928,Z1928⟩,⟨(R Z2872 u127 127),(R (R Z7749 u99 99) u104 104),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5060 u20 20) u84 84) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),(R Z5746 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6925 u99 99),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3231⟩,⟨⟨(R u76 Z580 76),(R (R Z5172 u20 20) u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1553,Z6048,Z1553,Z1553⟩,⟨Z2429,(R (R Z7154 u99 99) u108 108),Z2429,Z2429⟩,Z3501⟩,⟨⟨(R u71 Z736 71),(R Z5433 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1761,(R Z6384 u104 104),Z1761,Z1761⟩,⟨Z2657,(R Z7448 u104 104),Z2657,Z2657⟩,Z3739⟩⟩,⟨⟨⟨Z141,(R (R Z4906 u20 20) u84 84),Z141,Z141⟩,⟨(R u85 Z1108 85),(R Z5627 u96 96),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u7 Z1984 7),(R Z6832 u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2925 u104 104) u128 128),(R Z7781 u99 99),(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5088 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1346,(R Z5801 u127 127),Z1346,Z1346⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6994 u99 99),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3351⟩,⟨⟨Z621,Z5293,Z621,Z621⟩,⟨(R (R Z1601 u96 96) u127 127),Z6148,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u64 Z2464 64),(R Z7222 u104 104),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3593⟩,⟨⟨(R Z783 u12 12),(R Z5480 u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1821,(R Z6508 u99 99),Z1821,Z1821⟩,⟨(R u124 Z2703 124),(R Z7526 u104 104),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z887 u20 20),(R Z5531 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),(R Z6612 u104 104),(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨(R u126 Z2807 126),Z7596,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4985 u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 (R u71 Z1169 71) 85),Z5655,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨Z2054,(R (R Z6874 u104 104) u108 108),Z2054,Z2054⟩,⟨(R u57 Z3029 57),(R Z7831 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z469 76),(R (R (R Z5120 u20 20) u84 84) u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1393,(R Z5849 u127 127),Z1393,Z1393⟩,⟨Z2336,(R Z7061 u99 99),Z2336,Z2336⟩,Z3415⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5352,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z6244,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),(R Z7288 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3663⟩⟩,⟨⟨⟨Z35,(R (R Z4178 u20 20) u84 84),Z35,Z35⟩,⟨(R Z940 u20 20),Z5581,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1905,(R Z6700 u108 108),Z1905,Z1905⟩,⟨Z2836,(R (R Z7713 u99 99) u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z321 71),Z5037,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1231 u84 84),(R Z5697 u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2140,(R Z6894 u99 99),Z2140,Z2140⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z519,(R (R Z5141 u20 20) u84 84),Z519,Z519⟩,⟨(R u85 Z1481 85),Z5996,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2396,Z7119,Z2396,Z2396⟩,Z3456⟩,⟨⟨Z705,Z5420,Z705,Z705⟩,⟨Z1744,Z6316,Z1744,Z1744⟩,⟨Z2613,(R (R Z7388 u104 104) u108 108),Z2613,Z2613⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4554,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1067 85),(R Z5610 u96 96),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6764,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2876 u127 127),(R Z7753 u99 99),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5068 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),(R Z5767 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z6937,Z2194,Z2194⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u76 Z589 76),(R (R Z5183 u20 20) u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1558,(R Z6076 u99 99),Z1558,Z1558⟩,⟨Z2440,(R Z7164 u104 104),Z2440,Z2440⟩,Z3545⟩,⟨⟨(R u71 Z745 71),(R Z5437 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1766,Z6412,Z1766,Z1766⟩,⟨(R Z2664 u99 99),(R Z7457 u108 108),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3753⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4915 u20 20) u84 84),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1114,(R Z5632 u96 96),Z1114,Z1114⟩,⟨(R u7 Z1992 7),(R Z6843 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2930 u104 104) u128 128),(R Z7793 u108 108),(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5093 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1364,Z5817,Z1364,Z1364⟩,⟨Z2247,(R Z7004 u104 104),Z2247,Z2247⟩,Z3357⟩,⟨⟨Z632,(R Z5314 u96 96),Z632,Z632⟩,⟨(R Z1605 u127 127),Z6168,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z7243 u104 104),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,Z3609⟩,⟨⟨(R u76 Z802 76),(R Z5498 u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1825,Z6532,Z1825,Z1825⟩,⟨(R Z2715 u84 84),Z7540,(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4050 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z907,(R Z5541 u127 127),Z907,Z907⟩,⟨Z1871,(R (R Z6636 u99 99) u104 104),Z1871,Z1871⟩,⟨(R u126 Z2815 126),(R (R Z7613 u99 99) u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4996,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R Z5662 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),(R Z6878 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R (R Z7845 u104 104) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z478 76),(R (R (R Z5124 u20 20) u84 84) u96 96),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u124 Z1424 124),(R Z5861 u127 127),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2346,Z7073,Z2346,Z2346⟩,Z3424⟩,⟨⟨Z682,Z5375,Z682,Z682⟩,⟨(R Z1706 u99 99),Z6264,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7300 u99 99),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4370 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z964 u84 84),(R Z5589 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1918,Z6716,Z1918,Z1918⟩,⟨Z2848,(R Z7734 u99 99),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z329 71),(R Z5046 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,Z5717,Z1235,Z1235⟩,⟨(R (R Z2161 u46 46) u58 58),Z6898,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u76 Z526 76),(R (R Z5151 u20 20) u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1496,(R Z6016 u108 108),Z1496,Z1496⟩,⟨Z2407,(R Z7138 u99 99),Z2407,Z2407⟩,Z3471⟩,⟨⟨(R u7 Z714 7),Z5424,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1752,Z6340,Z1752,Z1752⟩,⟨Z2632,Z7413,Z2632,Z2632⟩,Z3722⟩⟩,⟨⟨⟨Z88,Z4603,Z88,Z88⟩,⟨(R u85 (R Z1074 u69 69) 85),(R (R Z5616 u96 96) u127 127),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨Z1968,(R Z6786 u99 99),Z1968,Z1968⟩,⟨(R u64 Z2886 64),(R Z7762 u104 104),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5077 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5785 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2207,(R Z6955 u108 108),Z2207,Z2207⟩,Z3318⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R (R Z5189 u20 20) u84 84) u127 127),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1566,Z6100,Z1566,Z1566⟩,⟨(R Z2451 u127 127),Z7179,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3563⟩,⟨⟨(R u71 Z751 71),(R (R Z5442 u96 96) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1779,Z6428,Z1779,Z1779⟩,⟨(R Z2689 u20 20),(R Z7464 u108 108),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4936 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R (R Z5637 u96 96) u127 127),Z1129,Z1129⟩,⟨(R u7 Z1997 7),(R Z6851 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),(R Z7801 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5097 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1376,Z5824,Z1376,Z1376⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z7017 u99 99) u104 104),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3375⟩,⟨⟨(R Z646 u69 69),(R Z5327 u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1614,Z6184,Z1614,Z1614⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z7254,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,Z3632⟩,⟨⟨(R u65 Z840 65),(R Z5507 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1829,(R Z6552 u104 104),Z1829,Z1829⟩,⟨(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R Z7557 u104 104) u108 108),(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R (R Z2743 u21 21) u54 54) u61 61)⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R Z5513 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1834,(R Z6576 u99 99),Z1834,Z1834⟩,⟨(R u85 Z2758 85),Z7589,(R u85 Z2758 85),(R u85 Z2758 85)⟩⟩,⟨⟨Z270,Z4955,Z270,Z270⟩,⟨(R u7 Z1148 7),(R Z5643 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2031,Z6860,Z2031,Z2031⟩,⟨(R u121 Z2959 121),(R (R Z7818 u99 99) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z440,(R (R Z5108 u20 20) u84 84),Z440,Z440⟩,⟨Z1386,Z5832,Z1386,Z1386⟩,⟨(R (R Z2320 u46 46) u61 61),Z7044,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3384⟩,⟨⟨Z652,(R Z5342 u96 96),Z652,Z652⟩,⟨(R u64 Z1626 64),Z6212,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u121 Z2535 121),(R Z7265 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4139 u20 20) u84 84) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z912 u84 84),Z5561,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1893,(R Z6660 u108 108),Z1893,Z1893⟩,⟨Z2826,(R Z7690 u99 99),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z312 7),(R Z5011 u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1205 u20 20),Z5683,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2119 121),Z6886,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3059 121)⟩,⟨⟨Z483,(R (R Z5131 u20 20) u84 84),Z483,Z483⟩,⟨(R (R Z1470 u30 30) u61 61),Z5960,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),(R Z7090 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3441⟩,⟨⟨Z693,(R Z5402 u127 127),Z693,Z693⟩,⟨Z1726,Z6284,Z1726,Z1726⟩,⟨Z2599,Z7323,Z2599,Z2599⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4441 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1050 85),(R Z5595 u96 96),(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨(R Z1923 u69 69),Z6739,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2855,(R Z7743 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z334,(R Z5055 u127 127),Z334,Z334⟩,⟨(R u121 Z1268 121),(R Z5737 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6913 u108 108),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩,⟨⟨(R u76 Z575 76),(R (R Z5167 u20 20) u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u126 Z1545 126),Z6036,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2425,(R Z7147 u104 104),Z2425,Z2425⟩,Z3491⟩,⟨⟨(R u7 Z723 7),(R Z5430 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,Z6368,Z1757,Z1757⟩,⟨Z2644,(R Z7439 u104 104),Z2644,Z2644⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4726 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 Z1104 85),(R (R Z5624 u96 96) u127 127),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R Z1976 u104 104),(R Z6811 u99 99),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2905,(R (R Z7777 u99 99) u104 104),Z2905,Z2905⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5083 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1339 u122 122),Z5797,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z6985 u99 99),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3324⟩,⟨⟨Z609,Z5261,Z609,Z609⟩,⟨Z1578,Z6120,Z1578,Z1578⟩,⟨Z2461,Z7217,Z2461,Z2461⟩,Z3572⟩,⟨⟨(R Z779 u12 12),Z5460,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1818,Z6448,Z1818,Z1818⟩,⟨(R u124 Z2697 124),Z7491,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z864,(R Z5517 u96 96),Z864,Z864⟩,⟨Z1838,Z6592,Z1838,Z1838⟩,⟨(R u126 Z2800 126),(R Z7593 u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z291,(R Z4979 u96 96),Z291,Z291⟩,⟨(R u71 Z1163 71),(R (R Z5649 u96 96) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2047,(R Z6866 u99 99),Z2047,Z2047⟩,⟨(R u121 Z2963 121),(R (R Z7825 u99 99) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5117 u20 20) u84 84) u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1390,Z5839,Z1390,Z1390⟩,⟨Z2330,Z7050,Z2330,Z2330⟩,Z3390⟩,⟨⟨Z663,(R Z5348 u96 96),Z663,Z663⟩,⟨(R u1 Z1672 1),Z6232,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),(R Z7276 u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4158 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z916 u84 84),Z5577,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1900,(R Z6680 u104 104),Z1900,Z1900⟩,⟨Z2830,(R Z7701 u108 108),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z317 7),Z5031,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1224,Z5689,Z1224,Z1224⟩,⟨(R u121 Z2126 121),Z6891,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u124 (R (R Z3120 u108 108) u122 122) 124) u128 128)⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5137 u20 20) u84 84) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1476,Z5976,Z1476,Z1476⟩,⟨(R u126 Z2391 126),(R Z7100 u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3449⟩,⟨⟨Z702,(R Z5416 u127 127),Z702,Z702⟩,⟨Z1740,Z6300,Z1740,Z1740⟩,⟨(R Z2610 u122 122),(R Z7365 u104 104),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4467 u96 96) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1056 85),(R (R Z5607 u96 96) u127 127),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨Z1931,(R Z6757 u99 99),Z1931,Z1931⟩,⟨(R Z2873 u127 127),(R (R Z7750 u99 99) u108 108),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5062 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R Z5749 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,(R Z6927 u104 104),Z2189,Z2189⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u76 Z583 76),(R (R Z5173 u20 20) u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1554,Z6052,Z1554,Z1554⟩,⟨Z2432,(R Z7155 u99 99),Z2432,Z2432⟩,Z3503⟩,⟨⟨(R u71 Z739 71),(R Z5434 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1762,Z6392,Z1762,Z1762⟩,⟨(R Z2660 u99 99),(R Z7449 u108 108),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3741⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z4908 u20 20) u84 84) u96 96),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u85 Z1109 85),(R Z5628 u96 96),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u7 Z1986 7),(R Z6835 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2926 u128 128),(R (R Z7787 u104 104) u108 108),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5089 u20 20) u84 84) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1347,(R Z5806 u127 127),Z1347,Z1347⟩,⟨(R Z2241 u99 99),(R Z6996 u104 104),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3352⟩,⟨⟨Z625,(R Z5297 u127 127),Z625,Z625⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z6152 u104 104),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u64 Z2471 64),(R Z7223 u108 108),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3594⟩,⟨⟨(R u76 Z791 76),Z5483,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1822,Z6512,Z1822,Z1822⟩,⟨Z2704,(R Z7527 u108 108),Z2704,Z2704⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,Z5534,Z895,Z895⟩,⟨(R (R Z1867 u99 99) u104 104),Z6620,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u126 Z2809 126),(R Z7598 u99 99),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4987 u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 (R u71 Z1171 71) 85),Z5656,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z2055,(R Z6875 u104 104),Z2055,Z2055⟩,⟨(R u57 Z3030 57),(R Z7837 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5121 u20 20) u84 84) u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1394,(R Z5851 u127 127),Z1394,Z1394⟩,⟨Z2342,(R Z7063 u104 104),Z2342,Z2342⟩,Z3417⟩,⟨⟨Z679,Z5357,Z679,Z679⟩,⟨(R u65 Z1695 65),Z6252,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2556,(R Z7289 u108 108),Z2556,Z2556⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4186 u20 20) u84 84) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z941 u20 20),(R Z5583 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1908,Z6708,Z1908,Z1908⟩,⟨Z2838,(R (R Z7714 u99 99) u108 108),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z322 71),Z5038,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1232 u96 96),(R Z5701 u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2151,Z6895,Z2151,Z2151⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u76 Z522 76),(R (R Z5142 u20 20) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u85 Z1484 85),(R Z6004 u99 99),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2401,(R Z7121 u99 99),Z2401,Z2401⟩,Z3458⟩,⟨⟨(R u7 Z707 7),Z5421,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1746,(R Z6324 u99 99),Z1746,Z1746⟩,⟨Z2619,(R Z7404 u99 99),Z2619,Z2619⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4558,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R Z5612 u96 96),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z1955,Z6770,Z1955,Z1955⟩,⟨(R Z2877 u127 127),(R (R Z7759 u104 104) u108 108),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5069 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1288,Z5771,Z1288,Z1288⟩,⟨Z2196,(R Z6939 u99 99),Z2196,Z2196⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R (R Z5184 u20 20) u84 84),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1560,Z6080,Z1560,Z1560⟩,⟨(R Z2448 u127 127),(R Z7165 u104 104),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3547⟩,⟨⟨(R u71 Z746 71),(R Z5438 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1770,Z6416,Z1770,Z1770⟩,⟨(R Z2665 u99 99),Z7458,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3754⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4916 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1116,(R Z5633 u96 96),Z1116,Z1116⟩,⟨(R u7 Z1993 7),(R Z6844 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),(R (R Z7798 u99 99) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5094 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,Z5819,Z1372,Z1372⟩,⟨Z2253,(R Z7005 u108 108),Z2253,Z2253⟩,Z3359⟩,⟨⟨Z635,Z5315,Z635,Z635⟩,⟨Z1611,Z6172,Z1611,Z1611⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z7244 u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3610⟩,⟨⟨(R Z808 u96 96),Z5499,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1826,Z6536,Z1826,Z1826⟩,⟨Z2719,(R (R Z7547 u99 99) u104 104),Z2719,Z2719⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4082,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,(R Z5550 u127 127),Z908,Z908⟩,⟨Z1876,(R (R Z6640 u99 99) u108 108),Z1876,Z1876⟩,⟨(R u126 Z2816 126),(R (R Z7614 u99 99) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4998,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,Z5666,Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R Z6879 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u124 (R u121 Z3046 121) 124)⟩,⟨⟨(R u76 Z479 76),(R (R (R (R Z5126 u20 20) u84 84) u96 96) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u124 (R u76 Z1430 76) 124),(R Z5865 u127 127),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨Z2347,(R Z7075 u99 99),Z2347,Z2347⟩,Z3425⟩,⟨⟨Z683,Z5390,Z683,Z683⟩,⟨Z1712,(R Z6268 u99 99),Z1712,Z1712⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7302 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4371 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R Z5590 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1919 u69 69),(R Z6724 u99 99),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2849,(R Z7736 u104 104),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z330 71),Z5047,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),Z5718,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6899,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u76 Z529 76),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u126 Z1533 126),Z6020,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2408,(R Z7140 u104 104),Z2408,Z2408⟩,Z3472⟩,⟨⟨(R u7 Z716 7),Z5425,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1753,Z6344,Z1753,Z1753⟩,⟨Z2634,(R Z7416 u99 99),Z2634,Z2634⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4630,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z5617 u96 96),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1969,(R Z6788 u104 104),Z1969,Z1969⟩,⟨(R u64 Z2887 64),(R Z7764 u108 108),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5078 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5787 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2210,Z6961,Z2210,Z2210⟩,Z3319⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R (R Z5191 u20 20) u84 84) u127 127),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1568,Z6104,Z1568,Z1568⟩,⟨(R Z2452 u127 127),(R Z7195 u99 99),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3566⟩,⟨⟨Z754,(R Z5453 u127 127),Z754,Z754⟩,⟨Z1787,(R Z6432 u104 104),Z1787,Z1787⟩,⟨(R (R Z2691 u20 20) u60 60),(R (R Z7469 u99 99) u104 104),(R (R Z2691 u20 20) u60 60),(R (R Z2691 u20 20) u60 60)⟩,Z3775⟩⟩,⟨⟨⟨Z247,(R Z4939 u96 96),Z247,Z247⟩,⟨(R u7 Z1135 7),(R Z5638 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R Z6852 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R (R Z7808 u104 104) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5098 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1378,(R Z5827 u127 127),Z1378,Z1378⟩,⟨Z2295,(R (R Z7018 u99 99) u108 108),Z2295,Z2295⟩,Z3376⟩,⟨⟨(R Z647 u69 69),Z5333,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u64 Z1615 64),Z6192,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2507,(R Z7258 u99 99),Z2507,Z2507⟩,Z3633⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R Z5509 u96 96),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1830,(R Z6556 u108 108),Z1830,Z1830⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),(R Z7563 u108 108),(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z5514 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1835,Z6580,Z1835,Z1835⟩,⟨(R u85 Z2761 85),(R Z7590 u99 99),(R u85 Z2761 85),(R u85 Z2761 85)⟩⟩,⟨⟨Z271,(R Z4965 u127 127),Z271,Z271⟩,⟨(R u7 Z1149 7),(R Z5644 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2038,(R Z6863 u99 99),Z2038,Z2038⟩,⟨(R u121 Z2960 121),(R (R Z7819 u99 99) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z457,(R (R (R Z5114 u20 20) u84 84) u127 127),Z457,Z457⟩,⟨Z1387,(R Z5834 u127 127),Z1387,Z1387⟩,⟨Z2323,(R Z7046 u99 99),Z2323,Z2323⟩,Z3385⟩,⟨⟨Z653,(R Z5344 u96 96),Z653,Z653⟩,⟨Z1659,(R Z6216 u104 104),Z1659,Z1659⟩,⟨(R u121 Z2538 121),(R Z7267 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4142 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z913 u84 84),(R Z5565 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1894,Z6664,Z1894,Z1894⟩,⟨Z2827,(R Z7692 u104 104),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z314 7),Z5014,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1206,(R Z5686 u127 127),Z1206,Z1206⟩,⟨(R u121 Z2121 121),Z6887,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3060 121)⟩,⟨⟨Z491,(R (R Z5132 u20 20) u84 84),Z491,Z491⟩,⟨(R (R (R Z1471 u21 21) u30 30) u61 61),Z5964,(R (R (R Z1471 u21 21) u30 30) u61 61),(R (R (R Z1471 u21 21) u30 30) u61 61)⟩,⟨(R u126 Z2386 126),(R Z7091 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3443⟩,⟨⟨Z699,(R Z5407 u127 127),Z699,Z699⟩,⟨Z1729,Z6288,Z1729,Z1729⟩,⟨Z2602,(R Z7349 u108 108),Z2602,Z2602⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4442 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1051 85),(R (R Z5597 u96 96) u127 127),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1924,(R Z6741 u99 99),Z1924,Z1924⟩,⟨Z2857,(R Z7744 u108 108),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5057 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),Z5739,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6918,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,(R u64 Z3220 64)⟩,⟨⟨(R u76 Z577 76),(R (R Z5168 u20 20) u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u126 Z1546 126),Z6040,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2426,(R Z7148 u108 108),Z2426,Z2426⟩,Z3495⟩,⟨⟨(R u7 Z725 7),(R Z5431 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1759,(R Z6376 u99 99),Z1759,Z1759⟩,⟨Z2646,(R Z7440 u108 108),Z2646,Z2646⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4904 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u85 Z1105 85),(R Z5625 u96 96),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1977,(R Z6813 u104 104),Z1977,Z1977⟩,⟨Z2911,(R (R Z7778 u99 99) u108 108),Z2911,Z2911⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z5085 u20 20) u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1340 u122 122),Z5798,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2238 u108 108),(R Z6987 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3326⟩,⟨⟨Z615,(R Z5267 u127 127),Z615,Z615⟩,⟨Z1591,Z6128,Z1591,Z1591⟩,⟨(R u64 Z2462 64),Z7218,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3585⟩,⟨⟨(R Z780 u12 12),(R Z5463 u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1819,Z6496,Z1819,Z1819⟩,⟨Z2698,(R Z7497 u108 108),Z2698,Z2698⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,(R Z5518 u96 96),Z882,Z882⟩,⟨Z1860,Z6596,Z1860,Z1860⟩,⟨(R u126 Z2803 126),Z7594,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z293,(R Z4980 u96 96),Z293,Z293⟩,⟨(R u71 Z1165 71),(R (R Z5651 u96 96) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2052,(R Z6867 u99 99),Z2052,Z2052⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z7827 u99 99) u108 108),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z5118 u20 20) u84 84) u96 96),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1391,(R Z5842 u127 127),Z1391,Z1391⟩,⟨Z2332,Z7054,Z2332,Z2332⟩,Z3412⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5349 u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1674 1),Z6236,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2547 121),(R (R Z7283 u104 104) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4170 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,Z5578,Z917,Z917⟩,⟨Z1902,(R Z6684 u104 104),Z1902,Z1902⟩,⟨Z2832,(R Z7707 u104 104),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z319 71),(R Z5035 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5692 u127 127),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2128 121),Z6892,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u124 (R (R Z3121 u108 108) u122 122) 124)⟩,⟨⟨(R Z517 u12 12),(R (R Z5138 u20 20) u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u85 Z1478 85),Z5980,(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨(R u126 Z2393 126),(R Z7102 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3451⟩,⟨⟨Z703,(R Z5418 u96 96),Z703,Z703⟩,⟨Z1741,Z6308,Z1741,Z1741⟩,⟨(R Z2611 u122 122),(R Z7366 u108 108),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4487,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1058 85),(R Z5608 u96 96),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1937,(R Z6759 u104 104),Z1937,Z1937⟩,⟨Z2874,(R Z7751 u99 99),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5063 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),Z5758,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2191,(R Z6928 u108 108),Z2191,Z2191⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5177 u20 20) u84 84) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1555,Z6060,Z1555,Z1555⟩,⟨Z2434,(R Z7158 u104 104),Z2434,Z2434⟩,Z3505⟩,⟨⟨(R u71 Z740 71),(R Z5435 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1763,Z6400,Z1763,Z1763⟩,⟨(R Z2662 u99 99),(R Z7454 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3750⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4909 u20 20) u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u85 Z1110 85),(R Z5629 u96 96),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u7 Z1987 7),Z6840,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7788 u104 104),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5091 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1349,(R Z5810 u127 127),Z1349,Z1349⟩,⟨Z2243,(R Z6997 u108 108),Z2243,Z2243⟩,Z3353⟩,⟨⟨Z629,(R Z5302 u127 127),Z629,Z629⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z6156 u108 108),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2472,Z7224,Z2472,Z2472⟩,Z3595⟩,⟨⟨(R u76 Z795 76),(R Z5487 u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1823,(R Z6516 u104 104),Z1823,Z1823⟩,⟨(R u124 Z2706 124),(R Z7532 u99 99),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,Z5537,Z897,Z897⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),Z6628,(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨(R u126 Z2812 126),(R Z7601 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4988 u96 96),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u71 Z1172 71),Z5657,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,(R Z6876 u104 104),Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R (R Z7843 u104 104) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z472,(R (R (R Z5122 u20 20) u84 84) u96 96),Z472,Z472⟩,⟨Z1395,(R Z5856 u127 127),Z1395,Z1395⟩,⟨Z2344,(R Z7064 u108 108),Z2344,Z2344⟩,Z3420⟩,⟨⟨Z680,(R Z5362 u127 127),Z680,Z680⟩,⟨(R u65 Z1703 65),Z6256,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z7293,Z2560,Z2560⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4187 u20 20) u84 84) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z942 u20 20),(R Z5585 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1911,Z6713,Z1911,Z1911⟩,⟨Z2839,(R (R Z7723 u104 104) u108 108),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z327 71),Z5039,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5704 u127 127),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6896 u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u76 Z523 76),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1485,Z6008,Z1485,Z1485⟩,⟨Z2402,(R Z7123 u104 104),Z2402,Z2402⟩,Z3469⟩,⟨⟨(R u7 Z710 7),Z5422,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1749,Z6328,Z1749,Z1749⟩,⟨Z2620,(R Z7406 u104 104),Z2620,Z2620⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4590,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R Z5613 u96 96),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨Z1957,(R Z6772 u99 99),Z1957,Z1957⟩,⟨Z2878,(R Z7760 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5773 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2198,(R Z6941 u104 104),Z2198,Z2198⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R (R (R Z5186 u20 20) u84 84) u127 127),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1563,(R Z6084 u104 104),Z1563,Z1563⟩,⟨Z2449,(R Z7167 u108 108),Z2449,Z2449⟩,Z3548⟩,⟨⟨(R u71 Z748 71),(R Z5439 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1771,Z6420,Z1771,Z1771⟩,⟨Z2666,(R Z7461 u99 99),Z2666,Z2666⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4920 u20 20) u84 84) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R Z5634 u96 96),Z1121,Z1121⟩,⟨(R u7 Z1995 7),Z6848,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),(R (R Z7799 u99 99) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5095 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,Z5820,Z1373,Z1373⟩,⟨(R Z2264 u12 12),(R Z7011 u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3372⟩,⟨⟨Z641,Z5320,Z641,Z641⟩,⟨Z1612,Z6176,Z1612,Z1612⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z7252 u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3613⟩,⟨⟨Z811,(R Z5502 u127 127),Z811,Z811⟩,⟨Z1827,(R Z6544 u99 99),Z1827,Z1827⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7548 u99 99) u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4086,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z5551,Z909,Z909⟩,⟨Z1879,(R Z6644 u99 99),Z1879,Z1879⟩,⟨(R u126 Z2818 126),(R (R Z7623 u104 104) u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z5001 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1191,Z5668,Z1191,Z1191⟩,⟨(R u121 Z2112 121),(R Z6880 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u124 (R u121 Z3047 121) 124)⟩,⟨⟨(R u76 Z480 76),(R (R Z5127 u20 20) u84 84),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u124 (R u76 Z1436 76) 124),(R Z5867 u127 127),(R u124 (R u76 Z1436 76) 124),(R u124 (R u76 Z1436 76) 124)⟩,⟨(R u126 Z2377 126),(R Z7077 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3427⟩,⟨⟨Z685,Z5397,Z685,Z685⟩,⟨Z1713,Z6272,Z1713,Z1713⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7303 u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4382,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R Z5591 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1920 u69 69),(R Z6727 u108 108),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2850,(R Z7737 u108 108),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z331 71),Z5048,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),Z5728,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,Z6900,Z2171,Z2171⟩,(R u126 Z3207 126)⟩,⟨⟨Z545,(R (R Z5158 u20 20) u84 84),Z545,Z545⟩,⟨(R u126 Z1535 126),Z6024,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2413,(R Z7141 u108 108),Z2413,Z2413⟩,Z3473⟩,⟨⟨(R u7 Z719 7),Z5426,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1754,Z6348,Z1754,Z1754⟩,⟨Z2637,(R Z7418 u104 104),Z2637,Z2637⟩,Z3727⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4646 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z5618 u96 96),Z1076,Z1076⟩,⟨(R Z1971 u104 104),(R Z6789 u108 108),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2888,(R Z7769 u99 99),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5079 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1336 u122 122),Z5792,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2228,(R Z6966 u104 104),Z2228,Z2228⟩,Z3321⟩,⟨⟨Z599,(R Z5240 u96 96),Z599,Z599⟩,⟨Z1569,Z6108,Z1569,Z1569⟩,⟨(R Z2453 u127 127),(R Z7197 u104 104),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3568⟩,⟨⟨Z758,Z5455,Z758,Z758⟩,⟨Z1788,(R Z6436 u108 108),Z1788,Z1788⟩,⟨Z2693,(R (R Z7470 u99 99) u108 108),Z2693,Z2693⟩,Z3778⟩⟩,⟨⟨⟨Z267,Z4945,Z267,Z267⟩,⟨(R u7 Z1137 7),(R Z5639 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R Z6856 u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),(R Z7809 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5099 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1381,Z5828,Z1381,Z1381⟩,⟨Z2310,(R (R Z7027 u104 104) u108 108),Z2310,Z2310⟩,Z3378⟩,⟨⟨(R Z649 u69 69),(R Z5339 u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u64 Z1616 64),Z6196,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u57 Z2509 57),(R Z7261 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3635⟩,⟨⟨(R u65 Z845 65),(R Z5510 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1831,Z6560,Z1831,Z1831⟩,⟨(R (R Z2745 u21 21) u61 61),Z7578,(R (R Z2745 u21 21) u61 61),(R (R Z2745 u21 21) u61 61)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3837,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 (R u65 Z854 65) 85),(R Z5515 u96 96),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1836,(R Z6584 u104 104),Z1836,Z1836⟩,⟨(R u85 Z2764 85),Z7591,(R u85 Z2764 85),(R u85 Z2764 85)⟩⟩,⟨⟨Z272,(R Z4966 u96 96),Z272,Z272⟩,⟨(R u85 (R u71 Z1158 71) 85),(R (R Z5646 u96 96) u127 127),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨Z2041,(R (R Z6864 u99 99) u104 104),Z2041,Z2041⟩,⟨(R u121 Z2961 121),(R (R (R Z7823 u99 99) u104 104) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z459,(R (R (R Z5115 u20 20) u84 84) u96 96),Z459,Z459⟩,⟨Z1388,(R Z5836 u127 127),Z1388,Z1388⟩,⟨Z2325,(R Z7048 u104 104),Z2325,Z2325⟩,Z3386⟩,⟨⟨Z654,(R Z5345 u96 96),Z654,Z654⟩,⟨(R u1 Z1663 1),(R Z6220 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),(R (R Z7273 u99 99) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4146 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z914 u84 84),(R Z5571 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1897,Z6672,Z1897,Z1897⟩,⟨Z2828,(R Z7693 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z315 7),Z5022,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1207 u20 20),Z5687,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2123 121),Z6888,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u124 Z3106 124)⟩,⟨⟨Z493,(R (R Z5134 u20 20) u84 84),Z493,Z493⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),Z5968,(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨(R u126 Z2388 126),Z7092,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3445⟩,⟨⟨Z700,(R Z5411 u127 127),Z700,Z700⟩,⟨Z1734,Z6292,Z1734,Z1734⟩,⟨(R Z2607 u122 122),Z7359,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4451 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1053 85),(R Z5601 u96 96),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1925,(R Z6743 u104 104),Z1925,Z1925⟩,⟨Z2863,(R Z7748 u99 99),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5058 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1271 121),(R Z5742 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2187 u122 122),Z6923,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u64 Z3221 64)⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1547 u96 96),Z6044,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2428,(R (R Z7153 u99 99) u104 104),Z2428,Z2428⟩,Z3498⟩,⟨⟨(R u71 Z733 71),(R Z5432 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1760,Z6380,Z1760,Z1760⟩,⟨Z2652,(R Z7446 u99 99),Z2652,Z2652⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4905 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 Z1106 85),(R Z5626 u96 96),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u7 Z1981 7),(R Z6814 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2917,(R Z7779 u99 99),Z2917,Z2917⟩⟩,⟨⟨Z387,(R (R (R Z5087 u20 20) u84 84) u127 127),Z387,Z387⟩,⟨Z1341,Z5799,Z1341,Z1341⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6988 u108 108),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3328⟩,⟨⟨Z620,Z5292,Z620,Z620⟩,⟨(R Z1600 u96 96),Z6136,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2463,(R Z7220 u99 99),Z2463,Z2463⟩,Z3589⟩,⟨⟨Z782,(R Z5472 u127 127),Z782,Z782⟩,⟨Z1820,Z6500,Z1820,Z1820⟩,⟨(R u124 Z2700 124),(R Z7524 u99 99),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z885 u20 20),(R (R Z5520 u96 96) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),Z6600,(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨(R u126 Z2806 126),Z7595,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4984 u96 96),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 (R u71 Z1167 71) 85),Z5653,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨Z2053,(R Z6870 u108 108),Z2053,Z2053⟩,⟨Z3018,(R (R Z7828 u99 99) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5119 u20 20) u84 84) u96 96),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1392,(R Z5846 u127 127),Z1392,Z1392⟩,⟨Z2334,Z7059,Z2334,Z2334⟩,Z3413⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5351 u96 96) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z6240,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),(R Z7286 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3661⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4174 u20 20) u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z938 u20 20),(R Z5580 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1903,(R Z6688 u104 104),Z1903,Z1903⟩,⟨Z2834,(R Z7708 u108 108),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z320 71),Z5036,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5694,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2136,Z6893,Z2136,Z2136⟩,(R (R u124 (R (R Z3123 u108 108) u122 122) 124) u128 128)⟩,⟨⟨(R Z518 u12 12),(R (R Z5140 u20 20) u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1479,Z5988,Z1479,Z1479⟩,⟨(R u126 Z2394 126),(R Z7103 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3454⟩,⟨⟨Z704,Z5419,Z704,Z704⟩,⟨Z1743,Z6312,Z1743,Z1743⟩,⟨(R Z2612 u122 122),Z7368,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4510 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1064 85),(R Z5609 u96 96),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6760 u108 108),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2875 u127 127),(R Z7752 u99 99),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5066 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),(R Z5760 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2193,Z6932,Z2193,Z2193⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1557,Z6068,Z1557,Z1557⟩,⟨Z2438,(R (R Z7163 u104 104) u108 108),Z2438,Z2438⟩,Z3506⟩,⟨⟨(R u71 Z742 71),(R Z5436 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1764,Z6408,Z1764,Z1764⟩,⟨(R Z2663 u99 99),(R Z7456 u104 104),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3752⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4914 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1113,(R (R Z5631 u96 96) u127 127),Z1113,Z1113⟩,⟨(R u7 Z1990 7),(R Z6841 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z7791 u108 108),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5092 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R Z5815 u127 127),Z1358,Z1358⟩,⟨Z2244,(R Z7002 u99 99),Z2244,Z2244⟩,Z3355⟩,⟨⟨Z631,(R Z5309 u127 127),Z631,Z631⟩,⟨(R (R Z1604 u96 96) u127 127),Z6160,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2484,Z7239,Z2484,Z2484⟩,Z3596⟩,⟨⟨(R u76 Z797 76),(R Z5493 u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1824,Z6524,Z1824,Z1824⟩,⟨(R u124 Z2709 124),(R Z7535 u108 108),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3903 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z899,Z5538,Z899,Z899⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6632 u99 99),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u126 Z2813 126),Z7602,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4990 u96 96) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1174 71),Z5659,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),(R Z6877 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),(R (R Z7844 u104 104) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5123 u20 20) u84 84) u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1418 u12 12) u20 20) u60 60),(R Z5859 u127 127),(R (R (R Z1418 u12 12) u20 20) u60 60),(R (R (R Z1418 u12 12) u20 20) u60 60)⟩,⟨Z2345,Z7068,Z2345,Z2345⟩,Z3422⟩,⟨⟨Z681,(R Z5372 u127 127),Z681,Z681⟩,⟨(R u65 Z1704 65),Z6260,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7298,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4319 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,(R Z5588 u96 96),Z943,Z943⟩,⟨Z1914,Z6715,Z1914,Z1914⟩,⟨Z2846,(R Z7729 u108 108),Z2846,Z2846⟩⟩,⟨⟨(R u71 Z328 71),(R Z5041 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5706 u127 127),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6897 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u76 Z525 76),(R (R Z5150 u20 20) u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u85 Z1487 85),(R Z6012 u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2404,(R Z7124 u108 108),Z2404,Z2404⟩,Z3470⟩,⟨⟨(R u7 Z713 7),Z5423,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1750,(R Z6332 u104 104),Z1750,Z1750⟩,⟨Z2623,(R Z7407 u108 108),Z2623,Z2623⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4595,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R Z5614 u96 96),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨Z1959,(R Z6775 u108 108),Z1959,Z1959⟩,⟨Z2884,(R Z7761 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5075 u20 20) u84 84) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5778 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2204,(R Z6942 u108 108),Z2204,Z2204⟩,Z3317⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R Z5187 u20 20) u84 84),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1564,Z6092,Z1564,Z1564⟩,⟨(R Z2450 u127 127),Z7178,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3550⟩,⟨⟨(R u71 Z749 71),(R Z5440 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,(R Z6424 u99 99),Z1773,Z1773⟩,⟨Z2669,(R Z7463 u104 104),Z2669,Z2669⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4932,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,(R Z5635 u96 96),Z1128,Z1128⟩,⟨(R u7 Z1996 7),(R Z6849 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7800 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5096 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,(R Z5822 u127 127),Z1375,Z1375⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z7012 u108 108),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,Z3373⟩,⟨⟨Z644,(R Z5326 u127 127),Z644,Z644⟩,⟨(R u64 Z1613 64),Z6180,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z7253 u108 108),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z3620⟩,⟨⟨(R u1 Z814 1),(R Z5505 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1828,Z6548,Z1828,Z1828⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),Z7554,(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4130 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z910,(R Z5558 u127 127),Z910,Z910⟩,⟨Z1885,(R Z6652 u99 99),Z1885,Z1885⟩,⟨Z2821,(R Z7629 u108 108),Z2821,Z2821⟩⟩,⟨⟨(R u7 Z308 7),Z5005,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1197,Z5673,Z1197,Z1197⟩,⟨(R u121 Z2115 121),Z6884,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u124 (R u121 Z3048 121) 124)⟩,⟨⟨(R u76 Z481 76),(R (R Z5128 u20 20) u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1447,(R Z5870 u127 127),Z1447,Z1447⟩,⟨(R u126 Z2380 126),(R Z7078 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3428⟩,⟨⟨Z689,Z5399,Z689,Z689⟩,⟨Z1723,(R Z6276 u104 104),Z1723,Z1723⟩,⟨Z2589,(R Z7313 u99 99),Z2589,Z2589⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4386,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z968 u84 84),(R Z5593 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1921 u69 69),Z6732,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2852,Z7738,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z332 71),(R Z5050 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),(R Z5731 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,(R Z6910 u99 99),Z2180,Z2180⟩,(R u126 Z3208 126)⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 Z1536 126),Z6028,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2422,(R Z7145 u99 99),Z2422,Z2422⟩,Z3475⟩,⟨⟨(R u7 Z720 7),Z5427,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,Z6352,Z1755,Z1755⟩,⟨Z2640,(R Z7419 u108 108),Z2640,Z2640⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4670 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R Z5621 u96 96),Z1088,Z1088⟩,⟨(R Z1974 u104 104),(R Z6799 u99 99),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u64 Z2895 64),(R Z7771 u104 104),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5081 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1337 u122 122),(R Z5795 u127 127),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2234,(R Z6967 u108 108),Z2234,Z2234⟩,Z3322⟩,⟨⟨Z603,(R Z5243 u96 96),Z603,Z603⟩,⟨Z1571,Z6112,Z1571,Z1571⟩,⟨Z2454,(R Z7198 u108 108),Z2454,Z2454⟩,Z3569⟩,⟨⟨Z761,Z5456,Z761,Z761⟩,⟨Z1790,Z6440,Z1790,Z1790⟩,⟨(R u124 Z2694 124),(R (R Z7479 u104 104) u108 108),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3780⟩⟩,⟨⟨⟨Z268,Z4952,Z268,Z268⟩,⟨(R u7 Z1139 7),(R Z5640 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),(R Z6858 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),(R Z7810 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,Z5829,Z1384,Z1384⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7033 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3380⟩,⟨⟨(R Z650 u69 69),(R Z5340 u96 96),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1623,Z6200,Z1623,Z1623⟩,⟨(R u57 Z2512 57),Z7262,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3637⟩,⟨⟨(R u65 Z847 65),(R Z5511 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1832,Z6568,Z1832,Z1832⟩,⟨Z2748,(R Z7584 u108 108),Z2748,Z2748⟩,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31160 ok31160)
