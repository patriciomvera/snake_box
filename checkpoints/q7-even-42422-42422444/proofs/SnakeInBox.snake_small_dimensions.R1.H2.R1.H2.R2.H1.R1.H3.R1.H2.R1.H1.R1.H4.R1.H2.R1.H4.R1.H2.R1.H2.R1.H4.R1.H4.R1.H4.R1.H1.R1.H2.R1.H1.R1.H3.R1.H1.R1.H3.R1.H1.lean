import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s10825 : Store4 := (node (node (node (node (node (lf 548899) (lf 114362968260748) (lf 8412670146501176623132) (lf 548899)) (node (lf 819742003801809042) (lf 999919527894007962) (lf 126458199326806) (lf 819742003801809042)) (node (lf 1026915284316078212) (lf 893035) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 1107989974220161174) (lf 3547567) (lf 1107989974220161174) (lf 1107989974220161174))) (node (node (lf 112711552966797) (lf 114912791199888) (lf 125355869110316) (lf 112711552966797)) (node (lf 120409073901723) (lf 14967038159) (lf 8043735291414593568844) (lf 120409073901723)) (node (lf 3288670217) (lf 1657385143260479536) (lf 3288670217) (lf 3288670217)) (node (lf 102816351084699) (lf 3391845) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 10403094675) (lf 118761551708308) (lf 112162266251316) (lf 10403094675)) (node (lf 14966579355) (lf 13134568226422340206660) (lf 1044957167595880542) (lf 14966579355)) (node (lf 33538393350187) (lf 974935) (lf 33538393350187) (lf 33538393350187)) (node (lf 12819292319) (lf 3506553) (lf 12819292319) (lf 12819292319))) (node (node (lf 117108257235077) (lf 729113) (lf 125356808634426) (lf 117108257235077)) (node (lf 12013887651) (lf 7047274597) (lf 8560172043696106668064) (lf 12013887651)) (node (lf 3959857203) (lf 2023647) (lf 3959857203) (lf 3959857203)) (node (lf 15436726471) (lf 128653061865496) (lf 15436726471) (lf 15436726471)))) (node (node (node (lf 10872832132) (lf 7449747535) (lf 8633913988392851816488) (lf 10872832132)) (node (lf 2214797335) (lf 6241869853) (lf 116561923440716) (lf 2214797335)) (node (lf 10847144907794660253730) (lf 893005) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 450613) (lf 3424597) (lf 450613) (lf 450613))) (node (node (lf 1302673) (lf 6107603027) (lf 116559775957036) (lf 1302673)) (node (lf 87971467575444) (lf 1585318752055656480) (lf 972859991139221526) (lf 87971467575444)) (node (lf 15637749927) (lf 1007715) (lf 15637749927) (lf 15637749927)) (node (lf 102816283967642) (lf 3408231) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 14161207443) (lf 103367511432038939215151126) (lf 112162400469046) (lf 14161207443)) (node (lf 88521357631641) (lf 15369789637) (lf 8560036922513145774088) (lf 88521357631641)) (node (lf 7449600047) (lf 2023639) (lf 7449600047) (lf 7449600047)) (node (lf 55531042086981) (lf 3441021) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 117110136348821) (lf 14564360344) (lf 8634112156672061128762) (lf 117110136348821)) (node (lf 15369314467) (lf 860201) (lf 8560172052492199690288) (lf 15369314467)) (node (lf 12148170899) (lf 16577847487) (lf 12148170899) (lf 12148170899)) (node (lf 129206509478091) (lf 7822176177757792567324) (lf 129206509478091) (lf 129206509478091)))) (node (node (node (lf 13221601413) (lf 13893198023) (lf 98967589650476) (lf 13221601413)) (node (lf 119307817394313) (lf 6241820749) (lf 117661971955796) (lf 119307817394313)) (node (lf 127005875298467) (lf 1957999) (lf 127005875298467) (lf 127005875298467)) (node (lf 434201) (lf 3391835) (lf 434201) (lf 434201))) (node (node (lf 1695903) (lf 14295916691) (lf 100067638165556) (lf 1695903)) (node (lf 2214846487) (lf 6913040483) (lf 972868787232243750) (lf 2214846487)) (node (lf 102815948431523) (lf 2023635) (lf 102815948431523) (lf 102815948431523)) (node (lf 4094074925) (lf 3408241) (lf 4094074925) (lf 4094074925))) (node (node (lf 99516071190675) (lf 9076798002144061571222) (lf 125356540198966) (lf 99516071190675)) (node (lf 88521156264080) (lf 108203214755541699262988326) (lf 7674521151578461880332) (lf 88521156264080)) (node (lf 12819226795) (lf 16577650871) (lf 12819226795) (lf 12819226795)) (node (lf 125908377182341) (lf 3383707) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 7822230220957885309074) (lf 104576584816600607743361050) (lf 1785946) (lf 7822230220957885309074)) (node (lf 11611218053) (lf 15638233256) (lf 8560289157077627813956) (lf 11611218053)) (node (lf 12550824099) (lf 3244303) (lf 12550824099) (lf 12550824099)) (node (lf 1053962173398221003) (lf 8633850931400998748188) (lf 1053962173398221003) (lf 1053962173398221003)))) (node (node (node (lf 92368641532036) (lf 16040714439) (lf 8633913990591875072044) (lf 92368641532036)) (node (lf 102815008792731) (lf 122610245099727) (lf 125358956118106) (lf 102815008792731)) (node (lf 1384489) (lf 16040943847) (lf 1384489) (lf 1384489)) (node (lf 94905178124558541550665770) (lf 3440993) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 10805715085) (lf 981902380739747986) (lf 116560312827956) (lf 10805715085)) (node (lf 12819112095) (lf 15369789603) (lf 972891876976427088) (lf 12819112095)) (node (lf 129205167022243) (lf 1728691) (lf 129205167022243) (lf 129205167022243)) (node (lf 11732412989545260630046) (lf 3408249) (lf 11732412989545260630046) (lf 11732412989545260630046))) (node (node (lf 117110136283283) (lf 5973401685) (lf 126456320278586) (lf 117110136283283)) (node (lf 1859747) (lf 9076870068535266394278) (lf 7674728322658879438870) (lf 1859747)) (node (lf 97318524526761) (lf 1007675) (lf 97318524526761) (lf 97318524526761)) (node (lf 125358554259588) (lf 116558433779736) (lf 125358554259588) (lf 125358554259588))) (node (node (lf 10256777044239291973655) (lf 122060489244874) (lf 117661971955796) (lf 10256777044239291973655)) (node (lf 15369314437) (lf 130857656139978) (lf 15369314437) (lf 15369314437)) (node (lf 12148162708) (lf 3424565) (lf 12148162708) (lf 12148162708)) (node (lf 42336231399437) (lf 1277980) (lf 42336231399437) (lf 42336231399437))))) (node (node (node (node (lf 1204357) (lf 112713499443340) (lf 8634031075386093895708) (lf 1204357)) (node (lf 963857191877664914) (lf 761947) (lf 125358956118106) (lf 963857191877664914)) (node (lf 1026919682362589316) (lf 7315742821) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 1107986125593821334) (lf 3227975) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 918828891648401540) (lf 14027440272) (lf 126455380754476) (lf 918828891648401540)) (node (lf 120409073868947) (lf 14967038111) (lf 8486484175180238897236) (lf 120409073868947)) (node (lf 7046832169) (lf 1007735) (lf 7046832169) (lf 7046832169)) (node (lf 104466155454634) (lf 3424613) (lf 104466155454634) (lf 104466155454634))) (node (node (lf 12013707411) (lf 972894631594852500) (lf 116560312827956) (lf 12013707411)) (node (lf 12819095703) (lf 1603340847951945826) (lf 8559964864919107715080) (lf 12819095703)) (node (lf 97318390292621) (lf 974903) (lf 97318390292621) (lf 97318390292621)) (node (lf 860289795624386718) (lf 3375485) (lf 860289795624386718) (lf 860289795624386718))) (node (node (lf 117110136316053) (lf 119311441764505) (lf 126456320278586) (lf 117110136316053)) (node (lf 15235113123) (lf 7047274597) (lf 8560262115688654241824) (lf 15235113123)) (node (lf 12282405043) (lf 1958111) (lf 12282405043) (lf 12282405043)) (node (lf 126458200178887) (lf 116558433779736) (lf 126458200178887) (lf 126458200178887)))) (node (node (node (lf 1122437) (lf 7449731143) (lf 1376296) (lf 1122437)) (node (lf 1677910025) (lf 761941) (lf 119860458373196) (lf 1677910025)) (node (lf 100616656707747) (lf 892973) (lf 100616656707747) (lf 100616656707747)) (node (lf 450601) (lf 3490133) (lf 450601) (lf 450601))) (node (node (lf 1433745) (lf 6107619411) (lf 119858310889516) (lf 1433745)) (node (lf 87971467575436) (lf 1585318752055590944) (lf 972862190162477082) (lf 87971467575436)) (node (lf 1044931881915957384) (lf 811091) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 4094124085) (lf 3441003) (lf 4094124085) (lf 4094124085))) (node (node (lf 12013756563) (lf 122609976631447) (lf 116560447045686) (lf 12013756563)) (node (lf 88521223381137) (lf 127558718603460) (lf 8560081958509419560968) (lf 88521223381137)) (node (lf 11879702699) (lf 2023607) (lf 11879702699) (lf 11879702699)) (node (lf 125908377247941) (lf 3473789) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 117110136283269) (lf 52232909840411) (lf 1671244) (lf 117110136283269)) (node (lf 12148121763) (lf 128108608659625) (lf 8560172060188781084734) (lf 12148121763)) (node (lf 12550856883) (lf 16577716415) (lf 12550856883) (lf 12550856883)) (node (lf 129207314784459) (lf 8412471988117571960860) (lf 129207314784459) (lf 129207314784459)))) (node (node (node (lf 1220741) (lf 14966972619) (lf 100067101294636) (lf 1220741)) (node (lf 972861642219094152) (lf 6241755165) (lf 119860995244116) (lf 972861642219094152)) (node (lf 819750800968704162) (lf 7449927759) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 335897) (lf 3440987) (lf 335897) (lf 335897))) (node (node (lf 1695919) (lf 14698602707) (lf 7896026217641687826484) (lf 1695919)) (node (lf 4228112411) (lf 7181475939) (lf 972881981371777086) (lf 4228112411)) (node (lf 129204227498147) (lf 2023603) (lf 129204227498147) (lf 129204227498147)) (node (lf 4094074909) (lf 3482023) (lf 4094074909) (lf 4094074909))) (node (node (lf 117108257235091) (lf 9076770979996205891734) (lf 128655075131446) (lf 117108257235091)) (node (lf 1368227) (lf 128108608643239) (lf 8560172032700990390284) (lf 1368227)) (node (lf 16040452267) (lf 206716105719896) (lf 16040452267) (lf 16040452267)) (node (lf 125358554316997) (lf 85772107743256) (lf 125358554316997) (lf 125358554316997))) (node (node (lf 7822230218758660702340) (lf 122610245066955) (lf 1867876) (lf 7822230218758660702340)) (node (lf 15369347241) (lf 109412288176133265261609002) (lf 8781695121958818873412) (lf 15369347241)) (node (lf 12550824083) (lf 3260687) (lf 12550824083) (lf 12550824083)) (node (lf 128657491869899) (lf 102265050841116) (lf 128657491869899) (lf 128657491869899)))) (node (node (node (lf 92369178402948) (lf 1712209) (lf 1409068) (lf 92369178402948)) (node (lf 102814874558611) (lf 14967070935) (lf 126458467762266) (lf 102814874558611)) (node (lf 3288670247) (lf 1076488969238724782) (lf 3288670247) (lf 3288670247)) (node (lf 94905178124558541550665754) (lf 3490145) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 14027071633) (lf 12544200349672429731908) (lf 119858847760436) (lf 14027071633)) (node (lf 14966595743) (lf 15772475619) (lf 1044949471014486096) (lf 14966595743)) (node (lf 837765199746654370) (lf 135255098540210) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12819325111) (lf 3424633) (lf 12819325111) (lf 12819325111))) (node (node (lf 99516339658901) (lf 729175) (lf 112162668904506) (lf 99516339658901)) (node (lf 11476983971) (lf 9076843046387410583718) (lf 7674755344256643710998) (lf 11476983971)) (node (lf 97318457409704) (lf 761917) (lf 97318457409704) (lf 97318457409704)) (node (lf 1630279) (lf 117657945423896) (lf 1630279) (lf 1630279))) (node (node (lf 100615582834835) (lf 122060489244826) (lf 119860995244116) (lf 100615582834835)) (node (lf 12148121733) (lf 130857656139946) (lf 12148121733) (lf 12148121733)) (node (lf 1499191) (lf 3359035) (lf 1499191) (lf 1499191)) (node (lf 44535388872717) (lf 125354795368476) (lf 44535388872717) (lf 44535388872717))))) (node (node (node (node (lf 1335429) (lf 114362968211596) (lf 98967321215016) (lf 1335429)) (node (lf 963870386017198226) (lf 6241869909) (lf 128657491050586) (lf 963870386017198226)) (node (lf 1026919682631024772) (lf 7315742765) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 1107989974220062870) (lf 3375445) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 918828892453707908) (lf 14027423888) (lf 128654404042796) (lf 918828892453707908)) (node (lf 981871590655615122) (lf 6376005665) (lf 8634112170965712289876) (lf 981871590655615122)) (node (lf 7046766601) (lf 974947) (lf 7046766601) (lf 7046766601)) (node (lf 104466155454618) (lf 3457381) (lf 104466155454618) (lf 104466155454618))) (node (node (lf 14161191059) (lf 117112082825364) (lf 126455917625396) (lf 14161191059)) (node (lf 1318945) (lf 1603340847750594628) (lf 8560009900915381501960) (lf 1318945)) (node (lf 11611234445) (lf 7986667575) (lf 11611234445) (lf 11611234445)) (node (lf 4765294659) (lf 3391869) (lf 4765294659) (lf 4765294659))) (node (node (lf 99516339626117) (lf 14564376788) (lf 8634058113476532584506) (lf 99516339626117)) (node (lf 11611218083) (lf 860263) (lf 8560081975002093977638) (lf 11611218083)) (node (lf 12550840499) (lf 1958079) (lf 12550840499) (lf 12550840499)) (node (lf 1663051) (lf 117657945423896) (lf 1663051) (lf 1663051)))) (node (node (node (lf 13221568645) (lf 14027448523) (lf 7896161319033439420456) (lf 13221568645)) (node (lf 2214797321) (lf 761933) (lf 125358016593996) (lf 2214797321)) (node (lf 100617059377319) (lf 7315693645) (lf 100617059377319) (lf 100617059377319)) (node (lf 450585) (lf 3424599) (lf 450585) (lf 450585))) (node (node (lf 1695889) (lf 14430150867) (lf 125355869110316) (lf 1695889)) (node (lf 86321998758028) (lf 1585317652275527712) (lf 972865488697360416) (lf 86321998758028)) (node (lf 1400875) (lf 13651140118577370775602) (lf 1400875) (lf 1400875)) (node (lf 4094124077) (lf 3244399) (lf 4094124077) (lf 4094124077))) (node (node (lf 14161240211) (lf 118211661586583) (lf 117659958689846) (lf 14161240211)) (node (lf 88521290514584) (lf 1892455) (lf 7231799293808627335180) (lf 88521290514584)) (node (lf 12819243183) (lf 16577781975) (lf 12819243183) (lf 12819243183)) (node (lf 117111747289221) (lf 3506557) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 6641530511650192507012) (lf 104576584825608357357961290) (lf 1736788) (lf 6641530511650192507012)) (node (lf 15369412771) (lf 15638249700) (lf 8560199085085080240196) (lf 15369412771)) (node (lf 12282388643) (lf 135255903944894) (lf 12282388643) (lf 12282388643)) (node (lf 119860593524939) (lf 94568469331996) (lf 119860593524939) (lf 119860593524939)))) (node (node (node (lf 13221666949) (lf 16040714443) (lf 102266124582956) (lf 13221666949)) (node (lf 1269787) (lf 1826911) (lf 125358553464916) (lf 1269787)) (node (lf 1035923583082487970) (lf 7449927727) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 34638710399003) (lf 3490139) (lf 34638710399003) (lf 34638710399003))) (node (node (lf 113261375897744) (lf 14430134419) (lf 1474612) (lf 113261375897744)) (node (lf 10805829787) (lf 15504023779) (lf 972885279906660420) (lf 10805829787)) (node (lf 129205167038635) (lf 1859795) (lf 129205167038635) (lf 129205167038635)) (node (lf 4094009373) (lf 3359091) (lf 4094009373) (lf 4094009373))) (node (node (lf 99516339626131) (lf 9076798001593970114710) (lf 1523770) (lf 99516339626131)) (node (lf 1400995) (lf 127008828350631) (lf 8560009908611962896406) (lf 1400995)) (node (lf 12819226791) (lf 1007723) (lf 12819226791) (lf 12819226791)) (node (lf 116561924366468) (lf 102264782405656) (lf 116561924366468) (lf 116561924366468))) (node (node (lf 7822230220957885309060) (lf 122610245066907) (lf 1884262) (lf 7822230220957885309060)) (node (lf 12148088965) (lf 131407411962027) (lf 12148088965) (lf 12148088965)) (node (lf 4094074901) (lf 3227927) (lf 4094074901) (lf 4094074901)) (node (lf 44535388921925) (lf 8412553052910864777244) (lf 44535388921925) (lf 44535388921925)))) (node (node (node (lf 112710479126669) (lf 663629) (lf 116559775957036) (lf 112710479126669)) (node (lf 120407060603027) (lf 14967070927) (lf 126459138850916) (lf 120407060603027)) (node (lf 2751782921) (lf 7449747505) (lf 2751782921) (lf 2751782921)) (node (lf 94905178124558541550600218) (lf 3514795) (lf 94905178124558541550600218) (lf 94905178124558541550600218))) (node (node (lf 14027202705) (lf 12544200349672429731860) (lf 125356405981236) (lf 14027202705)) (node (lf 10671579287) (lf 15504007331) (lf 1044953869060997208) (lf 10671579287)) (node (lf 1053937981860438178) (lf 2023543) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12819325087) (lf 3449251) (lf 12819325087) (lf 12819325087))) (node (node (lf 117108525703317) (lf 5973401625) (lf 116560715481146) (lf 117108525703317)) (node (lf 12013854883) (lf 9076870067985174806694) (lf 8560172040397571784730) (lf 12013854883)) (node (lf 97318323159184) (lf 1711434935858593852) (lf 97318323159184) (lf 97318323159184)) (node (lf 1468229558850871362) (lf 119856968712216) (lf 1468229558850871362) (lf 1468229558850871362))) (node (node (lf 118209782161559) (lf 122060489179290) (lf 125358553464916) (lf 118209782161559)) (node (lf 15369412781) (lf 130857655943338) (lf 15369412781) (lf 15369412781)) (node (lf 855784546461073558) (lf 3522875) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 112713566560397) (lf 128653330300956) (lf 112713566560397) (lf 112713566560397))))) (node (node (node (node (lf 1335443) (lf 5436465223) (lf 100066832859176) (lf 1335443)) (node (lf 1253401) (lf 6241869901) (lf 126459138850916) (lf 1253401)) (node (lf 1368103) (lf 893029) (lf 1368103) (lf 1368103)) (node (lf 9076653868811560468630) (lf 3391829) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 1216014783430770704) (lf 5839167571) (lf 112161729380396) (lf 1216014783430770704)) (node (lf 981886983952621714) (lf 1585318752055656528) (lf 8634112174264247173210) (lf 981886983952621714)) (node (lf 11342766217) (lf 974931) (lf 11342766217) (lf 11342766217)) (node (lf 104466155389082) (lf 3506533) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 10403111059) (lf 1761367) (lf 1490998) (lf 10403111059)) (node (lf 2214830105) (lf 1603340847951945796) (lf 6494001586253917896712) (lf 2214830105)) (node (lf 7449468967) (lf 2023655) (lf 7449468967) (lf 7449468967)) (node (lf 1613893) (lf 3416479) (lf 1613893) (lf 1613893))) (node (node (lf 117108525670533) (lf 14564376728) (lf 8634103149472806371386) (lf 117108525670533)) (node (lf 12148088995) (lf 860261) (lf 8560172049193664806954) (lf 12148088995)) (node (lf 12148170915) (lf 1827007) (lf 12148170915) (lf 12148170915)) (node (lf 120410416455883) (lf 8634103130781108699160) (lf 120410416455883) (lf 120410416455883)))) (node (node (node (lf 1155205) (lf 16040730831) (lf 8412679160297501147176) (lf 1155205)) (node (lf 119307817394327) (lf 761885) (lf 126457528238156) (lf 119307817394327)) (node (lf 127005875314855) (lf 7315693613) (lf 127005875314855) (lf 127005875314855)) (node (lf 434217) (lf 3359067) (lf 434217) (lf 434217))) (node (node (lf 1433759) (lf 14698586323) (lf 8634103141776224976940) (lf 1433759)) (node (lf 87971467526284) (lf 1859683) (lf 1044923082735419424) (lf 87971467526284)) (node (lf 102816082665643) (lf 2023651) (lf 102816082665643) (lf 102816082665643)) (node (lf 4094124061) (lf 3285391) (lf 4094124061) (lf 4094124061))) (node (node (lf 1220629) (lf 9076798002144061571270) (lf 119858981978166) (lf 1220629)) (node (lf 88521290481808) (lf 61029808136231) (lf 7453160222693544607756) (lf 88521290481808)) (node (lf 11745452199) (lf 16577781943) (lf 11745452199) (lf 11745452199)) (node (lf 125907840311429) (lf 3539325) (lf 125907840311429) (lf 125907840311429))) (node (node (lf 7822122132367603810436) (lf 104576584825608357357961242) (lf 1753174) (lf 7822122132367603810436)) (node (lf 12148121769) (lf 15638249640) (lf 8560226106682844512324) (lf 12148121769)) (node (lf 12282388627) (lf 3514795) (lf 12282388627) (lf 12282388627)) (node (lf 128656686547147) (lf 8412490002516081475612) (lf 128656686547147) (lf 128656686547147)))) (node (node (node (lf 1613957) (lf 14966972615) (lf 8412553061706957799468) (lf 1613957)) (node (lf 50031738724379) (lf 6376087639) (lf 126458065109076) (lf 50031738724379)) (node (lf 1035927981531652258) (lf 13503516619794991923246) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 33539064422427) (lf 3408225) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 1187857) (lf 14698569875) (lf 112162266251316) (lf 1187857)) (node (lf 10805829783) (lf 15772459235) (lf 972886379418288198) (lf 10805829783)) (node (lf 129205167055019) (lf 1859763) (lf 129205167055019) (lf 129205167055019)) (node (lf 1564735) (lf 3252619) (lf 1564735) (lf 1564735))) (node (node (lf 117108525670547) (lf 1777753) (lf 125356808634426) (lf 117108525670547)) (node (lf 1466531) (lf 9076870068535266394310) (lf 7453367393773962166294) (lf 1466531)) (node (lf 16040452263) (lf 1007707) (lf 16040452263) (lf 16040452263)) (node (lf 125358017388676) (lf 1245208) (lf 125358017388676) (lf 125358017388676))) (node (node (lf 47832447000599) (lf 122610245001371) (lf 1917034) (lf 47832447000599)) (node (lf 15369412777) (lf 131407411765419) (lf 15369412777) (lf 15369412777)) (node (lf 1387141674136125460) (lf 3227943) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 44535388921869) (lf 8633913981795782049820) (lf 44535388921869) (lf 44535388921869)))) (node (node (node (lf 112710479093893) (lf 14027440332) (lf 119858310889516) (lf 112710479093893)) (node (lf 120409073885339) (lf 14967070879) (lf 128658296356966) (lf 120409073885339)) (node (lf 7046766631) (lf 1657385143260479568) (lf 7046766631) (lf 7046766631)) (node (lf 105015911211163) (lf 3375461) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 10134659219) (lf 118761551708356) (lf 128654940913716) (lf 10134659219)) (node (lf 12819095707) (lf 15772442787) (lf 1071975466825269336) (lf 12819095707)) (node (lf 1053944579064430763) (lf 974951) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12819292335) (lf 3473785) (lf 12819292335) (lf 12819292335))) (node (node (lf 99516071190661) (lf 729173) (lf 119859250413626) (lf 99516071190661)) (node (lf 15235080355) (lf 1908841) (lf 8560226083593100328986) (lf 15235080355)) (node (lf 1466419) (lf 2023663) (lf 1466419) (lf 1466419)) (node (lf 14362984647) (lf 125354526933016) (lf 14362984647) (lf 14362984647))) (node (node (lf 118209782145171) (lf 120410617757850) (lf 128657088397396) (lf 118209782145171)) (node (lf 15369412741) (lf 129207784521898) (lf 15369412741) (lf 15369412741)) (node (lf 1107989974220161190) (lf 3277119) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 114362968260804) (lf 8043735265026314502172) (lf 114362968260804) (lf 114362968260804))))))
set_option maxRecDepth 524288 in
private def p10825 : Prog := (q (q (ReplayFast.packedGroup 6 0x15dc101403984520e8a011c0a9015a00e401141d5800a0752250c28d05061282058c2b50161148614d854a89f70c2c1da444384be110a203c18f0312101a248c25f092100ee01d852088670d0c1a0843287cb01a40bc4345819e069210cc26104b60f920b9c5970136165c10c80990105033e0b8817281570d0c1a0844c805b0d140d3802b005a033c0554223815202b401c80ce8407062422341f383e6080a10cc16b03760d2c27d8186841f083c11141df85b60b6410c81de8a2705ac289459782d606ec0d2459382d606ec0d1457782d606ec1a58512871b0d1c2b2424987260e34124442f86160c1c2174177836205da289c5770345143e27a83b489f7144c0d142c58352143c0d2425d89f60d4a0bbc3c904ba0e740bb85930589156611785588b2b0d3419d430586060c122acc23f0ab215122c9c1c7009e09122c8c34f0ac9161e11780170b0d0ffe141828f07fd163e187838084770a1411d458d865a154e2a983a68477072411d458b83620832182c305084116160c4841280e70074055807301590946119835100fa09422bbc5130add10e62c28438880b10c40c5840487f708dc051827a841b0d54159830301b30364161420586920cea02bc4f70482015c004417382e600220f9c1f3041a0812154c57707f50896154822506a516262c4843480cf07340334589835611522c3c013048916160c4844a88a7062422743c18686114a1cdc0c9006901ce0658072870f06ec2c2421b87720f041c3839b043516161a5836c8b070e2c1d34581868e0b722bfc1810afb02f402380a48af70ac417083070995124612d8490870b08d419d423b845209c41c2823a8a7b08d403f853c87570eac161457987720d4a2bbc0c707bd15d60c484508ae70624229414d84c605322a6c2e10a9909d60608274805b00b40118005027a00cc0f7402d805a07ba2b8c09f0acd15be0b5817e8adb05940d242f7842a054c17b831a849f0d24119829b049d01d614d807482b304140ac8102832310d40c883d68ad70b9424e4275809a09d22b4c0d50201159e117827a8acb0cec15ec2bd0011158e145825f0991144e06d85128ac30c341604109859e04222a4c285045208ea156c549055905361a8814c828f027c0a3454f850a153a2afc2b306060b0a197c335065e094a2aec1eb05f1156e113823a828f05ac0d24109828e042213ac275014d156600a81d689b30cfc1a944d1845a13361a8833a865b0acc1604255846609e4285825483f30ac419641f583f213440fa84cc83f307dc0fc84d88aaf15241544555869209422a9c38b0475154615982c28a9f08a411e44e5845e09fa265c3cb074a0b021b7c36f047913261a983b907420e0419482c2842f053c06d8114829b01f4116812184a2094c10b81e0823b0384071833a817302e40a6411b8236132c08e84e48237048c08d812109911536183835c8a9708cc295414d829a070a2a4c39b07990dd60a88034833f005c00440b1869e0cea03cc0b106ea01e20aec0bf033e05440e1415b82ba00ac0ad437d804202ba1aec2b10585016e02d817880eb08cc13d407180ea000c038419d86ba0df40ce4547845e08fa1d5c39d0755151611782408a870e1c1d082c1065608ea2a0c22f048914fe010809f015914f61a882548a77058c29a43c586a20602121c22d04850b2e1e282ca8a7308b4120453783d609fa29ac35100fa0602299c135035114c615b82f88a5f07ac13c452d86a201f413182508a57027c13d406780ce091215cc2b90011086e12f823d0476013c0e380af040a031410d82ac8a5308bc13c4271850a09c2282c13505f50ed61da835289fb05940d14271845209c227cc34906d90f4615d82f885330a641198278879f0afc00441e3842e078a1e3c2b705950f1600b81d4833305840cc43bd81ae04020e2c0d7020906160e281dc810300fc040417d82fa0ccc0c243b380be1412179c35505e509b61ab826c83330d640cc427186ae09c2137c35704dd0e8e1ab84f8833b0d640ce419b86b2066a1c6c3bd07190e761de83a287030f1c1e2437d87020df21cdc39d07350e561ce839487170e741c543a587660e921aec3cf06b90f361e6835c878b0f141ae43c387860d721e5c3cb06b90f261e4835c876f0d5c1db43af856e0bfa1b9c0d30201009e1b9802686ff0ebc1bf43b7850608ac14b826e876b0d741dc83c707890dbe1b7838a87230f1c1c84387878e0e1a1bbc3b706ed0dee1e8837a865b0cb41ae84fd07690dc61b8802687070edc1c14375804e0dd41db83708a4f011c053452582aa034c08a41ff843607fa06ec0dd01be0cea1b7c36f0781148e03e81828a430074102451f80b60e5e0b1817885570d7415583970789147606b80088a37003c080451982ca05e21cbc3c7072d145e11682630a2b0174120438f82ca018c0bc4389877a0e221c2c38506f30f441c74345834a069c0b8813c84bb0ef41bc4249868a097403b82488a27053c09e43bb86a60a9c112c3bb077a0e6210fc21f005a0892288c1a503520354287c1510279143616380d986ba0e8c1de83c881af035c06c833a8a1708440f045098422077a283c0450471034601f806e819b034401480cc8a0b014407580088a0708440f6450181fe13fe076800889fb0f441e144fb87720e861e383a089f30a0c13744f78462002227ac25b08dd) (q (ReplayFast.packedGroup 6 0x602089c33b005708dc004400783ea001c26781fb09b5006600c802b022507ce01081f283f30c1c0fc413f860e04fa078c25f0a9d039607280f1001109ee183830107cd014e02980610011083e19f82d0828b0cd413d403d807a083a039c14500e50b6615d82d884a7098c12940bd817a149a106c33f04190ff6181858c87c3004c28e407180da01c400a854685c70ac4171825908910dde1f080c707f90a9e14681c904be1042136c06306ed07fe15381ff04d91126224855a863f0c2418f444b8696165c0b581bb0afd11262c182c0887f08bc2c383bc887b0f8c02f839685ff07ac17f82fd066a0d8c13c420786320f42011c09f004505560c0818302aa081a21dc155022d0c860b1832084a30a6c12843f3853608cc29743ed87da06b41f9400783ea135a002c005000e01ba21cc06500aa0af209fc359027d10de0b18590814b0104052443383660ed2218c2370a010f1612f83b48203001c00181008037002c00d431f843a0c7a0e6c1cd04890f060b183c501f601fc004424b84960cc419c818087070aec15b82ec86ef098c29c4371826a0bfa15fc009057e04e41b4c1eb05fd00ee0cf803a859f0b9c2b5401f803e0f020c2c3830309081e06e8114830b081c0c241dd86d20bd419d4109841205241b8404b80960a6c0534001859e082c1c1837703ba000408443e986aa0fa2217c397080f004c03742d185620b421f4c35706b2119205fc1a9017e068a196c28b051e0fa216ec22d0b290b5e1a382bb080d0a061198280816f0ad416b82dd05d602da12ec25d06591006147828b0801109600480a30689107e16e82ec883b0c1c15884ca88270aec18c82fa8823150c2bc440786320b5a202c1cb047d0b661a3831905b1094e116835100fa094a1ddc341052e0eea1d5c22d0a59053e08e813a81b70c2c183842c816f036c0a781128153088c05b80a8808f011c1d542d185c60b42042c03f01090ffe2248189086d0f96182805a87c70c3c004805102f10c8e173830709920c9419180d887bf084c0f6413f835e0e02097c137025e00b2071c13f0276038c17c43b7856e0bea0f2c1e505f106ae04b83b6833705840d5819a86df0dbc1a943dd85160ffa196c30306590f6e005851c841b0b94106432f80fe0cba090c07f02410d3e03d818285b70d3c16d40b5816a029a1e0c00901360d12199c0ff06650e1621a818f08150d361a6838484f70cc42cd409d813a09ea110c233099900a60148220875702f404143a384be11720ccc1ab03310e760348245067205e2061c18302fe030c0414321864214021cdc15502290e260b184cc86671404187805502f10c861a8838486230154004430f82ce05a4004430582da05bc00442b382ae04520bec25f04c20f8a05dc0bb044504961a8823502de0cea064c0af015a0324053412380fa05f208fc25f08d9046e08d81250246047c26340438086011419d40cb81960e6a05dc0bb015109ee11b827a841b0c241da41fd880e101203bc46f088e01dc1eb41b18362106a0dec09f04fd05de0de80990349057e0e4848a81ab0e942a6407381aa146a016c20d071200b40b58165007315d421e402d841a00b401c816b0ae500e6016820d02ca10fa016c039005a0acc1818355041a05ac0b2815f067201cc09e828302ee1612039c20d02ca10d2016c20d02ca00e419c809f0a560a7413f81fd00ba0a7c199807306ce00b20fec245015a07f40f742f3869a159213ec22d048a005c0eb420d8a960832115c27d076d083621a83e5007105ce18182f28283039c07a800880b70d442914039871200e402d843d031215dc228405b871215dc0b28451031a016c1ef403982e60c1401c8141041a10441a485130b0908360dd858508210506182817302820d241068513061e0f02106c3490a2600e421f825f08620d0c1ce41418376080c1828173007210d209ec453087500e610680390a4204f420f4039841a04f42908039090904f62b6809509fa097c0b2828b0452035409e8153074613e201cc2e7061e15b404a828b02820c4427c8295064200e4115839286431484238420d86420b9c18381bb04be11dc106841287470a541d14321837611dc173830f04be0bcc1a18446841b0d0c1794141861e0504106430582e60c1419041418282079c1d8432186420d242898438864306ec21c430582e60d241828165089606342ce43058376144a0b9c38902e60c3c182842482e70eac0b9857706420f042c2432184be10fc219832087830a2c0d882e70ac6162c1e043ab88f2107423f825b06820e76187832185ce0bce1a983b903cf0e842a8417382ca016c0f385a102ca05cc2cf809504be0bcc227859908990bce12f818d07ba16641ed41e782ca016c0b985a10b3e02540f34073813e08bc0398067019d09f604a80a882830acc1908141075609f2162c301085d09f615982f284570e742a841e7845611ea039c1e7058a06a40d28005000e054408e81bd006a08bc03941e7853a079c13e43a38a220e8a1ecc095076d092604f84e48457112c1ec847904560a5c12483b68b1b07242c645a1813e167a2ccc285045214441db438987121662110c0310441167602d83d883ff07940ff4511847a0e4a0f8c21303e10e260b285110136140211ec3890b3a08f22cfc1650a21167602781788b3708cc0ef44a1851612822ccc4350a97) (ReplayFast.packedGroup 6 0xcc0b2806d0792015c01382e706a60ee40f38476804f059409a853305fe02fc0528518802b11bc1458029003211cc248822706820054173832306a610d401381b0802b0d0411382e7002a0dba036c22704b208f202bc3f9036a106a019c25907f210d40d98322806306bc1fc40278042086a00cc11f08da006422a847300620b9c183802705160c8a013c35b00ae16240d783f90066009c26c8343068211d4223846f072e08cc21c8388806700841dc821b07420cac161403188da00a6239846b023e0b9c14881c9054e0c9419385530ac10066236847108e60b9c00c8455005200cc2394029806200a2027c36502fd00ce08f8285064500c60d780570b120fe4077851f0816064c1eb4029850a08a40d78057088e0fe41a180210436009e08f8352803311ac2368471003211cc114829108ee0b9c08f83fc803311ac23683090032009c02782f1006211c41488095000200a42c480ef00ad00c600c802708e60c6415d809508be0e8c0f2823a80530c6415d83c306f20794138402788d611b400c830905da0b3c0e98473017a07241488095004e09d402684f1014e02d401484e1054a13ba013c475034e0e7c1d3847106f20e2c171822904de15242378257052a155200cc019004e0c6402782f1040e0cd419881ed0a0608dc01980310b020db408781c2809f0b5c2818206804f11ac2368291059e0bb402781d308e6072426e806d032e139c0d7858900ae0fe4099802680db00042bd8474809f1184036845c803311ac027850300e60aec18c82d705e20d1c00c407388da0bb416781d308e6072410f821d09dd015e0d6841a809f013c02b406d88c60cfc1534057840e0bf4235847105da0b3c0e9847308da07241b18056809f013c103800100e60b3c036848b08b61224213848f067e0c2c14281ad078901b60278073040e0004036845f0932124c24d842b02be0a440d6857a80db081c143830903a6000416782ed00ee01b422e8497085206b406a83ca80db072402b836106c6087c0a784f309de052c0364077859e0c240008461092a10b424e81ad067e0f12039c46b040e0bb416781d3000201cc22f84990926126c0af829109d613740ca857a80e7081c17682cf03a611cc23681c909da015c1b1821f09e613bc0fb84d3028601b618e84e8809f013c09681b700da0004245845b091a0a2404b81af060e0672036c29300020d9c1b282f907a20e0c167807308be1264249849b035e01b2039c2cf043e074c02b807308ba025c10e84de80e70a4c00081c908c212740d7825f041901b60af841c80af13c4276826b09b9013e0a8804f0276038c07081dc809f04cc0db812d06ca0f44027802707f1013e25080010b12013c245845b0912123c24684410452058419f81f8809f1624000804f06120f0c1bd819908a9013e0008443041a1112013c2b1015a03bc03940238b0e08bc04f8069034214dc0114015809e1462000c35508ee000412b806d056e005418082e1092208cc1a4829b049e01dc28583af05020dc4040400180da0adc18082e100020d1c18c8531076e01dc14d82730a120cec0b580b6800302141b1805705c20c04036808506ce12cc14d81e3096e0a7c14e82b7002a0d6429883b7097e157413b82cb027204dc0a4820b043e12ac1778035097202cc08c80370212009c000837f096206e40bd8116810b01b415b8301010a15740474085860201b417083fb010a0adc1af808f0a5e0da40e783390272044a047c30100da0b841fd8085002a07540cf4085878e0bbc03ac0e900e303e4004405780da0adc00a830105c2099414d83f300ae0b2c07c82ee80db0054180806d04ae05f4248823306920a6c03a8251049e09e410881e10632104c0ae836c80db0c04038829b002a0994180835500da0b3415d83190aba12fc0e9821f096a12e410480e7096605241e883170a120eb40c284b680e30054180807100ef0d1c18c80e706d901c616782ed00da1304132826906920fcc12a821f011e12ec15284ae80db0b3c17684bc80af0fec11983cf001205c410240158602161c0c68057060208bc00a854505c201b415b80cf040a099a036c2e1060208bc00a80710489015e180822f002a0914170818d00ae01b4038c1d70a6e028c15f406d8b0e0c0202bc2e1060200541c7822f031a0adc12281d1019e0cec1a580e703fa03a4212401580da068c180822f05c2099c11f8015019e01c404f857101ea015a038c301045e068c0368267047e00541708071019e08641aa80cd095a0ddc0f58559056e0cec1a5808500ee12a2038c06d03460c0411782e106aa14a40de827f019a028c1338219095a01c40b2858706ee0f3c1b0833a80db068c18082e1002601b2040c137024d01b603a80a105360fec1a48521045e01b40b282f304aa0024040811d0b25068e0c6806105c2014c067813901ce068a0c6c35508ed03d61a281a906d60472073c2e10376111c0c58189031a102c21a83d701ce03d41f1430186ae11c2170c35908a90b4605a80ae856301941884083807e020a046c4c3011a1352045c28f06450226045808909890a9e18682a683cf0c0c0f341a785620b8416041a1813e033c2994129826a14cc0d3833706ca1412093c33b0342053a00dc29d0acd0066094841e8017034c00581270032006c21e8127070908de13983de83f713dc12241f582c6))) (q (q (ReplayFast.packedGroup 6 0xf82009c005045a008c0b184d105920912002c09500460d2c02c80050026010c15a8010800b008c04a8059000a0d2c0b180ad007e04541cd802f0106060201fc095015a008c1a581630156011401f81548157008c1a581630185016600880590129025e05683bc812b0e5c011408d84c6090a040c0ad012d01b60318541087e0ad4055806c80970fac025840e80b30164280407782020232025c28f017500ce0358032806301d4018809500960cfc040404b86a605cc1dc83a106ba129c14284a4806301d401883b909b20d4c24380770096021619280d880630e8401880850a9a01da01dc44b0b2e028c217403180ea0e841c08329058600c201ac03b006902ae0e8830e8133026420081730155029607580fb0149026604c83b48183058c02180c50181032615d80c7869a0022059c02d027213f204cc0b302e60262046c569079e0bea044c089011903160bc801301a1030616a8182817f0ae418284d0812b025423e40bd867e0d0424040bb8682096c1da40ab851602aa05cc0fd002102de15a82dc80370a8c00d40b5866a0c82059c0b3036a06b41fb40b3883206bc1f840af87a606bc1ea40ad81ee0042055c28f0805026604c83f5036a105a04cc1ad035e0fba01ac56d09fa0264097803481530d641aa8408814b0c3c1588178812f05e4080840680970d641aa8468804f009c025402380460042013c02700ea008e07b8022809701d40254095850a120a03ac097012a009c16f834b021e01d40504043808601ba050c2b503bd027e11a808a80eb025c01382b5024a01d404a409d846201d204bc2e508e9019e12f8066812b0ba42054091856e0492047c21705660bea045c3510241021621081ad08ad0206141828b094501de21181ad08b101ce1f681af036a1052018c359006101b6117833a80cf096c206404780d6011a00cc16b0032069202ec2b1015d015e19a824d05b5011e02c8008807b05bc1a740398376051a015c02b086d00c61aa846680530ecc1cb4023888e062c2054015836210d2008c011002a0a3c1fc401588e60b9c183801107f2008c00a8001005210d40d981890702111c1dc816b037600c429a80388053008c00a838f004600c400a4023807a11cc183845500220fe40118029002a0004173828f027e0f341e183a907720e541bd8047086a0624223818f0816015c2388251007313d401c4057812e06ac0cd846f036e094c09181db020e043c1078474808f0004183828f079a0e54031854508e206ac136846e807b0f5c239801107f2008c1478261064500ce11682f28053004400a802908e60c1c1fc825700020b9c0188263071e11bc21a8341051e10ca018c3d70322064c28c840b00b20502014c0110046095c014808b08e500a600883f8804700c422a4021868e0c641b6401b854200d200bc2d10159004600a80110042006c014802d002e145c02e847305ce11bc27a847106820a0c14b8353044a0ee4062839104550086008801b002a00a401685170002036c23982e708de13d42358341051a08741da83bb036211c401184348037005400880290a2e017427a847305ce11bc1a0835307720e4400d80210a7e02b41ec8470803711ac00d828d043a0eec238401b813e092400d812903dd005e0f582488023009c008801508e6011c01980150a2e13d400a805d045e08c428b80168067145c02e851504ae09140e38589060e00cc033804b069600f2025c447031210d2023c19100230044013c2e708e5004600a806900220e741cb8179038e0ce41208257004e09b42398307058e0e941df80ab06a5009e05d82670182012a008c47305ce009c2398307002a064428b805d00220d2c2c48047045e08c427a80178b120c1c0c88033002e000401c847108360ee4141858e808f064402e8245038e145412b85170066019c01ec30506760abc16083a5077e00e61a9834108dd00ce000846f08d60d0414683b48023009c2c48015000200a428b8011045e04f414180ab00720c1c173850e802f00840644011804e004417380388023009c0148017002a01741228347038e145412b8589000211cc183801100ce07140fe80e50a1a0274141813c8023075c1ff8011043a0a3405780c50559005e00a802900ba09140e3851504ae009c2c48001059e11cc00b833d060e09741a983b507720a3414183a107fe04f40d3852f093d005e00a80270052017412282ed0a2a011c06b80170066041408181d7012204ac01080b902b20db4065803d042a0802023c0dd022e10ec0ab836c8067035c00b810506fa075a014c191004f0054034839d02f2059c0b4819e803b011c0544015802a11b200cc047030100561458473023e0c8c00e83f9023e11cc17380150032015c0d98435004e111c0dd80ef0a760bc413480cd07ae031c271402780320074239811f05ce00a41a1835307720e84013855f08ed009e1fc81b3086a009c02b401d8516005400c8521005211cc173811f08e2007421a8323036200cc23b81750abe160c0784033826a164c101401d803214840368165003a0cfc1a18475088e0c6415d81bb070e092c102401d82ca05dc290847104520c1c1a9823d0772086c1c983990742150c00e81c703fe153414a803308e901b601680fb03b207ca019c319040e104c27c81e906e90056239846f060e006400a847300520a2c24880010682) (ReplayFast.packedGroup 5 0x11b200ec0bd00ea000427a801509f6106a00cc28b002e06440a6846c802f005c0c8400d801a02440384017821e03e41f24013801e072c13380e901f2014c0fd400f813a1012002c00d04c6023404f8004801b05b4085805a801706fc0868122801308b404581d1017d001603e8093001a0022001c02302c6001400580030b2e164c04d800f01f604c415e80c7069606ec28f8018801f165c04d8039037600b405982070042084c1ef801f006a0172001c005014a0014011800b0696058c056800f0006025403282b1071a0444280818305e2015a007c00b0046001428f834b02c6003c04a805500ca00ac08880c2801f0014011800b02c6003c02a8069005d003e01180050a3e0d2c0b180ad003a009c08080170052003c0e08373030d000e011800b0696058c0018235002500be03282390719002e011834b02c602b400581bb0b26085c0bf400b800a025401780230696009c002809500ca025c0b180550a3e02b41b980c30466002c162806902fa00c2017c0eb056100a60538222804f0ccc002400b804600140058163015a025403280a506960dcc02780768017147c1a58163015a03fc07682b70012023c19d80550092061c02681c104450016011834b015a001400581bb0b2e146422585930ade028c069805f0056085a005c0110046058c0058027016a02c2013c00b004600140148027072e03ac07d80510055009e0058023000a009c088843c804f02b401d8023000a0d2c01e800b00660b64014802f02b6009c08d814507b5009e1628073065a02a4033802701320214025403b8046058c0058033005205140584033815a0bc4011800b0052058c21880b0805f02b40364029800a00bc0148022805f002c002802306960254031805f0a0e058c009c0b1012d002e008800b004600141a580ad0a4a07d403d850080170044011834b000a025402f803d09fd001600580230b2e00140b180950082004c019803a8027164c2cb81bb0696058c0568217030e15f4110829b070e054c17a82f705320c6a005c02f0046058c0028013022200fc07d80c9012a002c022834b008e010c03780c1018a0abc169853d065e0a5414d8257019a009c1ee83e9011202bc13d80d90552155a023c111008d01161a58163056a02dc07f8042807f02b40028013008a040401f842f0045011601181630026001401f80b1046a10ba01fc0230696058c05b822d007e025a009c00500460d2c0b180ad005e004c0698525008a0f04040404582c6140403f8180802700bc05c8023000a058c26880df045a02b40098373007f01ac0e6827c8027011c009402f812a0014011834b02c6060c03f80c5045a)) (q (ReplayFast.packedGroup 2 0x61c280010026006400840018026004400b8475067e106c1858191001601f4043800d002a0004123807502f60e041da83b104ae047c128800f0756145c0028061001207c410f846b004a0a5400d821d063e001c01b82ab06260c5403c401386960044009810f05d60282009c011003a0a2c146846b0026) (ReplayFast.packedGroup 0 0xc21a820300060e1400080f30021))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10825 : (runProg 5 (evenMask 217) (s10825,get4 s10825 0) p10825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h63 h64 h69 h82 h94 h96 h97 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u3 := (R (R (R (R Z4421 u32 32) u36 36) u96 96) u100 100)
  have u67 := (R (R (R (R Z4422 u32 32) u36 36) u96 96) u100 100)
  have u5 := (R (R (R (R Z4423 u32 32) u36 36) u96 96) u100 100)
  have u127 := (R (R (R (R (R Z5597 u32 32) u36 36) u63 63) u96 96) u100 100)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u48 := (R (R (R (R (R Z5591 u32 32) u36 36) u96 96) u100 100) u112 112)
  have u56 := (R (R (R (R (R Z5595 u32 32) u36 36) u96 96) u100 100) u120 120)
  have u60 := (R (R (R (R (R Z5596 u32 32) u36 36) u96 96) u100 100) u124 124)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have good : Claims4 f s10825 := ⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z1974 u110 110) u118 118),Z5015,(R u1 Z17 1)⟩,⟨(R Z540 u67 67),(R Z2347 u125 125),(R (R Z5620 u32 32) u96 96),(R Z540 u67 67)⟩,⟨(R u82 Z913 82),(R u62 (R u56 Z2774 56) 62),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R Z1390 u92 92),Z3620,(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩,⟨⟨Z293,(R (R Z2078 u100 100) u112 112),(R (R Z5241 u32 32) u96 96),Z293⟩,⟨Z641,(R u127 Z2444 127),Z5709,Z641⟩,⟨(R u28 Z987 28),(R (R u56 Z2900 56) u64 64),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1490,Z3776,Z1490,Z1490⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z2185 u110 110) u122 122),(R (R Z5352 u36 36) u100 100),(R u65 Z418 65)⟩,⟨(R u71 Z746 71),(R Z2581 u58 58),Z6703,(R u71 Z746 71)⟩,⟨Z1078,(R u60 (R u57 Z3021 57) 60),Z1078,Z1078⟩,⟨(R u127 Z1598 127),Z3863,(R u127 Z1598 127),(R u127 Z1598 127)⟩⟩,⟨⟨Z481,(R u60 (R u48 Z2261 48) 60),(R (R Z5526 u36 36) u100 100),Z481⟩,⟨(R u65 Z854 65),(R u56 Z2667 56),Z7466,(R u65 Z854 65)⟩,⟨(R u57 Z1242 57),(R u128 (R u127 Z3243 127) 128),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R Z4834 u32 32) u96 96),(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u7 Z1987 7),Z5111,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u28 Z552 28),(R u62 Z2358 62),(R (R Z5653 u36 36) u100 100),(R u28 Z552 28)⟩,⟨(R Z940 u3 3),(R u62 (R u56 Z2786 56) 62),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u60 (R u28 Z1398 28) 60),Z3710,(R u60 (R u28 Z1398 28) 60),(R u60 (R u28 Z1398 28) 60)⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z2089 57),(R (R Z5248 u36 36) u100 100),(R u71 Z320 71)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R u48 Z2477 48) u64 64),Z6219,(R (R Z701 u94 94) u110 110)⟩,⟨(R u82 Z1000 82),(R u57 Z2942 57),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1498 u94 94) u125 125),Z3786,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z2212,(R (R Z5432 u32 32) u96 96),(R u65 Z428 65)⟩,⟨Z785,(R u82 Z2596 82),Z6816,Z785⟩,⟨(R u7 Z1149 7),(R u127 (R u121 Z3056 121) 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1729,Z3876,Z1729,Z1729⟩⟩,⟨⟨Z485,(R (R (R Z2294 u100 100) u112 112) u124 124),Z5577,Z485⟩,⟨(R u82 Z894 82),(R u60 (R u56 Z2684 56) 60),Z7710,(R u82 Z894 82)⟩,⟨(R u121 Z1271 121),(R u127 Z3255 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1900,Z4911,Z1900,Z1900⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u71 Z2016 71),(R (R Z5195 u32 32) u96 96),(R u65 Z68 65)⟩,⟨Z590,(R u62 Z2365 62),(R (R Z5663 u36 36) u100 100),Z590⟩,⟨Z958,Z2825,Z958,Z958⟩,⟨(R u60 (R u28 Z1410 28) 60),Z3735,(R u60 (R u28 Z1410 28) 60),(R u60 (R u28 Z1410 28) 60)⟩⟩,⟨⟨(R u71 Z331 71),(R u121 Z2119 121),(R (R Z5314 u32 32) u96 96),(R u71 Z331 71)⟩,⟨(R u7 Z710 7),(R u57 Z2509 57),Z6435,(R u7 Z710 7)⟩,⟨Z1054,(R u121 Z2956 121),Z1054,Z1054⟩,⟨(R u62 Z1518 62),Z3827,(R u62 Z1518 62),(R u62 Z1518 62)⟩⟩,⟨⟨Z469,Z2238,(R (R Z5437 u32 32) u96 96),Z469⟩,⟨(R (R Z810 u96 96) u112 112),Z2637,Z6912,(R (R Z810 u96 96) u112 112)⟩,⟨(R u71 Z1169 71),(R u121 Z3060 121),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1758,Z3881,Z1758,Z1758⟩⟩,⟨⟨Z489,Z2320,(R (R (R (R Z5590 u32 32) u36 36) u96 96) u100 100),Z489⟩,⟨(R u82 Z902 82),(R (R (R Z2718 u100 100) u120 120) u124 124),Z7815,(R u82 Z902 82)⟩,⟨(R u121 Z1279 121),Z3385,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z1921 u69 69),Z4933,(R Z1921 u69 69),(R Z1921 u69 69)⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),(R u71 Z2022 71),Z5231,(R (R Z190 u67 67) u100 100)⟩,⟨Z628,Z2438,(R (R Z5681 u36 36) u100 100),Z628⟩,⟨Z970,(R u127 Z2862 127),Z970,Z970⟩,⟨Z1469,Z3760,Z1469,Z1469⟩⟩,⟨⟨(R u71 Z362 71),(R Z2131 u97 97),(R (R Z5342 u32 32) u96 96),(R u71 Z362 71)⟩,⟨(R u71 Z739 71),(R u121 Z2542 121),Z6675,(R u71 Z739 71)⟩,⟨Z1067,(R u121 Z2963 121),Z1067,Z1067⟩,⟨(R Z1579 u63 63),Z3859,(R Z1579 u63 63),(R Z1579 u63 63)⟩⟩,⟨⟨Z476,(R u60 Z2245 60),(R (R Z5516 u32 32) u96 96),Z476⟩,⟨(R u82 (R u65 Z847 65) 82),Z2661,Z7267,(R u82 (R u65 Z847 65) 82)⟩,⟨Z1209,(R u62 (R u57 Z3131 57) 62),Z1209,Z1209⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z4828 u32 32) u96 96),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩⟩,⟨⟨(R Z518 u3 3),(R (R Z2342 u110 110) u125 125),(R (R Z5608 u32 32) u96 96),(R Z518 u3 3)⟩,⟨(R u82 Z906 82),(R (R Z2766 u118 118) u125 125),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z3566,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z1931,(R (R (R (R Z4979 u32 32) u36 36) u96 96) u100 100),Z1931,Z1931⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1975 u110 110) u118 118),Z5017,(R u65 Z21 65)⟩,⟨(R Z541 u67 67),(R u62 (R u48 Z2351 48) 62),(R (R Z5626 u32 32) u96 96),(R Z541 u67 67)⟩,⟨(R u82 Z914 82),(R u62 Z2777 62),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R Z1391 u92 92),Z3645,(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R Z5242 u32 32) u96 96),(R Z296 u69 69)⟩,⟨Z644,(R u127 Z2446 127),Z5763,Z644⟩,⟨(R u28 Z988 28),(R u57 Z2938 57),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R (R Z1495 u94 94) u125 125),Z3778,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R Z2186 u122 122),(R (R Z5353 u36 36) u100 100),(R u65 Z421 65)⟩,⟨(R u71 Z748 71),(R (R Z2582 u18 18) u58 58),Z6762,(R u71 Z748 71)⟩,⟨Z1105,(R u60 (R u57 Z3022 57) 60),Z1105,Z1105⟩,⟨(R Z1600 u96 96),Z3873,(R Z1600 u96 96),(R Z1600 u96 96)⟩⟩,⟨⟨Z482,Z2272,(R (R Z5527 u36 36) u100 100),Z482⟩,⟨(R u65 Z856 65),(R u60 Z2668 60),Z7484,(R u65 Z856 65)⟩,⟨(R u121 Z1265 121),(R u128 (R u127 Z3245 127) 128),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z4839 u36 36) u100 100),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R u7 Z1996 7),(R (R (R (R Z5115 u32 32) u36 36) u96 96) u100 100),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u28 Z554 28),(R u62 (R u48 Z2360 48) 62),(R (R Z5655 u36 36) u100 100),(R u28 Z554 28)⟩,⟨Z945,(R u62 (R u56 Z2787 56) 62),Z945,Z945⟩,⟨(R u60 (R u28 Z1403 28) 60),Z3713,(R u60 (R u28 Z1403 28) 60),(R u60 (R u28 Z1403 28) 60)⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z2095 57),(R (R Z5250 u36 36) u100 100),(R u71 Z321 71)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R u48 Z2478 48) u64 64),Z6279,(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1021 u92 92),(R u57 Z2945 57),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u62 Z1507 62),Z3805,(R u62 Z1507 62),(R u62 Z1507 62)⟩⟩,⟨⟨(R u65 Z430 65),Z2228,(R (R Z5433 u32 32) u96 96),(R u65 Z430 65)⟩,⟨Z795,(R (R Z2607 u118 118) u122 122),Z6837,Z795⟩,⟨(R u71 Z1158 71),(R u127 (R u121 Z3057 121) 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1755,Z3877,Z1755,Z1755⟩⟩,⟨⟨Z486,Z2310,(R (R (R (R Z5587 u32 32) u36 36) u96 96) u100 100),Z486⟩,⟨(R u82 Z895 82),Z2696,Z7774,(R u82 Z895 82)⟩,⟨(R u121 Z1274 121),(R u127 Z3256 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1905,Z4915,Z1905,Z1905⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R u71 Z2018 71),(R (R Z5209 u32 32) u96 96),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z596 u92 92),(R u62 Z2368 62),(R (R Z5664 u36 36) u100 100),(R Z596 u92 92)⟩,⟨(R Z964 u67 67),(R u56 Z2831 56),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R u60 (R u28 Z1414 28) 60),Z3737,(R u60 (R u28 Z1414 28) 60),(R u60 (R u28 Z1414 28) 60)⟩⟩,⟨⟨(R u71 Z332 71),(R u121 Z2121 121),Z5318,(R u71 Z332 71)⟩,⟨(R u7 Z719 7),(R u57 Z2512 57),Z6587,(R u7 Z719 7)⟩,⟨Z1056,(R u121 Z2957 121),Z1056,Z1056⟩,⟨(R u62 Z1519 62),Z3830,(R u62 Z1519 62),(R u62 Z1519 62)⟩⟩,⟨⟨Z470,Z2239,(R (R Z5439 u32 32) u96 96),Z470⟩,⟨(R u82 (R u65 Z840 65) 82),Z2643,Z7014,(R u82 (R u65 Z840 65) 82)⟩,⟨(R u71 Z1171 71),(R (R u60 (R Z3092 u58 58) 60) u64 64),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1759 u97 97) u100 100),(R (R Z4738 u32 32) u96 96),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩⟩,⟨⟨Z490,Z2332,(R (R (R (R Z5592 u32 32) u36 36) u96 96) u100 100),Z490⟩,⟨(R u82 Z903 82),Z2741,Z7817,(R u82 Z903 82)⟩,⟨(R u121 Z1280 121),Z3386,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z4966 u32 32) u96 96),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z2030,(R (R (R (R Z5235 u32 32) u36 36) u96 96) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨Z631,(R u127 Z2439 127),(R (R Z5682 u36 36) u100 100),Z631⟩,⟨(R u28 Z975 28),(R Z2874 u120 120),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1470,Z3762,Z1470,Z1470⟩⟩,⟨⟨(R u71 Z369 71),(R Z2157 u58 58),(R (R Z5344 u32 32) u96 96),(R u71 Z369 71)⟩,⟨(R u71 Z740 71),(R u121 Z2544 121),Z6683,(R u71 Z740 71)⟩,⟨(R Z1070 u69 69),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u127 Z1592 127),Z3860,(R u127 Z1592 127),(R u127 Z1592 127)⟩⟩,⟨⟨Z478,(R u60 (R u48 Z2248 48) 60),(R (R Z5521 u36 36) u100 100),Z478⟩,⟨(R u65 Z849 65),Z2663,Z7278,(R u65 Z849 65)⟩,⟨(R (R Z1230 u96 96) u120 120),(R u62 Z3193 62),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z1765,(R (R Z4829 u32 32) u96 96),Z1765,Z1765⟩⟩,⟨⟨Z522,(R (R Z2344 u110 110) u125 125),(R (R Z5609 u32 32) u96 96),Z522⟩,⟨(R u82 Z907 82),(R (R Z2767 u118 118) u125 125),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1341,Z3589,Z1341,Z1341⟩,⟨Z1937,(R (R Z4985 u32 32) u96 96),Z1937,Z1937⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1976 u110 110) u118 118),(R (R Z5075 u32 32) u96 96),(R u65 Z22 65)⟩,⟨(R Z543 u67 67),(R u62 Z2354 62),(R (R Z5628 u32 32) u96 96),(R Z543 u67 67)⟩,⟨(R u82 Z915 82),(R u62 Z2781 62),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R Z1392 u92 92),Z3707,(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R Z5243 u32 32) u96 96),(R Z298 u69 69)⟩,⟨(R Z647 u69 69),(R u48 Z2463 48),Z5779,(R Z647 u69 69)⟩,⟨(R u28 Z990 28),(R u57 Z2939 57),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R Z1496 u94 94) u125 125),Z3780,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z2187 u110 110) u122 122),(R (R Z5358 u36 36) u100 100),(R u65 Z422 65)⟩,⟨Z758,(R (R Z2585 u18 18) u58 58),Z6791,Z758⟩,⟨(R u82 Z1108 82),(R u57 Z3034 57),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u1 Z1663 1),Z3874,(R u1 Z1663 1),(R u1 Z1663 1)⟩⟩,⟨⟨Z483,(R (R (R Z2289 u100 100) u112 112) u124 124),Z5562,Z483⟩,⟨(R u82 Z891 82),(R u60 (R u56 Z2671 56) 60),Z7586,(R u82 Z891 82)⟩,⟨(R u121 Z1268 121),(R u128 (R u127 Z3246 127) 128),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1871,(R (R Z4840 u36 36) u100 100),Z1871,Z1871⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u71 Z2007 71),Z5148,(R u65 Z65 65)⟩,⟨(R u28 Z563 28),(R u62 (R u48 Z2362 48) 62),(R (R Z5657 u36 36) u100 100),(R u28 Z563 28)⟩,⟨Z948,(R u62 Z2789 62),Z948,Z948⟩,⟨(R u60 (R u28 Z1404 28) 60),Z3719,(R u60 (R u28 Z1404 28) 60),(R u60 (R u28 Z1404 28) 60)⟩⟩,⟨⟨(R u71 Z322 71),(R u121 Z2112 121),(R (R Z5252 u36 36) u100 100),(R u71 Z322 71)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R u48 Z2480 48) u64 64),Z6335,(R (R Z703 u94 94) u110 110)⟩,⟨Z1023,(R (R u57 Z2948 57) u58 58),Z1023,Z1023⟩,⟨(R u62 Z1509 62),Z3821,(R u62 Z1509 62),(R u62 Z1509 62)⟩⟩,⟨⟨(R u65 Z431 65),Z2230,(R (R Z5434 u32 32) u96 96),(R u65 Z431 65)⟩,⟨(R (R Z807 u96 96) u112 112),Z2613,Z6909,(R (R Z807 u96 96) u112 112)⟩,⟨(R u71 Z1163 71),(R u121 Z3058 121),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1756,Z3878,Z1756,Z1756⟩⟩,⟨⟨Z487,Z2316,(R (R (R (R Z5588 u32 32) u36 36) u96 96) u100 100),Z487⟩,⟨(R u82 Z899 82),(R (R (R Z2713 u100 100) u120 120) u124 124),Z7806,(R u82 Z899 82)⟩,⟨(R u121 Z1276 121),(R u127 (R Z3263 u125 125) 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z4924 u32 32) u96 96),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u71 Z2019 71),(R (R Z5222 u32 32) u96 96),(R u65 Z70 65)⟩,⟨Z599,Z2401,(R (R Z5666 u36 36) u100 100),Z599⟩,⟨(R Z966 u67 67),(R u56 Z2832 56),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1450,Z3739,Z1450,Z1450⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u121 Z2125 121),(R (R (R (R Z5340 u32 32) u36 36) u96 96) u100 100),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z733 71),(R u121 Z2535 121),Z6615,(R u71 Z733 71)⟩,⟨Z1058,(R u121 Z2961 121),Z1058,Z1058⟩,⟨(R u62 Z1520 62),Z3833,(R u62 Z1520 62),(R u62 Z1520 62)⟩⟩,⟨⟨Z472,Z2241,(R (R (R (R Z5509 u32 32) u36 36) u96 96) u100 100),Z472⟩,⟨(R u82 (R u65 Z843 65) 82),Z2655,Z7200,(R u82 (R u65 Z843 65) 82)⟩,⟨(R u71 Z1172 71),(R u62 (R u57 Z3129 57) 62),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1760 u97 97) u100 100),(R (R Z4813 u32 32) u96 96),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩⟩,⟨⟨Z492,Z2334,(R (R (R (R Z5593 u32 32) u36 36) u96 96) u100 100),Z492⟩,⟨(R u82 Z904 82),Z2758,(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R u28 Z1300 28),Z3425,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z1925,Z4973,Z1925,Z1925⟩⟩⟩,⟨⟨⟨Z288,(R u56 (R u48 Z2044 48) 56),(R (R Z5237 u32 32) u96 96),Z288⟩,⟨Z632,(R u127 Z2441 127),(R (R Z5693 u36 36) u100 100),Z632⟩,⟨(R u28 Z978 28),(R u56 Z2888 56),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1471,Z3763,Z1471,Z1471⟩⟩,⟨⟨(R u71 Z370 71),(R Z2159 u58 58),(R (R Z5346 u32 32) u96 96),(R u71 Z370 71)⟩,⟨(R u71 Z742 71),(R u121 Z2548 121),Z6695,(R u71 Z742 71)⟩,⟨(R Z1072 u69 69),Z3018,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u127 Z1595 127),Z3861,(R u127 Z1595 127),(R u127 Z1595 127)⟩⟩,⟨⟨Z479,(R u48 Z2249 48),(R (R Z5522 u36 36) u100 100),Z479⟩,⟨(R u65 Z851 65),Z2665,Z7375,(R u65 Z851 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R u62 (R Z3194 u58 58) 62) u64 64),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R Z1788 u3 3) u36 36),(R (R Z4830 u32 32) u96 96),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩⟩,⟨⟨Z529,(R (R Z2345 u110 110) u125 125),(R (R Z5611 u32 32) u96 96),Z529⟩,⟨(R u82 Z908 82),(R (R Z2769 u118 118) u125 125),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R Z1388 u92 92),Z3596,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z1957,(R (R Z4987 u32 32) u96 96),Z1957,Z1957⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u7 Z1984 7),(R (R Z5089 u32 32) u96 96),(R u65 Z31 65)⟩,⟨Z546,(R u62 Z2356 62),(R (R Z5638 u32 32) u96 96),Z546⟩,⟨Z917,(R u62 (R u56 Z2783 56) 62),Z917,Z917⟩,⟨Z1393,Z3708,Z1393,Z1393⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u57 Z2086 57),(R (R Z5247 u36 36) u100 100),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z651 u69 69),(R (R u48 Z2475 48) u64 64),Z5828,(R Z651 u69 69)⟩,⟨(R u82 Z999 82),(R u57 Z2940 57),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z1497 u94 94) u125 125),Z3782,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z2189,(R (R (R (R Z5431 u32 32) u36 36) u96 96) u100 100),(R u65 Z424 65)⟩,⟨(R u48 Z771 48),(R (R Z2586 u18 18) u58 58),Z6807,(R u48 Z771 48)⟩,⟨(R u7 Z1148 7),(R u127 (R u121 Z3055 121) 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1712,Z3875,Z1712,Z1712⟩⟩,⟨⟨Z484,(R (R (R Z2293 u100 100) u112 112) u124 124),Z5573,Z484⟩,⟨(R u82 Z892 82),(R u60 (R u56 Z2677 56) 60),Z7665,(R u82 Z892 82)⟩,⟨(R u121 Z1270 121),(R u128 (R u127 Z3247 127) 128),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1899,Z4890,Z1899,Z1899⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R u71 Z2013 71),Z5159,(R u82 (R u65 Z67 65) 82)⟩,⟨Z579,(R u62 (R u48 Z2364 48) 62),(R (R Z5658 u36 36) u100 100),Z579⟩,⟨Z952,(R u62 Z2790 62),Z952,Z952⟩,⟨(R u60 (R u28 Z1409 28) 60),Z3733,(R u60 (R u28 Z1409 28) 60),(R u60 (R u28 Z1409 28) 60)⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z2115 121),Z5299,(R u71 Z330 71)⟩,⟨(R (R Z704 u94 94) u110 110),Z2507,Z6343,(R (R Z704 u94 94) u110 110)⟩,⟨Z1051,(R u121 Z2955 121),Z1051,Z1051⟩,⟨(R u62 Z1510 62),Z3823,(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩,⟨⟨Z440,Z2236,(R (R Z5435 u32 32) u96 96),Z440⟩,⟨(R (R Z809 u96 96) u112 112),Z2632,Z6911,(R (R Z809 u96 96) u112 112)⟩,⟨(R u71 Z1167 71),(R u121 Z3059 121),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1757,Z3879,Z1757,Z1757⟩⟩,⟨⟨Z488,Z2318,(R (R (R (R Z5589 u32 32) u36 36) u96 96) u100 100),Z488⟩,⟨(R u82 Z901 82),(R (R (R Z2717 u100 100) u120 120) u124 124),Z7810,(R u82 Z901 82)⟩,⟨(R u121 Z1277 121),Z3337,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z1920 u69 69) u97 97),Z4931,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R u71 Z2021 71),Z5229,(R u82 (R u65 Z71 65) 82)⟩,⟨Z609,(R u48 Z2402 48),(R (R Z5667 u36 36) u100 100),Z609⟩,⟨(R Z969 u67 67),(R Z2851 u63 63),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1455,Z3759,Z1455,Z1455⟩⟩,⟨⟨Z334,(R u121 Z2128 121),(R (R Z5341 u32 32) u96 96),Z334⟩,⟨(R u71 Z736 71),(R u121 Z2538 121),Z6639,(R u71 Z736 71)⟩,⟨Z1064,(R u121 Z2962 121),Z1064,Z1064⟩,⟨Z1553,Z3854,Z1553,Z1553⟩⟩,⟨⟨Z473,Z2242,(R (R Z5515 u32 32) u96 96),Z473⟩,⟨(R u82 (R u65 Z845 65) 82),Z2660,Z7266,(R u82 (R u65 Z845 65) 82)⟩,⟨(R u71 Z1174 71),(R u62 (R u57 Z3130 57) 62),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1761 u97 97) u100 100),(R (R (R (R Z4826 u32 32) u36 36) u96 96) u100 100),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩⟩,⟨⟨Z503,Z2336,(R (R (R (R Z5594 u32 32) u36 36) u96 96) u100 100),Z503⟩,⟨(R u82 Z905 82),Z2761,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R (R Z1313 u18 18) u58 58),Z3501,(R (R Z1313 u18 18) u58 58),(R (R Z1313 u18 18) u58 58)⟩,⟨Z1928,Z4975,Z1928,Z1928⟩⟩⟩,⟨⟨⟨Z291,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R Z5239 u32 32) u96 96),Z291⟩,⟨Z635,(R u127 Z2443 127),(R (R Z5698 u36 36) u100 100),Z635⟩,⟨(R u28 Z979 28),(R (R u56 Z2899 56) u64 64),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1487,Z3775,Z1487,Z1487⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z2183 u110 110) u122 122),(R (R Z5348 u32 32) u96 96),(R u65 Z415 65)⟩,⟨(R u71 Z745 71),(R u121 Z2551 121),Z6699,(R u71 Z745 71)⟩,⟨(R Z1073 u69 69),(R u60 (R u57 Z3020 57) 60),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u127 Z1597 127),Z3862,(R u127 Z1597 127),(R u127 Z1597 127)⟩⟩,⟨⟨Z480,(R u60 (R u48 Z2254 48) 60),(R (R Z5524 u36 36) u100 100),Z480⟩,⟨(R u65 Z853 65),Z2666,Z7390,(R u65 Z853 65)⟩,⟨Z1235,(R u128 (R u127 Z3242 127) 128),Z1235,Z1235⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R Z4832 u32 32) u96 96),(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩⟩,⟨⟨Z535,(R (R Z2346 u110 110) u125 125),(R (R Z5613 u32 32) u96 96),Z535⟩,⟨(R u82 Z910 82),(R (R Z2770 u118 118) u125 125),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1389 u92 92),Z3610,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5013,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10825 ok10825)
