import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s30744 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9328656424) (lf 8781397866791225835556) (lf 90117)) (node (lf 88859811120685952352403462) (lf 98960341893160) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 1053952272424058952) (lf 1646665) (lf 1646665)) (node (lf 16175194289) (lf 16845176902) (lf 16175194289) (lf 16175194289))) (node (node (lf 109960357789828) (lf 8456192011) (lf 93464394514474) (lf 109960357789828)) (node (lf 103915460010125) (lf 810742495222071340) (lf 103915460010125) (lf 103915460010125)) (node (lf 131955221430472) (lf 1117021358905032810) (lf 131955221430472) (lf 131955221430472)) (node (lf 1040497) (lf 747672309632122888) (lf 1040497) (lf 1040497))) (node (node (lf 7748434236364146507923) (lf 1080990363466727526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 1053941277307781172) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364451407) (lf 1130500273425743892) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211569) (lf 6272586616372495335436) (lf 3211569) (lf 3211569))) (node (node (lf 156132597514252) (lf 1117004865827602456) (lf 156132597514252) (lf 156132597514252)) (node (lf 103915929829532) (lf 128651317035066) (lf 103915929829532) (lf 103915929829532)) (node (lf 66527500738601) (lf 1130514568285077542) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375461) (lf 6494019607249497178132) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1138823) (lf 9329164328) (lf 855774095059959844) (lf 1138823)) (node (lf 31338833174537) (lf 126450682773544) (lf 31338833174537) (lf 31338833174537)) (node (lf 58829979623499) (lf 8855464092651374805076) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023651) (lf 138004682096744) (lf 2023651) (lf 2023651))) (node (node (lf 42334217805837) (lf 131948912050187) (lf 1071953475720118320) (lf 42334217805837)) (node (lf 4228243495) (lf 954857684640202796) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 1130507969201946632) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260681) (lf 828737102924939272) (lf 3260681) (lf 3260681))) (node (node (lf 810733704834072708) (lf 85764591550488) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015777091735) (lf 918834384642506806) (lf 105015777091735) (lf 105015777091735)) (node (lf 15504007331) (lf 137998776188950) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 7231871351402665394188) (lf 3522875) (lf 3522875))) (node (node (lf 6375596055) (lf 1053968763756265496) (lf 6375596055) (lf 6375596055)) (node (lf 105015575691422) (lf 981901273039798336) (lf 105015575691422) (lf 105015575691422)) (node (lf 131407546245347) (lf 1130534359763107882) (lf 131407546245347) (lf 131407546245347)) (node (lf 3162479) (lf 6272631657866327261206) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1409392645) (lf 94566456066059) (lf 7231952430489609371686) (lf 1409392645)) (node (lf 58827831877675) (lf 1026930672914726952) (lf 58827831877675) (lf 58827831877675)) (node (lf 182524098199564) (lf 9150621006130030886998) (lf 182524098199564) (lf 182524098199564)) (node (lf 8121147495) (lf 666607517949919240) (lf 8121147495) (lf 8121147495))) (node (node (lf 385041) (lf 109959619084299) (lf 8781532989073698357310) (lf 385041)) (node (lf 62125695672361) (lf 9150566939844758159404) (lf 62125695672361) (lf 62125695672361)) (node (lf 16510542034) (lf 1130484879725854732) (lf 16510542034) (lf 16510542034)) (node (lf 3162391) (lf 1071931485487415304) (lf 3162391) (lf 3162391))) (node (node (lf 118209782210711) (lf 94562295316504) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558581) (lf 8855464076158700388406) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003074083391570215076) (lf 137999044902938) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162443) (lf 8781442889593360089100) (lf 3162443) (lf 3162443))) (node (node (lf 12013838499) (lf 819740898383806492) (lf 12013838499) (lf 12013838499)) (node (lf 46734412161093) (lf 1035953265466703936) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175177901) (lf 1103486374658949176) (lf 16175177901) (lf 16175177901)) (node (lf 3416479) (lf 8781505945485701529622) (lf 3416479) (lf 3416479)))) (node (node (node (lf 188423) (lf 1116992772475125814) (lf 91265773912102) (lf 188423)) (node (lf 26941055082509) (lf 1053962166686400552) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 1117012562812010586) (lf 6375989323) (lf 6375989323)) (node (lf 16712122612) (lf 693629115311538184) (lf 16712122612) (lf 16712122612))) (node (node (lf 1140957193) (lf 1117012563684425818) (lf 111057654333510) (lf 1140957193)) (node (lf 12148170915) (lf 954862082686713908) (lf 12148170915) (lf 12148170915)) (node (lf 12691900403601495457864) (lf 1103492968776024076) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3211559) (lf 666609715362562060) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 136347495383064) (lf 1269787) (lf 1269787)) (node (lf 66524816023593) (lf 136347495432250) (lf 66524816023593) (lf 66524816023593)) (node (lf 135255904018598) (lf 1103492970386636836) (lf 135255904018598) (lf 135255904018598)) (node (lf 3359063) (lf 1071933684510818316) (lf 3359063) (lf 3359063))) (node (node (lf 125906229436579) (lf 8634112140179386712092) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907571875973) (lf 918844283602698312) (lf 125907571875973) (lf 125907571875973)) (node (lf 132507192090855) (lf 138001460740158) (lf 132507192090855) (lf 132507192090855)) (node (lf 125351036649483) (lf 7231889373497756303386) (lf 125351036649483) (lf 125351036649483))))) (node (node (node (node (lf 155659) (lf 117656804573224) (lf 765702102512386084) (lf 155659)) (node (lf 819750800901554310) (lf 98964502642728) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745223) (lf 9150539935839179931724) (lf 57730333745223) (lf 57730333745223)) (node (lf 974931) (lf 138002265997386) (lf 974931) (lf 974931))) (node (node (lf 1138699) (lf 112155286831115) (lf 7010591507102250238000) (lf 1138699)) (node (lf 8707655931444491223180) (lf 9150395803058917769260) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107619411) (lf 1103463281693196296) (lf 6107619411) (lf 6107619411)) (node (lf 925761) (lf 8781397851398063046664) (lf 925761) (lf 925761))) (node (node (lf 46732801155093) (lf 126452293746699) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 900819985864540214) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12913288357382309134366) (lf 137998641971220) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3391797) (lf 693631313126834188) (lf 3391797) (lf 3391797))) (node (node (lf 12684861595) (lf 116556688949272) (lf 12684861595) (lf 12684861595)) (node (lf 69823350956087) (lf 954873077803057216) (lf 69823350956087) (lf 69823350956087)) (node (lf 62129453998121) (lf 1103512761730449446) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506533) (lf 792714904183635988) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1204363) (lf 94567328596012) (lf 1071946878650482724) (lf 1204363)) (node (lf 26940786647049) (lf 109955995140136) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291233317385788735498) (lf 8855473099850629562452) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056403) (lf 6272523563778688778248) (lf 2056403) (lf 2056403))) (node (node (lf 81000834017453136398098442) (lf 9060728896) (lf 855785090578890808) (lf 81000834017453136398098442)) (node (lf 11879702695) (lf 1053936877918748716) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257522401300) (lf 137997836664840) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195149) (lf 855758700689211400) (lf 3195149) (lf 3195149))) (node (node (lf 7822230220957683957892) (lf 85770362912792) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669463) (lf 1026920777310011446) (lf 135802102669463) (lf 135802102669463)) (node (lf 1876069) (lf 1130534358420930582) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 7010528436916257636364) (lf 3350935) (lf 3350935))) (node (node (lf 1564831) (lf 128651317035032) (lf 1564831) (lf 1564831)) (node (lf 1597507) (lf 1117009263874179136) (lf 1597507) (lf 1597507)) (node (lf 129207851638955) (lf 1130511270421233712) (lf 129207851638955) (lf 129207851638955)) (node (lf 3309935) (lf 747680006213517334) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9463472261) (lf 900818886352863243) (lf 828753597209968678) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 1117002666804314152) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906480331) (lf 1053959969005453398) (lf 15906480331) (lf 15906480331)) (node (lf 7986798679) (lf 6789077433839769534472) (lf 7986798679) (lf 7986798679))) (node (node (lf 647179) (lf 1117004867103031372) (lf 1071961172301365310) (lf 647179)) (node (lf 91880723694654925561987088) (lf 1026915281496997932) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16510541974) (lf 1103472078054785036) (lf 16510541974) (lf 16510541974)) (node (lf 3293463) (lf 74773770731528) (lf 3293463) (lf 3293463))) (node (node (lf 963870386419851398) (lf 94566456066072) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 35737953558553) (lf 1053942376819408950) (lf 35737953558553) (lf 35737953558553)) (node (lf 61029942616103) (lf 1103475378200330276) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375437) (lf 855760900920426508) (lf 3375437) (lf 3375437))) (node (node (lf 15235080355) (lf 1116978477548388380) (lf 15235080355) (lf 15235080355)) (node (lf 97926090784102505085681668) (lf 125352782102592) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1957999) (lf 1103492971728814136) (lf 1957999) (lf 1957999)) (node (lf 94560952975371) (lf 82469681037334) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 1237127) (lf 109955995090955) (lf 91266445148198) (lf 1237127)) (node (lf 1351106279510409228) (lf 1080989262411497512) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449862223) (lf 1035953267077333092) (lf 7449862223) (lf 7449862223)) (node (lf 2056411) (lf 6493992579054663139336) (lf 2056411) (lf 2056411))) (node (node (lf 1543675923) (lf 119856096591962) (lf 130849266401350) (lf 1543675923)) (node (lf 1482805) (lf 1053941275965259828) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 137998105296908) (lf 1794139) (lf 1794139)) (node (lf 3326247) (lf 666609717644263436) (lf 3326247) (lf 3326247))) (node (node (lf 85231410240267290920763402) (lf 117653516058648) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416630964) (lf 981901273039798330) (lf 12416630964) (lf 12416630964)) (node (lf 57731273498697) (lf 137999715909668) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359067) (lf 675621312663830548) (lf 3359067) (lf 3359067))) (node (node (lf 125906229436549) (lf 94561892663336) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172896167502018) (lf 9150548940839411433544) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132507192058031) (lf 134703328313412) (lf 132507192058031) (lf 132507192058031)) (node (lf 8455913483) (lf 855768597904474138) (lf 8455913483) (lf 8455913483))))) (node (node (node (node (lf 548883) (lf 125353654517800) (lf 7231916400593078714404) (lf 548883)) (node (lf 8486322024707295297670) (lf 963870381587218472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 8855491109851092566092) (lf 48933166948361) (lf 48933166948361)) (node (lf 679987) (lf 1103512764146368586) (lf 679987) (lf 679987))) (node (node (lf 614411) (lf 119856096297024) (lf 855780693203468336) (lf 614411)) (node (lf 1433647) (lf 8412535047308448284716) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1103472077786349576) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 765686709349597192) (lf 3252619) (lf 3252619))) (node (node (lf 83418980840616371656237060) (lf 128651921178730) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 34638441930775) (lf 981884780365168694) (lf 34638441930775) (lf 34638441930775)) (node (lf 7181475939) (lf 1130493676490096662) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 8781343810401557757964) (lf 3359031) (lf 3359031))) (node (node (lf 12684861589) (lf 1117010363385823256) (lf 12684861589) (lf 12684861589)) (node (lf 96114251527134608856825886) (lf 1035937872303685696) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 108807751488355205487591464) (lf 1130507971483648042) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3539303) (lf 855765300040679444) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1597587) (lf 954857684640038923) (lf 765703202426667046) (lf 1597587)) (node (lf 57727112224777) (lf 126450682822696) (lf 57727112224777) (lf 57727112224777)) (node (lf 8043708269824413548682) (lf 1080980467258097748) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1728691) (lf 7453115184498247565320) (lf 1728691) (lf 1728691))) (node (node (lf 112711552966797) (lf 963880280748900424) (lf 1071957873766481976) (lf 112711552966797)) (node (lf 12819226795) (lf 7822320301741961707564) (lf 12819226795) (lf 12819226795)) (node (lf 1098995421161226388) (lf 137997836812296) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162383) (lf 8781505937789120135176) (lf 3162383) (lf 3162383))) (node (node (lf 30238650343447) (lf 4295295000) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 1116992771199598646) (lf 135801968320663) (lf 135801968320663)) (node (lf 1603336999258325028) (lf 1130500273828397082) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195205) (lf 765688908372852748) (lf 3195205) (lf 3195205))) (node (node (lf 1302685) (lf 1116978477548240924) (lf 1302685) (lf 1302685)) (node (lf 5570650179) (lf 1053959967663112256) (lf 5570650179) (lf 5570650179)) (node (lf 9224435015574619766954) (lf 1130514568956166192) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3391859) (lf 792716004769005590) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10000375941) (lf 1080962874132037643) (lf 7453340380972290916390) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 1117004865827602472) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871693) (lf 1026940570264436826) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712130743) (lf 675614716802023432) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695883) (lf 981902375839809622) (lf 104460584681534) (lf 1695883)) (node (lf 11879694508) (lf 1080958477025542188) (lf 11879694508) (lf 11879694508)) (node (lf 48934106603545) (lf 1130496974353940492) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293467) (lf 5682263784414951669772) (lf 3293467) (lf 3293467))) (node (node (lf 48929945346069) (lf 100059450884120) (lf 48929945346069) (lf 48929945346069)) (node (lf 66524279136281) (lf 112155286831162) (lf 66524279136281) (lf 66524279136281)) (node (lf 108203214782563847118798886) (lf 1103483074781839396) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490125) (lf 76972122750988) (lf 3490125) (lf 3490125))) (node (node (lf 1351717) (lf 1116978477548437532) (lf 1351717) (lf 1351717)) (node (lf 125907571876035) (lf 126452293746752) (lf 125907571876035) (lf 125907571876035)) (node (lf 69826572574823) (lf 134702523285560) (lf 69826572574823) (lf 69826572574823)) (node (lf 4295163915) (lf 6493992588950267789338) (lf 4295163915) (lf 4295163915)))) (node (node (node (lf 40133852274697) (lf 119856096297018) (lf 7010555475006696325162) (lf 40133852274697)) (node (lf 103915460059301) (lf 1117019159478976552) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893214409) (lf 9150666049822886068324) (lf 13893214409) (lf 13893214409)) (node (lf 2007229) (lf 738665110377365512) (lf 2007229) (lf 2007229))) (node (node (lf 10403094675) (lf 1080989262411497483) (lf 111057654448202) (lf 10403094675)) (node (lf 1387137825643986964) (lf 900818889976905780) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558295504352788506) (lf 1130485979774369812) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244331) (lf 6124994649384040972300) (lf 3244331) (lf 3244331))) (node (node (lf 87421711769747) (lf 136347495432216) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576050203) (lf 117656200593466) (lf 34638576050203) (lf 34638576050203)) (node (lf 62129454243881) (lf 1130496976098770982) (lf 62129454243881) (lf 62129454243881)) (node (lf 3539291) (lf 6272631656766815633428) (lf 3539291) (lf 3539291))) (node (node (lf 1026919682161262724) (lf 963864884028997672) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670172895966150788) (lf 8855464086054305038408) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8855513644349823500462) (lf 134703328591940) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 85770362912779) (lf 84669375234074) (lf 85770362912779) (lf 85770362912779))))) (node (node (node (node (lf 1138821) (lf 131950724382760) (lf 792723701350400036) (lf 1138821)) (node (lf 57727112241189) (lf 100064014286888) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490495625) (lf 9150548947436481200212) (lf 13490495625) (lf 13490495625)) (node (lf 2007267) (lf 16442523742) (lf 2007267) (lf 2007267))) (node (node (lf 1663115) (lf 126453166161984) (lf 96762929397808) (lf 1663115)) (node (lf 7449485359) (lf 981879282807029804) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 1103478674856214536) (lf 14698569923) (lf 14698569923)) (node (lf 3547567) (lf 792708305905909768) (lf 3547567) (lf 3547567))) (node (node (lf 99516339626117) (lf 131949851967499) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 1080963973643714614) (lf 65424633159703) (lf 65424633159703)) (node (lf 15369789635) (lf 1103483073842315286) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 7453223273088327909388) (lf 3391803) (lf 3391803))) (node (node (lf 2080595991) (lf 119855223881752) (lf 2080595991) (lf 2080595991)) (node (lf 12819284142) (lf 109959619084352) (lf 12819284142) (lf 12819284142)) (node (lf 1630363545429098538) (lf 138000118513706) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3441003) (lf 81370840498196) (lf 3441003) (lf 3441003)))) (node (node (node (lf 872488965) (lf 1053936877918584843) (lf 792724798580326438) (lf 872488965)) (node (lf 57728185999369) (lf 8456241192) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634058124478159274122) (lf 981902374967394390) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007253) (lf 6789068426640514777096) (lf 2007253) (lf 2007253))) (node (node (lf 918828892453707914) (lf 1080973870792310856) (lf 1071957873766760504) (lf 918828892453707914)) (node (lf 16040583343) (lf 8855401020266358947884) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 137997836943368) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293455) (lf 909801896486158344) (lf 3293455) (lf 3293455))) (node (node (lf 84023517546408279848181766) (lf 125351036780568) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076626847213796245654) (lf 954863185017077814) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 130307497435301) (lf 137999044624410) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260743) (lf 792710504929165324) (lf 3260743) (lf 3260743))) (node (node (lf 2885984291) (lf 9150359765465805717532) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 1053962166686400576) (lf 15235326147) (lf 15235326147)) (node (lf 15906726093) (lf 138000521216048) (lf 15906726093) (lf 15906726093)) (node (lf 3449251) (lf 828744800714293270) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 981884783653765174) (lf 8781505954281794551846) (lf 13221666949)) (node (lf 1417261) (lf 116556688949288) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 8855491117547673960538) (lf 130305886822541) (lf 130305886822541)) (node (lf 2039929) (lf 6272586614173472079880) (lf 2039929) (lf 2039929))) (node (node (lf 1433759) (lf 117656200593419) (lf 107758045675588) (lf 1433759)) (node (lf 3691421747) (lf 98960341942324) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865737) (lf 1103486371706159116) (lf 66526426865737) (lf 66526426865737)) (node (lf 3440925) (lf 6493920523659648335884) (lf 3440925) (lf 3440925))) (node (node (lf 31337759285257) (lf 4295442456) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339638497305) (lf 125351036977210) (lf 31339638497305) (lf 31339638497305)) (node (lf 135255904018658) (lf 1103489671851704356) (lf 135255904018658) (lf 135255904018658)) (node (lf 3424597) (lf 909804097522712588) (lf 3424597) (lf 3424597))) (node (node (lf 55528894308389) (lf 8634031075386093895708) (lf 55528894308389) (lf 55528894308389)) (node (lf 117111747322053) (lf 1117024657037197376) (lf 117111747322053) (lf 117111747322053)) (node (lf 69826438291535) (lf 1130511271360757822) (lf 69826438291535) (lf 69826438291535)) (node (lf 116557292929048) (lf 7010510430214329516058) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 79791760605864921497911300) (lf 128652189450298) (lf 8781442906086034505770) (lf 79791760605864921497911300)) (node (lf 103915728511141) (lf 1117024657037197352) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679561) (lf 9150666050922397696102) (lf 1679561) (lf 1679561)) (node (lf 8523735103) (lf 6272640657369000624136) (lf 8523735103) (lf 8523735103))) (node (node (lf 12013723795) (lf 125352782102539) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995749) (lf 8855464075059188760628) (lf 103915996995749) (lf 103915996995749)) (node (lf 137453652033690) (lf 1130494775867523092) (lf 137453652033690) (lf 137453652033690)) (node (lf 3457325) (lf 675616914617319436) (lf 3457325) (lf 3457325))) (node (node (lf 981871590588432522) (lf 1035937872303685656) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1414162721943142426) (lf 1117018059967332410) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66528037642341) (lf 1130507971215212582) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293535) (lf 6789149498030877360148) (lf 3293535) (lf 3293535))) (node (node (lf 56628540153895) (lf 1080958476085461032) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217785703672605851654) (lf 8855473093253559795784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974385) (lf 16442392646) (lf 1974385) (lf 1974385)) (node (lf 100064886702120) (lf 6494001601647080685604) (lf 100064886702120) (lf 100064886702120)))))) (node (node (node (node (node (lf 155653) (lf 109960491499560) (lf 6494019616045590200356) (lf 155653)) (node (lf 100617059360931) (lf 900818886352863272) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933166964805) (lf 9150666034429723279432) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177905) (lf 134706147213382) (lf 16175177905) (lf 16175177905))) (node (node (lf 109960357789828) (lf 9329164346) (lf 93465468256298) (lf 109960357789828)) (node (lf 130303739076749) (lf 7379508371979579588652) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 1117024657439916144) (lf 1728595) (lf 1728595)) (node (lf 1040449) (lf 7453232278088559411208) (lf 1040449) (lf 1040449))) (node (node (lf 1220629) (lf 1080990363735162982) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 1080962875072053300) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825364451359) (lf 1103483073708097556) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244337) (lf 6493947545257412608012) (lf 3244337) (lf 3244337))) (node (node (lf 1279038238836817932) (lf 963886874261880856) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 131949851967546) (lf 1564735) (lf 1564735)) (node (lf 57731139051561) (lf 137999850127398) (lf 57731139051561) (lf 57731139051561)) (node (lf 3391845) (lf 7231889370199221420052) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1204359) (lf 810742494416699403) (lf 855774096133701668) (lf 1204359)) (node (lf 57728185999399) (lf 128649974464552) (lf 57728185999399) (lf 57728185999399)) (node (lf 58829979639883) (lf 9150611997831264501844) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023635) (lf 5460866824533992112136) (lf 2023635) (lf 2023635))) (node (node (lf 80999653353768227677749252) (lf 136348502523968) (lf 1071953475720249392) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 963864884029161516) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522516036) (lf 1103489669972656136) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293449) (lf 828737104132898824) (lf 3293449) (lf 3293449))) (node (node (lf 954848892909928580) (lf 774704900767711256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505339063) (lf 954863182198341686) (lf 135802505339063) (lf 135802505339063)) (node (lf 15772442819) (lf 1130514567211335702) (lf 15772442819) (lf 15772442819)) (node (lf 3244351) (lf 7453232280287582666764) (lf 3244351) (lf 3244351))) (node (node (lf 6375858207) (lf 1080990361923141656) (lf 6375858207) (lf 6375858207)) (node (lf 35738356228145) (lf 1026937269984591936) (lf 35738356228145) (lf 35738356228145)) (node (lf 130307900137643) (lf 1103483075587145776) (lf 130307900137643) (lf 130307900137643)) (node (lf 3244399) (lf 6493992586751244533782) (lf 3244399) (lf 3244399)))) (node (node (node (lf 2483134469) (lf 98959939239947) (lf 828753595599355942) (lf 2483134469)) (node (lf 58827831894059) (lf 1035937872303685672) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495237412451287052) (lf 1035945570495938646) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147479) (lf 666607518621007880) (lf 8121147479) (lf 8121147479))) (node (node (lf 647185) (lf 1026932871938015243) (lf 104459510792254) (lf 647185)) (node (lf 62126769446957) (lf 981879285223211052) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430126230) (lf 1130485979237498892) (lf 14430126230) (lf 14430126230)) (node (lf 3211543) (lf 909801897425715208) (lf 3211543) (lf 3211543))) (node (node (lf 819742003734659206) (lf 900814488306286616) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 31339772813353) (lf 1026920779055136822) (lf 31339772813353) (lf 31339772813353)) (node (lf 1099008066820014244) (lf 1130534358689366042) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195211) (lf 828739304229896204) (lf 3195211) (lf 3195211))) (node (node (lf 15235063971) (lf 819740902544556060) (lf 15235063971) (lf 15235063971)) (node (lf 55530505183301) (lf 1053967664244621376) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676941) (lf 1130507972423172152) (lf 15906676941) (lf 15906676941)) (node (lf 3383707) (lf 82469278236694) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 100064014286859) (lf 91266445000742) (lf 319495)) (node (lf 1351106279510458404) (lf 1117012562409111592) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731147) (lf 8634112179761805312100) (lf 7449731147) (lf 7449731147)) (node (lf 136905708437688) (lf 693629116385280008) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3288473613) (lf 119855223881735) (lf 1071967769371164742) (lf 3288473613)) (node (lf 12148170899) (lf 963869282075672628) (lf 12148170899) (lf 12148170899)) (node (lf 12691760790363645214744) (lf 1130514566540247052) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3227943) (lf 7453151215494289850380) (lf 3227943) (lf 3227943))) (node (node (lf 50029725442067) (lf 8456192024) (lf 50029725442067) (lf 50029725442067)) (node (lf 66524816023577) (lf 8456241210) (lf 66524816023577) (lf 66524816023577)) (node (lf 1108016365720846502) (lf 1130514568150859812) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178841) (lf 1071933684510867468) (lf 3178841) (lf 3178841))) (node (node (lf 99517413499013) (lf 1080949680932519964) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 7896161336625625464904) (lf 125908377247941) (lf 125908377247941)) (node (lf 132507192090831) (lf 134702925938750) (lf 132507192090831) (lf 132507192090831)) (node (lf 131950455947288) (lf 7453250302382673575962) (lf 131950455947288) (lf 131950455947288))))) (node (node (node (node (lf 286731) (lf 117657073008680) (lf 765702103586127908) (lf 286731)) (node (lf 1035923583015338118) (lf 100059450884136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964745) (lf 9150548943038434689100) (lf 48933166964745) (lf 48933166964745)) (node (lf 974899) (lf 138002266046538) (lf 974899) (lf 974899))) (node (node (lf 106507) (lf 116553870213131) (lf 828759093157494832) (lf 106507)) (node (lf 8707709976289488486540) (lf 810742499382820908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430150867) (lf 1130484879457419272) (lf 14430150867) (lf 14430150867)) (node (lf 3187075) (lf 6494019600652427411464) (lf 3187075) (lf 3187075))) (node (node (lf 46732801187861) (lf 126453166358630) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 918834384642457654) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 105785658223678075989245982) (lf 1130514567077117972) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3473717) (lf 7453178237092054122508) (lf 3473717) (lf 3473717))) (node (node (lf 86322065875085) (lf 1026938369496236056) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956063) (lf 963880277192015936) (lf 69823350956063) (lf 69823350956063)) (node (lf 66527500509225) (lf 1130534359494672422) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539301) (lf 792714905257377812) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1335435) (lf 94562295316491) (lf 6789167522324991524902) (lf 1335435)) (node (lf 57727649128485) (lf 116553870213160) (lf 57727649128485) (lf 57727649128485)) (node (lf 113813212455107) (lf 1035944470984310868) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056371) (lf 6493884492663606050824) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017453136196747268) (lf 8456241163) (lf 855785091249979448) (lf 81000834017453136196747268)) (node (lf 12819243183) (lf 1080958476085624876) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 1103492968507588616) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244301) (lf 7453340364479616499720) (lf 3244301) (lf 3244301))) (node (node (lf 954862087519248516) (lf 98959536488472) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 100617327796375) (lf 1035927976698970166) (lf 100617327796375) (lf 100617327796375)) (node (lf 57731139018789) (lf 1130493676758532122) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408193) (lf 7231889365801174908940) (lf 3408193) (lf 3408193))) (node (node (lf 10671579287) (lf 1117024657037197336) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 116556688949312) (lf 4765294659) (lf 4765294659)) (node (lf 9224444023324234498250) (lf 134701986136112) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3342703) (lf 747680007421476886) (lf 3342703) (lf 3342703)))) (node (node (node (lf 10000343173) (lf 918833285130780683) (lf 828753597881057318) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 109959619084328) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13758980237) (lf 9150666042126304673878) (lf 13758980237) (lf 13758980237)) (node (lf 7986798647) (lf 7010438362724686807048) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 112158642372619) (lf 909831584239665214) (lf 81605370723245044590002182)) (node (lf 91882494582086001678942224) (lf 9150620983040286703660) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135254360342678) (lf 1130493675819008012) (lf 135254360342678) (lf 135254360342678)) (node (lf 3326231) (lf 74773770780680) (lf 3326231) (lf 3326231))) (node (node (lf 7896026205551422750854) (lf 1053941275965161496) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 66524816023607) (lf 1080963974583681078) (lf 66524816023607) (lf 66524816023607)) (node (lf 57731273252903) (lf 1130496975964553252) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391821) (lf 7453367388276404027404) (lf 3391821) (lf 3391821))) (node (node (lf 12013887651) (lf 85770363158556) (lf 12013887651) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 1053968763756265536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129856929895) (lf 1130514569493037112) (lf 62129856929895) (lf 62129856929895)) (node (lf 98965375057944) (lf 82470352125974) (lf 98965375057944) (lf 98965375057944)))) (node (node (node (lf 1368199) (lf 116553870163979) (lf 91266445197350) (lf 1368199)) (node (lf 97318390292645) (lf 1117018059967332392) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695947) (lf 8855491123045232099428) (lf 1695947) (lf 1695947)) (node (lf 2056429) (lf 6789140484234552836104) (lf 2056429) (lf 2056429))) (node (node (lf 1812111379) (lf 1035953267949748324) (lf 6980091974) (lf 1812111379)) (node (lf 31339638464533) (lf 1080962874132135988) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232909840411) (lf 134699570495500) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408169) (lf 8781316788803793485836) (lf 3408169) (lf 3408169))) (node (node (lf 85232590831888008332066826) (lf 125351036977176) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136351858475188) (lf 1117009263874179130) (lf 136351858475188) (lf 136351858475188)) (node (lf 57731273498665) (lf 134701181108260) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440987) (lf 675621313871790100) (lf 3440987) (lf 3440987))) (node (node (lf 810742502000967812) (lf 94562295316520) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7822338331541218279556) (lf 963880279876485192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407411994831) (lf 138001863196740) (lf 131407411994831) (lf 131407411994831)) (node (lf 85766202163211) (lf 855768598575562778) (lf 85766202163211) (lf 85766202163211))))) (node (node (node (node (lf 548899) (lf 126450682626059) (lf 792723699068698660) (lf 548899)) (node (lf 26940786663461) (lf 1026920777309929512) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259970569) (lf 1080976069211586636) (lf 57729259970569) (lf 57729259970569)) (node (lf 1666396739890462770) (lf 1130534361910591562) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1155211) (lf 125351036977163) (lf 8781505959779352690736) (lf 1155211)) (node (lf 3288719403) (lf 819749698637578284) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 1130493675550572552) (lf 14698602707) (lf 14698602707)) (node (lf 3293443) (lf 765686710423339016) (lf 3293443) (lf 3293443))) (node (node (lf 99516339626131) (lf 128652189614186) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772698647) (lf 1026920777309962294) (lf 31339772698647) (lf 31339772698647)) (node (lf 7181492323) (lf 1130494776001740822) (lf 7181492323) (lf 7181492323)) (node (lf 3408183) (lf 6272631652368769122316) (lf 3408183) (lf 3408183))) (node (node (lf 12684861581) (lf 117656200593432) (lf 12684861581) (lf 12684861581)) (node (lf 96114251527134608588390430) (lf 1053952271081603136) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1925227) (lf 1130511270018580522) (lf 1925227) (lf 1925227)) (node (lf 3309929) (lf 8781505944386189901844) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1597603) (lf 963864884028997643) (lf 765703203097755686) (lf 1597603)) (node (lf 31339370061833) (lf 128649974513704) (lf 31339370061833) (lf 31339370061833)) (node (lf 8634004080183119200394) (lf 1117009264277127252) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224480056518695862450) (lf 5534689829625983565832) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 774704907278172292) (lf 1026930675263766600) (lf 909828286778523704) (lf 774704907278172292)) (node (lf 16040452267) (lf 900814491930394668) (lf 16040452267) (lf 16040452267)) (node (lf 134154714382484) (lf 134699301978120) (lf 134154714382484) (lf 134154714382484)) (node (lf 3211535) (lf 882780298453483528) (lf 3211535) (lf 3211535))) (node (node (lf 47832447000599) (lf 109955994943512) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 100064014368822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1603338648727093284) (lf 1130504671874973722) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3162439) (lf 765688908775505932) (lf 3162439) (lf 3162439))) (node (node (lf 1294492) (lf 6641602571436743295004) (lf 1294492) (lf 1294492)) (node (lf 6644392003) (lf 1080981565829988416) (lf 6644392003) (lf 6644392003)) (node (lf 9224444022773874507946) (lf 134701986283568) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3506547) (lf 8781442895090918227990) (lf 3506547) (lf 3506547)))) (node (node (node (lf 11074117765) (lf 1116991672963498036) (lf 855775194571587622) (lf 11074117765)) (node (lf 1053937981860438154) (lf 963886874261880872) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15906480325) (lf 8634112174264247173210) (lf 15906480325) (lf 15906480325)) (node (lf 16577781975) (lf 675614717875765256) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302663) (lf 1035945568885194763) (lf 1071961172301512766) (lf 1302663)) (node (lf 131953275027628) (lf 1116987274044571692) (lf 131953275027628) (lf 131953275027628)) (node (lf 66526426882121) (lf 1103478675124649996) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326235) (lf 6051198665889813790732) (lf 3326235) (lf 3326235))) (node (node (lf 31337759301641) (lf 100059853537304) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542185) (lf 116553870213178) (lf 35737953542185) (lf 35737953542185)) (node (lf 108203214755541699262988326) (lf 1130504672546062372) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3539277) (lf 76972793839628) (lf 3539277) (lf 3539277))) (node (node (lf 29139809902627) (lf 85770363207708) (lf 29139809902627) (lf 29139809902627)) (node (lf 117111747289283) (lf 1080992560946430016) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826438324327) (lf 138001058168888) (lf 69826438324327) (lf 69826438324327)) (node (lf 9328656408) (lf 7453223280784909303834) (lf 9328656408) (lf 9328656408)))) (node (node (node (lf 40134926082057) (lf 125353654517818) (lf 792726997603581994) (lf 40134926082057)) (node (lf 95119232770189) (lf 126452293746728) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695945) (lf 1080989263351119972) (lf 1695945) (lf 1695945)) (node (lf 1941693) (lf 738665111585325064) (lf 1941693) (lf 1941693))) (node (node (lf 12013707411) (lf 1080989264223535204) (lf 6980091992) (lf 12013707411)) (node (lf 1387139475112755220) (lf 9150503893848021368884) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 12765570287405265141786) (lf 1130488178797658132) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309867) (lf 6272568601973985820684) (lf 3309867) (lf 3309867))) (node (node (lf 711654513434574986) (lf 8456241176) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1414164371814629418) (lf 1035947767908483130) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66527500755017) (lf 1130500274633703462) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162463) (lf 6493992585651732906004) (lf 3162463) (lf 3162463))) (node (node (lf 8412526040113556504708) (lf 981879282806915112) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167501956) (lf 9150611991234194735176) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1080995317913600174) (lf 1130534361507938372) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 94560953106443) (lf 909811793030365210) (lf 94560953106443) (lf 94560953106443))))) (node (node (node (node (lf 1204357) (lf 136348770959400) (lf 8781442902787499622436) (lf 1204357)) (node (lf 31339370061863) (lf 4295442472) (lf 31339370061863) (lf 31339370061863)) (node (lf 13490487432) (lf 963886876946251860) (lf 13490487432) (lf 13490487432)) (node (lf 2007251) (lf 16845176926) (lf 2007251) (lf 2007251))) (node (node (lf 1155085) (lf 128649974513675) (lf 96764003139632) (lf 1155085)) (node (lf 3154468903) (lf 1053936877918699564) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 1130500272620437512) (lf 14698569875) (lf 14698569875)) (node (lf 3178761) (lf 792708307113869320) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670533) (lf 136348502573176) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855654) (lf 1116992771199549494) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15369789603) (lf 1130507970141470742) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 738667310608580620) (lf 3440955) (lf 3440955))) (node (node (lf 4228112411) (lf 1035953265466703896) (lf 4228112411) (lf 4228112411)) (node (lf 12819284126) (lf 1117004865827602496) (lf 12819284126) (lf 12819284126)) (node (lf 1630363545428901930) (lf 138000118562858) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3457387) (lf 6125012669280108625942) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1409359877) (lf 1080958477629521964) (lf 792724799788285990) (lf 1409359877)) (node (lf 89464347826477860678582308) (lf 918844280247222312) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1679437) (lf 1026938371241181270) (lf 1679437) (lf 1679437)) (node (lf 2007221) (lf 7010429355525432049672) (lf 2007221) (lf 2007221))) (node (node (lf 7527046286980775231620) (lf 1117002667811340360) (lf 882809985267433534) (lf 7527046286980775231620)) (node (lf 1450033) (lf 9150548925446248644652) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 1103512759717183496) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 74772696842248) (lf 3326223) (lf 3326223))) (node (node (lf 84023517546408279781031942) (lf 136347495235608) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 963870384271835190) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1099008066820260036) (lf 1130514567479771162) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3293511) (lf 7453277316283856453644) (lf 3293511) (lf 3293511))) (node (node (lf 2886000675) (lf 9150395794262824747036) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 1080983764853276736) (lf 14161633475) (lf 14161633475)) (node (lf 15906726061) (lf 134701986414640) (lf 15906726061) (lf 15906726061)) (node (lf 3539321) (lf 855766397270605846) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221798021) (lf 1026920779927552054) (lf 882796793409601574) (lf 13221798021)) (node (lf 26941055131685) (lf 1026938369496236072) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062962225558880396) (lf 1053962168028708954) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121032793) (lf 7010456377123196321800) (lf 8121032793) (lf 8121032793))) (node (node (lf 1695903) (lf 1035947770123173978) (lf 107759119417412) (lf 1695903)) (node (lf 3959857203) (lf 1053941275965210676) (lf 3959857203) (lf 3959857203)) (node (lf 48933972287513) (lf 1130507969470382092) (lf 48933972287513) (lf 48933972287513)) (node (lf 3473693) (lf 6789068428839538032652) (lf 3473693) (lf 3473693))) (node (node (lf 48929945329673) (lf 119852807700504) (lf 48929945329673) (lf 48929945329673)) (node (lf 66524279119913) (lf 126450682822714) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108016365720846502) (lf 1130511269615927332) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473749) (lf 8781559983183671934988) (lf 3473749) (lf 3473749))) (node (node (lf 55528894341157) (lf 9150539909450900865052) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840344261) (lf 131949851967552) (lf 125907840344261) (lf 125907840344261)) (node (lf 110621361578709332567638062) (lf 138001460543550) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 116553869885451) (lf 747682205236772890) (lf 116553869885451) (lf 116553869885451)))) (node (node (node (lf 79791760605869319544422404) (lf 131948912001035) (lf 828755796904312874) (lf 79791760605869319544422404)) (node (lf 97318390243469) (lf 131949851967528) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174915785) (lf 1080990362862747750) (lf 16174915785) (lf 16174915785)) (node (lf 8523604031) (lf 6494001586253917896712) (lf 8523604031) (lf 8523604031))) (node (node (lf 14161207443) (lf 125353654730852) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 9150611980239078457396) (lf 99517816152213) (lf 99517816152213)) (node (lf 137453651968154) (lf 1103475377126588436) (lf 137453651968154) (lf 137453651968154)) (node (lf 3506477) (lf 7453160222693544607756) (lf 3506477) (lf 3506477))) (node (node (lf 1286173) (lf 1080973869248479256) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 125352782102586) (lf 12685058221) (lf 12685058221)) (node (lf 62129454227529) (lf 1130511269750145062) (lf 62129454227529) (lf 62129454227529)) (node (lf 3318163) (lf 7010510426915794632724) (lf 3318163) (lf 3318163))) (node (node (lf 88858040197222780681601030) (lf 1116987273641295912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 9150620998433449492552) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856913457) (lf 16442441798) (lf 62129856913457) (lf 62129856913457)) (node (lf 9060171816) (lf 6789149506826970382372) (lf 9060171816) (lf 9060171816)))))) (node (node (node (node (node (lf 286725) (lf 112155286634507) (lf 7010528450110397169700) (lf 286725)) (node (lf 127005875298467) (lf 1080962874132037672) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259987013) (lf 1080973870188331080) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507124990128) (lf 138004682096710) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 13422895238) (lf 109960223064128) (lf 909820590197129258) (lf 13422895238)) (node (lf 6936768500368374268044) (lf 7822230229749414133804) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 1103458883646619656) (lf 5839167571) (lf 5839167571)) (node (lf 991345) (lf 747672310840082440) (lf 991345) (lf 991345))) (node (node (lf 29139004497941) (lf 1117019160754192486) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759972) (lf 1116991672091082804) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12913148743045081579550) (lf 1130507970007253012) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309873) (lf 7010456379322219577356) (lf 3309873) (lf 3309873))) (node (node (lf 10537361557) (lf 1053958868151468056) (lf 10537361557) (lf 10537361557)) (node (lf 35738356244535) (lf 136347898544186) (lf 35738356244535) (lf 35738356244535)) (node (lf 66528037642313) (lf 134701315325990) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424613) (lf 7010555462912068419604) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335431) (lf 94561892663303) (lf 8781505953182282924068) (lf 1335431)) (node (lf 57727112241161) (lf 136347495383080) (lf 57727112241161) (lf 57727112241161)) (node (lf 99739700883462732043010058) (lf 1026937271729553492) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023603) (lf 5682227753418909384712) (lf 2023603) (lf 2023603))) (node (node (lf 81000833945388945089052676) (lf 136347495432203) (lf 855785088968278072) (lf 81000833945388945089052676)) (node (lf 7449600047) (lf 1026915279751872556) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522515988) (lf 1130511267736879112) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326217) (lf 828737105206640648) (lf 3326217) (lf 3326217))) (node (node (lf 954862087519248530) (lf 1053928081825431576) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101717107859607) (lf 963870381587300406) (lf 101717107859607) (lf 101717107859607)) (node (lf 15772442787) (lf 137998776385558) (lf 15772442787) (lf 15772442787)) (node (lf 3277119) (lf 747674509863337996) (lf 3277119) (lf 3277119))) (node (node (lf 1302683) (lf 1117019159478976536) (lf 1302683) (lf 1302683)) (node (lf 4362592305) (lf 1035944469373550656) (lf 4362592305) (lf 4362592305)) (node (lf 131407411962027) (lf 1130504673351368752) (lf 131407411962027) (lf 131407411962027)) (node (lf 3260783) (lf 6789149499130388987926) (lf 3260783) (lf 3260783)))) (node (node (node (lf 4630618117) (lf 98960341893131) (lf 7453313359374526644262) (lf 4630618117)) (node (lf 58827831861283) (lf 1053952271081603112) (lf 58827831861283) (lf 58827831861283)) (node (lf 182524098150412) (lf 8855491115348650704982) (lf 182524098150412) (lf 182524098150412)) (node (lf 8523800679) (lf 6124994647185017716744) (lf 8523800679) (lf 8523800679))) (node (node (lf 253963) (lf 1053954470104891403) (lf 104459913445438) (lf 253963)) (node (lf 35737416572945) (lf 8855464070661142249516) (lf 35737416572945) (lf 35737416572945)) (node (lf 135254360342678) (lf 1103466580496564236) (lf 135254360342678) (lf 135254360342678)) (node (lf 3227927) (lf 909801898499457032) (lf 3227927) (lf 3227927))) (node (node (lf 963857191810515078) (lf 954857684640038936) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 66524279136309) (lf 8855473083357955145782) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892455) (lf 1103473179177041956) (lf 1892455) (lf 1892455)) (node (lf 3260747) (lf 7231979437793722482700) (lf 3260747) (lf 3260747))) (node (node (lf 11476983971) (lf 85766202408988) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 1080989262411497536) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676909) (lf 1103489673193881656) (lf 15906676909) (lf 15906676909)) (node (lf 136348770959367) (lf 82470351978518) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 581639) (lf 4295442443) (lf 909818391173873702) (lf 581639)) (node (lf 1351106279510458380) (lf 119855223881768) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989319) (lf 8855473108646722584676) (lf 6375989319) (lf 6375989319)) (node (lf 16712106168) (lf 6125057697579801018376) (lf 16712106168) (lf 16712106168))) (node (node (lf 3288473609) (lf 119855828156506) (lf 6308954182) (lf 3288473609)) (node (lf 12282388643) (lf 1026919677798383668) (lf 12282388643) (lf 12282388643)) (node (lf 103972048106303450790821912) (lf 134699570364428) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3260711) (lf 666609716570521612) (lf 3260711) (lf 3260711))) (node (node (lf 50031738724379) (lf 109955995140120) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279021593) (lf 109959619084346) (lf 66524279021593) (lf 66524279021593)) (node (lf 62129454243941) (lf 134701180977188) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277145) (lf 6789077440436839301140) (lf 3277145) (lf 3277145))) (node (node (lf 125906229502117) (lf 1116978477951549468) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311429) (lf 9150539933640156676168) (lf 125907840311429) (lf 125907840311429)) (node (lf 132507192090799) (lf 138001460822078) (lf 132507192090799) (lf 132507192090799)) (node (lf 131948911722507) (lf 765696604954247194) (lf 131948911722507) (lf 131948911722507))))) (node (node (node (node (lf 548875) (lf 119856096297000) (lf 6789194542823244169252) (lf 548875)) (node (lf 1035927981061849222) (lf 100059853537320) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259986953) (lf 9150611993433217990732) (lf 57729259986953) (lf 57729259986953)) (node (lf 811091) (lf 134703731245130) (lf 811091) (lf 811091))) (node (node (lf 221195) (lf 117653516058635) (lf 828759094365454384) (lf 221195)) (node (lf 8707709974640019669132) (lf 819749694074175532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698586323) (lf 1130485978969063432) (lf 14698586323) (lf 14698586323)) (node (lf 3195139) (lf 7010528434717234380808) (lf 3195139) (lf 3195139))) (node (node (lf 83417800140907063963435012) (lf 1080992560946429963) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424645268) (lf 954863182198292534) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1859683) (lf 1130534358286712852) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 693631314334793740) (lf 3506485) (lf 3506485))) (node (node (lf 103914386186381) (lf 1035945568885194776) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823216705591) (lf 981894675969933376) (lf 69823216705591) (lf 69823216705591)) (node (lf 108807456308923179341512744) (lf 1130500274902138922) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359079) (lf 828743701202665492) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597579) (lf 900814492534374444) (lf 7010528451209908797478) (lf 1597579)) (node (lf 31338833158153) (lf 117653516058664) (lf 31338833158153) (lf 31338833158153)) (node (lf 129206375243971) (lf 8855491114249139077204) (lf 129206375243971) (lf 129206375243971)) (node (lf 1859795) (lf 7010393326728413020168) (lf 1859795) (lf 1859795))) (node (node (lf 95118293049477) (lf 9329164352) (lf 101160975908920) (lf 95118293049477)) (node (lf 16040468655) (lf 1116987273641459756) (lf 16040468655) (lf 16040468655)) (node (lf 134154714497220) (lf 1130514566271811592) (lf 134154714497220) (lf 134154714497220)) (node (lf 3260685) (lf 855758701897170952) (lf 3260685) (lf 3260685))) (node (node (lf 1237015) (lf 100059182333976) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 1053942375476887606) (lf 105015642742935) (lf 105015642742935)) (node (lf 1603338648727339076) (lf 1130494776270176282) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3547567) (lf 765688907164893196) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 131949851967512) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 1026938369496236096) (lf 5033730115) (lf 5033730115)) (node (lf 9224444023324234498218) (lf 138000521019440) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3482023) (lf 6494019608349008805910) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 1026919677798285323) (lf 8781478932684030279718) (lf 11074084997)) (node (lf 129204227498147) (lf 954875276826345512) (lf 129204227498147) (lf 129204227498147)) (node (lf 130305886871749) (lf 1080981566769725526) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712130791) (lf 675614715594063880) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302667) (lf 116556688949259) (lf 909831585313407038) (lf 1302667)) (node (lf 91882494649641645491159056) (lf 1053936879261270060) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 48934106603593) (lf 1130494775330652172) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195163) (lf 1071931485487693832) (lf 3195163) (lf 3195163))) (node (node (lf 13745439023113) (lf 1116991671687872536) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772715033) (lf 1116992771602710582) (lf 31339772715033) (lf 31339772715033)) (node (lf 61029808136231) (lf 1103478676735262756) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440973) (lf 909804095509413900) (lf 3440973) (lf 3440973))) (node (node (lf 15235113123) (lf 900805692213428252) (lf 15235113123) (lf 15235113123)) (node (lf 97926681115941660810297348) (lf 1080990361923141696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69826572574827) (lf 134702523154488) (lf 69826572574827) (lf 69826572574827)) (node (lf 100059182202891) (lf 1071939182068957206) (lf 100059182202891) (lf 100059182202891)))) (node (node (node (lf 1122313) (lf 117653516009483) (lf 1071947978162028582) (lf 1122313)) (node (lf 97318390292621) (lf 125352782102568) (lf 97318390292621) (lf 97318390292621)) (node (lf 1958095) (lf 9150639028225121796196) (lf 1958095) (lf 1958095)) (node (lf 2056381) (lf 7010501413119470108680) (lf 2056381) (lf 2056381))) (node (node (lf 1812127763) (lf 1053967664244621323) (lf 130849266450502) (lf 1812127763)) (node (lf 1387139475112869924) (lf 1116991671687970868) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1558297154224275530) (lf 1103512759985618956) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162411) (lf 5682272791614206427148) (lf 3162411) (lf 3162411))) (node (node (lf 85232590957989897477251082) (lf 128649974513688) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16644513974) (lf 116556688949306) (lf 16644513974) (lf 16644513974)) (node (lf 66528037642343) (lf 1103512761596231716) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473755) (lf 6272586620770541846548) (lf 3473755) (lf 3473755))) (node (node (lf 1026919682631049378) (lf 900814488306286632) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412634141899923931268) (lf 8486484168583169130568) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080995317913796814) (lf 134703328460868) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 85771235622940) (lf 7453367395972985421850) (lf 85771235622940) (lf 85771235622940))))) (node (node (node (node (lf 77978150488493595035746308) (lf 126453166161960) (lf 7453277329477995986980) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 1035927976698888232) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333745161) (lf 1117004866230616140) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023669) (lf 16845095000) (lf 2023669) (lf 2023669))) (node (node (lf 1269899) (lf 125353654517824) (lf 882802288686039088) (lf 1269899)) (node (lf 3288719399) (lf 94562295431212) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 1130494775062216712) (lf 14430134467) (lf 14430134467)) (node (lf 3318163) (lf 6789194527430081380360) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670547) (lf 1117024658043895920) (lf 117108525670547) (lf 117108525670547)) (node (lf 30239992635415) (lf 1035927976698921014) (lf 30239992635415) (lf 30239992635415)) (node (lf 15504023779) (lf 1130496975025029142) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 6493992581253686394892) (lf 3522871) (lf 3522871))) (node (node (lf 846763051944411276) (lf 1053962166686400536) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 96114251522628260181950494) (lf 1080973869248479296) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 61030076604459) (lf 138000118366250) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342697) (lf 81369766608916) (lf 3342697) (lf 3342697)))) (node (node (node (lf 7158066364012550996100) (lf 981879282806915083) (lf 6789194543922755797030) (lf 7158066364012550996100)) (node (lf 57728186064937) (lf 131948912050216) (lf 57728186064937) (lf 57728186064937)) (node (lf 8634058124478226456714) (lf 8634058128869695373398) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2040053) (lf 6124985639985762959368) (lf 2040053) (lf 2040053))) (node (node (lf 918820095354028164) (lf 1035937874518523976) (lf 101161378709560) (lf 918820095354028164)) (node (lf 12819226791) (lf 8855392013067104190508) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 137997836861448) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 882780299661443080) (lf 3244303) (lf 3244303))) (node (node (lf 84022336846697872777953286) (lf 116553870016536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 900819989488533558) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 130307497681093) (lf 1130507970409906202) (lf 130307497681093) (lf 130307497681093)) (node (lf 3211591) (lf 765688909446594572) (lf 3211591) (lf 3211591))) (node (node (lf 1335331) (lf 7527046286976412385308) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 1117010363385823296) (lf 13624713411) (lf 13624713411)) (node (lf 16175177963) (lf 138000521166896) (lf 16175177963) (lf 16175177963)) (node (lf 3252619) (lf 7010591492808599076886) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 98964502642699) (lf 855775194974240806) (lf 13221601413)) (node (lf 1053936882281627786) (lf 1026937269984591912) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13758931085) (lf 8855473103149164445786) (lf 13758931085) (lf 13758931085)) (node (lf 16577781943) (lf 6051225685288554807304) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433735) (lf 1080981565829988363) (lf 104460584730686) (lf 1433735)) (node (lf 16107577518) (lf 819754092523339828) (lf 16107577518) (lf 16107577518)) (node (lf 48934106505241) (lf 1130500272888872972) (lf 48934106505241) (lf 48934106505241)) (node (lf 3375389) (lf 6124985642184786214924) (lf 3375389) (lf 3375389))) (node (node (lf 48929945346057) (lf 1116992771199516696) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953542169) (lf 117653516058682) (lf 35737953542169) (lf 35737953542169)) (node (lf 131407143526567) (lf 1103486373316771876) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375445) (lf 909804096448970764) (lf 3375445) (lf 3375445))) (node (node (lf 29140078370853) (lf 900805695837372444) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840311491) (lf 1117021358502264896) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030076833871) (lf 1103512762938409016) (lf 61030076833871) (lf 61030076833871)) (node (lf 109960223064088) (lf 6272640667264605274138) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 79790579942186610048679940) (lf 126452897726522) (lf 792726998811541546) (lf 79790579942186610048679940)) (node (lf 130303739125925) (lf 1117021358502264872) (lf 130303739125925) (lf 130303739125925)) (node (lf 16174932169) (lf 1117018060370149476) (lf 16174932169) (lf 16174932169)) (node (lf 137455329968316) (lf 738665112659066888) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 14161191059) (lf 1117018060974129252) (lf 130849266532440) (lf 14161191059)) (node (lf 101716973740197) (lf 954862085505450036) (lf 101716973740197) (lf 101716973740197)) (node (lf 120410684874907) (lf 1103472078591655956) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375405) (lf 6493929530858903093260) (lf 3375405) (lf 3375405))) (node (node (lf 981871590655615114) (lf 954873077803057176) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1414164371814629402) (lf 1053962166686400570) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66527500754985) (lf 1103483074916057126) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211615) (lf 7010501419716539875348) (lf 3211615) (lf 3211615))) (node (node (lf 1026919682631049348) (lf 1035922479140667432) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 56630687899719) (lf 1026930674659786824) (lf 56630687899719) (lf 56630687899719)) (node (lf 1080995317645164718) (lf 134703730999366) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 94567328481320) (lf 84668704292890) (lf 94567328481320) (lf 94567328481320))))) (node (node (node (node (lf 1335429) (lf 9060728872) (lf 828752498369429540) (lf 1335429)) (node (lf 26940786663433) (lf 109955995090984) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 9150566961834990714964) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 138004682096734) (lf 2007219) (lf 2007219))) (node (node (lf 42333143965709) (lf 128652189450304) (lf 1071953475719970864) (lf 42333143965709)) (node (lf 4228243499) (lf 94566456180780) (lf 4228243499) (lf 4228243499)) (node (lf 8043744303020015894674) (lf 1103483072902791176) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3211529) (lf 792708308187611144) (lf 3211529) (lf 3211529))) (node (node (lf 117110136348821) (lf 136347898544139) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957927) (lf 100064014319670) (lf 101717107957927) (lf 101717107957927)) (node (lf 15772475619) (lf 1130511268676403222) (lf 15772475619) (lf 15772475619)) (node (lf 3473723) (lf 738667311682322444) (lf 3473723) (lf 3473723))) (node (node (lf 6375596059) (lf 1080989262411497496) (lf 6375596059) (lf 6375596059)) (node (lf 12819218590) (lf 112158642372672) (lf 12819218590) (lf 12819218590)) (node (lf 1630361895557480490) (lf 134701583761450) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506539) (lf 7010456384819777716246) (lf 3506539) (lf 3506539)))) (node (node (node (lf 2483101701) (lf 1080958476085461003) (lf 792724800862027814) (lf 2483101701)) (node (lf 1400875) (lf 954873077803057192) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 8634112172065223917654) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 666607516339306504) (lf 2023543) (lf 2023543))) (node (node (lf 139275) (lf 1117002668079775816) (lf 882809986475393086) (lf 139275)) (node (lf 35737416605737) (lf 8486484153190006341676) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641372183) (lf 1130534357481406472) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195157) (lf 74773099495432) (lf 3195157) (lf 3195157))) (node (node (lf 100615985488019) (lf 8456044568) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 981884782781349942) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1099008066820260004) (lf 137999044771866) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342663) (lf 792710506137124876) (lf 3342663) (lf 3342663))) (node (node (lf 11208532131) (lf 810733703289798684) (lf 11208532131) (lf 11208532131)) (node (lf 15235375299) (lf 1117012562409111616) (lf 15235375299) (lf 15235375299)) (node (lf 16175177957) (lf 138000521297968) (lf 16175177957) (lf 16175177957)) (node (lf 3187075) (lf 855766398478565398) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 1035927979182309430) (lf 909818389160575014) (lf 1105927)) (node (lf 26941055131661) (lf 1117010363385823272) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 9150666044325327929434) (lf 1695823) (lf 1695823)) (node (lf 66527500640313) (lf 693629114103578632) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1695919) (lf 1035947770391609434) (lf 107759119564868) (lf 1695919)) (node (lf 3959873587) (lf 1116991671687921716) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865689) (lf 134699570216972) (lf 66526426865689) (lf 66526426865689)) (node (lf 3490077) (lf 7010429357724455305228) (lf 3490077) (lf 3490077))) (node (node (lf 48932092846101) (lf 126450682773528) (lf 48932092846101) (lf 48932092846101)) (node (lf 66524279119897) (lf 128649974513722) (lf 66524279119897) (lf 66524279119897)) (node (lf 130857387704486) (lf 134701180829732) (lf 130857387704486) (lf 130857387704486)) (node (lf 3490133) (lf 76972122898444) (lf 3490133) (lf 3490133))) (node (node (lf 99517413499043) (lf 954848891365916700) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377215173) (lf 136347898544192) (lf 125908377215173) (lf 125908377215173)) (node (lf 110621361578709332299202606) (lf 1130514569895690302) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 117656804573208) (lf 7453232287984164061210) (lf 117656804573208) (lf 117656804573208)))) (node (node (node (lf 79791760605869320014209030) (lf 136348770959418) (lf 7231979454286396899370) (lf 79791760605869320014209030)) (node (lf 130304007577765) (lf 136347898544168) (lf 130304007577765) (lf 130304007577765)) (node (lf 1974477) (lf 1117019159881777254) (lf 1974477) (lf 1974477)) (node (lf 69826438225983) (lf 6789149491433807593480) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013756563) (lf 1053968765702455398) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447589) (lf 1026919679543509044) (lf 103916265447589) (lf 103916265447589)) (node (lf 1126020317460381850) (lf 1130496974890811412) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3522861) (lf 8781325796003048243212) (lf 3522861) (lf 3522861))) (node (node (lf 15944730714125) (lf 1117002666804314136) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058205) (lf 1053968763756265530) (lf 12685058205) (lf 12685058205)) (node (lf 62129454227497) (lf 134701315047462) (lf 62129454227497) (lf 62129454227497)) (node (lf 3342687) (lf 747678907909849108) (lf 3342687) (lf 3342687))) (node (node (lf 88859811084653856798556166) (lf 94566456066088) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768226848774) (lf 1035937873914544200) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584210993) (lf 16845094982) (lf 7584210993) (lf 7584210993)) (node (lf 9328607272) (lf 747687704002871332) (lf 9328607272) (lf 9328607272)))))) (node (node (node (node (node (lf 548869) (lf 116553870016523) (lf 7453250307880231714852) (lf 548869)) (node (lf 127005875364007) (lf 1116991671687872552) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 1117002667207360584) (lf 40136939708425) (lf 40136939708425)) (node (lf 974947) (lf 134703731114058) (lf 974947) (lf 974947))) (node (node (lf 13422895236) (lf 109955995140107) (lf 93465468403754) (lf 13422895236)) (node (lf 8707709976289488486564) (lf 8855247897879028072492) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 1130480481410842632) (lf 6107603027) (lf 6107603027)) (node (lf 991297) (lf 747672311913824264) (lf 991297) (lf 991297))) (node (node (lf 46731190542357) (lf 126452897923174) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759956) (lf 100059853570102) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12913288357382577569822) (lf 134700107087892) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3375413) (lf 7231817308207136849932) (lf 3375413) (lf 3375413))) (node (node (lf 10537361549) (lf 1117009263874179096) (lf 10537361549) (lf 10537361549)) (node (lf 69823350956091) (lf 918844280247222336) (lf 69823350956091) (lf 69823350956091)) (node (lf 66528037642281) (lf 137999850209318) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457381) (lf 792714902975676436) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597575) (lf 94561892663307) (lf 90166933520420) (lf 1597575)) (node (lf 31339370061861) (lf 8456192040) (lf 31339370061861) (lf 31339370061861)) (node (lf 99740291179273090748661770) (lf 8634112170965712289876) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056419) (lf 6051162634893771505672) (lf 2056419) (lf 2056419))) (node (node (lf 81000834017446539126980612) (lf 136348770959424) (lf 855785090176237624) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 1035922479140831276) (lf 11879702699) (lf 11879702699)) (node (lf 1531270608053633044) (lf 134699301781512) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178765) (lf 7231979435594699227144) (lf 3178765) (lf 3178765))) (node (node (lf 954862087049461892) (lf 1116978477548142616) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669479) (lf 981884780365217846) (lf 135802102669479) (lf 135802102669479)) (node (lf 8634112179769926238370) (lf 137998776467478) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309887) (lf 747674510265991180) (lf 3309887) (lf 3309887))) (node (node (lf 1302679) (lf 1117021358502264856) (lf 1302679) (lf 1302679)) (node (lf 1441187619047669808) (lf 1080980466318344256) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 131407411765419) (lf 1130507971886301232) (lf 131407411765419) (lf 131407411765419)) (node (lf 3285391) (lf 7010510428015306260502) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 98965375156276) (lf 828753596807315494) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 1080973869248479272) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980293) (lf 9150639020528540401750) (lf 13758980293) (lf 13758980293)) (node (lf 8523800663) (lf 6493929528659879837704) (lf 8523800663) (lf 8523800663))) (node (node (lf 385035) (lf 1080976068271767563) (lf 104460584534078) (lf 385035)) (node (lf 62126769446953) (lf 9150611975841031946284) (lf 62126769446953) (lf 62126769446953)) (node (lf 135254360342678) (lf 1130488178260787212) (lf 135254360342678) (lf 135254360342678)) (node (lf 3277079) (lf 74773099642888) (lf 3277079) (lf 3277079))) (node (node (lf 963870385950048390) (lf 1116987273641295896) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558569) (lf 1035927978309894198) (lf 35737953558569) (lf 35737953558569)) (node (lf 61029942616135) (lf 1130494776941264932) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342667) (lf 855760899712466956) (lf 3342667) (lf 3342667))) (node (node (lf 12013854883) (lf 918820090991296540) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 1117018059967332416) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906480301) (lf 134702523007032) (lf 15906480301) (lf 15906480301)) (node (lf 2684551179) (lf 1071939182068809750) (lf 2684551179) (lf 2684551179)))) (node (node (node (lf 1122439) (lf 9328656442) (lf 8781559997477323096102) (lf 1122439)) (node (lf 1351104630041640972) (lf 1035953265466703912) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731143) (lf 9150621013826612281444) (lf 7449731143) (lf 7449731143)) (node (lf 2056427) (lf 6272631650169745866760) (lf 2056427) (lf 2056427))) (node (node (lf 1204243) (lf 119855223881739) (lf 6980042822) (lf 1204243)) (node (lf 12282388627) (lf 1035926877187342388) (lf 12282388627) (lf 12282388627)) (node (lf 12691900403601361141784) (lf 134699570413580) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3309863) (lf 666609716973174796) (lf 3309863) (lf 3309863))) (node (node (lf 50031738740763) (lf 116553870213144) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614297269) (lf 112158642372666) (lf 136901614297269) (lf 136901614297269)) (node (lf 66527500755045) (lf 134701181026340) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342681) (lf 7010438369321756573716) (lf 3342681) (lf 3342681))) (node (node (lf 125905692565637) (lf 819749693805658152) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182341) (lf 954873080621727816) (lf 125908377182341) (lf 125908377182341)) (node (lf 132507192058063) (lf 1130534361105285182) (lf 132507192058063) (lf 132507192058063)) (node (lf 136348770959384) (lf 828747000811290650) (lf 136348770959384) (lf 136348770959384))))) (node (node (node (node (lf 286739) (lf 125351036780555) (lf 7010555471708161441828) (lf 286739)) (node (lf 1035927981531652230) (lf 900819985864507432) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333745221) (lf 8855473095452583051340) (lf 57730333745221) (lf 57730333745221)) (node (lf 811059) (lf 138002266128458) (lf 811059) (lf 811059))) (node (node (lf 352267) (lf 119852807749643) (lf 828759095439196208) (lf 352267)) (node (lf 8707709976289488437388) (lf 819749694476828716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 1130488177992351752) (lf 14295916739) (lf 14295916739)) (node (lf 3219847) (lf 765686708141637640) (lf 3219847) (lf 3219847))) (node (node (lf 83418980732527781374738436) (lf 1117021359777448042) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 963870381587251254) (lf 1499191) (lf 1499191)) (node (lf 6913040483) (lf 1130488178931875862) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 693631314737446924) (lf 3522869) (lf 3522869))) (node (node (lf 10537312397) (lf 1053959967663112216) (lf 10537312397) (lf 10537312397)) (node (lf 96111964126363120197550110) (lf 1026930672914726976) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 108807751456828358694338600) (lf 1130504672948715562) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457383) (lf 855765298966937620) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335443) (lf 918828887084204043) (lf 7453250308979743342630) (lf 1335443)) (node (lf 57728185999397) (lf 125351036977192) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410416439491) (lf 1053958869493825620) (lf 120410416439491) (lf 120410416439491)) (node (lf 1859763) (lf 630578719320277000) (lf 1859763) (lf 1859763))) (node (node (lf 112710479093893) (lf 963880280480464968) (lf 101162049650744) (lf 112710479093893)) (node (lf 11745452199) (lf 94566456229932) (lf 11745452199) (lf 11745452199)) (node (lf 134154714497172) (lf 134699301928968) (lf 134154714497172) (lf 134154714497172)) (node (lf 3293453) (lf 855758702970912776) (lf 3293453) (lf 3293453))) (node (node (lf 30238247673875) (lf 3892641816) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802505322663) (lf 1080963973643763766) (lf 135802505322663) (lf 135802505322663)) (node (lf 1603338648727339044) (lf 1130496975293464602) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3178821) (lf 7453250294686092181516) (lf 3178821) (lf 3178821))) (node (node (lf 12819095703) (lf 136347898544152) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 1035945568885194816) (lf 5033746499) (lf 5033746499)) (node (lf 9224444023324234301610) (lf 1103492971191943216) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359091) (lf 792716003695263766) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221568645) (lf 1053941275965161483) (lf 855775193363628070) (lf 13221568645)) (node (lf 783720904639398026) (lf 1026932871938015272) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112713566560397) (lf 1117010363788755030) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130775) (lf 7453160220494521352200) (lf 16712130775) (lf 16712130775))) (node (node (lf 1433739) (lf 981902375571374166) (lf 104459913592894) (lf 1433739)) (node (lf 132503030849709) (lf 9150666019036560490540) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882133) (lf 1103475376589717516) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277083) (lf 5534689831825006821388) (lf 3277083) (lf 3277083))) (node (node (lf 31337759301653) (lf 98964502642712) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524279136297) (lf 109955995140154) (lf 66524279136297) (lf 66524279136297)) (node (lf 108203214782563847118798918) (lf 1130500274499485732) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457357) (lf 76971720097804) (lf 3457357) (lf 3457357))) (node (node (lf 8338730055520019054755) (lf 954848888547180572) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111478853827) (lf 1117019159478976576) (lf 117111478853827) (lf 117111478853827)) (node (lf 62129856929871) (lf 138001058086968) (lf 62129856929871) (lf 62129856929871)) (node (lf 3892510731) (lf 6272631660065350516762) (lf 3892510731) (lf 3892510731)))) (node (node (node (lf 22541666230281) (lf 119855827861562) (lf 1071947978162110502) (lf 22541666230281)) (node (lf 130304007577771) (lf 1080990361923141672) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714443) (lf 1053967665586847844) (lf 16040714443) (lf 16040714443)) (node (lf 2007277) (lf 7231862342004387381256) (lf 2007277) (lf 2007277))) (node (node (lf 10134659219) (lf 1080989263955099748) (lf 130849266532422) (lf 10134659219)) (node (lf 1387139475112869908) (lf 98964502741044) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1558297154224275482) (lf 1130534357749841932) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195179) (lf 6051207673089068548108) (lf 3195179) (lf 3195179))) (node (node (lf 85232590957989897410068490) (lf 131948912050200) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16644513972) (lf 981902372551442490) (lf 16644513972) (lf 16644513972)) (node (lf 62129454243913) (lf 1130534359360454692) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490139) (lf 7453178241490100633620) (lf 3490139) (lf 3490139))) (node (node (lf 1026915284114751620) (lf 954857684640038952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670170696942895236) (lf 8486529204579442917448) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1080995317913796782) (lf 138001863393348) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 1116978478823964700) (lf 84668301492250) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 1106053) (lf 131948911853579) (lf 792723700276658212) (lf 1106053)) (node (lf 22542605918217) (lf 1116992771199516712) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532535098123534404) (lf 8412679184486756958292) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 2056437) (lf 16442523736) (lf 2056437) (lf 2056437))) (node (node (lf 1400971) (lf 126450682822667) (lf 882802289893998640) (lf 1400971)) (node (lf 4228259887) (lf 900814488306401324) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 1130496974085505032) (lf 14430134419) (lf 14430134419)) (node (lf 3350935) (lf 7010555456314998652936) (lf 3350935) (lf 3350935))) (node (node (lf 117110136283283) (lf 1117024658312331376) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 1053942375476838454) (lf 34638307581975) (lf 34638307581975)) (node (lf 15772459235) (lf 1130500273559961622) (lf 15772459235) (lf 15772459235)) (node (lf 3359035) (lf 7010501415318493364236) (lf 3359035) (lf 3359035))) (node (node (lf 1302559) (lf 1117012562409111576) (lf 1302559) (lf 1302559)) (node (lf 105015575691422) (lf 1117002666804314176) (lf 105015575691422) (lf 105015575691422)) (node (lf 1630363545429098570) (lf 1130514568553513002) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359083) (lf 81370169262100) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1089541) (lf 1026915279751708683) (lf 7010555472807673069606) (lf 1089541)) (node (lf 57727649128457) (lf 136347495432232) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634058123378647646346) (lf 9150566962934502342742) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007269) (lf 6493920521460625080328) (lf 2007269) (lf 2007269))) (node (node (lf 918828891447050372) (lf 1035937874786959432) (lf 101162049798200) (lf 918828891447050372)) (node (lf 16040452263) (lf 9150539918246993887276) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721031) (lf 134699302060040) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260687) (lf 882780300735184904) (lf 3260687) (lf 3260687))) (node (node (lf 84023517438318590189256710) (lf 117653515862040) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925142) (lf 918834387998048310) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 125909316706469) (lf 1130511268944838682) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227975) (lf 7010555458514021908492) (lf 3227975) (lf 3227975))) (node (node (lf 2617548835) (lf 7822194192156302082076) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 117656200593472) (lf 14161584323) (lf 14161584323)) (node (lf 15906726117) (lf 134701986332720) (lf 15906726117) (lf 15906726117)) (node (lf 3408249) (lf 828744799506333718) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074183301) (lf 100064886734902) (lf 855775195645329446) (lf 11074183301)) (node (lf 1053937981793255562) (lf 1117009263874179112) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15906480269) (lf 1035947769519194202) (lf 15906480269) (lf 15906480269)) (node (lf 16577650871) (lf 6125012661583527231496) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695879) (lf 1117010364661170262) (lf 1071961172301643838) (lf 1695879)) (node (lf 16107577516) (lf 8412535051706494795828) (lf 16107577516) (lf 16107577516)) (node (lf 66526426882073) (lf 1103483073171226636) (lf 66526426882073) (lf 66526426882073)) (node (lf 3391773) (lf 6272559594774731063308) (lf 3391773) (lf 3391773))) (node (node (lf 48932092846103) (lf 100064014286872) (lf 48932092846103) (lf 48932092846103)) (node (lf 66524816023605) (lf 119852807749690) (lf 66524816023605) (lf 66524816023605)) (node (lf 135805726941351) (lf 1130507971080994852) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391829) (lf 909804096851623948) (lf 3391829) (lf 3391829))) (node (node (lf 55528357437477) (lf 8633995046589074866204) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377182403) (lf 128651317035072) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438324303) (lf 1130534360702631992) (lf 69826438324303) (lf 69826438324303)) (node (lf 109960491499544) (lf 6789149501329412243482) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 79791760533807327459983364) (lf 126453166161978) (lf 792726999885283370) (lf 79791760533807327459983364)) (node (lf 130303739125901) (lf 128651317035048) (lf 130303739125901) (lf 130303739125901)) (node (lf 1974479) (lf 9150639029324633423974) (lf 1974479) (lf 1974479)) (node (lf 8523735135) (lf 8781388844198808289288) (lf 8523735135) (lf 8523735135))) (node (node (lf 10403111059) (lf 1117018061242564708) (lf 130849266532446) (lf 10403111059)) (node (lf 101716973740181) (lf 9150548929844295155764) (lf 101716973740181) (lf 101716973740181)) (node (lf 137453652033738) (lf 1130493676355878932) (lf 137453652033738) (lf 137453652033738)) (node (lf 3440941) (lf 7231799293808627335180) (lf 3440941) (lf 3440941))) (node (node (lf 981870491076804746) (lf 963880277192015896) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1414164371814563866) (lf 119855223881786) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 57731273269289) (lf 1130504672680280102) (lf 57731273269289) (lf 57731273269289)) (node (lf 3277151) (lf 6494001592850987663380) (lf 3277151) (lf 3277151))) (node (node (lf 1368103) (lf 1053936877918584872) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 8634112164368642523208) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1076488969238724782) (lf 138002265882694) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 98959536488459) (lf 84669375381530) (lf 98959536488459) (lf 98959536488459))))) (node (node (node (node (lf 1597573) (lf 8456044555) (lf 7231979450987862016036) (lf 1597573)) (node (lf 57727649128487) (lf 119852807700520) (lf 57727649128487) (lf 57727649128487)) (node (lf 50032947060803) (lf 8486529211176512684116) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056439) (lf 134706147213416) (lf 2056439) (lf 2056439))) (node (node (lf 42333143932933) (lf 131950455947328) (lf 96764003287088) (lf 42333143932933)) (node (lf 7449468971) (lf 900814488306450476) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 1130504670667014152) (lf 1744981) (lf 1744981)) (node (lf 3227913) (lf 7010591485112017682440) (lf 3227913) (lf 3227913))) (node (node (lf 117110136283269) (lf 136348771008632) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091751) (lf 900819985864589366) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504007363) (lf 134700241305622) (lf 15504007363) (lf 15504007363)) (node (lf 3506491) (lf 6789149493632830849036) (lf 3506491) (lf 3506491))) (node (node (lf 4228112407) (lf 1117018059967332376) (lf 4228112407) (lf 4228112407)) (node (lf 105015575691422) (lf 963886874261880896) (lf 105015575691422) (lf 105015575691422)) (node (lf 13355938164155175485482) (lf 138000118644778) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3539307) (lf 693636812295585814) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4630585349) (lf 1116987274916986924) (lf 7010591501604692099110) (lf 4630585349)) (node (lf 58826892337187) (lf 963880277192015912) (lf 58826892337187) (lf 58826892337187)) (node (lf 182524098199620) (lf 8855473100950141190230) (lf 182524098199620) (lf 182524098199620)) (node (lf 8523817079) (lf 666607517547266056) (lf 8523817079) (lf 8523817079))) (node (node (lf 253969) (lf 109960223506504) (lf 882809987549134910) (lf 253969)) (node (lf 26941055115281) (lf 8634058105779951190060) (lf 26941055115281) (lf 26941055115281)) (node (lf 103367511432038939215151174) (lf 1103463281961631756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326229) (lf 74773770584072) (lf 3326229) (lf 3326229))) (node (node (lf 118209782145171) (lf 810742494416699416) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515577) (lf 8486529194683838267446) (lf 1515577) (lf 1515577)) (node (lf 1099004218327990436) (lf 137999044821018) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408201) (lf 792710507210866700) (lf 3408201) (lf 3408201))) (node (node (lf 11476967587) (lf 819740897981153308) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 119855223881792) (lf 1613893) (lf 1613893)) (node (lf 16175177933) (lf 1130534360165761072) (lf 16175177933) (lf 16175177933)) (node (lf 3219847) (lf 855766398881218582) (lf 3219847) (lf 3219847)))) (node (node (node (lf 73735) (lf 1053942377691824182) (lf 91265371258918) (lf 73735)) (node (lf 24741897609229) (lf 1035947767908483112) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1080983765792981082) (lf 5302214727) (lf 5302214727)) (node (lf 13872496543862660726840) (lf 7453178234893030866952) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 927837191354269830) (lf 1053962168901124186) (lf 111056580591686) (lf 927837191354269830)) (node (lf 12282405043) (lf 900818886352961588) (lf 12282405043) (lf 12282405043)) (node (lf 66526426767385) (lf 137998105100300) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162407) (lf 7231790286609372577804) (lf 3162407) (lf 3162407))) (node (node (lf 48932092846089) (lf 128649974464536) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953443865) (lf 131948912050234) (lf 35737953443865) (lf 35737953443865)) (node (lf 135255434215590) (lf 137999715713060) (lf 135255434215590) (lf 135255434215590)) (node (lf 3539285) (lf 76972793987084) (lf 3539285) (lf 3539285))) (node (node (lf 125905692565667) (lf 9150611967044938924060) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111478853765) (lf 9150503904843137646664) (lf 117111478853765) (lf 117111478853765)) (node (lf 110621361574202983892762670) (lf 138001460691006) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 117657073008664) (lf 747682206847385626) (lf 117657073008664) (lf 117657073008664)))) (node (node (node (lf 9195012228) (lf 9060728890) (lf 8781505956480817807402) (lf 9195012228)) (node (lf 130304007577741) (lf 6715425585324827770924) (lf 130304007577741) (lf 130304007577741)) (node (lf 1974473) (lf 9150666053121420951658) (lf 1974473) (lf 1974473)) (node (lf 1040505) (lf 7010510420318724866056) (lf 1040505) (lf 1040505))) (node (node (lf 14161240211) (lf 1053968765970890854) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 9150639001836842729524) (lf 103916265447573) (lf 103916265447573)) (node (lf 69825364451415) (lf 1103478675661520916) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178801) (lf 6125012663782550487052) (lf 3178801) (lf 3178801))) (node (node (lf 156132597514260) (lf 109959619084312) (lf 156132597514260) (lf 156132597514260)) (node (lf 12684992669) (lf 126452293746746) (lf 12684992669) (lf 12684992669)) (node (lf 66527500738633) (lf 137999849930790) (lf 66527500738633) (lf 66527500738633)) (node (lf 3514795) (lf 747678908983590932) (lf 3514795) (lf 3514795))) (node (node (lf 88859811120685952419553286) (lf 819754091852234792) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217821735768159698950) (lf 8855491107652069310536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194349) (lf 16442523718) (lf 16175194349) (lf 16175194349)) (node (lf 4295294987) (lf 747687705076613156) (lf 4295294987) (lf 4295294987)))))))
set_option maxRecDepth 524288 in
private def p30744 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x323c366910702d5484668a91cf2422484a91ac09102f6018c14c922f01961acc35a868f0d221bbc36286e3246a34548e79213030a48ca91ac09100c60a640dd915b0b2a0874124825d190d48ce68a8cfd192e48c60a68134a45f03940718c86a45b46bc03180cb0d6a1a44371915b1a2a473c9098d96a44b189c30f91a38ab6468a911c26104ba352a90dc067035206cc03f91ef003644fa34fc7b50d3d176603182990cce1ac436f80cb08ce32a410e91e10baa176453b520b80c6087490551dba2ba46b48ed92231a26486c0d08d82a3b7199c044808d011e34b46b881ad23b5488e0728c9500ce488a90dd1ad1a26486c6eb922905320e641879225244d48ae2ca8d80a45311a46c1522780c2032c8de813aa44b48846bf522381ca038c64a91631999486e07380ed2435488625e8d82a43f0bb489b83748e2f1f0c38b521d81ca038c8b48c86a43745e4696521981b60e8266fc6690cce026421a844b19bd485e5ea867f17ad48563338bcb237e17445eb5213812246ac69780cb0d661a3c366816b09d6366a908d16b01ca038c64b8cd100ce0124040809308f202da380d16b035a44fc0788cfd22fe05ec03182990cce466c1cc8cd1061e010405186a70d521a2c34786df0e0207fc16585cb0ba22b328e5c6ef23960b2a907c4b91869483612d8ccaa41700ec03a52099b02481e2a68df6a40b1efc3545155a2aa0b2a901d16919994806187915aa3ff34b42a68d388f5f184c3d787808cef19dc62d51fd80a602ca8fdc6e123f31efc37751bba3761b8a8fbc06323c147d62e68c56a23f360465691e101ca447a8f9c6b10f7a1a9a8f8c66716fe17345be51ef8cda01240258194a2d311ac8b451b588c6119c6fb46978e7a032c34b86ba8d2b1b7c373868b0d2a1a6c39d91b4a3db1a448f5c6b5019547a606586b10d6a1a2c348869b0e6e46d68da8078a3cf1ed439b51e58dce1dec39d51e3836a095a8f0c1bb03f945a604986690cce45a28efc18f036547761d784bd07fd476e89f82b123b300bc12b51d78562095a8eac4671b59474e2ca83af09d610a28acc09522b147462348d9aa39f039c07691791a5d473603a80030269472e3df8700a393012c03f51c7809644228e2c099238711ac06f51b9a372032a8e0c7b50d8946fe3338bdb17a6174c5e651bd8d8a46ee3da86b4a3731adc88c81348e0b1a5438251b78332067469251b5800e0fe28d9c6270c3e156410551b18532455c03080651a4146be046808f1a5d46b615a9170a35734bc0cc8d14a2a7024c0c791528d831ef436051a9897a04ea367c7a70d9d469e0d480dea34b090451385d31441468e33389f713fa174c4fa51a18a8a0ffa8cfc31f07314596158839c9baf375c8c28dbe9baf375c8b2866d0cd60aec14382b122e1467614a806301961ad434883990dc60c3c0fd4dd78352375a8ccd18b22ad465e0cc8134a3270ad419c4dd787320c3c8c9916504f636fc8cb8cbd01ca017c1398da105260e740d982b5031e362c686821d22b600ec36f868b0d36466403a8dd7029a0c84694519b830e45fa8ccc23301ca017c34d81b3031e343401d815900e9465e8c98053221d46563de86dea32745948c8d1852319463e3df86cca31b19b4335866705160a3c04b82b1230306fc12b5165a2d636848c28dbf22ca0974677809304b635bc02980b3030e350c0bd9180a317454470e5181a2ca45ac6d091851b7e0974677809304b635bc02980b3016e46042258e1309d638728c4c7bd0e6546066df825d19de46042258e12a30f1efc35951819b7e0974677818f1a1a03ac047843b08aa38746f99151033a46028c2c1a923070aac1ce5181875a05ac21286cf0f4e1d128bfc66922fb02540ba517b8d161a6c03a5179835a44fa8bbc6c70f4e1b928bac13500ea45ce36087bd0d3545c60d4839ca2df1efc35e516583520e748b280d5056a0aac6c58dbf043a084c65e8d6f22db013403f47af8f861eba8b5c66703eb025c0fa5169889610d28b3c6950dcd45964fe868313d5458e024807ea2c30c840a1515f8dce032c34a86b8a2b319a48ac41f58562094a0f6c1ed003a07d28aec3210731456e0dd81faa2b303dc0bc51578592455606586ff0f7a1ac28a9c051016545462328e04a29f27ec33f89fca29b35bc8a5c1bd041145264fc868113f9451e03582b5037a082a8a2c01f228700cc0f55141809e441289fc669073702540bc4399873603641cc47158cce0ae42fb80db07390f6631c83d909591a6634c8714a26f44dc38b513d838e0724319417f82ca05fa384c7c10e1144ee31d82df060d44e688a80348e231f0c38851378f861c1a3acc7b90eb11da63b487c30da944d631a86628eab1d543e18768a26718d433047618f861d82898c1cd05660942897c2af04a144b631086190cc144ae2669129890a128a893c01b00620faa892c1bf04e2093a891c0ef02414486090802f03e1447e165911d8dbe1ef437f511b8e7244663d386c6a22f034406b8034a22b07040e18632a227069c0d951118c4218b4262510f80ce01fa3b9c7bd0ee5443607781228ccb18d4332510b8cce2e02884c0670105132626486230985441e65684eb1969440e04c83b52205441603384190101440e223846b086144060f481e1006943fe1bf8674a1fb071412747838f821e0a87dc47301bd43e624784910069) (ReplayFast.packedGroup 6 0x198c44e82eb1602456404a866d0c56187c33581a5227e466c0119191067a2614145891185520b5406f820b0bcf179c313861f0ab1198e0ba82eb012a069489f919b005e496a0bac91115520bac8ac889d249a18ac30f8175066e354c8c282331a9d05d617591591552244468880950cd206940ba818519ee053419f86170cda18ac17580950cd206940ba81850616199c331894a922324441758095113a19b430b86690c56199c4d48b0103d62b340d28175030a0c1c1b38ada96034564315861f005e06f48bc833c959b19fc48849a9812a19a400d81a502f124461758095113a19b430b86690c56199c0d28175030a2444580830706ce48e2488c2eb034a44fc017919b0cce24445c08aa922b2025444e862b0c3e0ba44d48acd24b6497c8ed8336a4bf19b431586270c3e19ac19f868b07060cf44c2828b0552037c10582d524bb179c2ac49a9834a44fc00d802f012a19a40ba818522b2199c12c81eb1a2233dc0a689a899e70aa41684aa9a49a074417580950cda185c334862b0cce06940ba913f23360614017830b19e6075492d8acd0d062aa292dc66d0cd6199c147828d24b30a9c12b4cf38cce2ba6580868315d12b6e3418bd4930b199c4c247198f821c62175c2eb19e648f46478adb1a81495e37986af8ef61aba69ec27b05a12b6e1758cf3249a185c30f8239046219846998d2b06020dba492d1851a610bae1758d2b124a323c4b6c04d221d2496333892513521a0c4b6492582b634f2331c6671352257c4b683870d150bae44e924d0cce198c1758d33124a323c10b8d2d233e0c9469a8d0f029a26a44af838712d9249608186170cce18a456d84af12492b6e03389d9a3de01fa331c6170cda040c31581d106162274926866715b62c045748663070e34d418f8d2d043235024c2c1c5055e095a492c925020a04244ec4925930a042c49246639a66493430b861f0cce252c1b2866315fd495637980150ef61a4a929cd250cfa34a2925c2a90411491e3d386b6a47b019c8e4523780d203bc90fc1a70285312630085f2913b22745a4924a932b08a4695489d8cce227458b8995248e0e641b48dc2932b2274926866d0c2e18ac4ca8305060e312491b8d349893199c43c8c48932b2654180839924a52656333889d0cda185c315830b0732493c682923d12bd22763338995165a265433382dd113a07441cc9255067e495c90f8ae8a4af495492786670602341491e896ca4ab199c9268dc3069a25b291bd18503520e8415a91db246e34c28edc1a9230a19b430b862b234645e48cd8307005e006c8c681ea9787476c6b9489d932a19b430b862b1786227418552538c5619b430b830b249a19a469a8d57012a03c40bb913f0232034c03f8ca10462379244ec667073222746248d349787265492686170c4e19ac333839915d2355c0ec853d1785491e9268667069a0d0c4a5523da4a605340268ca0989319a491e4995a48e0e64927812d0c3e199c3148de1132a04cc34184c518912656334861f0cce18a44d4899509fe13144c75253829a443c65052478cce491a926c667249a29da928c6b90195493e69a91591a3549363418a328eaf1f043ab524585b60bba885c2571b212d263338b49248a442a925c66716922d72924c0630cce456c0fd91e31a5d2d263338b49070a0e345eb4b498cce2d241c38b2ca48f1a0c5a4524587122c5a921c2cd0bf217b2920c2db05d948fe04a866704aa094c01780d9227d48f60d280f102f148ee0d2919aa4732f5c912c687190145660d591588317025433480f1031605da35ec6bd0f7e1a720fbc2bf1bae46b40fb92249ba734bc2ca8d3a83ef46b40fb821b046a361a0fbd1ad03ee35dc10f8dd2a46f34b410d8d32a20f441c64752359b9e086c6c1450382ce140c69f4ac1958213fc55d522393fa27cc27f89f0a437373c11a8e1aa39f11b406f51a980c2366c6ca91cf034246a2906c4651afd47460d78321074146ae1148d4683ef07dc15f91daa34703c48bc519d82ca1a2a8b0c069035e4582380c30103d507de0fb82bf857245c20fbc2bf032e07dc0338701227e27de00d807e8e03065c88791ef03651a2e16d921e83ef199c0fb89f7043a1a2a0fbc2bf018a02fc6eb916b22ba45c406780dd03ee46ac64b821d0e0107de0fb86270c3e16548ce821d234546760cb86690cce323465681990872323c018913e857f0aec15f46ed8f7a1bb255fc687155d1a3e911920d19a11a2e10f8cb88bb306ec8ce42bfa3b60afc6eb42c5812e0ac43338257036a467215fd21b22ba0a643348667035245c406780dd05620e640d9830f02f6176415f918d0162466c21a868b0d1e039464b8c8f220e16545dc82c514c11a3e8d78abe8d1746bc69d8d23195a03b4072868e8bb3030c064846308d2119c8e88ca90bb21a2c3538e0b0d2319a4333843519be10ec01c80a4857f0e641879171056203740678063053219a433382bf087248740189179235e032c35a86910dc6484c10e8c97195248b60dd854d0401484e031915b03fe15346ca42bf87320c3c8b882b100c60a6415f8cad1b2e039410e808f019646ec8ad52118f6a1b8a15fc17b07320c3c8b882b1035245740318299012248d48cd92110b2a0afc55fd22d043a323464780ed0d1d0afe334866701ca323c8838a61057e2afa347c063019648b4359821d0d1e)) (q (ReplayFast.packedGroup 6 0x354c8d7819700be36849328e1d22a2032c35886b70f7a1e9c37f8725071e4534949c22904b60b228dac05f034a0c548d68d5324da0e948da519981b6033402f86690cce382c21c8dfd07520ed48cc528f88d249e2944c25b153949e62338dfca36b354c8d786690cce34d46f38d911bc2069c68d80ed23421654275868318b546860cb926901961ad43da873723420c3c6ed84bd244d462e8da918aa4e71ac40655271a2d23772936d283052e364218ac1a7062949ae8d78d2f03760f22934c4651bb5492692482a3054a35e2924cd8b0542379a8ccd2791bdd44762758db0a21719a46c88d970cfa13ac62b43b18a9a49e218cc59516e90c5618a81a5032e0364066805f0cce343c6898d25011a0c6493483b11a2a095c0df8d11042e442c69482a3223a0f2407280e124d6345a88ec5491a4d442e18a81a51a1e349406680db0cce03641d88d1504ae344c0df8d11042e49a418c808d032e017c2fb85f30a8a1ec41e482a122e2346a1e4d15f03f90ec618a8d2524d2344c18c81a51a1e02340cb80db01b2017c333829b079234a42fb85f30a8a0ec40fe86e70ef61ae406587b181ca180468b43c9862a344c14d8d2524d2069468786690cce0f2469186af89d619de2ca867687930c640d28d0f011a065c06d80cd00be19a433384350872348421d8031003e0ea41da854d1a3a00fc20383f90e661cd439b87bd0f7e1ed4397868d0d6a0f2400a80cb093e03ac0708cf11986063c09143b1844a349a18cc0d9019a199c0da81bb04ae345218ac62b0c3e04b4947831507620e0c19e8319062e4474924910b1b722c9c3578b0686334a3c18a83b1062e04b4315861f07060cf488e92490542017c07283190f62387404682a12332366c1b88a0aa333065c06d80d9019a19a4333825704a600cc12c843922ae118c70547b180be0a8418b911d01ca0c64924808d034a065c06c80cd0f62466433e846924e14666333919924ca0964129431981b6036433385f70be615142fc831903fd492615081a5032e036c06c80cd0cce34fc92486df0dc61ef43da86ff0e460e4c33e8d430be617e490a8d3101ca0b3290ac0db0cce0364624511d834a08946a083172526442e3d88b2702ca2c460d889c08f6319a494a8b1087634a3c94d926d034a4a6c69a928f01b24a6418a929f0762379c06d866701b20ece2fb86270c3e157a1d8c1a51a6a0234885812d032e036402f86690cce0a8c23483b116ba0ecc0fe86e70ef61ae439d80cb0f6203846ee8cdb09d649345dc86938b2a36421d8c2a300be039406586b10d6a1ef43da86ff0dc60b340fe85f90b96151490a4319a23a0b3218ac1a501b249cc18a91711a690c56939928f01b20c5411291711bc90c5606c812d24e64a6494780db0cce4a6c94f8315052a0a8c94e8b5c862b4a7c1898319062a442c076805f0d2607f4373877b0e761ec46ee846109d60ec23d8c0db019a19a433384391bb60ea425e846507fd1a4e06d80d90cce15142fb8de7076715246f243b1811a065c02f86b90d261b44065816b01ca05ec94483a7002a1cac1d883b30f821ec4309529fa21603b40cb805f253e07ec373877b0d9204ec25e8ddaa53f036c06c8667052a0a8c6d3929d9892379a94dc0d922e14a668b88de0a4e74a3c096862b0c3e0e0c18b833d24e64a4c94c46af811a0a8406c80cd00be199c1b881651b36095c129924d036a096467481fb01c200e405186af0dcd4a6650c9297870e282a949c2251c3549ce18b9273025a187c314929725320e1c9495299834a4a6425e8d38a53304b430f862909962cea94bd273252a0e1c0b281b113854a56096861f0c522c74949c4ff098a2c3a947c12d034a036c06c80cd0cd218ac30f86670c5234b48b8833d1af2360c947929109d6360421c8d7f099600cc25e82571ae20dc4587838916e14a463349273070a0e245bb528f9b06036409691711af218ac30f833d034a34b406d80cd0cd2199c9478d7104ae00cc21c8d8109d62c9e3348b27177e0e345ab528f9b06036409691711af2069469686690c3e18a41b88b6316ae13fc2658b54a51b0874945c2251b794a260668037007200fc66d92891bb1442e06c80cd0cce06d40dd910aa513115405a52879b422c046b752858bee36fa941c29d0526369a0c5c039007633340c58cf8a5030a946d0527f9bba0c446e5527d9aa6452c6a551a181b6036406980cd0cd2199c6ee84391bb600cc1d484bd2342084293dc4bd16e1452e06c80d32295453618780d901a6453293cc40707f149de2a2820aa39b036433e85dd0bf20b528bac05f239a1dec37381fb001e00148ba51cd80be1a8c36491cca4eb11a48a851bba37607fa939c669167a0e1c588527181960e4c35b926f8f4e1c92936c2251bc949ae9268cc2a4d311946904b5d9b4e0c5c68b4b4996922d728c3c0150196461c34652678d72091c379c77b0de546063338d4f1b1a025c8c05265a4ca350a580c1bf160149961b88da0a4c710e46d85261837e0a2a92fc2a71ae11cf6394873ca49b024c333826d04a547ce8f980caa47306fc0f551db8d66032a8c8c6bd021945e66c683711b4d354e04b89849603199c04b826b04a92b6e33f8c72959b1a7c3554aa981da04d24d4c371048d252e0d691829223069489f8023005e456404a862b0c3e4614488833c8cc7023c123417582ea) (ReplayFast.packedGroup 6 0x257c7024995862a036406d838f01ca0e4c4af87b101c2337c0d481a70cd2187c333862906e2346c6f38ddd0b2a13149078dde862b0c541c991d292bf199c2f986011b591ec61c780e101b60e4c66f81a9034e039418a8d5301b2187c3148ddb1b2a49941b887b11c0a257c705867d098a382425c8b7092bf0e4c06c80db062a0e3c07280e10f6238146a98d950352376c1b881a724ca199c27585951c2a05544af47b18cce44742f943938352069c1c780e1062a354c334861f0cce18a426587b1132a30e461a837116ea2dbc5bb92990b2a19f469e83931a494a6670e84bd1a5130d6314861f099619a43338de11a36379c66d84bd22d2347461a4c398c52187c26586691b2234546cd8da1097a19f461c49958f6218a430f81a7099606a41c780e101ca0c546a9914b24ca49c41b883931a7a13ac4ca8db8872735a41c9927ba2d233a26b4d16919dd34f67098e0b0cfa49ea4cac3151aa60e3c070914b035249c41b881a724ca03b43d880c1034a46bc06c83af09d638746748595132a34f46b452719bc2336c2759270a4cb4a3c8b48cc2a297366c66884eb22d2365a3d8c6290c3e069c26581a9071e039418a8d5301b6036433486670be61ec48a5860122f236e492ac4bd16dd452e1c780e501b6199c06c85f301c244763008cd51b7245a488e4a978c0236324cac05f007a06e492a824a871f069454b8d39152e0e3c0d283151aa646bc0cb805f132a069c0d492652296032c35987bf0d9a4a6233bc6771bb94536694914d1bcd4a666908d951bb64536076837102dd1aee35d80ca932b2a5c1c781a5062a354c8d7819701b6036406980cd00be06a46ed92652296032c35b87a70e4a45344ca467986e2199c33c528f9a4a13ac69149959aa636541b886690cce38146fe84eb0cfa37dc1ca8439061e2652932d1d3053a376a8e9cd531b2945468cc9298a297036c06c914b24ea37f254bc1a5062a354c8d7819700be45348a88a971a8634bc947829f019534762ca8ddc952f474c68e914d062a354c334861f0cce18a40d48a971b22379c9328d1b099612f46ee859509d630d294ccd91053e379a8e9cd1d22a245340d283151aa646bc0cb805f035e37846c88de7053e032c35987bf0e8649948e98ddca4cb069418a8d53235e45440cb805f1a3a45346f38d91053e032c06d80d901a603343348667087246c41da8dd8a4a746bc334926516ee05bc0769252a4cb49941b88d151b3619f425e850aa52b19f41ca5293851a0b42947d151229a0c540d280db01b2034c06686690cce49dc21c91b1076a34da942c67d0a0d4a0621d8434a36b053409b4d1d834a0c546a991af22a2065c02f914d2332032c35b87a70eee347493b92811b4246d46cb5281a29a347493b81a5062a354c8d79151032e017c8cc80cb0d661efc3778371250a091c12c9280a50b453418a80d901a606d48d95281871e49f606c82d0a4f718a430f84cb0cd22ddc5b884eb097a348a93bc3151aa60694931c175242b374c6a151e98b2a10a28dac197034e34546cd84bd0cfa13ac2855199853a4a0268ed151229a069418a8d53235e065c06d80d901a6033402f86690cce107421a8439088e34746d08d93054a46c40654d1d806645448a681a5062a354c8d7819701b2034c02f829d019646648d88df31a6e19f41b881a70c3e18a4265927b1a3946c635a87b50e6e0ea4019805f080e49dc1fc5199834a0c546a991af22a2065c02f829d01961ad43da873701b2034c93b9198a3430c3c1045151a29a119c2328e1ca29b48541c7514b8cce3122700c4391b2d2a5e0d48de0871f0e3c54b81a91b4d2a5e1c78a971b5a349e2328db8952f0e3c54b8dac8cf3165433c8b80952f069418a8d53235e0e3c6c6829d032e017c06586b50f6a1cdc06d80cd0cd2199c6de840d152e0fe41d483af24c52a5e06d80d90cce15142a39284932b00cc1044393897a19f45b8438f834a0c546a991af032e036c06c80cd00be19a4333838f0bee17cc2a285f907260a5c0d3899501961ad43da8737152e37ac70d8d2723ba12f470783ff075210e26f5c237081a1aba54bc1a5062a354c8d78297032e017c06586b30f7e1b3406d8d391bfa36546908e0106e203b411b816f22aa13ac12e8cdf1bed265633583151aa6069406d80cd0cda19a433389951a7237f46ca8e0108c20dc46fb843519be45a4881847b04ba0a2c6f58413152d265633583151aa6069406d80cd0cda19a4333846508be34fc6cd8e1b1c160dc4206843522d211ec674828b04ba2a5a357c05f23d10e4e1c7831501b6036433385f70a8a06946a991af032e017c0d381a91a3649b46f28ddb1bc2103425e84650d2e0ff21c7c1a5062a354c8d7805f0cd2199c8d6926d071e34d46f38d911bc2069c68d80ed0d5e46821c7d1b5062a354c8d6926d229a4a3c18a91ad1aa649b48da914d034a46bc0cb805f01961ac435b87bd0f4e1bfc39283930cfa34fc6cd8371071e0c3c8a592931ad10e4e0d283151aa646bc8d6926d032e017c06586b70f4e1c940d391b507220e4c68a83711a1d0e4e0d283151aa646bc8d6926d032e017c06586b70f4e1c948da8393061e0e4435887bd0dfe1a6c0d3914d0cda19ac4ca927d229600f41148287059201d4347814d22a633f24cac1a5062a354c8d7819706e205d4120914b132a46c28a6c1a5062a))) (q (q (ReplayFast.packedGroup 6 0x26418a846b1c291a465bf839503f2289a1e5c3cb0d22354c8d68d908d231c8c1e5872f074a026493a819d011a19a433386910f62037414882b1054e10e46ed8d791b4e0ed42a680e5043a4a7c6ec47b18d220e94334866701324a92397cdd71bcd1a461e583a50e4649d40ce808d00be36846b88d9105461cbc95791ed0d211cbe3918da11ae20a8c1e58d91074a0264334866701ba0aac21c83b525411a4637186c505460c541d0830f242646a41108d1523a2363a1e5c3a501321c8c93a819d011a017c33686690cd6199c3d880dd052210d421c843b0066007c1d483b50d22354c1548d951b26363401f840701ca452c065809b0d620a2c3de86a70e5e029c1e5868f0a5207ba348c3a5013219a433387b101ba10e40198291152e0a9c12a869110ff45a4954469184b21c8c30f86670cd20e943138563013210e41da843524ea0674046805f01961ac43de869b236219f48b4869117022dfc2e5847d17051a46046805f01961ac43de86a70cce02643348435087605940548691199a33542a6887ea363017c6c58e051b7e37cc10e803f080e01e254bc7231b422a5c070914a8f630e9404c872324ea0674046805f0cd2199c95787b100d6354c6ca91990196440c2358d93236210e2957c099062a199c070914b04ae00948e147b18e460e0c92486670cd20e9404c9275033a023402f80cb0d621ef435387b1152e4a9612b8033240f11ac21c4b6f8072029a54bc67d0e4649d4046819d0706492402f80cb0d621ef4353861f0cce19a41d286270ac602646ca8d710a9a2dfc0b2914b08d600e494080a48f63026404686690cce3684129825704b200cc0df84371ade10ec225803d014e33ba1d2c4eb0e4649d40ce808d0f622a5c6cb83a51bba0ad41558b6f255d0e962758a971b2e1ec414887231c2649d40ce808d00be0dc433e9207055236c407280cb0d6e1e9c39283a50721481e39184eb1c2619f454b8d9706e24a9269ec4b502912a5e3919275011a06743d8829100be13ac1538db101ca033c4c28d811c260ac46ee867d240e21fe06586b90ef61ea42fe85dc8f631c8c2758e130f62365c54b887e96df03945b74a978e4613ac70987b11b2e0a7c93a819d011a017c54b80cb01ca36c48c28ddd06e219f416a8df70bce383c2a38b7e952f1c8c27587b11b2e0c5454b86b70f4e1c946fb80d71c260a7c0ce861f0c520dc433e83951a7a0c3c2608148a54b4a9470947b18e4613ac7099275033a02343d880e501c236c49268ce2a55f36046d892ad843a1762952c6270c3e158c9048b7e90ff0c5454b83710cfa220c43f80de8f63017c3338097130a095c6c081b5037e0a8c6b1821724120f22391c08d062a017c33486670f621c8c952809908de265421c8dfd1b360ed46f7803f080e45a467480e125560a4415682b71b72360c12e81bb043a091c03c86f18d3e1bc2955c09908de19a43338e14a54b1c8c046805f1c164a9414882ad056e0ae41598db91b0637846cd80e5037608740cd8dfd08be0f242a58e1aa54b11b43918e0b0f62023418a86670be618046dc92771c3608dc6cd92a5236e01a43fe80dea54b0a4c33385f70a8a37f494dc0e508be37aa3fdc6ff25351c8e046819d0ff60a4415682b705721c8c6ed8da71af24a8c6f247238ff60acc15b82ad0522037406784eb033a1ec404686690cce4a9421a9169088e10e41d492a1255211f402f86670bda15149538d7f1b5a087439152a780be11948f692a6a55303940708cd4a54f017c39b86e307f2101c6bd8da9037608740fe52a1833a023402f914b1b1a36546b88d9301c200e4232821d25414a9615b82ad052236c46c08e0f1bee4a8e07284650a9637aa391c1bb0cce17b42a281fd07921b8c28087b517061bc4391824705860e42950c40706330c64065529f880e1aba94ec21d07914a6e1d282cc8ff713ac18a87fb08da2a5c932c6690cce447254bc39d1bb91fee27587b1062a19a4333846d0be617dc2a29277152e447418a846d0cce17cc30092771b62383c11b92650ff6037a932cdb10cda19ac9324a97833a02346ca914b152e367c23280e1052e37aa93bc667012e095c01291d2a4cb024c671828b04ba20a2907c09901bd474e04b80de9c130fdc6efc4b502891ec63d88e0901aa0ae46ef8de09c130c54704839d1bc1382633383711bbe366c012802104ad1ec60b28167011a017c3d88e0905220ab415c82b324e236449348da701c200e412e91f30145382623683150cd2199c704911d8132385621c802701bd38263d884eb22e23772700c25b03ed1ec627586690cce0dc43d880250042009c06a80d704ae38026efc31506e2366c68ec0970566473a68dc2b9073930d623686270c3e199c15c83a10bee0cb42af4b6fa30a36c23d8c4eb06e21ec46ca8df7132b025c33382b304ae00cc334846f08711ec61b884eb02ca059c046831500be19a4333846508da0e4c6cb914b013210d4070803901be10ec052829123e50e4e23686270c3e199c04b898505660e3e2af85f686331ad434f8078862b199c06c80db034a0e3c07280e1062a34c46639169189249da18ac38f01c2039406d80d90cd2199c0d4839319be1ec44af8315132a37847058e1d06e20c624cac3150f620e3c07080db0726337c0d486690cce26545ba8b7716de19f468e4b6f81b2036c1c780e50726) (ReplayFast.packedGroup 6 0x2a5c624918a87630ec48c288e8876346141d881670552354c03582bb02c60c548dd895f0d721cbc54b869301bd46ee6ca91511bb637f48d4c66906e219f45bb515188da38121d8d18502ce0aa46a98163011a0c5402f91a91892454406586b30f7e1d0c8f191bb011a017c0b38d53055246a46249151019601ac0b183150cd20ec48e9c37110e2037a8d4c1671aa6023402f91d308da45440658de10d661efc3a1846d2351474e0b382a91aa6058c046831500be11b48a880cb0d661efc3a191d323c736443978a9722ba37728e9c08d00be032c0b1866922960ec635b87a70eee058c94283b08d271a4c6ee46b99aa6058c18a86690cce381435c8d9506e22dd48e8c5951bed46ee35987bf0e8646a60b38d53083f058c0468e1d1b36107c705915d875e47a2474c19b033a37820b3d18502cd23768dd80ca82cf058c18a816711d2117446e48e982ce37840b38163062a067447488dd989223746ed46938cd2199c04b869311bd23763978d790cd2189c30f86670a9a158c46d88dd18a62dcc62b80df0b9a0a9c62a8d91059e090455e4c498cce0ab462448e982ce35e4046805f08d611b46ee8ddb24921cbc1d7854d01961ad43da873707f210346f2416782c60c54474845d02ce49d470e84671bdd059e22e816691d3058c18a86692352059c8ae8d831b1619f45bb88e511d2037c1b8925ea2bb066c046805f2352059c92480cb02c60c5433486270c3e158c6f7915d0a9a236c5b98c5706e246de33e8d7b1b3546a623692491abe058c33486270c3e158c8d48de79b06362c33e8de718ad46a60cd808d00be032c35a87b50dc6037406881630cd2199c8d4854d16e6315c1b8838d0cfa366c8f18200a353066c046805f019645760b186691c3a0ec48a5c3710cf62dda70ac7351be71efc3a14435813210d26f7c6691bfa381433e8b7711ca0dc46ca8d7b854e474a6b4c05f01961ac43de869b00f200141e4450b8cfa142a6afc1630cd237f46bf8e050cfa2ddc1b88d951602357c10b8a64970335c41d28ccc94ef152c7104a2199b60e946c8487f819646f409b438f8c4e187c3338291071d21d6313861f0cce0e3a3fdc6690cce1ec604c84388e4b01ac15480de8e4736841d28cee8bfb017c2a2928d0791176618b88568a07017c2a6821707910ec635a87b50dc6368404b89851b160e0c924831500be199c94382a7042e06dc12b81fb004a00bc1878317028634a21cac297054235ca129c2b324ed059e313861f0cce0ab41c741638c4e187c39183951c3a058c6fe82530a06107c6f083b1236e059c8c2915d1b7246b491a8d830ac6153451043b19c3a0ec414f8467011a017c0dd91850a9a17641e4441f8a0602340cd8371083d140e070927a883f387414f86670cd237f4233809900be032c35887bd0d4e107c6dc916908d61a44674441f8a0638746fe8467053e017c06586b50f6a1cdc37187251c3a0a7c6fe8467062a017c313861f1b06158c0dd854d040221d41fe830f062e12d40a48d2484a71c8c1ca8e1d02c637f42338099011a366c4c28d83054615342fe82531bc2066c20f45fd872a366c0b180e5255e0a9c6dc441f813226146c185031bfa107c35785d9843a36e2281c6691bfa101c8818dee883f0c541538a9682c71c8c1ca8e1d0c4e187c3338e0b02c603940708db919d246146f083a51b3616541b88dfd0ab2386c2a38b7c879715345be43a5854e49320b1c723072a3874705846302c637841298d9b0b2a0e941d8d1ad1b050e961ca82531b3602340b08667230a36e410e8a770bb2140c5114253862a45920b1c723072a38740b18d530cf2366a0b1c723072a3874231808d0336017c15280cb0d661efc3778d8302c6366c2ca83710376092a0b1c3951b061c8c70e8463011a066c02f82a50196058c6dc821d0bfa0a9406586b10f7a1fea0b1c0970d661efc34686b10f7a1a9c1ca808d00be199c153924d04a6095c6748259036a00e45b780a3083e058c00a43958e460e941e583b1072a1ec407091ad24e11ec61e58723074a0ec41ca872f053e026493a819d011a017c334866701961ac43de86a710fe46b46d387b124e11a4612e869090ff0e941d88725862a1ae61548a96872b067404683711ad20aa443f80990cd2199c6b480dd08720ed41d4803305520a7411e927500be19b433580cb17021ad435b86b90cfa1ed43d3877b0e6e1c943d48395072245a41458a9d1be617746bd82c31b5937ce187806b0a8a08326bdc05f0bba0fe416184071b5135a60358099062a470a5c0d275053a017c06586b10f7a1a9c6df80990cd2199c6b487b184ba11ac348d28116dd0ec61e583a50e461ec434883b101c249c4155887e87631c8c1d283cb0f621a4439780990cd2199c06e8439076a0ea41489275033a023402f80cb0d621ad43de87b50d361cdc1d882ab17024a9c2a68d73178635ec6bb803f080e08cc03c43b18e461cbc02f8ddb1af20ec46ec4691813219a433380dd08720ed41d482910c3e189c2b19275033a023402f83710d22032c0708cdf1ad219f45bf854d24051a46148861f0c4e158c0ce86b70f4e1c94348867d072a2dfc51381f91afe379e2a38d868d231adc3d387250d6a1ed439b861f0c4e158c93a805f1b1638146f98691080e13fc1fb4b819bb635fc9568dac8f631ec41d24a9788d649923d8c6670cd2)) (q (ReplayFast.packedGroup 6 0x158c6ed854d18a505b6334816302da0b260b1816701ca094c33482c92552369c6df8d8d012636e44c2867d1ae629940b380e525150b260b1816701c2094c334872314420b246a98d9b0cfa26640378a648593059c0708b8104a61c8c18a8163059237bc33486270c3e15342b188db236e315a164c16304a619a4313861f0ac6357c2a68c57059219f42068e1a859319a43338c5318ae2fb42e684750d71094e2368c4902ce039418a866902c60e3c6d3816d86e2287c0b381630cd201bc4ad416782c6059c0b682530592375c8d683b1245208741c942c98592094e0b681630cd2199c129841f24ea1a441b88b7516ee175c70e469182da107c93a8de0883f094c0b68315083e01ac15b92ab0d22376c22f8ddc8d23117418a81630cd2474a20fc16d083e49a46f0441f8d2219a40b1825306e2107c6c1821d143d1a460b6841f241a0874129837102c619a450f45fd84ba2a6220fc167083e36b2285d291164d107e0b681671a4d094e0b6825324ea49e470e43b1a3aa36fa129c16d062a094c6ca84651b35094e22e8252871f094c6c6416d82ce058c349816d071e375c8d68bc3072719a4313861f0cce299453085d30ac6297a1c7c16d05930ae41d8416d8d26059c0b1808d00be23a41648d5324da032c35987bf0d9a1bbc1c78393083e376c8dd926d11d20234334866706e22dd4438816f02da003c075817b048e096412e825b19be4744285441f87260e3c474808d00be1a4c0b382c91aa649b406586b30f7e1d0c35887bd0d4e058c3348667083e1cbc8ae8ddd013245a4235869119b5107e1c9838f11d2023402f869302ce0b246a9926d01961acc3df87430dde1b340b1866906e221c40b7816d001e03ac0bd824704b2097412d850b2352107a285cd0d19de35bc02b80b287270e3c474808d00be1a4c0b382c91aa649b406586b10f7a1bfc0b18da10a160e4c6ca450b9b2249b433486671b1e0e8c1198bb9177e173416643938592354c6c8838f1b4223a4046805f0d26059c93680cb0d6e1e9c3bb86b30f7e1d0c366806b02c6058418a839324a6107c69e850a8727354c1928c38871f23a4046869302ce0b246a9926d0cce0adc1c7839308da17dc2a28ddb1bd637921c9c2b700d6058c18a866906e221c48e7438f856e354c333846d0bee15146ca8deb1b3d0b264748693011a017c1c7924901961ac435986b50f7a1efc3da86ff0d9a1bbc37183930592376c0b1823d23764924474808d0cd2199c1b88b7502de003c123825d19be17f49158d8a8bfb23a4046816306e205bc073866910de2ddc18a805f043a456c8f0830f0e66050c8a642c98726376c1c98d7f072623a4046805f071e492406586b10f7a1bfc34981630cd208742fe82c91c0a2994399c6690cce174c2e88b75070e0b322fec3931b290b2604b80cb0d621ef437f866711ba0f2418781b52522095412c82c8872723a4046805f071e492406586b50f6a1b8c35987bf0dde1b3435887bd0d361a4c1c985fd06e235e4397821d0a9a47822fec61f0c4e158c0b38163011a19a43338b7516ee21c40b7816d16e6003c075817b0ba6091c68691b104b2097402c80b319dd0e4e30f838f0c4e158c92488e90d26058c046805f0cd2199c1c98d791b221cbc10e80970a9a314c1e48c57036a173412a825922a90e4e0b1838f0c3e189c2b186691bce058c1c7861f0c4e158c474808d00be492406586b50f6a1b8c35887bd0dfe1a4c333821d0726025c2fe85f922aa0b3412c929104aa0c3c0da81fa8bfb187c313856302c619a433385fd0a9a47b435c45fd811a1a4c70e92a31c410e4e3348da1242615345b9838d18ad0e3e4748167071e0e4c9418ddb011a017c06586b30f7e1bbc366846d0d26059c0b1866906e22ddc438816f02da003c0bd824704b2097412d873300be032c35a87b50dc61ac43de86ff0cce08748ad85fd0712490a1c9c46d062a0e4c1298d90872723a42368693052e47d462c8d9f082a36621c7c38f02ce4a0c3498163011a017c33480cb0d661efc36686ef072635e41b8887102de05b4007817b048e096412e825b0e6733348fe8d4687271ad43da86e30d621ef437f846d00be199c10e915b23c20c3c2a2854b0bda17e416692911bc90e3e349846d07260e3c6c8819b18b210346cf469382ce058c349873312bf36b48d68d731b7e19b433486270c3e19ac333854d0ac6314c5b98a5f042e257c11e8595048236c455e91690515257e6c682b123011cce349816708da0ae44af831505724aac6d8846d0cce17dc2a283a11b7a017c313861f081a0ebc61a855f07f2345c18f87331b4a1ef40a982390d3601f2349c1671b5a059c6d3819b011a017c8bc8dbf054a032c35987bf0e86058c8f48d531b1a1a4c20f517982ce36b40b38da703360e4c6c69179081636d25e1c233043a2f0c6bb51f5862a094a8f6d1f518a547a630f86270ac619a46d38d731b7e36e48f1c67d0a9a315a8bcc08d00be059c94180cb0d6a1ed439b86b30f7e1b3411e8163062a19a48bc886f02de039c00880ed07ee377c68b4c59811a017c06586b50f6a1b8c35987bf0d9a1ac43de86ff0d36058c3338d711b2208746b480790a8a000c00285ed02de07ec2fc8385059931566dc84bd1a2d1ae6334866718be31642e98c548d27369c8d48dbe87630c541ce4167862a059c1d8845d0552) (ReplayFast.packedGroup 6 0x257c8ac816302ea1ae48cc850300be024433b86c7019519de0b181751aa61c8c33b85951b2919de35887bd0d36017c686803b029a01d411b8e208317140c3a191590316067c690418b82da1a4428192490e8619a404a831502f203c44af9159031629846d6418b8d2249240b685030e864564315861f067a19dc0c586c788c2118c70e418ba47e09640488669012a0c540bc80f101ce45fc0bd895f22b2017c06586b10d6a1ef43da86a70d361b1443786c70d9a062c6898cf901460534666807504e646aa366c09100be032c35a87b50dc61ac43de86ff0d4e09640b18175043a0b2c8ab85cb25220f240ff8421000a06dc18b80a71a2209cc66146c780be345c68086cd1ae519de3348095062a05e407880e722b223a436345038d2205b40b181750a06354c46d915912be1ccc8cc88db0cd2025418a817901e2039c8ac918b02c605d402f86e50122032c35a87b50d8a1c8c33b8595253246d4686467780be33f433b8d9a8e471c8c69446e580be365c6918d0b1c16023c0a684bd10fd1ae66d88d8d0b2a36fa281c16302ce1a44924816d10ea02548ac895f0cd20c540bc80e701e2462c02f88d301961ad43da86c512b61a440b6924910ea45644698669012a0c540bc80e70c56187c19e895f2316140c35c923f04b21b92469c6290c3e132c31385630122384c6918e0b241212f446946e5843a187c313856300be241c8ab91550a9a47c41c288dc8d7336c45ae8d1718aa0244913450390ea45644af918b00be1b9428186b91b62023c0dd9209253921d630f86270ac6058c6a18d2d0a9a058c698821d1a7e19f4539469182c60c54236869110ea01ac15b8d39012a037a43ac98510e92a5e4f589e9070e27f243ac16d08da1a443a1809522b20c544af866902f2008c078887505660e5402f8a971ae635c40c58d1319f2360c047814d241a032c6c386b1046e45ea54bc16d0d221d0c04a9159062a257c334817901e20e5454b821d144334845108d08952f05b46d64875862a037a348c46d062a19a4348809502f2008c43a82b701bd21d6236869122b226140b6895f0cd2025418a817901e20e5443a82b30dca36c4530cd811a46342c10e8a21862e05348ba498582c6059a4afc31523364aa2372c3af08be02441ca8669012a0c540bc80f101ce456402f80cb0d621acc35a87bd0f7e1ed434d868d0d8a1b8c12986e512b7344c67c922123691b963348095062a05e407880e722b2017c0dd801500763404678821d062e456a129c669012a0c540bc80f122b2363467e8d1504a635c2348c46d02da058c3338d311a760a5c0488691056e17dc2a28d4102ce4a6a348c16d02c634c40b18d2d01220a5c0b38d3f254635021d8d28324da3632129c14d241505b60b18175062a19a433382c904a634d4397809502f200c40b68595074b481c6ee416d84a605b41538d9084a70b2418a8253074a354c15483b10d210e961298163062a19a433383a50dca026421c8d39006205e2372c3a50592492412983150c56187c3a1915907620cf44ad46c780be34a46d08d8b033e0c5c43786c70f4e1b948ad82251c41256e1538669012a0c540bc80f101ce45640b1817500be059c35c88e91b2a37f46c08d231a1606ec33e8317029a2c7409a82410d8e2a4c3d382cf0dca2d2c2e5820091d319a404a831502f203c4073915902c605d402f809108c616546b88cfd1a2a053418b81350d8e1e9c35b80cb01c2466c66846b982c6059c3348095062a05e407880e722b2017c6d08e1d10de023c93a86c70f4e1adc35c80ca874b187c16486270ac649241298163062a017c334866702ce0e9404c843900620ea41da913f1a6e350c69f91ff080e119c33e83f912121cdc3da86b5019603848b48cc6874b187c16486270ac64924129816302ea0c543158629231623a48ac83b1067a132c1538503011e241c2ca92091c16348c33e83a4920f19a404a831502f2039c8ac816302ce34a494c8d8b062e489c35cc0e10d7123a630f86270ac6058c18a8d431a5a34fc46d867d0a9a025c153890701bd0ec633483b091b7058c931425384a6037406b82c91aa61a4433480d1062a05e401791b28d23058c0ba83151a862a5c6e9425382c603740688175062a19a4333825322a234e40bc802f04ae36542ca8a971bed094e06e8315152e094a1d2c4bd1885094e0b181670592492406e80d102ea0c54334862b0c3e199c1d2915902f20cf401780e701e2095c12980e10a061ae42ca919b19c5140e30f86270ac6366c3498690874b117406e80d102c605d43338d431a5a34ec6e9809116020e9412b8d2b198e06d4070850284a711740b1817500be094c04780cb0d6a1ed4362886f0b2a360469186cd1a1521be02f8d291a1a1b346c5425388ba0374068805f00da094c6b88d1501220c5c06591bd24651d0e0b18d388e67067c6948d230e47165468a46cd862e48c235cd19b19dd1a4e6d0854d1ae11a466d08d711a2a19f418b8b468cef12f48da441f8a9635021d8c09502f2008c06f4393a3121a6a164c46d189105b60b183150cd2199c69a8d91012a05b2129c163062a19a43338d3b1b2e05b68ec817882cf067c0d18d2522b234fa0b1c16302ce03940b68253057e257a129d18502db0b240b1816701c2094c334866702da336c3978de122d219da1c7cd790e5e19a4313861f0cce)))) (q (q (q (ReplayFast.packedGroup 6 0xecc6d38d570cda19a43358d91050e096c4f9408380ce01340414081848e058c09a8081195a384c705867d076604d4656896d084502061238163026a10e4040816d072a32d41d9c067012e199c4b6841f00fd0e562318395033619a4315861f09d619f428588e5067a069c162808d026a0ecc0d9817b031e322c28380eb0efa05ac39486d2876719a4471922f076514063d387770a0d0f2e09a8c97220e46a465a40818796020221cc3950336023409a862b0c3e32f46df8d8b1c3a019c031927509d6142c4b6830f067a35bc0d39113036e084c0bd81fb0dce1dec368877902d614140738dde8847358c6d8866d0cd6365c143837125110f2e04b81350cce326c4b683cb083f0074024925b04a90f2e09a910f193502060408d8c8767141c06592470eed091e1e58667048e0acc06d83b28797199c12380970566095c01291ce848f058c1ca819b011a04d40b68cad1b02365c03181bb06e20c5412342bf87462c1a123cd971b6219b4334866b0516338c12e80e31532091c54e86ef0f7e1acc06585011c1505b60b183cb01020afc18a813502da32d215fc37102c60e540cd808d0cda19a433586670516107c15f825d01c62a644128a9b09d6108c6c180cb0376499a20fc1350cd2441c2fe8c8681030dc433481350cda19ac3148c9b1b72019c275887112da0a1c6a78a9904be335402480b722a6020488283d91a0236a46da84a116d10f2e1ca819b026a325c6c68d711b36018c23084eb062a366c0468cd101c6032c35b87a70eee14146cc84b71b290e3e35b80ca862b012488742bf8cda19ac145866919aa33a42758a9912da1a3a0b1c315026a32840b180970cce0a9c15f8256862b0b240b18667012e0a9c12b82bf0c3e189c2b181350cd2325465e8ca9220e478c65a42bf804a007403f418ba3e6029a0b1c1630592094c30f81350c4e199c2b1818b194237746bc8ddb0e5e019c2a68595057e0e3a0c5c61f0592189c2b1816304a618ac0c5833d06e20c546c08d231c26482418b8b14862b058c16482530c56187c0c5833d06290e964df838913890c561b883150c3e189c2b18667074a362c2ca8b48874b199c18b8d211a521c8c1e543158c3e189c2b18667162e2c542ca8d8b14ee3812175c37110ae220c1c488668317058c1648253031601a4162c9d922250afe5be816513b22782129d21505d5062e09a86270c3e199c64a8ca1195a32f41b885950ac60f2c654417593ee050a0b6c4eb026a19a48a58ca082c734bc1648d9b1b42189c30f8d950ac61a4c8854087809e021a09ac163235a04d20b1c135062a19a4333816d0132058c0bc80310872059e06e917082c704d40b1831502ce4594697416782ce058c6988d2d043a05b409a81750c4e187c15f8dd70ac647fc8d289f522d246320b6c135062a19a4333818b012a05e401791d70cd2062c04a831502f2006c0178167026a058c0ba82bf1bae1ae48cd918d03ee1a3c0f582e902da165412e8ce282db19a404a831502f2039c8bf817b026a468c8ac816702da02fc67e82531a2a00ec0a69190857f0afc09a418b826a0c548b28135062a346c46d416d826a062c8d6816c83170e9409a416d82da026418a86690cce0b140bc8031087203740c542c582da059c09a816300be189c30f8d2d1a7234c410e8295083e375c2b184670a9a49ac40982c482db04d40b68315056a0e720b6c13502da0e961d2894b12bd0e96072813502c624920b6c13502da0e86148917082db04d418a86690cce05b404a8179005e475c1d08167026a058c0ba805f00da0e946eb86b908ce118c91485d50b9e175c6ca821d144e090488f43a587421174334816d012a0c540bc8023026a0ae406f43a1826a062c15883a1011e02446cb43a182c605d40b3813502da062c15882b90d72375c02f80cb0d621ef434d82530b2a4ab46c0418ba2e204d20b6c16702c634c469d8d2d02da118469f416d843a058c69d8091026a0c5402f80cb058a1ad446d8d2f0f6a0ae437192010741059e8c2813582c60c54334866702ce34d404a817900620e940b18167249e34d43348095062a05e40788d05029a039c011802f02da257c0ba80910a0635e46a98d910762165439782b7031619dc02f80cb00be1ad43da86c5234204d2281c16302ce493c281867783423782281c16d02ce369c0b1924f1a6a19a404a831502f203c4682814d12be482c34d87bd0d620a54048805f0196062e2308de082cf05b40b183150316140c0358d5307621a440b386670cd202640b183150d8e19dc69c46c78cce19a404c83150d8e19dc0b1805f1a62343c8d78d4301ca119c06586b50f6a1cdc23587fb07520ed469b840707ee12f469f46c782c60c5402f91591a6246bc6a180e508ce032c35a87b50e6e11ac3fd803107520ed469b84071c111a46035846f056e483a281c16302ce05b41ca8669031602640b183150a0636b469c8d7f01ca45640bc821d01e22882281c16d0316199c3348099062a140c33bc1790062481a281c395083e058c02f8d431a6234b48ff846701ca087423587fb076a34dc2038d690d2a002c0fe441f82c60c5402f846f132a1fec01883b5227e34dc6988d391a5a34bc01f840701ca087403c869b0f7a1b7c20f91e08317058c0ba86910316354c46d91590e66140c6fb86910316354c46d8669012a0c540bc80f102da) (ReplayFast.packedGroup 6 0x443a46ed16111b7006c88748d38a2e14ea44ec2ad05a10ece03483b2910703640d9487f8a1e14c243ac4810c07180c33a486f835206ca42bc37f0b820a32412c5f50be6204e28e85b087b3122c1ec47c387560fda3e0c5e301bd1efe02d83ea8a0f06bc03485068f7b142c1f747b98e8610fa3dac30f03fd1ece28b85b08f5b16d42d8468d80660fb22c7d11503dd0fee31a8674879b07f437086e90d1a1cf439783cd07f6133c2c747ab897a04ea0f9c02f03e51ea6250810e88af0ae42fa428988ae02da142c2890ce60a123d3c29323960922140c0530502064e0c980b28f43115405b46f18de201e23cdc1930ce9142e1dc83b70c650a0e141850a8f2f01d48b986e48677051432b833486670ccc312833a8f2b47941fc479388d247320c5c08b03150f2603183c88f1f018c46e478d81224a6a34ac0650d291e1e04789a88f0b02448ae477f80ca48b23bec46123b91dee02b91208ef3022c5b7470180ae1c0203cc05f00f101d602f807480f7017c03d407780be01da03ec05f00f905a6046816883f7018c0fd40a78116029a055c08b01550926047824882d702340b5416f811a05ba1fdc06507f50fe603283f88147022c05144278122109a1fbc06507ed0ffe03283fe87fb01941fe420180c608020fec06303f907fe03181fe8277018409d413780c204da09cc061027110960488424814b022c05240a9811602a2125c08f049510a60488428857f18d415f477780d247223b7c7b90f091d2e3e0874a8daf1f0436b47678f7a49ca3a0c7bd0f411cb63de87408e431cb4390470f8e5a1c3a37ec72d0df91d963bf876e8ebb1dfc3ae47518efe1d4236ec77f0db91d3e3d6879a8e8f1eb43c747438f5a1d3a39bc7ad0f0d1cce3e187968e631f0c3c647298e521eaa397c7290f291c9e39487668e471dec3d446f98ef61e4a377c7a70eed1b9e3d38764802b1efc00a468d8f7e1cc2309c7b30c25005634680148dcb03b403091968dc701ac92546df812e44c2369c097225d1b3604b91248863026421840bb812602ea05bc093016d14f631b853c861318ec184430b8c760c2a104c06b041110ce04c8432886f026421b45ad8cce16b2108c06b04210836035820c841701ac105420f80d6083a12bc09704ad093e04b824e84a3025c12846c7812e43f212ac09704a912be31c84ae89f319a427c45b18cce16c227dc66909f513de33484f6828701a40a1414980d205220a5c069029502160338084816b024c05a40b3812602ca05cc0930171051e0348146828b01a40a2453b8c6e14ea2a1c6370a8514fe31b853e8a8318dc2a044b38c7212ca256c639095912c631c84b08b5f199c2d745b38cce16ca2d5c6670b550c1e31d8306861b18ec18643058c760c120b9c09502e505de04a817689fb19a427e46c5883a058a113c097044d1ae632691328d6f04d465e46b5826a32c2359c13519591ac609a8ca88d5304d46524693826a327a348c13519351a3e09a8c968cf304d464a4677826a324a330c135191917f609a8c868baf04d464745d5826a32822e7c1351971142e14086748a0f0ae48e744398a4600d2211c5b90ce9107e38583cb8f5a1be2164c0e524150b16034921e857f193c330417580d2069c0ba42538336018c18b8aa882f31dec3934163a30a01fa065c7290e8d020604580e304c2010c051407f82c6020404a81350cd206940bc8023003601fc6568ca1012206948bf818502f6466c8ac8135193632349178c8719160a5c030819f0082094c05186a90f7e1acc06584611969094e09a825904ba48fc64b416382c601ac04080950cd206940bc802f1222492a123c03107e1058e04080950cd206940bc802f02c6089e333925882c702048ac862b0c3e0cf43348095034a05e400d802302c2227403f8135195a325c2ca82c9197902060408d53048e34ec12982b71a72019422f81631a6204d46478d3500d618ac30f82bf1a660b141d18d0f066e0c441048a0d037a089c69542bf826a323c6a98d2f053a46bc035896d00fe34ac00d80370092013c12d8503198e34dc68780e3087a067c0c54163848e020409a8163191d091e1238081057e369c09a8ca11aa636446ee806b0cda19ac4b6807f1aae0a1c025804923de013c12d8d0519b6108c6ec42bf826a32840b1cd5300d619b43358162848f10e41b88247010201ac1e58507058a18ac30f83370a164a3c20f8db11b9649fc15f441f89d6107c6dc921b1415141e33686170c56187c4b6807f00960c2c330836e8a0701ac0d3832502850f2e21c8371048e02046a981350cda19a43358c9b0796141c50f8b57057a0e8c54c8c9f050e06f42814507826a441a1e5c135079632f2281c13519520adc03586690c3e18a41048325191a441c65a84cb24a910e6123808100d6354c09a8c971b2e3634336866b12da01fc143804b009247bc0278cfd19a21a3c6c9842388b605f421e89b4848f02046a9806b0cda19ac16484230872058e123816319e510e609a8cad0cf232f2211c0811aa601ac09a8c9722c6020409a8d53192e091c154866d0cd64a4a20fc4eb251e0c446e743b3834e037a1cac03307e1091e035916c82db06f40f74163a2c60a32040c08102c634d46968d31026a323c336866b12da0ecc6958d2f050e084c12d8a968103058c0408ddd1af237842758da7026a32844b68d570426)) (q (ReplayFast.packedGroup 6 0x43aa8b9c023002e0bfc0c881209d6f3afc2018eb6a2db170433a5169a2b23aea8b2c06722ca3acc2078ebea2cb019c20184091d6d3f1e1098fc6a2c7009c00b86390c6e0fba8b0c0671d7a3b1c2048eca8317011412e818a9c033804347515d8046005c31d8639024d1b1606b8067004e1fec2a7c6c50d6512fe25f854ea2b7009c00b83ef0b860faa8acceb5080a3b227cbc41321cd39067cb8e4122af10342058f989c83019c72051558812390a8a8c5150a7944868908e86a21718ec88545618e120bca2aec5610c4215728a6d14d082a42be20590aea29b42b420690b6a297009c00b85bf0b7a0fb2898c1d924812a6e0098005153504c62de853a825f04c40979186a25f171433a51258c9a441287bc213042e3a6a64dcc9b198538de72381511c6d1ebe16c81d90a1e330c32587aea1db122c263506d82aa1f72830d0ed20d641842a3906ca1db43dc875854921d943de2a5854d21ed44861098e9ca23f087c734510b86fa19d2386c109248a1c343ae8d90a20f3e2c71b82251eed441603590fd8a2a157a845c0671d4208748455097802e00940f8837b03dd35fe3388d7ea12b443c00e82089fd3169c2d485589f8f0a541e446958d2a07f267ec3ab08060fda379c1b70da30a8c0fe46ad895a049a0b4c0492211003e1da843080070dc412e86ad02d2000c0078cfc8d5b1b4436786f30d5a1e1c00280a29f3f13ac0b74f9d83460a9494a4cfd852633f209dc19901da04ea7adc18701653d0e24a8f37877a18ca78bc29b04013be61af8355140d388668a90fa8edb1d3c3b64e1d8e661c1a70ac1450679384e03481450052037a705c06b041600ac06f47698ed20602704c48b1c0b195c3194dfd891e0fb26fbc65122653636288852c8c1318243058d8c9bdf06a467c46cd8a2e1ecc36685aa9bd7145429d4de78ea21e22652c53d0a76016c6524de58cae13026f0c2e3022e0c2a6efc3d107c200d2123c01b048d37760eb82bd04d1376e02a80ba9027026404b88129937326c3c54dd98126025c2e281e50519375e83d8f4304ba423a6e9c0d1019e026404b86210c9a36a26e7c1071b21372e3b7871a9b7f026404a84fa9b73193489a4313a1523efc18990549b6b00ac10446138c2636c63ae84a29b5b16f433a4da98b6216cc2da85f49b4f14bc6d2c7370e15368616c82ee9b37097c12d8f369b333c5c12e900e9b2f075c6cac5110a5d364e2be852e9b23121426884a49b1f00a400c81229b1b12946c5c2ef1b0f1c3c3af4d838afa206a492c0cd1249360601c80749aff2a5c1464d798e6e14b26b9c1d719852aa622f8aa88e331c643894d718132025424984fc9adf00e403b8acd0ef135a633f88ac9abf193c89a4d57855e07141054d4f882608c42958a409a8f0aa469a4a4d80aa02da51eca55149a0f0c51e44bf8c0e183425f41cb839607343194d3d811e0a4c9284d35837a082a214c45f075e0ffc70a84289a6715341fe4d31812211843b34d29889a19d2693c2a704d634960df824e9a4700c467490f9024534866908e9d044240f2690c235043608cc7434d1b9a2e346c340868317b1346e641868917b9345e342867f0d0e2f6a68ac0690991344e28885309a23016c3de4d0f857e0db2686cee502aa3b3a685cfc51f8e15247d44d0989d6109267ec25d19f934162a68ef89a03015c0934cfd8146495c33147a9808e1ea22edc5950bb533e604b82b101bd1af620884a10d7a01da678c0e901da3b4235ec6bd021d33be02d803499d3147c66fc6550c6506e614981b904b6092266dc4670a8e0fe266ac2df06fa0c1a666c651198f0d9c89a4cc38a1e14ba398c7310f0132f632891349973124c27c412b81e205ca092c12b0036049265ac08d01160602658c48d09591b3615986cc995b16d433a43f38a36077c29e43e987d2007c1f94ca980aa113c652c3b507d532868998c9f8c4214f264dc70f05d9325e3b687430885325624684ae89e713fc2794c93891a12c21bbc38706ed323e0f2830a8997195c2654c8d8cae0cda645c48b0961321e1ee84b298b318b429e853b00b60edc1f54c55891612ba629c2df0611312639986f498730f8c2a04c35a26e49122cdc5cd0b352fb628b85aa9787146c01a4bb98a36146401a4b81891a13da5bec2cf01bd2dd60d880de96e704741854b6f858609925b4c10b03051d4e3a98b5d8dfa099a36ac7170da92d5e28b853c96930b6c1bc49098122023c288859c912f225c3418908964f121c278400b80c61cec8f3916723d6002c0fe4b1d8122118c3b34b1780aa02d2583c30100ae07c2580cb0703322c02583cb071f3a06847f44b07833e066c0d18f9e960306740cd8fbe957b08dc554c3af081a2a6e1fc839300f12a6603084bd0efa446c09d4a978c7618dc0f8403f807e039411b841300f129de28e85aa94c3298484c841121292986203840b212d28867ad854d1e99287e07b82c4941706ac07b817293ef171c22d49f5892613da4f9c0f1034a27860c2817293b307b41be81ed03de0b8418347b38b6e1eca3d3c25b03721e9a4e2c03d00f110e62928438937f0ab430082d4936b149c31949a9824626161be830484a70c5c129917703f50a2628583ea84ff09fc144495f85560b424adc2df0609252e20f8262924b00a40a1491180d206bc06f490780ee23a656680a491cb16e42d848e38032) (ReplayFast.packedGroup 6 0x22c04786d30bfe11042ce8748918f007400f825101ba10ca2cec55d0e66225c289859c906f153434a4379909620141bc882f106e231c40bc83d102e1c74476c8c310f5231e2cd85bd118d232e0c38fe2918f10ec05b805301721fcc0468091030e3f4a41bc59b0cde19ac048808b011e17142e0828304ee23c480389090f3a1d44221852b21090de642588050b3610ec046808f118a02e405b801d003e014c21980dd04a220dc41e887b102e0b6c38e8378906f023404785bd0fe6061c7e747f38fe607640ea8836918b20bc2cd8091011617142e088f1121223143ce482f8b360244045808f121a20bc2de88ed03b6099c37d88c58ea21102461c08d011e2d223f9c80f03b61fca41cc54d0ac6225a40bc08b011e0f2c13381d5102d20be48685c110712016340868911551e7e0ed82668f3306f4104459b8122023c3cc85b70b8a16f42e188c5118e20bc3cf859b11951e7e045808f0f3e1bf413282c110091e663cc808b011e230c2e385bf0b7220dc47888ed11f20994160880e91f3024404786f50e66166c47c47998116023c3cc8d93189216fc2dc890d107a24240ed8b5d0f3d31266c9808b011e231c41785b503b623141338c491211364e2e085c7118d1e6684d90db0b76171c46289090a221e643b78d931009426e047808b03b6099c37a873312121a2484d50db905e16e441c89090a221e643b78d930fe543660848d909b2707646c9509b913616e4444484b9096426c428484f9bca48da425c5b5109e16f442689090f3a1d44048808b0b7e212c22185c11046023c3cf86fd21b214ac13350d98b82208c2de884d0b6a213c48487990ede144429781d70fed42e63119132a1371a0442a4d738ad635ca84cc2a9041d1bae3c186eaa11700bc00d81f0a0db0c741065063837a08327e3c5170b6e14f254dc63106711a5654d86949e2f06ec78b4fc5a16642e42ca907a8c930f1c68946478c92190c3238c7c9c67057471945858af616127e1cbf717fa172c6004bf78ba217345fb4fb78caa14542ac4f959f2a15b42c38a429f2b29242b88bfa9f0f16145f98587148116162c4858514d528ee1e383c5147507ee0db82a103f53dae025910c9e8706fc0f74ec3935e01cc53e4eb5891a13e2750c52100691b4e0e286d29cc3069c8ef4e3f85a2170416a4d3183660b4416a86ad86fe45b22f7c01f076a3d0c16f86ac8bdb17b406e85ee9a2b0aa41054a619c7e054c7b546d1811a019425b819d0d2e33f2055c54d0da10176034805d01562984205840d1f95298603480671ca210247294809890e128a362c1b71f8d0b260f585408157017405586c5029a34543ee84bd00ba103420590f281571b14055815100ba12ec03484c90fb902ae033805d22b2017420086c50206019c65786b501a63e1c8a58ec30cea345476384bd036606244048e6080bb02ac750805d2132105484d405d9d6a1b140558a61029a0394081840100d601747c38f95082a418c870829505921a6c69890ea9f2b0534072806b00ba417c86f829505921a6c69890e49f0f009c00b8ebd888e440c64a83ea9a6306846984a6180d2298275acf9701553a8675a8ea11d793ad62008eb49d7b019c35880d501a606cc33a837f05a13a8620091631d413ace2098de89d4337a42098dfe8fb3005c01282fd03d502ae3628ea100ce3aec03380691c9a10040a887d9093e12847598f8722b6019c65386b10cea019c06980231d7a02ac0b98e5c8157019c0348e4d01d204dc361916f240a009c00b83eb087602ac22a8e2e815703a4020817d0156043412c82e907013e1e20087d9093e009c00b806709423acc1f5843b22b601a4726815101d2040c06a817b1f2a38bc0208fb71cba06540cc837f026e1b0c90280a501c63e1a7dbc067194e1ac40c486749f2b1004013801708aa0faa3ecc06700d239340a881030fb231543ee4f8785a23a62087c04102fa043a75ec06700d239340698023033239740c481729d43019c0348e4d1d7a12e475d4e418c5a12c2053c261014d37ae2de8dea9c7b06dc0fd48cf8ebe1c3c179480989f613ac46746c5880238f409a88090d8a101c206840b22fe43747508f988d8b38f403586c520be105483146c59c7a01a43628a619f8610547e246c58d8a38f44048135080239047c38a611b563a868b990d89c8338f410e8e4110123454750813508023e546fc91730cea3ad68a58f96901338f43628e411a2a01ac0348eb5215a3ee4823908d097a08744044eb59c823454035806908163edc821908b1d4312e44044e3d80ce3a84033906d1d7632bc35a8e3d22e6100476484051d6a43668a58674a0db38f48b9840100ce45948b1914b20da10242e78674a0db10048b2916300ce1ac433a440f8812103c7594f6981ae035401387fb22e201fa71ec0671c791b1603386c51ed238f671e91551c7d3da636291571c8234540348f6920da3e52362c6c521b245cc8a650d9a2e6019c750cea11d461024752506d897241b27cbcf9721b2105486d4f9788223e5a362d15d0d894586203840d08164372362c4010d8a19d406b80d510ea180c2e382d2a16b06ec1e44e419c8245848ba840b22f645cc85a51819b4a14ca8bdc401080e102c8bd917fa2c637b28bdc40b081a101c09a84010cea452c86e5175a2ea45828bcc29b23ed452e06b8453229612028bad0e5082a))) (q (q (ReplayFast.packedGroup 6 0x264a60dcc1b131213545f3496792ce4a3426d84cd12d1259e5cf8b8909aa259a558cab117514a1e94384cf250e13744b4528d92ca13445c5528997d613444bf49ad802e009c03383f1083525be4b786890d0626b24b7c96f0d0225ca943cb9f09ae259a5f4d289250e136c2688be895632ed4268897092872ac426c84dd12852ac655884df12894a2e26c84df13051126224867492f725ec340897ea51330644c384d517c94a1e4be84cd132146068c082ec9fc701744164c418d0a3f8a322c64518814a16576883912994a0e0ed81d913f54476237911ca50315fc2c08579148d302e2108c0aa4ff0aac1cf527b8b0228d25efc3c717bd49e60848970a4ef0da489a52758c4a44ca6c3c683156520266c38808a4e730143418b94a4e32ab43418ad2a4db301c935c683172d493e9278808a4d348cc13452678d0649963448c5e97771a045dd4bdf878a2f7a931c48709123062442c05d1109497e32986331d43147c75051e5a3ca00d292dc05b07da496601981eea1b343645ee5257878e12a43245255892a33a2929c72d0d4d2f0e0ed8bc29e273c4c324524f9e26344a6d8c3c7090a36c4324524d871e1bbc28241f380ae07ca5e1cbc31515492e0a68faea49316fc1fd52478a221662921c1db04ce107c179523584ce48ce37e878aa46304cc7d8455183f215423b6c46f1e6e1ec22cbc76d0b2d48be2538f131b1948b6210843ea4570da46af51cd878e4732309c4850c2548a624a9100a44b03ec0a35221858e2a7a90fc4950c65486e2358434a42f45bc39a5215823207a41855207a40e484e02a81949b1704246c5520f878244aa906c5150a7d482e2de9150a41316f42a147438e861d6a903c0b703291d562108754a3ff007401983ea99bf18dc28a8cdea2eb0d4c49d47d580ba1f521a2c34523fe45d2901caef06c22822900c095012606528ffc35706820d544aa5175a2ea2cc28acd15908b536b631b8daca3fb0f8c8fbc3b5086547d62de83faa3e70ed421b51f180a202ca77cc46b1df210ca8f6cda5198534ee69d8bd4a3d30aa430251e58caa148431951e381b606ca8f0c3bf0961060e0818182a3bb12342568c9523b30ed48ebc05907d9462e2de918aa3ab2e740508aaea3a7194c31951aba356344a375c48d00b6015c25842c98b7a0b2211dc6eb047547462f48b74a39b36346d8cdb10f11472e2428c3693d7076c0ec89eaa393189489a51b1a36245b255fcabf15a546f663a8683178d46de23591b6a377016c1f751b788fa10d28dac0dd05a1253e083894ea3671be439d51b18d0e2e72254c4a90f112f0e0ec89fc87cb150c29e83e5178546be16c82eca357369417951a98caa0ce28d2c88305a143661a98a7c9b17362c86c51a38886379c29851a18886379c6c649cf93ba1a0c4e7519b867e44d28ccc05301753cde1dd8f36a32f19648a551918cfe2afa8c5d163059300cc00f82c89343028422142f18e1e0bc2128c9a104a10b261de83b5059145ce8b98d938d0e364a8bfc7890f161c3c3ae861105e145f60ec8a388c23184425344a98eba12a28bdc3bd0a4d45d61a18a36a2e7279434189d0a2db2e6c3418c14a2cb0764661516388d610ca894c3c7225145863298558909f213c264515d8c9a158a2b9c58b0ae6299a8adc6530ac5456623587b0a2af03c40905155a2aa1a0c33f8bbca2ab2efc3438c60957b45343418abca29b2eac3438c32a297485c3419224a1b7436c86fc68711f1436e582868315d9426e1538256a10b00bc018825701ba1ec2704c0d901b638220d6c1ad073941b6018801f024d401e00f81f09fc71a1c5e94fd3892a00d27e7c36f1aa13e7e32784c09f2f129c789c75d0f113be61de83b50a7507360e681bf0a79382612b80330f6112963db87090eae0bbc30884a4985b14546ec4c27984e30b26ecc64d0ab1309e2e88c269b4317342e98bf89b3717342e98c289253042c08489289b33125c3194755890e2c9c3aa84a29b2719fc4e94d7f892e350e09f84ca862713fc1894d3b86a60d5c53a4d398c2a19d24d0c2a7134134ce341868717092d265a4913724812e9e6998bab0d022e9a699c6830d1230c2697c5cb185534b63418c1a97ff1a24626459f8a26174c2cf4bf797ee2ffa624c3411b412fb60d281b296072c0c340868915dd2c0e581868315d52d760d280de868b0d141ae835b1259233e46784a8957b19fc5d44a998cfe2f224d0c2b30c0926560e282af04ad263e4d083f5131d243633f894e92130acc2f948f98cfe2bba001c297000523c622f8abc8da3119436848ed8cde35fa463cd9b1b31094e0d08a98821f0a8412940a781d6043a021c043014d23161549094909745847cb46cd8ce61b3241ec19d1f3d20e61b18ef8905f18e4704481788ce34ca3f9c2ab234d13ce24484f28f0f0a743c3478588be1e123bfc29f0efd1df6032877c838f071c8364779834e05123a4c5bd16ad1c5e07087788deb02340488d3b1a72023c6978d531a5a26546a186270c3e20e236fc66902ee00c4333917d01b61ec40d6807e8d8f16dc5f645ff86f637622cec5a50dbd166e15786c68883168c2288277118e02da1bcc84b0116023c40283790b6a16ec2db883d11e2076c13386f50e2e23b21bcc84b100a231440b844106f2022c047884b100a23142de81ed0fe63c4a220c84b100a2314417859b0122) (ReplayFast.packedGroup 6 0x70416485130c2518f623e81c10c7a1d24309463d83821d2428941c1838219fc3438b9909be25ca164c2c903223252131c24104c512fe33a84bf0c5212b22ccc189197112fe0439296838311f40e08deb0c6e16f425f837d0cea021c35a44bf8b7a07048a88deb00b6145431b9009231607ac012802b037a12fc2af86230b32062427e4599838214546f585bd22a2016c0f581bd0abe19541b59009231607448a0855d0c021664309914b22aa1a1c51c8b9d1d2a10848594599877e19fc8a5915521b61a0c58d8b9b0f721c2a25fc6750c3e179c8e8855a838311f40e086370b7a092425f837d0cea19a490d863d00fe257c04186ea897f07042cc84bf0c272f745698a7d160a2e148e582bd03aa252c95d44bf8d0e4a6425f45998b7a18dc309859906fa047433a8629095d16660e0867f0a2747f48a590db0d062f3c5b08a370a26174c12092bb1c3a1662309cf3d0cf607042de86370cd219d41be918b13ea19fc322914b21b62af43418bcf16c22ed428982db0c251bae34885e30bf919ee79e85bd0382486c31b867f10120df433a807f12be4a9a31ec5bd0c6e19d431385411b323ca433a41c18cf607042de86370cce19d41be836f0dd60f9c31e910914fa301c63e8ec30aee3a92375c5bd11a518f60e0863d0d171a1c94c463d838216f431b86670cea0df431e467b88fa1d22320c36f201918f634384bf97a22f5c320870f0f76197a0e0c47d119e0b242de86370cce19d41be867f16ae07043418b97179e15dc51b41c1891a199c31b86eb03d6445431e85170b7a48e42d685c90382074486d8683172e2f3c5b0868b248219ec1c6870b0e0e2cc43a38761188e2ed41fa84be8d171a2c0b08eb4859316f431b86670cea0df428b82c90a79233e28b85bd2286150423e85bd0c6e199c33a81d1119e3cf633f868317522e5c1e08b9a919f0df433f90db157a1a0c4674809a1b61a0c5568ba916c23cf44048bbca2870efc2de86370cce19d41be90db157a19fc3418aad1e7a233e93c88cea1b30f5c24784b08f7310843dc50758bc216b26ccc95f00fe19d2329c6531b31402628b85bd0bc216b42cd855c9e7b2bb40ea8a369e53450433b4f1b918e41c479482612009394604c92029c03380483a8f3d04be405a700ce0104b609847984e019e3609748044a8d87120e1c54646778d2201fc70086769c0b033c1684bd795de28e455781d517ad311e2498e04986f0a9c15685ac8e9330dc3a441ab83560512530c05b22860faa363c5bd0a79178e8b581f704ba1a3a0dfc1bf04a90b2686c85e305910d6e33f835a8bc7178c23586c6829f29840ac814f1ca130de2de8517194a4362605cc371816311a901c3b500690d6e1ad920281d303a409b42c9859210c21adc35b06ba24f295bc2b104ad380633381f51c01202640492408ff71fec03f529b877610c294ac6290ce948a619c8335035e051258dc2ed24820b6458d4ca98c6e24bc31b92b5245109262de8637049232a41be86750c56485494a4ca9995216f431b929b0a82189c3cd46458c8e191294dc249195216f402981eb0a3614ea94bc36f0d254a5623e80b6a4c70df494b51fb856a082a0b8c171034e04028e5d2b715a546b65c283851699436628b85bd0d8e16c40df92b295ff0b7c19d492f85be38123bfc371125d1ace1b0836312790cee19d8332849332a46f581690b7a18dc12c837f01622bfc33a86670c4e19a42a0843704e609ec94d86b300fe1a3c34886b7073246b41498595061e19e435881bb0efe47ec1244c1da4c6472c60e4aff81620dfc6548deb02d216f431b85190a82079413992950cea19a4347836f0d26436490d929b0d661adc2ca867f15fd32a604985bd0c6e32a48a887a104f60a0c3028f690bce4742496c92d1f1d4a5e88092ad252d4a8632a92a50c65348669092a0a52f044c1834b09870e2c2269dc03b00ed2f5e577924116c525563438954944f2d8c1208bd69433286451383851471286e50d929714192bfe69d8afea577075492052b9867203ec31952b7990209045c24ca999521e8295ac6571b314ace2d885e5049d4ac629e862f0a32146c18592af822600d2956c2e105c600d2952c2e525594a6e95286748f4301543d04359a1b219fc1ac51fd8d062ab2654d29b19524a5423591fca55b0b9c01a52aba1223abc10e905694370e241c68a1aa5530adc105529b8c6e16f41bf929b04f64a9e33a8605254b1c5403f52a38d2619d2950cb61071a2cc294fc30d06160b7c1b64b2d965a174c595529d823a0c3294dc37f250f16f431b853d0c4e19d2558d2871561423e752908f043a412a94cca3917a215dc5cc52859bca195c3188334a1b34a6494290d916094a664b98bdd06ba2bba942c35724052c3e1c38389161d24b64968fbca2eb0e144b1495592e604245d5492d829a3ab241cc05907d6049c16f850a86b34a141ac883922e90d6651b835912e10d264968955068e0d2449d495592aa0d7c50b492d966228dc1a6897086970d8c1a5836112594a3e5a9838d164534861c483871635132e0a084ca846b348411c8235044639ea7cac0f301ea18ca74ad28f206a089474a4bf99f2a291c5fc857518054a561bf8637251316ec9444b4b96960e145c152918c82310a947c21f046e39f256ccad5071a2b62946c5bb06fe4a2633386749837306c94484db099a)) (q (ReplayFast.packedGroup 6 0x2066479856b0aca2062479c8f30ae22042720c8f70ad6206a6f3d13501a2033c0158dd30ca217dc10888eb9d82152474048b791d620542c1857d116e11fc4814c298f66025c74780991d723b042ca890f185a23fa1f2c5c307c930863108625243d30662e1853a931717041fd495587c6390461c47b3812e02643d9494d816a0a32134c269246614c2486c683135d1e4602d81f08ec719fc5db4445888a379c29946998d321e4230bd1890ec5057630b898b02ba18d431d836f1ba1185e31a863b121a0d6431a8639130e128431d8635129a18dc4cf893b03b2255430b89aa92ab18d48b546178ce2185c33792e50c6e18e431d8dc51aa2016c0f8803307e211ec1f7490d8c7625544864c178cfe25fa4aac6390cfe25521c9c39323712c5e225846b09012bee1c9807a95ef113c1f849df8836268e22a8b16933b18dc31a863b15f6042c4ef499b8c2a186c0d384c48adb18dc57b84dd08fe268c4cd856d13392bde23f8af693472bdc2bc856709ba268a57bc6370c722bdc2b68579183d2bde31b86391842159c6144a538d06313a4c5d2f115ee262c5294af78c6a18e460b8c18931718dc31a863b13162bdc08489909317160426e898a94a718d431c893714a6137452e52f18c2a186c2604c178c6e18e460b858114a537ee25d84b91bf54bbe32a833c8aa3192c2a852eda392426430252eb8c7243fa974cf9500694b9e31c8335067206bc95c882f02891a3600e868c8177014405d529b85c20c12890c5c503ca45425e5c5c50a792d6e1f184ac96af2d5c01a431b89264a6a16ec1f905ba0c6a553caa7179609045ad503da07a448473a503da07a087410b9018a07b3ffc114903ca53f4a7c1b752e58cea0fec971c63b06dd2ad602f92e293df27bc1638ab4a5c701840328e4ca5c3012405b52df84de0b5a96ec7fb076a01fa96dcc5500b212b21b9c38d05ba0dca83ac51d20e94b662e18542a5af122c25652d58bc229da969d0a50a9640fa968c63b060e19b431952cf8cfe25ca8b5c681135d2cae5e88b5b071a2caa871c2b5041120de2338836a0cf038403c4b6b86e22daa82ec64b03f245aa638cc7120ba151c8334c718a96152487147959dbe3b547708467036e0eac201879495232a446388a6b14f2159453852cd94d6281c0ed89fa95af07540eb8afa95234b349678a690ada299a53fca7f15ae07545484a7f83b2075c53f52cf8ace15e453752cd8aea16042c38c6498e34b34638857118cd4b362b5857d18f14b2e2c18c709b6b36d406f52c9846e01f23bdc3010ef53a467488e8f08123a4a963c20f04160c9c89e52c5805a0fb2961c0ed026d4b06076816aa57f1b7c2eb52bd844a152c34a52b58976138a953c3af08be0fe2951c03900ed47de23591f6a53326bc34089aa86eb0b741ba5297811e0234780529185260b3293cc37f0b760fea931c1c5055e08220d5c0f70355049e02581268793003400983c8a48b0ab416a51b78b6e46da2efc4690bbd48e60778146a3930adc1074c9fa3920c143398c9ea43f0c14339853ca40b047466a45e38c76178a3bac50502d6463c3ba51c3a1f212b264fcc9f2269198e02d8e508197069404a91c281530ebc22f80650122066435d91db019647e490284250cc6059405452158b7e171c16b431980be0c62901c09701260a143fa51fd834212e407451d188ca33f28e5c097055e037a8dcc45f075e0fda483c411087a241a35ec03b0d791eae0d087aa9213169c48451b78a2e16b239fc7570e7d46b60728078a3170384554479781c200e43cb47318ace330a2a9c7310aa545ae16e8385063545a67208540a0eb16d483a49f7816227da8a1c37d242930e62e18c388087038c02143f38b8a0fca882c0ef0ef1348e0198d228bdf0eec2f7412f80c204ba3c9c2a50f25439603091b88f2b15343ca80aaa013016489381229d770fd40398eba9f7304149224f8d86f619d279ec05907d53ca60a78f8d1d4605347dc4ec38b5a166c2b14e1d8126026422d4d99909645a2603c13f06712f5e87990e5081a3b1a5abd2a525692c6e311862502011f9e3f388a706aa214a530c51907ae14ea25fc4bf1751000e0718002941b2e442e98b9292a31a0c45348ad8cfe22b24a5c62f0c420cda456c687115922c626b84df1161155e2ab86328f77121c2534249870e25420e6c6550abd070612481c106fe1eec0f281cc919f10dc03f47bb86b21eea404c5e10bd2095a3ddc36f03820dfc12485bd0c6e07340f3910925451ee60d2839a8ec301640934749a35a2f723a3c43500fd07362de828d0a7a073428b863c8e0f146c363467b8cae487a323c647252119168138ec9042e41a231ec28d051e0b3c12b42c983d2498a0e0c24903820df42de86370cea199c3158669242a44242fe82c9236e01fa309c613141a0d461a889308c270d941a789528a270d944b944bf972e13345da41c186b216f40e08deb22a2016c28984bf06fa078408e84af2402188c88290f8897f07046f585130b7a454402d85150c6e07ac0de84bf0abe188c0c884ae8a2707046f585bd22a2144c1be8deb0b7a454402d85150c6e11f433a83eb194a3da42f3807f005a2dd41cc82b91f6d178e16f8ce88a2711f453041c188fa07041be82490b7a18dc33a86670c5619a490a921b221201fc2fe82c992be178c34841c188fa18dc2de863d097e) (q (ReplayFast.packedGroup 6 0x18ec03b807902b208c47e7485b90b621846f88de9081237b2430c6350c7645041b7886090e318dc3388639051a21748dd48618c6a18ec1ac8dc71ba2103464e485b8c6a18ec1b7885b082618d431d83591ba1216e42d885f8c6a18ec1b7835919392176019801f11d9216e20080848bb70a7c2ed485990b2407482582171d49216642c8225043239aa42ccffb046239f242bc8571ffe08e47324857845a08bc7434821846a3a5484742498492254a406c929129e26f2405c219044a39da3e5ca730d0628c2097d107025e390c10e8f7e825f04bc10f8e34883f40f43e5841f10bd200e250840312e9200660d868312cd1ff61c48b088ff32ce45b6838517551fd65b88b3b070a2eda3e9ca0113d628ba3e5d03d045608c410c8e7a8f8b2bc43418ade8d9f1a0c51746978b6a30dc2f286048bb325fc34189648b2f32941f444fb92621a0c49e44ed8916474a214c11d06250d762e183e31c390d5e1ee92d685d70bac3e582eb06c6211a175c35706ba1f4a11fc093012e215a0a5c019005607c2010c8ad004104d6210859709d904be11282371eed03b612f825d1ee5027e2e390fe813b189431785588043027c09a80cf019a206431a802101da04bc6668d310126025c04e828a825f23cc0108651198e033c1688239046208dc02f80990126022400c8097005602540f5814b201a40547e890131e2a400c1058325063e117c1d7840d01c215147d1900f07f2066414e869681db23cc1188237004219440678019012e00ac04a913506ce03b409782d103d6052c7e89003063e0dc4807412f819a04ba076c673019a04bc118823700be033c04c80930112006404b802b012a0b440f5814b1fa2404c78a9003202a082c192831f08be0ebc070803910263e8c8078879033203b4414829d047e461a04ec0930032025c01585c503e20a12010c021013a0bac212c0cd03650bae3fc8801019e03340498097084a0da41be8301072e1ff41c282eb10b6480a212c36906270df490042eb9c7e4a4a0a5c0cf003200ac16881eb083d008604c809509f6008406680d1019e36d4112814b073e026404b809505d63f54817902d09d621c4448838510b10bae01080cd01a2033c6da82250296249404a839f1602017c04c809301120bac7ee8fdb1dfe3e6c7ec8461081a038425e829d0d2e46e2175c925019e03341cf8225004203446da809905d641447d3904f09d612f415f88d08297033c066839f012e0254818905505d63f7a04ec021019a03440678db50132024c0448029012e02546dc91350c9e374c2ec814b0bee0c4c1128239205641247d290451e3e3f5c821904d0a8e0272189c0cd01a200a40a580cf073e00846da88010ff220843fe880d10160e14189441f844a08dc1188ff886834aec20f8262813f027c6fb8818848b21c412088de8487152c760416b819e0b52097c37f0365027e097809f01a2033c06680211b6a43f43268818813f027c702812f0bfe238c3d980d1019e05ac93b84250bee10a4614416b86d6033c06683970056084443088a710a621f44828341070a4b4a04fc09f019e03341cf40a9900602a4713825b1c5502a612e825f1cd1027e09787b30132024c0448097012a238c42e87c510c2243c453892510fa1fd41c28e5b1d1a38b47558e971c96090c120824501c6117c1d7819901da02a41c7918708421b3c04f816a90bb04bc471885d10e610a444c485d825e238c3d980d1019e21cc2fb842910ba16f43024429819e04bc3d980d10bee00ac108842911d5217606780d10bee240c485885d11fe17341c48eb090e71ecc06880cf185a21cc2de85f28feb025c04a8e8f0fea3972214c54b085121ce28a864d0abe1e648a8485b8126025c78d481992a2247a397c72f0dd12056769852b1dbd176604c80950c4613f2097c8e3103204bc06780cd0bb224144858877073a22641c38651019e00640158cc7041620540f88e7f043239b22ecc819025e17642a588730ad615a42b2885b019e03340158651073a331c10588210ffa22dc73f4873819e033401588fb10e60e7444a8387041639fa42fd11f1cc9206609785d90852152c4858683113110a6067802b0422033404b80951cf2395c1cf82eb1cfd109631080cf00560844066839f084a2064214885e903303440678099012e36a2214c8ff122621e42a5838d1cfd109649280cf0056084406880970b2617dc21284290efa152c42e890b071a21da3bece790b2a3a22214ce8d0b2a3ac2212c0cf0056084404c8eab1c9e3a0c638831710b904be35c8818813b066407683af08be12f427582530efa10a439a8739231e37cc88c883d02d6109409b8243048a027404f812e916f006401581f1012e02541c38895108e20040ec88b691e72084341880090b7216c48b48b79caa0dc4733481991ee206440d858310b711fc45e48199b06245a401ce291cce098474547f586e23aa22ecc8030bb2033c066839d0fe9204606780cd07391fd604a8e5d012e3a3c754837110f9176632691350126329c35880cf019a006404b802b0bb20d9c0f88e710fea34c414247f5812638bc04b8e8f04be38143fa822b1d311766067802b04123a0404a8e5d012e3a3c066802902860e5c7268ea906e21762401c8b71c822064408856b0ad211fc40148119bce033c00c802b1022082c740821903f239c442d836703e1) (ReplayFast.packedGroup 6 0x9ac37290751dae1b0c3648371231e05e441e816f1f3a3b8c274876d1dd504e67728ee71dc203641048465096e04e449b81411d9d177676982311dd104e625c819701b2082c1048545061e3b84774813908121b2c39e89348a1312dc8e885090dde1ce2117c1a71a1907fe77481a71d9e054c76d87290b9203640ff8ed50bba3b3c1928209041e08bc0e491608e53119c77041ff8a9208940ff85f9834e3b3a0ffc2a3032e06940d48ed11dce3b74046831703fe1e3c37480e50e521e4c76c45dd9dce11a403085f900e23ba440a85dd0f46479c7708935897a0ff22fcc1a91dba0a947738469034a3b4404681970d761ca477485dd83523b741528ee70cfa11a406c88150bba17e42fd82d51db120562a38ee08f2b003476b83ff0a8a355a166c5fb0599197618782088b1b151c2068afb07f912768878e2286570a4c14f8ed91dd611b4392431186f644ea117c209005e051a0bac06b065618cc28580fb21f2127201bc22f1dc200dc7748ee522823b7c1d5817512da443c40a801d0036140c76784bb0622082c95482a91dd6163476c4311a41a132452d41759dd23b841178ee5006e24f476e8edb0cba1e540ba8ecf09760c4450b8d5f14211e56774822f1dca3b6c32e8ee122823b7c01b893d1dba0c3c4b688150f2a3b3c8878331003a44d4535920d255229c42a38eea8f2b067c25d89350d961cf48e88ee6845f08bc7678ee1006e24f476e8ee912da443c8a08ed3102a00741158ed9055223144df820b1dd63b942648ee71f6e12ec33e8c3a845f00dc774817512da0c94769822f1db50f361548d30806f3b5477480371dd625b48878ed3009e08643ca8ee4806f3b544df8ed91dc23ba410f8ee522823b7c1d584090a960a54887896d006e3b4c40a81b7079924f649e910e8b1b17ec2c6493d9dd20ad400e8209065a3b3c187820b0a8a019c0d4801901be11740278edf127a3b6c77083ab080a0fe439c8ee722323b940d08934927b0ad418f9094926b12ec0ab8138926315141578ed705523b6415b8eeb00c20a4469e872312521774495c5fb1dd124a633e8ee6827708048bb813a924b103477449238a923ba2490c06701bd0a76047829d23d5245e11c8ee89227142c677490b8a963ba2481c4651dcd23fe159846f0b4e10cc019825691fb08cc1d192908b1b151c76f8815080a336c8d9858c91f7023c85a48f7843e3ba2479c44723ed23b639d86a319b6001c03c42c581ce0b12475c1971a1e0522471cee90432237e4b68ed291a315341d5846707fd22de182913b1133015c091487196562dfc1c28b4690c32d0c5e4838516f5217642e8b29071a2d6242ec389070e2c4a42dcb2b07120e1c58a47918f222a3c54a838d155d1e465468a93070a2a723bcc24922ea25ca124c24912ad1d2669087488e2f1c5c12f825b1de91c5e777825d1f4515b6406898883f74a946464135826a07ec4db8109136507ee0828107150904d64a28923021624fa093c48902690306060885f0c6a18ec1b7847b1b9a049c23d8d0303f6057425a87791a3212ec6e3412783f618e431d8126818318d431d836f018218d431d835908fe18dc31c847d1ba20fa46a78dc488f718d431d835888eb0f1c242922e859f387c6ff854d1b09052e02d83f081830304167826b10ba18dc31c85c1029621c402d847b07e1052e42d80c1059e09ac42e86370c76052c30c861b0b8215b43008ceb0b5a11d4670846b22c61ec423d8717034a13e238bc6190c2a1c942ac879088eb1804676826b0b8218642d68ceb199e18542ca886119ba15642a38d4711fa1e4423a871690c333b430d81a50352331427c8cd919ce19f42758c5a8adb07ec167886104b203842b68d6e90c318d431c863b06de0d64680889902b637322b6c0c10ada18d431d836f06b2335a2b6c43b01820b3c135885d0c6a18ec2b6916310c210f41b783591b89218631a863b06de0d646e4456d84d618642e086010b590b3e31a863b06de0d646a8426d80a204a20acc0550c6e18e443040c1818209ec1368d49059e18040ac885b1ada0a7c6ae8467116d030613d82cf0182030c300885b0ada22de6ac86011ada35ac2fc8d5d0756336c2a3873b0e4617746b3867d22e235522b6c6370c72015422a80b507d2063c67a8d6502b615b244ac059025121861da8af6906f00ec43047918c6e18d44398bfb148616045f7415990b6180431b86190c2a18ec16781590ab20e5410587911ad635b46ae8d450546089441b43958c6e18e400e83948e2f18dc338863b0b822df46bd809302960a322b6c6190c2a156431a863b06de0d646e88dd51b9a371c2b685471349056642d81fb0c7218ec2e08259087611ec22a887104d635ac66480390e2e1aac34f815910c31d8467a41fb8c6a18ec1b7863b0c6a0d64011802903f611dc5be41fb90c218ec31b908b1aa200f444a80ef1a32008c014802f0c2a187431c82cf04b2036c092817b0fe6063c19b8dc119ae082407080a31aea1aac10b8317242207ea44ac63b0c6a0d641b788951b99226631a863b06de0d64681489590c218ec31b908b004600a430e86350c72186c167847701be05c41b783591ba23544681823102b624ac49a810b1241218600d886090f3295453584cf14b521de68f8df91a0e37ec0ae487390e615242a58e0290e736242a38d7c90c3443c42f41598c6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b2c39e91c100de3b540d084bd00263b4407e8061045e00bc913829d001a3b5c1ff82af0a8a008c1088eeb191a19f446c410f9dc2039c0318ecf01561eac365873d238201bc76a81a1097a0184117810f244e0a743ca410f80263b4407f8cc1197e09ac76c82a9258e151404e40ab80de3b540558ed904d60c3c0318ecf034200bc1068931041101be0318ecf00de0c5c0b78edc80df01bc76c8ee102763bac2a6810f013905be0378ed91dc204ec775854d03fa043e77080631d9e039c15382ab1dae3b7418b810f0f5504ee0378ed9055a0caa011c02f011e024476b80231dc501be0ff826b00c63b3c0d08ee1097a08bc10e890b0015008e2d382568017002c1e483fe802701bc0098eeb004600a400282ad01be004c2368eea80df018c767806f1daa05bc18b8edd061e3b6409d817882df3b6409d826b065a092a09dc26b00263bac0378ed500c63b3c77082b91dba0c5c481824a802701bc76a80631d9e06640468ee1045e153423381b702763b64135832f0026388c18b816f1db904ee0db8ee100de3b540318ecf054e0aac76b8edd03760c5c09d8ee6836f3b840378ed50a9a018c767800504a6027418b83971db9004e770846700c63b3c0cc822f011a018435d873d24a2459c0378ed50a9a039c872878f0402004c0db83f91da6100403980831c45094e770806f1daa1534187809d9dc2018c76780e7004600a400280df08d63b9c1298ee280df00bc04e806f04d6345476c406f813a0a6c017806f04950a6e4818ee084973b840318ecf011a0664073822f244e12ec772409d80c6058404e82b70655027658d809d0ab218b408041fd861e05e20b7c2ab05623b6476b826b043a23ea087d1771e2d02ae154802f0cb901be187820c80c73b84152806f1dd60adc76a806305663b5c0dd822f00360ab476c80ab121607f2055c21d0939018e152806f1dd60adc76a806301ee3b4415c8edd05663b5c1b881bb055a3b64135829b01ba023411780e700621b8490891f9231e47ac125816f08be164c190406f854a0a7c76c82a705523b5c76a838f0dc201bc2a2917911c6043c711406f871e1b84152829f1db20aa476a806301ee3b441558edd054e3b5c1b881bb05360234117872923b63b842a680ab11c6388c037895c871f03dc76882a5053e3b641558edd054e3b5c1b882a91daa06ec14d80dd045e039c01891f9231e092c0b785930b2a0c8627487b11dc50a7e77080f71da20a941908ed5056a3b741578ed706e20a6c135808d045e236c711805f08ce0e3c9378331053e3b6c1d1892907210a7e07b8ed101f203ec117802f064a0a7c1064331846e3ba2190c8f704d63b9c2348320865f09ac2a686c511bd0c8614d806301ee3b44046822f23d6479c9289167000a3b842a680ab0f1e004c18783ff096a052214dc0f705363b42152c0290046001406f83211dba0a9476a80f701f60cac23584fd065e3b442358ee31dce13ac775855d1daa3b842a68a5e865f043c71188dd1db6088c774432186560c82196c0290046001422e80de8657008c0148005239d0c8607b8ed103360a9476a822f004600a401780051dd60c8406f846b1dc23b9c771854d0cfa13ac19587a50e8a177c3c2859304ae3b5a195cee708d63b8c27580c30a010c8677580f71da2066c1528ed500c60234117872923d6479c19084b51dc2234440b8edf0802021c4928e22864303dc768808d045e066c1528ed500c61ca4928872322ce3b9c491867d054a3b54117802f000a177c2c982571dae3c5c1878148854b03dc76880fb01f2330465f832b06620cb419286331dba3b6c15282cd0a3a3bac4ca8ed706e2265476b801b004600a400280df221e11ac7118ee3122e1654511429f997e33041668eeb08ce15140468ee9081a1abc14dc19d1dcd08be148802f0536082414f8eeb1dc20c8414d80e7005200146608cbf061e0b9c1978545059a03ec7678ee704a63b8c2d3822f1dad0cbe14d8291054b00bc105429f86420a6c148802f0b920a7c14c8ed71db20a941058a770b6a4b7a152c29b052200bc1048321053e3b5c2d482a51dba172414d8291005e0cbc2ac820a865700bc104432185360c84775829f132a3b5a190c46d0522008c014800501bd0b362aa855685373b5415083a11db908be195829b1da906d60d188eb06423b7209dc2a3097a153409d4179800a0e7a09cc2ad239d001e37491950e7a1a6c1fc800700f5043e1128ee8800b07fc77481391daa08940d381a503523b3c7688edd062e08bc0bc810f2232001435081b484d703940ffc0371c45071614c82cc836b01ec2068ee082f3069c0d28ecf0dca3b4209cc1a7006e05e47758e2303fe04e20bccecf01b205e4104830f1dc200dc71181a503523b446788ee71dba06d43d54179837a071476b8179034a06a47688edd06e226fc76b8ed31db20a1412d89e8836b1b0c36591f90e7a09ac0da81bd038a3b4c76b878704b2096c1688ed884d7082c2a28ee11dd211942068934827305e409c81a91dba06947688179038a1dfc76b41798bf20364135830f006e388c0bc80730bba069469a8cf11dce151477087ab097a1194365873d07f909ae06c8209003a06f488785dd1c4505e67748e23032e03646608cbf046208e411b8ee71da63b6c76c87991a6a0c9418f831d061e0c9c7678edd034a0b447688cf105aa) (ReplayFast.packedGroup 6 0xa962b782a489db18e42764347868e4172001c19b000501f61bd807c8dd74634375476d8cce49e23b3c0e125451d6e01c90668e8b11bc484474182a247f239dc4b723a115fe32c857e8e53063c19647258b6e234a391c5b525a91c5e0459296848b122c96d41f78cce187c313855f0bd906a633381a90cd20ae488e8f690d3a008470780951a82386c27591851b7a19b4049866b1a3a0a2c0fb82451b3d1c160168d228e07449c41c45ef8cae17ba37fc37d25611be617392b88dd316d4959463d8b8218f2372c2e917851b8607288f08c8f18ec497463f8cd2311a175c2eb0fcd15fe31f8646899f133c5f445738afe15ca36ac05722711b260cc92c28d8b188c54d46bb8b824baa16ec64b05b91abe1bf898a839f08140e746a3996223cc5c0469d88da00fa34ac3c70d2a44a234cc6390ce91a566bc875a824b0c0c092465d8cba31e42e98c7e8cbb17342e88c768bf331f464185cb1901177e0ea81d715f10ace2d885ab056617d2267c4cf09a64a2a267c4cf09ae13745f144cf92ea133c4bb449d893a1c5c77945dd891a213c62a45dba3da0bca09dc33706720ad409d45b382663ef20bfc165070a05fc36a83748b53188c31483fb05fe44d2037c5b70c62123c248910100de12ac18545a79b0e2a7a2bdc48b0981155e16f8ca8859716dc03742a385960a8a2aac2db230115461ed92d88a07159c64d445d89ee05da1e6c3cd08ba293a280c37d07f5127604d87171f4209847d64469803a00bc0914463805e00cc8ff83e507dd117651e83cd078229021ffc11902263a821fec0590f790fe61808d00879b28ec51e43c988ca12dc1fb861709c5030e39a869d07ee030c03b43a1870a0e345cc4111894204421cfc46b08610e5e2308d088723015c0298194871f0f1c917438b81ea3f4a1b8c2dd0d321542198c2df0bc64792197cbb903ca02aa196c05101690cae1b3913a864318ec95687fb0c650c5e5878b2485a716d42dd82d2855f0abc2b2856f14810b2e42c822310ad0abe521857b14cd0a962b4857714d10a8e42c88570442085473a429f805e006c0f7429da4d214ba14dc5bf0ce9085e14d906f2052085c766429b90163a24118900084d7199c65642538bca1f02125c37b255a0c2a124c53f0a8618bc339830a845f0f1c296420182320c2a0ffc2df060a32340f1813f006907f629e867312b50716855907b06e23f9a0ddc65922a906de1bd8c8e8027004c79f8f1d04b63cd20dac655066d05e6794806302f23d940ad8e4882f305540a88e3882df188c3188336829f18dc897414381b2082a087c5c10b8e1202003c06b000d03f62458b5a81cf18ec7c640ab8b8a150204ec37d16e501f60f1811f061501b631786210669018e0a7815702be38ca01fc2b9234d00de124877907120e344ac4013802641dc12f90188027098412e900a801b17b42fa846f0b61001e0de8912800b3b8448180371c46001c13580051daa0a5410e890b021e3ba2002c005000e00dc711801306620adc775892b05220abc76b82b51dba100413580371c46003401f80630d361bfc03e88fd1db6140c6864063811e09ac01b8e2300be1d9c0d18ee6807f0adc3948eea802700141578ed7056e3bac003826b006e388c77482370bf6004c76987a700da164c2ca87031dc61a7c479803f1dbd004e0038005056e3bac77485fb006e388c11b82af1dae0a44035826b001a06f400986631dbe104c01f809d0d46018c38282cb0482287204eca4720ea20545214063806e388c11b88f31dbe104c5224013837a001c01b8e23046e00141578ed7056e3bac14880dd019e01ac0068ee30b2a004c01f8edf00b600d41dc8ee10b661034522400580d6001c01b8e23000a47147718ee106623b9c01b8e23124a01ac77483af000e09ac01b8e23000a008406f846d1dd6151c2fd829911da008c3c687050df21cf403181c50b221a9476d8363259101b614980aa800f3b640038ee880c706d40d08ece80c30a9c16a4007800a008400380611daa01ac770854702723baa030c0070a963b82003c00701aa0182003c0371c4600146608cbf000e08941e68ed4800f03f4003855d0552018600280e6800f00840038ed5013a351c769806300c23b82031c0371c460034031806d0a063b6c0af8ee4827744f41054061806e388c01e8aa908d63b8a003c0fd1dd6008401b8e23000a0a8c03080df000e3b84233810e80c30a8c01b8e2301ba11740308ee1021f103434a4061806e388c006800500c6018439d91670f6a050a07ec005055a039e6608cbf1a6102ae12d82ca813b0014392406f8a2e1502036c02104d63b64002806d000e3b84206806902723bac2a3800d028a050c32b84c121f618b42ac897880c734347678021000a01b40038ee1081a3b9c26484bd0fba43ec4bb40079c4609ac76c80c3001a001415682a9054e3bac76a8ed70a9208948bc86e90e7a3b842068817000e12d40a28d0c80c30014010826b1db204e477580df1dc211ac01183af1dc5008e2068cda8027001403591cb1dae1a8c382869b0e82017c01080df0e4a0adc15a8ed91dd63b7413582370bf6118c58e81c50716176a006cee112063b9c017806f1daa003415a865d00de3b5400682b5005e004a006c06f1daa00bc76e80ab001a09ac76c82a9002702742a2820a801b3b740878ee101ce018c76780ab0f56)) (q (ReplayFast.packedGroup 6 0x28f607783388df31be49144a3b892a26fa518c8b50b0d288e42b926c92ff13744bf48578cfe1a1c5cc47fda4c615721d0c7fd163e1ff41d08b4e8ffb215c1c287fd1669072e0e58254943b170434c45758aea2fba3b4c05b116913c63b484f0942312740aa80a88e671e04399924692cb25941b28a2894070bd4489406986f612c40348491091e078c0ee803493d3069c0a447b98f7206524e1c9c3140527760ee88b49397047401384b3095e016c6fe49c383b627b2058c37f016123ee234830a802f005c47d4923802e248a485c0171215126e00b849a8cf7005c33d46d5802e1b523dac0170f691e9e00b87a680df005c037469d802e1a72125c01704950cbe00b832e88c7005c23141ff802e07fa1c5c0170715270600b8ea0937f005c92f43ff802e0ffa190c01706410cc600b833084a7005c1294913802e244a331c0170cc504e600b8138807f005c01f41fb802e07ea4dec017254126de00b8bb89367005c8e149ad802e3472065c01701951bfe00b86fe92f3005c72842c9802e0b222abc0170aad25de00b92ac92a3005c95243e5802e0f924a7c0171bbd245600b8dee9203005c6bd4705802e1c1247ac01719f11fce00b87f2917f005c5ba48bb802e440206fc01701bd22e600b90fa806b005c01a48b5802e43e2457c5c701cd098e1318648910b18ec1be826a9077005c06d8b74868f05941a3482d8a3a3b0a40ec2631b29064e02a81928163171c058828c902f35cc0eb82bd04c7098c3c545678b02159c52145758aea29023eccc5909ed1f565f28bdf17e51ebe3198439802e10e2380c3c71711161e1e984ac81af005c08c92ae81ab03bc0a240d39a0a3bc2035c5bf0d3101a64a8830a80cf04744a8809c804f0474013809c80bb15ac3d740278c6212ba012d24b1f11005e3ea881d102e0cfc02e8f6901aa01ac0338017004a034c168841f0e0207bc54b87d9025e035c4168069004e22ec2c38dad1171009e6438026905b20740698817067e017444282c7057a20b423f883a81af035440e80d305a2009440b806b00ce107c38088ef002e07bc89282bf0fb22a5c19f805d110a3da401388b51fc622bc45f8dad057a035c45c48efa2661f8e31184ae81a703544778f6901a61f8c0608d3091df1f8c2e0881d00d6019c00b8025083e2a5c7b480d321fe06ca3f1c81d1ed203540358067002e009416a841f152e1f8c47790970ce923be40b806b00ce207406a82d5083e07941b788b39bee0da23f1c06b00ce207406a82d5083e1f5440b833f00ba221401285c50b8e2c1c09787e3116623bc48082c711ea161c03447e3903a009440b806b00ce035416a841f160e0cfc02e88850fc60b1c45c894f120344cc31184af13591f8e03380d5103a0b54035812f0faa01a42be856b0b02240435c891480d301a40338e9d029a3ec2263c33d0c62131a3eac885102e0cfc3ea847f0d121f8a4b3c4e90861254631884b0903b254440e495da1ae41642a590c88c2304243084957823a12ca4a8c6831109184630882ee91ef23dc7df494f8d0e2452454c37f0162171c14740d781ae035403485d10bea22a2013cf6900ce009c00b841b08f219d429c83f0928b04741be84b10c620c1a40bc665102e2212454cfb3213a12ec850421b843639a2451c5c101cd2216442867f115122164518665110a22a249fc4bd1f9924f61148e84913f23dc7de48858d02227c19f847f110924d602c9212926324c449a8c670b062fea49ac5770ad62fca498ca4914d615a4538492fa0660884749492ba266188429f4929841a249628d81bd0a79248e04a8b5c84c71bf413145858b0a4a047c38bf10b1629a22c2c58518064b2c53c45858b0a3e1c2be8a4887d70fbc1f585c322a1246e04580911e15245e56882bd17b5242e32b84c7222218a4318867a92132ed45ee84ff1779240e15e82c7159d23f6047808b01223cba47dd0f9096123e61c68b5e8cf719ec5ab48f791ee12f425c90c291ef431425d90ce8bc70adc104449b8936126401a43bb8776178a478c683189907c60de816d03e223b61bd830691d729e44fd82c3146d238e5e2927b17b1131688984c491bf16ec292824d0b5907d62cd81f506691e3e25c86c8874b0e943c789ca91bb019c02592e88dcb1b9450481d703b22a2a469c04f07e103b607680048cbb2b2c5678565158d17e632e85f891a3023c0458f2c8f6b17143da83f31bbd0a7615e81d7053912a61e384a9045d1cfe25b84b91f751c660ec87190ad647b220bc4cd22561cfc20b486186fe45ca42ec46f001d1c661a99130868f0dd438c834690b3312489b837490af1ff45b2484f80324b1241ec46f086120e634186871699205e34186871235205632b824518aa448c876480d828206ca405ce3b02aa3d9a3f3c20b1aae0aa414247b58f6a14ea2b6c80d0ada27740828af48fbb08f483a47c191f22bb23dacbb903ce150a3d8cd69114d0ad60b782b50d891e9e06792a50f4d1e965b0867f16c50e963c783a488c3023427584612499000e0be80028f1f1e3c3d289d28f57449c44a47a78cae464c0fd47a5871a27023d1c0e11b011e661bf81b3034e13223cac37f17d91e4e23f8d1a86eb0e141ba478f870e0e144e1478d8c9e1e16249878519711e1e317813a8f0b282c26244c3892632e450584c28eff2174430477993e632e222ec45d09f9) (ReplayFast.packedGroup 6 0x4132121c2431d02151c7444c179e86300a006c00d0b59300e2d685af013210e25fdce01229d24f649e90f71ce6087480b493da07624f47fe4bf780b215d25f9c05907dd00965f9821d00492fce7be814d1f5508861108fc4848715241214be9a4b20fba497c63b0ce916562ca90f48f470fbc45792588efb00c400f812284473b243d18f5e844308841114663925e198a111cbe904461df2497c3b503c20fba110c239044224bc837859520c92fc6119822d04423fe25f7cf95116d2fae523868114952e067e18b808efb1df4741430d80b2016c1864be99d8a3a4c2ca8ecc97cb212c75b4abb928e135455d4be39276135452e4bc3a15e3a925ded0ef21c216548414bb99896317427f8c82972b114c34c4b89948a0c1a2e6c5cd1b36174c2668c3e9703368460248b181ba4862417c305060e015c88647df97ee3002254c5650a1e12a23ebc9b712a220ba269c8b10fbe134c3eb49c199d227044de428d812e024c146470187861c025bfc6690ce92df63399168968f10844d041b783ba092a055c5ff03ca02ac0db90d907ce25da1eac3d511760f92573c47f10ad2b460f283dd01550d3e343834f259d137e5ca868117310d3e1a784df0cb22a4e511894588fe345a1a8c94506a122a60ec91ae869f0d3c549460b85da182c32f40b18a2a13b2030c8a900c202c24a2c94508520f5c16449eb851a426c14749d98cb211fc0e04115823604544db495583f22b9a498c66911450d465a3811d128a016c4ec434f8d0e162c1a7865906da42da1a7c34f06a120ee4f587d303ae2a0237fc67f17390d763128ad0865f17fc2e2853d0c5e450c37f417181b220ea07cc147029203e40b841af98720d740d7895481570dec6f0832f015618bc03e490781c2241a2b3c5671261118e015846287cb0f541f24a8588522a121eac51907a9246e046891a96f72dd48f742278cda19ac147822705192dd600d86df0cda19a4024804b0f710dc6325837083ff0dec0ff45ef806217ba5b9c64f0af50cc631d8330916f0b7c45b458d88ce1632483c045120d1dd60ce87748223103495e4047808e0442231c01d08c51426232850896e30aa496346bd82b61af2037c7b300dd0cbe2ff832e85930b245674b678cfe07aa5b0c5c30a792d768638eaf080e42fa547ca8f0866036c0958eb496b701641f84b59a416346a4c4c6330a1612ac79e43df87be12b226cc4d909be26225abc67f1327215c26f84d3132526fe31d848b18aa091408b89be969b10a40338aed01392d1e1be929c968705347e54b3b8cd235c424989be9667196425784ce9657074418091e10a650f7e1ef83cf148a2ca645a84ae84f709ec05b4b1d828e48e424884ae963705840c04b158b9a31a2589d0c31d5a434c8108f49219600f42a3918a96133ed40aa8e9e8b1719642c58d1a8be711b42f94b0787ba4822438cdc31b821ab242dc85b10e12c064a7813095f7047462a4af991e6106a57bd1410dd52bb61ef83cf12ed2b6e5ce838516cd289e5138aae95a318c42604acf86fa2614186811912ed2b2e1be80d712ee0c1a3aac1650ea922661828307053e22622f4c5e90ab923ee17088fa95271a1c33f8b328b1711fc2c547438e86110a542c11d21b2009c2578491117529865478c9494ab171c34c431d8a2a0c72488d0ad081a3a8a2c5ca670b16215a404c68317d51eae3418bc48dab1454010853b0abe081414543d587aa30622bacf9502450fce20d84ce876f03ec19b428b87ae0a2a18ec3e31831037e06f8d16835f146428d8a4480db188431786270c5a18dc09d80ef028a03640d7806c851714541f38a8481bf11fc06f41eb8d0e47546c940df94aa037c0f5847d0b7a0a2c32c81c1016a15d423b85bd051600841f988b514c2254466f87fb12224632145c01b07ce0a2c54941eb88fa196452a81c10172037c0f585748517298431b80210a7618b431386210da907ae23b85bd14c2008432a8deb2416145402d91410abe3edc1028601116a07ac54286eb064105d624584ca81bf196452a81c1076e11f42ba8a550b7a31641f986370cb2008432a8deb2416145489091270f56016c65290fd1f6e20244b68acb01be268c145845d0cda05d466f831d099e0d640bc8ea3215a103460b4acb94aa24463008fb6876f196452a81c1076e15d23dfc47712210ede31b80211bd6482c02d87bf00620f541db83b5228a376c198896d15151efe28a847d0f7d2a2e545807e81bf145454a865724ba16f4010847d18b2132c06f4a9d8a0e29ca3cbcf5d1d8e3f243cb8ff49537355c95485ac9533082c95491e880db146c105806c952b19542f482070ab51efe2de81310f7e14f2345c62f0d152a4e01085430a7a0f9c4db468b8c421a2a517c8bb0a32155a345c339066e24948fd45758cfe1a2a1b2c68715310d8e1b28363145d15ce019801f03dd159e2b985670ae615d2547c48d08ba03c427e413d8caa0cd419b8207027a384a4eec07d13b92a3631c8669091a18ca545c54f0dd52a1631c88b5137929a600e8a6894e719cc3024a6986f6078c18580510c791c1600f870494cf19fc3438a3894bf19fc51c4a558cfe1a1c51c85811791147e316851f148a12ba49bc4d309be24da522c11f1489293e060927c91c709141f692d68dab1b542584579948615e434388e2948b045c01a4a438d0a2b6a520c2050399))) (q (q (ReplayFast.packedGroup 6 0x30fa345c0a108423d622a9c50f0aa506de00e81b686870d0c45441cf8a42073a291c52311c904d68878b7b062a013400e82270cda18ac025830b0c52013c2588cf7026a199c12a8d4b1ab619a400f866b22b210dc6b18ccb087a2dd4695817d13ae09044e3413d85ce04f2230c5150d1506760ce84608a3f148428f4609950a272a2ffc4071bd9126e5b8833c8033006424d457f8062044c125444383b22a1a1adc3c70a650cbe221832e827704fc09d432f8cb2346c4ec832f02460d6a2a8c3f51e9d0cbe32c8d1b0aa20cbc583834f024620545ab45518cfe1544091858b0afe197c3db87090d0e2d8c57789731f72274a2a8c32f069e048c40a432f82460d6c197453f8cfe2eaa197c4dd0b16048c32c90db157a0cbc6c941158c5a045425844a58c5a189c3c343e787ce0f5c3eb42e594c2325465883b5151d046e00d811b0f71073e17281ce865f042c30484a50cbd072e18b83a107ea216a091c1cb065e048c5e581ca8247072c68b837b061619642ff81af0aa23f1c534834f024603d429f86b28bff072c68b837b061617142ff8fc70eaa00bc019846917021ed454791c723e61d2a3aac32d0c791d2e34c854f0e520a3a359c1cb06f60c2c68b85c51f8e1acc47d863d1346150a359c1cb0b8a0dec31b8ad1238e1ad433a453f9a86133a26cc6c71a35072e22181cb06fa19641a782df22860c2c0898d1703821b1c3838b011c0a126c4db41cb8396110e9058d16839719640e592091a35072e0e583db1bb6162c7e38d170e0e095433f868716ce289c79a41cb89b24b6431b84d9059614fc31386210c5a072c221867f0cb21a1c8b98abd10ae2d9c5ce8973144e0f040838f2b01763e0a26cc67f0b16110c7e38d170d6611f432c84d9077e47dc4fa868722e62af48aa914b173a1d545b146b389b2144c2bf865f0f6e1d5c23e865910ae1a1c55e8b9d241e2eda26cc4d912fe2f9a221c67f0cb22d64289844325ae0d3c16f851308862df408f81170a7e0b7c31089b718f203344088e148a271acc2898a38888719645ac834f07ba0f5c7e381af0b16110c36bc6570af5110e1df8443151e0efc221848d0afe3ad459981610cbe196436b4443932615fc32f87b70e9631143438b6708862e72289c6b30a251b5e8b987b70dae2d9c0c0482d8b6a20b24b5c68314f91ebe33387ae92730af4838490382260b7c31d81dd01ae244c1dd89f686c324e41b0896a91d7240c475449b819a025c06780d11c1631b2198c49b066131e60e489b7019e082a309c0970c25204e2dd881298db443c309c0210126184a399c2410e65184e009841f24050b3631d82cd25510d2e1a58612936326c452880a113f5240e4818bd9120631b23eac7d521b91cce3998d94936b44544da4c77809a208213dc05304f5192e05084212345154e32581f90ad6154c6b94c7196b6052c1854c6d85822ab2633c20d20c64a6a62ec07d06f60c140ee89769393078458049298b6e24a240ec81d13912c064db8b0096fb2df41854bf98b122fe260bc29f182d316e23c839e984f309c3dc4c098c76311a3eacb090fa92de65bc8c6c977b0fd45de49db956e302405089da929b09344a64c59877e12b2117c487045d262617b8988989b0f5c5224c4b81da3dc2624d1e3090128c608f8a311489137633f868709b918fe31f917b13e9311632c867f0d0e45548a58421173930fe12985ac835b18b40d6894b141613e20d6c1ad09f113764b984dd1755309e02a8c26987b4b5c55e4b5da3ba29822c3c48b0b0e291462a4b19870e0e2458c422f878e3e5c1174b139626434224ec49d029a02a2209c41316b91ba601986e8980718ec48983088827104c753840d2175104e20984051d512d463be8bf29367047c4d94b218d122e62585cb0b071a0e245a84b0b96160e1c5904b7996f2090456345a18872168404b8c02985f36fc24d84f8984f02dc3dc4c23a0fa407c12f8f44961f435c864840d1d611fd66118d9b184d16962a48547209d16862f684390b4a16840678c3e8dd3148c37443178fea0c5c1c68b0f16a9308e6188d2f185d17362e68c27099a30f42e88c44981b2f3c3418c7c961b19fc9354b099612303461147ab8d021eaa3fcc7f9251e0e1c1c48b0c981b0f041e28c0c96130f0c1e28c0882af20fc120887c82a7054c0ab8b08980b22d41ef44238d121a0c602415f8cce108a0a9cfbd1d5a054c853415782ae057c7254c4784d6346a486c90d12e11ba62da86e90b5530fe2918c03222e17d2472c42d11c92c562e58b149877020c8e3830a801b16e40064acf959e07740f18aca94774b5c28588e29027204c51d4c39a1b222ea616c5850b9d30a60f2832e96873e645a18ec897cb1aa420285ce8b2b43c42ca9086979718bc5e54be380b62fa2425c4eb1d89103e6cc884b081e2f92001d09f1fee421c8688f9900063d7a51dc6670a3a194c51d80348567003c15944ed8cce147427649438026105405444db92862adc26d8946978700c41f7476987d2213c346811d004e1da4257406d8a2a01b25c4c11d07d11ff62f087fd20e901ae03583ec905b17844164b818b7a146c2a04ad3978642da186c30d01320ed44bb4ac195822b4a4cbc991132e13fc4d74937926e2f8a3efcb810fbd25de4bb8b889833306482381551f4930660af81531f55152e60c85490a9642c260cd0430a8e) (ReplayFast.packedGroup 6 0x18ec62981cf0e0a2912026c04b0caa281416f863b0a520cfc333851d0df2081c102804d19aa25fc06b83bb0bd622fa026c04b0cce0cfc502863b05be195428e86f9040a0134059831106f62fba059c977009619544168d1a809b18ec333851d0c660cfc45a8491023e300c259404b940a0b7c4bb863b0a2614a419f804d00964814472837d19aa04640e88103016602dc0ee863f01b6297c68d86ad026a173a06dca7d14ea298c52b8681090e29e4253847d14a102de32b8a0505be25dc31d85130a520cfc0e1816d066a25ac52f89a7046a036c4af847d221e02da06dc5290b1e0a6c241838f130102ce50280b300970cfc502804d0cae0b7c31d852901b6086c0ff88990cda012c2b989b5101a1b148a38c8c809714a42898977140a070c19f82df1132195c025896a83872a440e1421b8dae013206dc04d0cae281416f8529067e08841398899140a0b7c026865704e60cfc29482210faa036c025829f024a086c00e823306720cd40a0895f04a629ca10dc1f108720ce421683348097144c4bb894703ae281416f833f18a611a411985e5066a012c4af821a84e718ec62a8117091609143d7422185be0dec2dd81ff12b601f413984ec81b725dc289896a809b25dc502863b0a2614a419f804d240a0df466a89d70206187c06d833b1a360a6c4b589a70442260211ac98706be2ea2110cabd08ea205206dca05009a02ce1be8977181101364bb8513009a036c19d89770a26281408182df0c760cfc059837b12b6077406a861f1a361704498829b0d3230744b589a713020e3c55e40b392ee144c50282df0c7614a419f81c30166256c02b829f0ae648f40b68f432452187c14d896b134e08d48da889d08660882059c5290a2625dc50281c3067e0c0c4b580b313ae1df423486230466179400d845c84674aa410582a914e502ce4a3896b134e075c18181c3023e48f4059847d1cea3c744c08233014220720e1c8eb05ae294a06dc9770a260cec333804d140a0b7c4bb863b0a260cfc0e1837b0b76256c0f181dd01aa188454d87d505361a64498882f0efa0ccc359910f073a036c21887ad1a4e20844b547d592ee346a0e1ca0512ee18ec623851312ee01345028529067e19cc181896b038626dc23486211536179402582a28bcb144c4bb894703ae281419f87bf01de0ccc4af910f0435070e2898977140a0134181896b0ce60cfc91e81c30546144c4bb8a05060648f44a3896b03ae080c73a823305a240620e1c117023e10e454d82a2809b281416f89770a2614a419f8309060e0c440e886730cda251c14f8573067601342f28d1b038626dc311845d88fa251c4d38d970f121d444c0916308ba2af48aa9173078e2d1a399c47d24b5179653e8a7114ea28942e98732867726e452f8a3c809b144c4bb833f140a0c4416f83090a520a7c183867312d601344db86210fc61f5400e81bd182e17948b8833a8fab07bc02d847d08fe133c3ea433b8676069c19947e385ae1f8c00e81bd221e20823f1c1ef153631da026ca0505be0cfc184852906220c1c3368673009a070e53b81c3037a1f8c9734a77853e07bc02d84b10c462a64914404d867e0b5c026801d037a443c11a404d83de016c02684b1104218b454d496b92d628da4c0c98106be2e6a52fc56b14bd251e4a389fa94c3256c16f83350672257c54e49a797aa0d7c4d34a5f979e0d7c4d24947955a0d7c4a349ab97b229e41af89aa94a717b452945878caa161a529c5f9214502de05b86ea946b0b5c4758a34947b1a0c51b4a3b8d062c342c18a36946b161480c49b994fa15ac63e410b956e042c4dc4a0592ee0d624fcc6551059274e4e989f794f61a0c51a49d983b2075c54149d785be26dc188837b01aa07744ad49d38d021a2451c49cb8d0229624e3c2c7057a2a1a221c9c7088627e24e3c1d703b628124dbc2df12fe050c18489a9853e264e91491471a6a0cdc06c814492ff0b7c4728cd50232044c0b6922892ef19448cd48e585be26120a1c46901ab03548fd8a3d2451035619b833502860352076c00501da09847c048a9a02208cc737421b97e2086c73242e785ce301a21bcf37086d20ee0908c92894f3c4c253481594a62ed23fecc15078e30ca3dfc2df1352314a2c3d1a901de48a2291c529107509ce0ee837b04e625da198c66906610c363d384cb0739046e056811a82eb17041bd895b03ba0c440ba92d70d32161c394830d00fe460c8c643bb8cce16ec1dd8a7683ff195c1bd82df060a0774188877d105e07fc8a3833887170e2c6f2445ba56e265419a442d8d661efa1e9c0d901b617da139c52307a610b4139845a8faf1ff42b347b988fa345a3adcacd0eb51d5630f8d388bff17fc6fc474b8066401a2d0d0c70a9a415a276c6670916191c29282df09da195c31d8c55048a28ec08b847f0b411116197844506c9049e27f81268a2719fc28944458cfe144c22244a7878e129a222c4450d0e1bfa222c34f01be19643a58755088a452c6c6878b0dfa19645338d931a3619fc343834f05be2d8c3dc837b1262228c1859155247a059495f47b98cfe1a1c5b38a27155e1ed60eb8266888b196453387551a3619fc343834f01be199c4518b67155e075c2224787814237723aac65907862a4a3a5c687069e037c52f867f15de076433f865916c6346c2aa83c315cd1ace2da80d90562)) (q (ReplayFast.packedGroup 6 0x12e026804a80a3381404b881b114e247c43e883f00a20e1c49c40638042026404b890f120a235c5de88bc80a3055c487404b867e281416f80630cae012c31486270cda4b444ad8057016e07841c5404b80a2018c502833f009614542ab81fc80a30cfc5028063009601b40f1865705be014433386270cda07d44ad805703c2443c06a80db027e04c206dc04b067e28140f1806300da014416f86570cce07d4336895b00ae443c06a8cbd03c2036c0e088b7189a26ca06ac2d70cce17b434786910d6e03541d185d522a61baa06ac667144e2a9c2e891be80a30cfc502804b03c6018c32b80bb12b6014433987071532298205dc06d00ae02ea028c33f140a018c02581e305ae01b431d895b11ca048c33980d5128e23ac08c835708d204fc165854104aa17e42f6813b203641e4028825f1e81046632b854301b60f941f3870281ab0cfc0318657226902ee0f0813b0aad01b616f863b06120c1c0f081e90cda04ec33d404b80c6195c025833f226a06b2031ca05067e018c03680b703c637ac05d85e725ba257c3d08af68177018c32a80b70a2a281416f863b00da482c6f581e1152a0cfc4899171028102de0258a05199a06b2036c33f00c6195489a8d1a80c70cfc502806311ca0b7c66a81131326194402b81c300da27240e0406d940a018c19f88e505be335408989930ca2346a031c06308fe1f52031c33f140a073c0f1806d016e018c06f91990cfe1a1c09a4063839e2814036833f03c625dc05b80632332133c041894703f607fc4c04063940a073c036806303c225dc6268513067e078416f80d50c3e0c0c0f180bb0b7a1a6205dc2d711d626ac39281f114a502de19f8a05039e018c03681e10606170c16f875501a901b60318a05039e01b419f80b705be30840a1406d80c60cfc50281cf035e25dc4ad8673017601b4804854081770cfc0f180bb0246047c4a3910903f626040ff81eb06be0af44be89af13222694493896107ea0e1c050811912be3d1a0f5c1eb12e213545da41ff83fe0d7c4be8991134a249c1fa80a11e9d07fe0f58971179e3aec5da41fb949229c452e89b1126e154205bc95b0ce60f7405b41af940a073c0318977035e0cfc4ad86730246078c036854107b611f40fd4135826a2f42031c9771a3611fc2898a0505be0cfc1848083121a018c44191e3076507ee26782d711d626ac84f81f197f225aa0f5c965172d078e1bd81e512b5073e50281c380960cfc0ba81ad835a29ac4cf835f178d06b61b1836082eb0b7c31d865113ae05d406a8117132648a44ad81c90ce619b42d4863282eb0b7c1848311135104fe1f083d1027e253a08ac3dd022a14ea09dc6370c5a189c28c865712a204ec01a413f827e05d43d3820a82eb195c1734141876e18ca09ac68710ae07ac5db83f51ea504963408a6c8233404c11682151d3240e40b48d571e72097c83940db803600c409f8497061a07ea05bc06d0a8102ce2e88c6e8097012c026c51312ee2062025ca0505be25dc31d85130a520cfc0258655009a02cc90288e519aa044c08c83ff167602dc56781dd1026125492a84cb08b60e6c4b6868f0bae036c10383350572158a06dc39d117e01fc2ea842b076a2dac7108bdf0d5102de66a83ff0232239432a82df02da46a419a8141073a0ae48ad40b3809a012c50289770a520cfc05980b706f635fc45b40b786f6256c0ee81e306220b7c4df8c05247a05d461640b3809a012c32a8a0505be25dc31d85130a520cfc05988990ce619b492a8947016e074409280db12d604d4029805b0f0a08d44d3915913020f1c324878922e645543a88b46826b0b7c0f8880d2351036e502833f0a520b7c44c866d0a3a191c4068c8d056a45c205bc51312ee281419f852905be012c02680b31132251c31d866d24aa19cc6298103026a02dc02880590ef225ac8ac89a703ae08d406d848722a902de19f804b0caa281416f804d016604d40fa80b6826b0cfc2948a05009601340598c5308d2144c4bb82df1132251c31d866d24aa195428e88dd17ee25ac40681d7046a32340e1895f13020f1c45440b38caa15ea026c04b0caa28144bb85130a520cfc02680b3240a239466a8113023225fc0e881dd02060cc44b68c1d026a269c06d8479120611f461640db81b608d209ac93b14ba29d452b8a6309a2493c92b83c514a211e452440b38096195450282df067e02cc188837b0b0e081c09a882f22e20cda09aca0501660cfc1bd895b05be012c188896d12ee144c31d8c5d0e0a441435a86b1102a12ec33040b392ee144c502804d0096195416f863b0a520cfc4a380b3113219cc336896b134e075c11a8135053e15cc9148007040e05b44b68053039e06b40ff89810c921e243c5881522e61d7437e8dcf0f0e25c20ffc47d0be615620e7c235134e45644c083f3078e493c8aa41358a2625dc502852912d608d44a381d7134e0cfc32a82df113207d433686730c76314c08185870efa081c05b805100b204d40d686330906036c0e1c47d08f228d209ac235134e30748ac80db894e260205bca05067e314c29482df113219b42898977128e195431d87bf0aea03bc4a5895f221e47c44b580a90472004a059c04b140a0b7c294833f016644ec4ad8587023e05b2059c04d0096195450282df0c7614a419f866d03ea02cc181829f2452001c25940b385be) (ReplayFast.packedGroup 6 0x4a0c544402d94d62b5c563401f803e00b488482530316066c03f854f116200fc33586048337007c0188033038d062e0c581f704a6007c88480310066066c2a781c792f22f94358419b803e44240c586910d6e19e4313861f0ac6071c2e7418b803e44243348667006200cc6a986e321c6082434786910762175403f80d901ba0adc90e8979227e10d435b86b10d52175c21d806508ce2c5c0cd818b0bf9094e00f910907320e842ea424f8d122b7a124c367001908fe1c682dc847320245c54233857a08ca116c64d199a08b211ac655198d08ce0ea8340845b003489a4225896e12f47e542218d062fd210fc7ab18e5086e0c8838083bf079c0ef8034842b0da4328836e83ff1884317849b1295003e2de846b1df2145c392800f08fe165c34b80cb1d6907d682f84b91f5104468548e9f214a422481f90ab08ca04420f8d2ab03e208dc112903683e33a5c10f8e7e83d70df41bd91a483d30194048845f23d5073e32b84c68397012c1a58348838f17ec2a4821f14dd070e29187d315ca075455241af8c5619b418541ad992a12bc2598491184d05c60ee807d1651055e17690da829327644e14147873201fa0a1c1db10fd04460728295022104fe46d8146826b036416a41318e7e23da097c27d05ad046650d8a18817302e4089d023212208a475740b981723a5c118900e817308ac11b8e6c801b0db435c800c816f037416a40178846137a006c00d0c5619b461d83990baa072c358400d801a005c1898301003201860678e05047e0b5200bc425001b018417e836d001a005c05b92491146496a05bc0610602020c20789e907420e6405b40618226009c0898061238e021c259406182260db4477800d08fa005c0308113081e1a34451863b05fe09ac301820d083e02e458e8b5d04aa13ec08c8e0124462f5a08cc4d5142227c2089c08500c2003400b847d07d20e64209885b0ff20c5c3bf83f5078a15a420b40b78bb2019e05b892c80c30184451800c80c3018400b800d00ce035623e83e880cf019c09a40b79016056c0a88e4a80cf0184006801706da0bfc03392491711019e03082ff002e0db400692490d1a08340128087234a107a030c01700c2019c08c4061801a02dc259802501aa19cc976808500c1035605b811306d902de01282ff06da471c06a88fb041a018644182d1100224f2012ca290d06292a006c01706da0034012806100b60c0405b88ef17d102de31d809f0ed101860068017004a0db41be811306fa18ec17b811d07fa0fa42298754804b003400b80610106103c006802502e20522012c00d002e018418080b706da418c5f580830a0209f4012897a816f005c00680610602020c14f897b028e418c16b802505ae02da012c12f01b600940a8815b1c8e087c7224025804a3a1410f8e9a81b72d0c0a8815b1ca5018603080a9810a103a030c08500ce0df41b680a900c20c2c1d08399038e1db445785ed0fbe430410b83cc80c30214054806706da063c030926321320a12030c0610eda17b43ef821707420e641e690c0815325ec16b837d01520c2c17181c7028e107c05bc0b713d902a605485a6816f291c5078a29147e0abc161923081530b5c0c783a10732231c5f5841f24c6004c0548c231a9e4012006c0170c76003405b82fd00b60bd406d83e917d21ef42e3875481b702dc00b877b026902de00b80db016e00340438131026a0fa423188af027d050600d8bc2827f083416b841f1106093c16b89a30026452209ac8ef06d904c631d82ff23c619d4229848081b7003400b8beb01b60fa4098805b0f4504c65a883e9010e118c106841f05ae4854922837b042e0c2c3ef862f186e0b5206dc01706da036c3bd88ee81b70db4477801717d60034043863b05fe036c52a92890d1a17b43ef820d042d036e006808705ae220c06d40b7816e1624152858318c902de15282af14dd003600b80b706da04c48998621001a22bc624400d81060a7c0a3840f12f6478c44185f51a4a0e641d08c49001a1f7c7c98fc1029a3ac2098c4b3023302142078801026902de18082ff016e04648e3840f026104d61cc83a121a242f48108d4f1d5904c6234820d115e471c394888302620b5414741319106478c2fa85bb0fbe085c5f5411981aa0db205bc30106da02dc06ad0b9095902de16b91c708d2083420780d4802f0db400b85bd19420bf42de892e815718ec4c44017816e02ac00b836d023214e4280411986fa044e93a830a816f02ac54280170602044c61483e51f8e021c16b8463041a107c12a80b702621e8409a40b787320b5c2f687df074227b4812907f04b6424a055c0ab002e18ec08c82fd0b6e145c05b8b7f023f478c15941199f8e02ae00b8119023e0dec0f285c5015623ec4d189ea823f005c08f813b85fa14e4497411f86da005c08c88ef05ae17b40438399023e268c4798463041a095420f81311c021e445894131873217b460d813114362c3a09ac2d723fe083412a893d1c024522098c5cd1835047e1cc85ed0fbe0e8481290d31f26424c758822902b624ca08cc01705fe18ec08c80b7201104661f18c4881b7083c06ac41f17d5005e1b68017225a04c200bc1190106103c39285ed01aa04640f481e1002e1f7c1cc80da8233035412440db8742200486940d5860224ac1b640b78b8619d2036c63b1405013682184652091)))) (q (q (q (ReplayFast.packedGroup 6 0x16f4650801a80c73be43ec401b8036018c1b740a5a3c617da031c0a503d64a1a00dc1cb014a482c03d85bd0c6e11f423f84770c020cbc77c853d02c618b4310851b0982070403188830fe60ecc0ff82110035029e31b85bd16fe11f423b81c6814b16f4302920b014711fc03d81c1033501ee23e8fc70c6e09ac00786cc807f0c3c3cb899701be427c8788f5f0446439c14b80e3007d01de53f89ff13ce076c50940758dca29b456481d515f901ae1b7833480cb041c117405fa472489407c405383960cfc332404fa36a49f4480404d81ca06e401e86f0809301ac8dd4045a5da3ffa01dc03b0d0a00ec521836f06b2011422181ed203901162bc803b85ae23ac0f6802d06b2190201cc37d0401006e606874925a642aa00ac01b208a01147bc80392086117c024804d009e05ec00a91412082411c25984a119fa260c39a904b1abe45bc4c387a901be0b1200ad0431cfa096c0228f790076013c0bd804d0036411482183af00ca024401c8d751aee017c8dc80c31e3e1cf48b781870d4a3f5c03d8d3b01d6039400a810d206a074c3cd8ffb00a609fa027d11300910136821825f208d01267d290432092068482384bb008a3de400d9045007203a4365873d014a46e2008c40b097601dc008869a807f1a7c0f4401b809e3c7c01f80490036112c05a401ba092411c82184b7009a01147bc801b1fae03ac0278f1f007205ec0779041017e113c3ba84e9209621742a5855d131900fe824801b1fae013c78f9047083a39f401f80e5206a112c13d9043081601d40bd80f080eb12dc0228f790072268c22290410942067439d401b834a013c78f844b00ea02d400d817280eb013c0c38f1e809f013c20e80752091013e022804f01464102027d043208e029c02780f71f49013e82380451ef200e40d391090036013c0a290411916200a053d043208e01147bc80390802028c820904b094203dc7d29049096e1cec39a873922de1b9c05384e51fae037c50f40f7a08601147bc90490e82446c39d40759cfa038401fd045208e01147bc8e7d007200fc23c84470966410420884a112e900fe82380451ef239f401d8039007e01d434d91890d821dcc3a08fa5025203dc8204129a08e39f488184e9013201147bc803b0072412c821804d096e1634282904d0346141c81f403f90420a8c13d90431e3e00fc0948fd681ef1cec82140bf808a315402a844f076a0fc46ba8d77089e29342e287990ce9028e1da804f08323af2020c4e9220500fe2358099008a3de402081a512460a4409680bf0346068481f8fa5056200fc3f980f7205640d412e8139014605ec0b94139a056411c02286ab0d4e479c376873b20820ed488188f3088e32542c991b70372052c7fd412da08e022c2358099008a04b407080e31cfa40d409c89010fe6413481f867d0a1241041da910311e6111c64a91b711a504b625b846500ca47ac92691e709d21cec8819040825301147bc817d208e03c60228f7901d6119401c84b70eea13a4881904101df1cec90b87a8808b410c0228129093e41041d59047080600e41e49048808b01146bb819101e23c7c8f8812d1f4a03bc457826c825b064482381292082100c25d812d08f208e2096c12d09910646022832d1e3e03c60c88fa5009a03c20c8d04702524104201804500723dac73e87670d36462413e40f1808a411c0949041080600e425d87c30e72446437786c91fae03c482481a10a0a13a40bb4129a08e011401c904313463c7c0949045228239f412f81908253410c82391411cfa102c8a08e7d076a111c4798099008a268c78f904300b2411c01c87670d361a8436086e70332127c1f88fc7025203bc0788fa51fae12ec3644129917604a20ccd04700724ad42718fa5096a4412022c045031e3c7a022d23d1cfa0114820817b030a3f5c0cc8fa5220a12d465c80392206411c82281912085066601c81992092411c3c786c3231e4b0427484eb22064112022d04702f60a147d28293008a00e42088273120e10ec822846b246e441432b831b09810a4e3bb8e7c850b0a1425d9042850b0a1439c827d20850a1601c91190d9206147eb427d8e764122139c76701c223a209bcbaf0ad62eb2008d1890d820fdc008813684bf12dc824419d8c2e13920c8c40b00bd0296204904a80bf0e4c3b3403984e639f460c81a7208e056c7bc80ef246e27cc7eb805f220a195c12f8f1f01c235d46bb9049036615ec01c88e505f62bfc8c28811206a28bc34e8d11209a410414c86d1208500e66bb82731cfa3064823815b1ef2441491b8657034e03bc0d981911aea15ec0bd89f3197241247eb825f1e3e00e4070906d0ec24104052904508920e7a02fc2731cfa3064823815b1ef203bc0d389e1050a40d41398e7d1832069c239827d11ea40ac1499049208e056c7bc9105096a48dc12f8f1f01c2017c6ba8d771fae32e40ce90450bde316a142d18504fb09cc73e8c19208e056c7bc9105250a48da139c085208e4504820923d1ef2128482484012096410c25b873b0e721b9c32d84e084bf0c5473e90471832056c7308f7884b710348254253924a178a11dc23b1ae50826704913e80d3047403441c784d61d1c33a4115822a07020cdc3d3036504c6098889e814b0eb421e839724a60292076c49d01da312a0c5c8e1233a214a085c10b151100b6966802d15ae) (ReplayFast.packedGroup 6 0x1404f8f9f0d5e1d144ca837f00220374217825701d60682008c08b08660ef48ae88970022011c02780d31df9013e04584b9097a3d3a023c88d0d122352008cf271ec615347a840099c1242141cd40058122022c04786690dea0014668810d19c5001691d86f48003022c04780010dea48fc91d8cd0800318d40bd818d0a020df40008047009e16e4054800508a205a422c80af1eb60042002c37d02f6022c0028085001102a60df825505c20c2a004c8fd1a520022027c18d0a0218240e280a9038e0fa2023c001031a0df428086b908f204b40239207031e061c048808b011e00148a081511e5e38c46ab804f02b63c8c79d821d0f8d063e1da9163226616dc3128c7082a30244045808f1eaa3cc41da85a322c5011e0c686b908f204b444b840106fa0004195850105d205ec045808f031e06540028a1f008e054479885a30da623fc7928f610a9a3d3a0a8c08b011e074c7958ef70b461b4c0a88f210f8e07e43e641d38942222c34188cc808f02440458f4b1eaa3bec0a88046801302f4004808b011e38a479886bd1e55063e0bd80bd0012023404792e1030e00442208f6d1fca3f8435e8e58802302f4004808d01223fcc72f8f6f0d7a3fb2000c18d0a020044000818f089a061448d41c78a720afc1248c9e8023061400841c5910e1a0c4604011831a00440428501011a022c04781c51e02246c7838e250b461b4c0278eff1e123c0c203821d00490716394818d0022021428085bf242a063c0c2808d01163c347838e251e0610440b9401188f20006666923d0e52061405e800101920314046808b1e1a389491b8eed02aa0044784418d86f20634239808908fe0fec31a808d0116023c3cd8189117e3c3c780891b05620a9c3a28f051e063c4433e884112320b0c455418d831a211442488230116071442686b9112e143c2b4829d0fed0716007868910a106360c681a083831a0c420418d838e014c046808b011e06340e0888b106221ac4618b490e3a076c0ea83cb16de074a0e0c21b18a906360e280530382079c0ef818d10da135443441e7811a024441988271186053c38f81030eca325441a84f3108106360ef86b910d221b4046808b112e0fd47a7818d1fdd077e046808b011e230c5a4871d03b607541e581d316de1ffa0e9c9f7001e203a0e3c1c7108a1a0c42a41c7838a014c084814f10ca1a0c44041c58116023c3e887c90f9e230c38e83cb0f3e2dbc3f0800f0fc90706046808f11161f6c418886b06aa2d240ea8806821b421408641b98dbe1bd20d0c37907f5054e045808f0f69053e61a88c2828f25b45a14029805200c462e829e81ef1244246848f034a03dc01a411f823a0df40d640fd81be012c32f860b0c0e369a079c6390f32054c96b8c55048a06842e280fd07ae003c0a386670a2e053c07986530986047a0a7c7b30b8a077c4a68034828f06843cc86d701fa4b5c2ee91f3028e053a0d0c1a125ae111c36b81a10f32051c52a41a198aa068496b91d91a361b5c3cc81471439054e62a81b90342471c15f86d706da0d3c94c83990e9248dc0a941b98d76122c30f84c0836b498414741a1836a06843cc81b7943a346a0dac1a90dae48aa0d4cafb084a06a40ee848b07bd06a63cc81a90dae343a0d4c35d0609069601985bb0a4a06920d3c09703390696126819c83431b5c33383d90cd24b5c8f981468107159c04185ce833b16b441e85b08337199c6ab82cd0b5d06662218ac4812b003c68d40938042024c04b8095038a375c4144197a4c642641434191862a25b4147418b83b2436a0bfc8b30cc905f63418bae82f319fc343897309ae2eda0bac2ef15d105367d7814d1d35011e250804709ce1c9c35f4173804a49cc160922082df07e409c416395d2162c6ca4069885201a20a5c095012e024c4088e05000505164ac868312c504f6287834303b215ac6d341398ad60af40eb823a802b319c00a412d823a23ba094c10311dd048615f824882371a244fb411186ce05d205dc0bb0a2a155a026c22900990436334820881f30d4c11940f786fe046a066c621019903c6014857e81df148452040eb805606da074c04b0689038e32a86d4819b186425240c38802136a05fc05b0cc5007e1cc86670cd2007c46740b58fae1612053c221171d029634092728147178428e8dd880f7245c53d406385820b0c51c403f801e120201bccb71bfe101c6f8401ba29645b42109154801f02d403d85bd08fa11fc77c8063006e003c01f869d03820e0c00d8281016a074403d80a306f60bac052868710c2062c43e40a590ce1fb4448919d108d028e4568021107e1fbc48788c90d16238201fc5bd08fa01ec77c8037001e006c302827912bd00de2de86370cea029c0d481630c09003e00d847f010602fc2de807b08fa018c05a803704f2181401f8271001d00fe1bd834f04a62184410893b142e289451b8a0714c604140bf400f8c6e11f4007807f006e1ab40d981a7032e03342de801b04f2181444187990f2a0dec0f3805308fe020c05f807b00c611dc14080b502de1184052813d137a14ec09083d702f2133c8468ea3214e000c11b803e806f014c00d847f010602fc05a85bd018606cc1c081a705f20c0c0bc81eb0c0a028c0da8253006e0442061c0b5038102fe05a801b05fa0dba031c6a300c502d615f847f0cca44cc12482148037)) (q (ReplayFast.packedGroup 6 0x41a432290d121ce3b247e5902721e20a8427d8071033e38f422f915e80a3048c7e386c7181a17b42fc800b21e900fe5a88b612011006600c80611b1d00d631d809d006a0064301816a806b268c043863b1462111433a91e310ea043c20f81fa805700ac01980c909b22e548eb40318006001c16f863b064e00c4105802b0066072406484ab151a18cc881807e8063355c0038003064e0164043800506ce0b7c31d80cf01b20374154820325ba242c28580d7148a00d44d1812b17e6133c04680f50fce13f40918e0115822f5a001c00500621324001403185be0c2c1be86730a7a188428d833d1106082a001c087000a0b7c185837d13460dec33981af000e0d9c2b38031067a355c01f862d00a22a34248817719e6004c0018179157501466ab8567010e0fa423184cf088e4aa454d8b4321ce16544c7403f8c76142c31984af227a149c1f48447033500c61b38623064e12bc2678b430c8a13ea002c00706ce0c0400286230062346c23e84af07d100c629c8007000a187c01f4005800e0d9c04382df0c7600c402885370a720794036831f00de18cc38a800512be1812037c63b00a2001c29c82fd252901b604380070062014403781e10a6e0bf402d830105be18ec19e8d35019e037496e863300da0a2407f8455032a220a037c53903c214dc02d82df07ae01bc19e8d35019e037445a832080df0784180836705be18ec408831f187222d408086330dbe045400240518c760b7c018800706ce020c688805b0a160fb417e8b948063016c04382df0c7600c4028814107d21ef405f845515150146018800706020b7c028817100b603bc0f7405180b600ac04c8811109e07bc03f88ae8063001c17e830106ce0b7c29b81e10a7207940e68559063e00c4546831d10ba01fc66f828b0162038c037805109a6052a018c537039a081c2ac85390062025c04c80d1001e2092018c0070a6e073418f855903c20b7c31d8031122602fc03f4031800e14dc0e6831f0062033403f846f0ff5033609d8006807f0bf44974007810e0b7c0258693007e19548d48337040a204405d8cbd000d02ee31d850b0612261402c8a450aea00d428a8140800f081432a804b010e1a4c16f863b000e03340a080bb099e244485b40cd85be0a2c014403f85be012c06683370666194409c805b1a6a06f406780dd025a05b401f80311596220a09cc0871842053a066ccbd019a021c025813903fa053e2b38ad28273016c025881102ce04b409c81e1007e00c4565886e82732f8c902886e825b021c349810f01cd00fe1ea803e821b147c702861281a700e40d940c9805e00748ff83d507dd002e2b785770016159a063ca6712d503164a180c2817b418c0cb40af91f22f6a056c683012102a639b804e813f06ec630817f012306ec6308ccd012206ec35c8c6081230244561837b177e027c931906321320a1c2e09264813f299459e8c5703f22efc5bb8399070a1a2462f90570ad602a2048cb3d14ca027c5df81bb18c2024435c8c5703f204e4054c00f18a1027e1a6899880fb01f445a4091a4ce2efa047c3f9060207ca046c4471e79022e7438ebf0a9a3b32044c4e90352022423f8bb90d122422044c16506f634fc0db404f8ad64592023d2350c91004657989bb01422a22004ce91082a103484040058cce187c31385cf03ee162c2ad85f90d6d00060008687000219fc455400180022014450800900021ffc002882b001e1ae4449889702a648cc6b94001800a07040008683103d0006045808f057a099400086fb0dba32d2005c00f13ed000600087eb0d061fc2002c01100020234048808b000a239c3f8800b119a121c278400b8012001400087f10022239c046809101162dcc46c848909e10016002800f0d06201445040058022013c023800b01121a0c04680910116224c002809e8113002431a9289011a024427987710e420dec341884511862192005c5bb001200040dc808d01221a0c1fd87990016223438f876509e5011e0468091008e1e743b28089164e13cc341809f8012222c5b9888c81130044027c683111d011e0048091011e011c2cf86b9112d004602780111101013e00880010fe2004445580090c6a00040dc804f192a040c044885506f622bc94482e4811302340a788590096218a027c01100120004466878d11b2013c38d87591b9e1fa2027c009002222ac04688c306ea21546668862802300442dd80010372023404586830fd6039c432884511861c7c36e8b691116060c64a40118022011e341889a802320140088047009e0234047887b06ee2282027c08d011e013c1bb89311089013e4988842808f0044461868310c90046048808f0e3a1d3c2cf88970d720022005c0010372219444488c3115e2112000c00100132294341891c800b2c9c1e38c9680030234048808f00021db41bf800507f6002413b88cb0eda001431a809f24361db40028635050602b41bf80890362477c0c38c2f0066092c0d040098c6a1db4002809f0d5e022c04780090e2e23f4468800b09ea3e7c79981ab1de612f4023400ba43623f2004c0090122022c1bf876d000a0fec13a8f1904de3cec7aa8f57036226b47a684b700162654791400b8122022c7a680bd0192031406382131442002a004c0090eda18d4002809f2436458c24c84f880131db400484f51f3e06ac4f9876d0c6a) (ReplayFast.packedGroup 6 0xde01b80831d66329a041c405081a328a03fc55f152101d60ed899c80d701fc035807501820aac16a407f80d618ec31a835906d6370403bc34f0e9101d603f863b0c6a0dac1ac863703da35440e1807724fe01d41c48dc080ff293c09a406b8c2a187431a863b00fe0aac154806a80ff0b5406082d0806300c42e985cb18e501966318b1518c900c60598c6a804b1d241cc836d10e1005e5ee868108fe2f62002ca23004a357c00b8005045a020a012c0170242288a00bc017004a001403f4025800a2ff4511864d004a49dc51140259bee288a00bc6b914450016002800f002d00162a280a70a1e0014001802500a615ac01883a100ca1a0c58f8b4f06e208fc506871301161e0c6b98a9e80cb00c45cc847d084500c60538005004a15ac02980030a1e15140188a2301262f845cc8b35084605bc0fc8ab306f624c405e809f0bb2021433c8501143a27540328be68127029c00280250ad6014c001850f0a8a1a043419273170e2c7c0fc809319861e04388823f169d024e01280030062288c0eb8a9f06f624c404280bd171a176433c8a1d0a0200a403289cc800b029c3e280930d0600140128053009e1e2c3879241169d001600287c481271f145cc80a7004a1c645b24005800a029a046c0530e19022e33388ae81072ff403fc683172101ee89986650c9e0922018c07b00fe108c0128031014e01fc939857d02e60b5c0418adf00060e841cc909080ff009401880a7010619cc3358a23249216d40458adf153e2e645c38b93169e33340eb807f04822c7c6898dcb06e5022e6c385b501161a0c600408b804a00c40538083011602343418b64811b288c341881717fa0afc116408b8d062bc2018c673144619ac8fa92730b6e0b5c0b9808b00060e841cc80310bda3f0c849408b849e020e0458b990ce6288c3358083014e47d4052408b8ce6288c3358083014e47d4211408380f6020c5598b99011649cc2da8c01004a03e45b2408b9642020e0418683170e16fc052408385d201ec511814900a61a0493985b50d062e4c03f8d1323561e243c581030eba1c3c2ec861111de00a203fc5b51726144451183bf0e022dcc11c86b9196228340938b8c80f719cc511866b131601ec2118b9880f719cc511866b13160292038c689005101be87890f309d63fda036ca7d03ae31d2031c2430115018625b893e80a304c401c803512b901263418a5880330064500403f8d022f4201cc17d188500d62d285a08063193415f822d24ed00a65d38a2b001e2e8c0188ba900520764570847f005500a60188ba9006a2c8c00487b70f06003c5d180290e622e9201ac03117520c3c1a74031801e2e8c0148ba5145615ac01885c1057e2e7c0bf893102222eac5d08b2325da13fc0fc906a8063014c0078ba3154200c45708029174a28ac6b9878b0e1e4aec5a94031801e2a845d18029174a28ac5d580531ae61e04388847f00062c8c11f8b528057000c1a740298d7214fc5d4401992aa2b52005c00f1a2d002606f804b00161a1c33f80088017002c36b84dc80171a1c33f8d17001e2f2432c800b002711fc0014009976e00244b9400ba1b645f407e40098c86135c32f400180020c62003c07b00c62abc16389fc800b07640124003800633345114003810a103c0018087000e19540028009064a43f2004c5150caa0b7c31d804b0d26337c28580fb00120c2466a84251175002616f863b0a16078c02584ab17ee0b244088e05012500160038655010e0b7c31d804b01de00243498ad3004202ec0028c0300523442004c00700060c942ae81cd0772189c009823501de195404382df0c020024005841f0b3a1e8408680c517f5004e00382351a35001e0038ccd1a35001e0038ccd001e159c04385cf0006003c16f847d220a213c34686570009001e00780d50006001c1948ccd05be315404385670b9e18ec28581ab22260df404e83910091002602d82fd0091001e16f8c5311da1cca002c63b0a1629141fe4003800a001c1b3808705be18ec001865501de00242e7850b00160064185837d10de4bbc2cd802b0326004a015c087000a002416f800706ce000c32a80ef0b9e002c31d850b00320c2c1be886f25de081c1684013802600ac0188073229d00c606d8e42805713ec0a2894112920e1c089401980b20fac04e84251489002e31d850b06f6448494f83fd23ae29142e3828c8013000c0778005000e0d9c16f863b004200241bd9121253e01640058b51022e12ac4d182271381002e1b3837b253e016489080ef0caa0b7c31d809d01e20ffc3de89790015002601080030caa0014003836705be18ec004837d013a00e494f83eb07fe0ed4285800b839a467c03f400981be00840018655000a001c1b380870012002c2c282d711d6454428a86910b8602aa005c059000603bc002808705be18ec905800b16a228c408b84ab05a2476433b89c08013001c1b380df121a000c0778005010e0b7c185867322a216144fc8251001600244d182d116f203b42c189fa8017081c2f44003800a001c1b3808705be18ec0018323063e006426484cf0d6a00ac09180510a6a2434606800b05fe19d2005c00b168500ae04386b50ace191427d83fd1685006604e886e80070014003836705be0c3c00182ff00620cf40e7861f0c4200ac0008087156a00d42678019007e035c1da80510ace))) (q (q (ReplayFast.packedGroup 6 0x36548cb402f869e00243db878301be00f401587b9009600bc02d8533077e01a40b18561020612ca02dc02b0c6200f40e8809d009618a431187b9091a00bc03c834f01be008402d8659012610841b790b2812700ac01e804b012617043dc802f1881024e025802b0c524bac01e402f891a123c31685bb034e03da015c34f005e00f406f80090f6e1e0c01580930f7211140e88c590a65024e5a68b2b240900be00487b70e121e0c06f803d013200bc08184ad077e3634049852c805f0264017803d00121edc3c180df09620efc6c68ae903b21a1c51940998f72026422280010095026600487b70f06037c04c402f81be00243db8783005d02660e8802f8a660efc256803c803b007401781a503ba20ea049c60f02e900f61a78d170cb22af406f80090f6e1e0c01e81d106b6016e34387b90dfd00f602587b9088a0dfc06f805b12b611142e0910b007a173a02dc04b0f72111432c805b06de1a4c5bd910e812311f468d408b89ee0082040ceb50041012e025808103b64642040c08121bd012e040834f00121edc384878301be012c32c852f0c1e055a040c945005501fe1878b0b15b501f65e0868318d101761e08004806713340024027806603aa012c37d023a255c01384af035a1da457689dc8027004c012404f83b60bca01cc689002b014c03f8081175a013c5718ccd0d7228b45db8b2500720054551805d0e2608fc5aa401580fa2ecc03f804f15c633345928a2d0d7200e40fc837b002a11fc124404f8102013c35c807e80bb1e0c0eb8d7300ba00e203fc7631769013e0278a2c80bb01743c18d95176201fc5db80a30cfe2ed202ec5810d722ed2027cbad03b2014c01c805d176a140c16c8b2500121edc3c1804e80bb04dc5d681d900a60174010808b02063254014810912d101765d6805d005204a45d6813703b2014c045c5db0071017601c848700ba37dc59240838d7200e2040c00f00ff2ecc03ec681176d0006000928c80f3000421b407580022dfa035c00102bd016e00086ac80ab000414d404d800209aa021c0010ce900f632c923d12da11141b7837d253d00ee318807c806f15bc00240238786008a006c003001900868aa802102fd00b62c1802388fe0012010c02108fe01ec8aa4021812202b45dd40018042000403586370ce218d4337863b0c0a064401d4021804218d4971402188f6008c31b86190c2a18d46e8807f000200b46e88021083237146e6806b1b4625b415b8d51117208ac295899b0c6e18d431c8878805b18d401186370b0a3742011c6370c6a18e423f847d000a37441f48dc50b162c22000c02310be000423e80050c6e18e41f480830bfd008e23f800080231a0c01440018126106c0498401000200dc03c809f002232bc01680231c0d00b60358db31aca18dc33886390cde0ed40ac844711e6022c5ad828f19ca11140264023802232bc0358db3006e359401e8df900021b842a280a4802301ac02180110046015401680ab1b6d015601b8001012618dc31c8023048e00440218079013e008402d803d00aa01d443b8473076501d631c863b0ec1016e31c863b1aba20dc02ac6370c6a0264370402d806e000403586370c6a36ac6a68231007a0264554402388f2024a008c0430126100401b806b002210ec22384551ac236bc0538ce08023010c01b8001012601e404f8401004201ac31b86390022277c0ac80551bea35846d783f1007a02c41d4869b2312008c708846d117d004631b8639048e010c01b8001012601e404f840100d619c431a866f0c760a3c02d8895088a00b46a68cd319fe276c0088075021500b601b84450cde01ac338828f0c6e18d431d8081005a3322040c001046e00dc2228635136101362c986370c2a18d431c863b009a0984085865d1fd233ea02dc05b00d605ec0458d611b5e338411589c5159a0202045c6710176022a021c037000201e404f8671008632ac0ac8447011602cc05dc0cb1269027e30c8615056e156404f40438002024c05d8021008622fc4ef40438086024c6538037192201ac64c8401000218dc31a8c85016605ec04086ab23ce026495340b3992201ac64c8c8504c219bc338828f0c6e18e412386350c762254222810b1911010e0498ca7075e117c05d8037192201ac64c80790802000421d8455190a010c35586a723ce1cb466d92a7084e32ec2a28593056e17c2049c0930001029604f800080f3000431b86190c2a18d403f4001800211cc0594001996e02cc0008037014a01e2058c229235901e6200806b1b7635ac20d8dff0452039401e80790d3646249538e0d11e6245405840a58166106c2a2800108f20e548fd8457014902ee6538caf0c32185431a866f0c3611ac2368471195616ac65984c109ee05e425b8c0a816700dc65b8d6b1c2e001403586370ce218d431c866f0822102c6f48dab07d211541478cdd04c2030a000c0371c32378c0d18cb71ad600f40358dbb04520a5c0728e17000237fa058c0b11b3900062058465000102c62c9804c815701ac072805b1b561ca425b815d19fd029e114875b0085016e03580e501c2334a01bc05b006d029643982ce813f18dc31a8a90806f106c01b40998a8a2a4201bc0370009024e31b86350b09022e31b8639076a111c1f8405b80b601ac31b86710c7219bc31d81ed0e962a5c1f884550369020e20a84111be1) (ReplayFast.packedGroup 6 0x76417986b90e1602a461540258006193c06184c4804704f4615401f8a920864379872f012d006e7c882371c75005e666800280271994001400b80061994899807b042900268998003812a1e4c00190db1a36002404880a500ea002c0e580030059002e69980128007002c02a82e90006006c1cc8053001a4292009cd1b0122004c00b85c10046000c00f80e68047014c00b80310f82024404e800900ea00cc3d240138046024404e87b10012004c0e580250f821e4c03a8026804701e40048091013a01a402580a1007600c434081d7013e008c01e914b1a261e2c37e826704821e9201ec0090122027403480310d02027c01181d70016015c05d8553002e000c049403b8122002404e80790f82012c0508d1b0046076c05e81cb020a490c02791ab01b5009e3d2807903b6009a005c00b016a0ba40e580091a36024401e40338196033c2aa40278aaa033c018400ba1b600cc0558013001604742148027007612ba019c0130016436c12c835100aa00340098479023d002e02980b50066346c005809106f600240099173014a008c0268a1d02ca1b7c69b92bf0112021a019cd1b0122002486d8047013a00cc3d24047a1b6346c04880091a6600f60528033804600b600480c7019600b42aa400b9a3602ac8b98091014a002401180a1007a0244004801300aa029c05f8047001600cc20e80c902c2060436c86db0ede0f2c2988d1304ce14348a5823d0f5900f6048803d157e46c4050801300aa016c00480bf0046011c005805d2296144468991a30f12107436e8b1b019101760048023017e028403480570176143c13482bd018d015e0508056808f002401180bf014203448a580470176015e3919075083a08f43a989a0808f11fc0664033804626843a6876f0a6611fc058401b80ee000c02b87c1070e0262009cd1b002600cc01487a500361f02019cabd0026436c699801b85b603a400d80b3014d004e0198053157a011c009914a809b03044514013801e002400980a50036029c24280c7009a00b48e6404d89a202f2023c37b0099004e00d80a7090a0dec457806b002618ac060917314d2011c03487a509fe0594277876b018a1d646c880bc808f03046998165221e4afa019c47d018e0194007800900660044036809d00f2012c00d80a7090a075c05083c70f4a011c8a5805d0176143c2b58ab10d29011e120804680bb1c8c23f841d0e860172036c683006701940638abf007a46c4050914d00d20af4007800900da02b43c382690dee183400d80a70eb2128c23f803280cb031c06c91b100d22afc8a68065057a003c004806d110a098c8a540db81761f748a540d98156006c0538683014a2af4442800f2296002455880bf1b6102ce6c580bc8037006c06c4055857e025415f805480bb00a4059805d09450366007800881af0f1c3dd409b9d96212c731403781361ae401b409b8136346a068c511015602fc052864b22e5026e23f809a8197062c004409b801e002406780c6807f04742574037806e0f7423f803f043e026c2b8812481371a245e0403f81361a242b2803e8137032c04d8bcc81971a0c63d809b8ad627da027c04f1b4a050a03eca912266194403e8a15168a15f459f407d80fa15c42b58b4080fb27dc2b28a12806f01f401b87cb019631ec3418bcc806f00dc06889f680fb003c03e802f01a2026a03ec07d019e1f2a06ac46b12cd025e2008096800b102c002407380e60012068c5770009033e2c18004819b0fd400240cb8b120012010c4f90041032627e80208187124c01040c18cd20082051c05305b9026e3678a6c80c30184051809b1a15028e2a3822480c3018468584b921d1021623f8084813707d425c854921cd01d61e1800480ab006c004404583da011200dcd1b0036028c03a914b1a261e243a88055004211f491680a480ab01d43348cb9013601540c48bec813727d420e80a30036452c68987890ea210fc05240758146026c2da8075197213242cc8a0a81471e4c00283bf078a30f204dc09b157a11f407992d70f2614a488186e911c5026e010801b0136436c06080a2816b34cc3d240a3a2fe1eec298875f0c1e0bc204dc49f0b6a1e4c2948003018e02d404d80bb25da11f41f4905b03f2030a04dc5e10a3a41d4931915a80371e4c00285290036199c68d80bf01561e64079805501460fa404d90db000602d403b8399217d006e68d81d1017e02ac00d90db01370764063401b8b821e6403a802101e62af42438793000a0f148a580c70b0648bc08181af0616015417080a5003618f404d91a0818b041c05e40c39072024a060c109017902fe0eb80c6801300248de40138012004a00bc009002d01b6004806c81130024044401b8012006a05ec009121902ee0048c0c8167002425f40b1801228ea056c0090ff902ae0049270814f002440a40a5801245b2051c0091611027e0048bd8813b00245cd409980122b7204bc0090b21024e0048b3080f30024556406980122f72032c0091709016e0048c4e80af0024582404b8012274201ec00913c900c60048a36805f15a4002402b9fd6435427590cc803b00c4032400b891a0082004c00b06ca144c02587b9007a00ac316848f091a0d3c06f80090f6e1e0c017844503a214cc1df805b0b7600740ce8097116a015c259405b869e037c00487b70f061ee4017844503a2)) (q (ReplayFast.packedGroup 5 0x5c16b805500660174003807d004600de099803509a23e2491c8fae806b00145d3402380aa011c2b2857114b5001e7c5909f24723ec40aa923d1d39000e00282d70006015401a8029002a134401b8023000e00cc5e88571213d00de3408002806b1a24001402f804a2c0a010c9f705ae006e00d923d1f0a3e44115896d1ee9006e05c802100363e1200cc02f0031003602a88f08007001402a8009006600b41cc803713ee000c0148bdb165e00545e6800d015e07e426890d32392414a001c02d000600be58c8b4a80070014016800913ee0b5c01b8399000600bc01080611f0900be016800913ee0b5c01b8399000600847c78f8500a20122001c003228202e2012c005004a00bc0148055002a02345af40258d020092017c683004b01540178025002900be0028ba70d122ffc0468b82804b2d8c002808d0051001601f8005095900660578b2e801f271c575400d801a17442a285c9002e2cb44a98b2f0b6a4bb4042847f00e6018a006c00f0032015400640198d060c3c2e985d10a8a172423f8bd313ee0e640578b5f01461c4c3c18035125208345e288df1ae62aaa007c68300821744575847f0d0601042e88aeb0ba62ba42e4800f15ca00bc2da830f0a8a280400c80451502237c1068399004a415a022c02f001e0c3c2a2825903ae0112024c00f09a2015455c404185d20c3c0324005800a12bc01fc6230011001691e80048027023c0094037842a004a015c053074d00861808012800b00144f98080800b00141e7847901aa00842558041006e0024009804913e600cc10a803f060200f417f88830056010c169820f083e0462020c005095611fc004804900aa441401985ed00ca00fc441820f0099008630f8008800b016402a800d00b6471c25580210082001202dc18522ad001601b806f0136001402d406586d2004a030c02900a227ba02ec681000d014615e805080b7438487584eb1fe1015e2ef819880a30b0c4fb404f9822304c2e98c0e809b0e64028885b062e018483040118022273a025c07f16162cda001c92b000501263288002808f000c15f8082807b005c1cc403ba21e25b406940338d72000a006c00d0025008e0118003002600cc090402380462822019ca3908fe046a011c2e9004500963418ad8804705fc001401180222964001802d00222ce40128af500e230c400786b900463092012c011004a12d40148013001a1a2423f8c308063000c2e281e5194100b66fb8002804f220c16a4025804a01c40148683184a003c61840258052012401380291a5a000c009836700520094341800300522ce435c8c2b068e2db2013c00300a6004457a8a590ada) (q (ReplayFast.packedGroup 4 0x1e0028001006a041c0178017020601540048625000e27a403340078006005400b813f1f7a04cc588803a800b274c344802f002e0004081800706fa003415d8055001227a430f8625000a0c2a006c02f002e00641cc8033001a02e483181f0801b0004081802f06fa25b418586250011001e0008035020e1a0c4f14005a21604bc4b68103029a056c71b4003800a00a42688014800300140178017000e000c0198031001a003c000802309a2272a000c0550001003e02a800f000300042688038800300141cc87f9002200042f687f521ad003e002857d0ae2008c2688c1e801b00bc00180090c3e22bc02a80310066005c1cc8007001a3e3c868923900fa16cc011400d800a1fe442d877f0952012a003c0251606005c4fb83990032006c005801700320e6405b813502d6001c49088c5247a25b41568f911ef63e4c00f8f74800f001415d800b002e00641cc800700060dec4fb85d50066009c0159099248a002445780310002010c3958623025e1d5c57c821701161fd402780d70039001e02a8005002e2cbc0148015026613441cc801913d23ef2001c025000e000c4fb8021001d000e002800700060b5c4fb800d1f16004c80c80570043005c003839900320082006c02d00aa001c16b8003006601f401b8055001a0052003c003005e) (ReplayFast.packedGroup 1 0x108fe002a000c96f005e00f44e98007000200bc00b8019006a041c1d2800502060df400b805500660024001885b0c4a017c2b881470615)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30744 : (runProg 6 (evenMask 217) (s30744,get4 s30744 0) p30744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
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
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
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
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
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
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h64 h76 h80 h84 h93 h96 h99 h104 h112 h116 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u111 := (R u112 (R u104 (R u80 Z2489 80) 104) 112)
  have u110 := (R u112 (R u104 (R u80 Z2495 80) 104) 112)
  have u108 := (R u112 (R u104 (R u80 Z2498 80) 104) 112)
  have u128 := (R u112 (R u104 (R u80 Z2500 80) 104) 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have good : Claims4 f s30744 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4140 u84 84) u96 96),Z7500,(R u1 Z4 1)⟩,⟨Z943,(R (R Z5075 u84 84) u96 96),Z943,Z943⟩,⟨Z1818,(R Z5704 u127 127),Z1818,Z1818⟩,⟨(R u104 Z2914 104),(R (R Z6648 u99 99) u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4419 u93 93) u127 127),(R (R Z7669 u99 99) u108 108),(R (R Z189 u72 72) u76 76)⟩,⟨Z1119,(R Z5195 u96 96),Z1119,Z1119⟩,⟨(R u104 (R Z2079 u72 72) 104),(R Z5871 u127 127),(R u104 (R Z2079 u72 72) 104),(R u104 (R Z2079 u72 72) 104)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6811 u99 99),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z436,Z4698,Z436,Z436⟩,⟨Z1328,(R Z5414 u127 127),Z1328,Z1328⟩,⟨Z2415,Z6128,Z2415,Z2415⟩,⟨Z3546,Z6920,Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4857 u76 76),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1547 u93 93) u96 96),(R (R Z5583 u93 93) u127 127),(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨Z2681,Z6428,Z2681,Z2681⟩,⟨Z3775,Z7107,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4188 u84 84) u127 127),(R Z7535 u108 108),(R u65 Z24 65)⟩,⟨Z978,(R (R Z5110 u84 84) u93 93),Z978,Z978⟩,⟨Z1879,Z5776,Z1879,Z1879⟩,⟨(R u121 Z2955 121),(R Z6712 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z267,(R Z4459 u96 96),(R Z7729 u108 108),Z267⟩,⟨(R u7 Z1146 7),(R Z5237 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,Z5996,Z2151,Z2151⟩,⟨Z3355,(R Z6841 u99 99),Z3355,Z3355⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4733 u76 76) u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1373,(R Z5432 u96 96),Z1373,Z1373⟩,⟨(R u121 Z2548 121),(R Z6208 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,Z6963,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z723 7),(R Z4894 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5609 u96 96),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2746,Z6492,Z2746,Z2746⟩,⟨Z3818,Z7203,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4251 u127 127),Z7589,(R u1 Z40 1)⟩,⟨Z1032,(R Z5132 u84 84),Z1032,Z1032⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5809,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3020 57),(R Z6745 u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4511 u127 127),Z7775,(R u7 Z305 7)⟩,⟨Z1195,Z5290,Z1195,Z1195⟩,⟨(R (R (R Z2236 u99 99) u108 108) u111 111),Z6032,(R (R (R Z2236 u99 99) u108 108) u111 111),(R (R (R Z2236 u99 99) u108 108) u111 111)⟩,⟨Z3422,(R Z6868 u99 99),Z3422,Z3422⟩⟩,⟨⟨Z538,(R (R Z4771 u76 76) u96 96),Z538,Z538⟩,⟨Z1395,Z5496,Z1395,Z1395⟩,⟨Z2611,(R Z6288 u116 116),Z2611,Z2611⟩,⟨Z3661,Z6991,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z845 65),(R Z4953 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1723,(R Z5638 u96 96),Z1723,Z1723⟩,⟨(R u126 Z2813 126),Z6534,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3875,Z7264,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4364,(R (R Z7615 u99 99) u111 111),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z5168 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z5837 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z6775 u108 108),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4644,(R (R Z7821 u99 99) u116 116),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),(R Z5342 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2263 u48 48),Z6078,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3500,(R Z6894 u99 99),Z3500,Z3500⟩⟩,⟨⟨Z599,(R (R Z4824 u76 76) u93 93),Z599,Z599⟩,⟨Z1412,(R (R Z5519 u93 93) u96 96),Z1412,Z1412⟩,⟨(R (R Z2664 u99 99) u116 116),Z6378,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3716,(R Z7033 u108 108),Z3716,Z3716⟩⟩,⟨⟨Z899,Z5047,Z899,Z899⟩,⟨Z1754,(R Z5662 u127 127),Z1754,Z1754⟩,⟨Z2852,(R Z6592 u111 111),Z2852,Z2852⟩,⟨(R Z4027 u76 76),Z7335,(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4154 u84 84),(R Z7508 u108 108),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),(R (R Z5087 u84 84) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1826,Z5715,Z1826,Z1826⟩,⟨(R u57 Z2940 57),(R Z6660 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z194,(R Z4427 u96 96),Z7688,Z194⟩,⟨Z1125,Z5206,Z1125,Z1125⟩,⟨(R u57 Z2095 57),Z5958,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6817,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z456,(R Z4707 u127 127),Z456,Z456⟩,⟨Z1338,(R Z5419 u93 93),Z1338,Z1338⟩,⟨(R Z2426 u48 48),(R Z6144 u99 99),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3564,(R Z6925 u99 99),Z3564,Z3564⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z4867 u76 76) u127 127),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1560,(R Z5588 u96 96),Z1560,Z1560⟩,⟨Z2685,Z6446,Z2685,Z2685⟩,⟨Z3782,(R Z7124 u108 108),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4200 u93 93),(R Z7566 u116 116),(R u65 Z28 65)⟩,⟨Z982,(R (R Z5115 u84 84) u96 96),Z982,Z982⟩,⟨Z1897,Z5780,Z1897,Z1897⟩,⟨(R u121 Z2959 121),Z6719,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z271,(R (R Z4466 u96 96) u127 127),(R Z7738 u111 111),Z271⟩,⟨(R u71 Z1161 71),(R Z5243 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6004 u99 99),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3373,(R Z6849 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z491,(R (R Z4750 u76 76) u127 127),Z491,Z491⟩,⟨Z1377,(R Z5437 u96 96),Z1377,Z1377⟩,⟨Z2560,Z6232,Z2560,Z2560⟩,⟨Z3613,Z6973,Z3613,Z3613⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4900 u76 76) u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1659,(R Z5615 u96 96),Z1659,Z1659⟩,⟨Z2764,Z6504,Z2764,Z2764⟩,⟨Z3824,(R Z7220 u99 99),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4267,(R Z7594 u111 111),(R u65 Z62 65)⟩,⟨Z1046,(R Z5136 u84 84),Z1046,Z1046⟩,⟨(R u104 Z1953 104),(R Z5813 u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z3032 57),Z6754,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4548,(R Z7781 u99 99),(R u7 Z310 7)⟩,⟨Z1203,(R Z5302 u127 127),Z1203,Z1203⟩,⟨(R (R (R Z2240 u99 99) u108 108) u111 111),Z6046,(R (R (R Z2240 u99 99) u108 108) u111 111),(R (R (R Z2240 u99 99) u108 108) u111 111)⟩,⟨Z3428,(R (R Z6879 u108 108) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4783 u76 76) u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1400,(R Z5505 u127 127),Z1400,Z1400⟩,⟨Z2620,Z6354,Z2620,Z2620⟩,⟨Z3671,(R Z7005 u108 108),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z853 65),(R Z4977 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1734,(R (R Z5642 u96 96) u127 127),Z1734,Z1734⟩,⟨Z2825,Z6546,Z2825,Z2825⟩,⟨(R Z3983 u76 76),(R (R Z7287 u108 108) u111 111),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4375 u93 93),(R (R Z7628 u108 108) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5180 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R Z5856 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6795,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4648 u127 127),(R (R Z7829 u99 99) u108 108),(R u1 Z389 1)⟩,⟨Z1288,(R Z5348 u96 96),Z1288,Z1288⟩,⟨Z2295,(R Z6092 u111 111),Z2295,Z2295⟩,⟨Z3506,(R Z6899 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z620,(R (R Z4829 u76 76) u96 96),Z620,Z620⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5543 u93 93),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2669,(R Z6392 u111 111),Z2669,Z2669⟩,⟨Z3733,(R Z7046 u99 99),Z3733,Z3733⟩⟩,⟨⟨Z910,(R (R Z5059 u84 84) u93 93),Z910,Z910⟩,⟨Z1759,Z5678,Z1759,Z1759⟩,⟨Z2858,(R Z6602 u99 99),Z2858,Z2858⟩,⟨(R (R Z4047 u76 76) u127 127),(R Z7367 u111 111),(R (R Z4047 u76 76) u127 127),(R (R Z4047 u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4168 u84 84),Z7514,(R u1 Z16 1)⟩,⟨Z969,(R Z5093 u84 84),Z969,Z969⟩,⟨Z1833,Z5747,Z1833,Z1833⟩,⟨(R u57 Z2947 57),Z6670,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4440 u96 96),(R Z7703 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,Z5216,Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z5974,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,(R Z6825 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z466,(R Z4718 u127 127),Z466,Z466⟩,⟨Z1347,(R Z5423 u93 93),Z1347,Z1347⟩,⟨(R u57 Z2512 57),Z6180,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,Z6931,Z3572,Z3572⟩⟩,⟨⟨(R u80 Z690 80),(R Z4874 u76 76),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1577,(R Z5593 u96 96),Z1577,Z1577⟩,⟨Z2691,Z6460,Z2691,Z2691⟩,⟨Z3792,(R Z7143 u116 116),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4215,(R Z7575 u111 111),(R u65 Z32 65)⟩,⟨Z986,(R (R Z5122 u84 84) u96 96),Z986,Z986⟩,⟨Z1919,(R Z5787 u127 127),Z1919,Z1919⟩,⟨(R u121 Z2963 121),Z6725,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z293,Z4480,(R Z7753 u99 99),Z293⟩,⟨(R u71 Z1169 71),Z5248,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2187 u110 110),(R Z6016 u108 108),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3382,Z6855,Z3382,Z3382⟩⟩,⟨⟨Z499,(R (R (R Z4755 u76 76) u84 84) u96 96),Z499,Z499⟩,⟨Z1387,(R Z5441 u96 96),Z1387,Z1387⟩,⟨(R (R Z2585 u54 54) u58 58),Z6252,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3633,(R Z6978 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u112 (R u80 Z788 80) 112),(R Z4919 u84 84),(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨(R u1 Z1677 1),(R Z5621 u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2770,Z6512,Z2770,Z2770⟩,⟨Z3835,(R Z7246 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4303,Z7599,(R u65 Z66 65)⟩,⟨Z1072,(R Z5146 u84 84),Z1072,Z1072⟩,⟨Z1960,(R Z5827 u127 127),Z1960,Z1960⟩,⟨(R u121 Z3048 121),(R Z6760 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4592,(R (R Z7792 u108 108) u116 116),(R u71 Z326 71)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u96 96),(R Z5311 u127 127),(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96)⟩,⟨Z2246,Z6056,Z2246,Z2246⟩,⟨Z3447,Z6885,Z3447,Z3447⟩⟩,⟨⟨Z550,(R (R Z4799 u76 76) u93 93),Z550,Z550⟩,⟨Z1404,(R (R Z5510 u93 93) u96 96),Z1404,Z1404⟩,⟨Z2635,Z6362,Z2635,Z2635⟩,⟨Z3677,(R (R Z7019 u99 99) u111 111),Z3677,Z3677⟩⟩,⟨⟨Z864,(R Z4989 u96 96),Z864,Z864⟩,⟨Z1741,(R (R Z5646 u96 96) u127 127),Z1741,Z1741⟩,⟨Z2830,(R Z6562 u116 116),Z2830,Z2830⟩,⟨(R (R Z3999 u76 76) u96 96),Z7309,(R (R Z3999 u76 76) u96 96),(R (R Z3999 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨Z159,(R Z4392 u93 93),Z7634,Z159⟩,⟨Z1107,(R Z5185 u84 84),Z1107,Z1107⟩,⟨(R u104 Z2057 104),Z5860,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u126 Z3206 126),(R Z6799 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4683,(R (R Z7838 u108 108) u116 116),(R u65 Z418 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5362 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6104,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3521,Z6904,Z3521,Z3521⟩⟩,⟨⟨Z626,(R (R Z4836 u76 76) u96 96),Z626,Z626⟩,⟨Z1461,(R (R Z5558 u93 93) u127 127),Z1461,Z1461⟩,⟨Z2673,Z6404,Z2673,Z2673⟩,⟨Z3741,Z7083,Z3741,Z3741⟩⟩,⟨⟨(R Z914 u84 84),(R Z5064 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1763,Z5695,Z1763,Z1763⟩,⟨Z2874,(R Z6622 u116 116),Z2874,Z2874⟩,⟨(R Z4119 u127 127),(R (R Z7381 u99 99) u116 116),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4180 u84 84),(R Z7520 u116 116),(R u65 Z20 65)⟩,⟨Z974,(R (R Z5101 u84 84) u127 127),Z974,Z974⟩,⟨(R u104 Z1857 104),Z5759,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2951 121),(R (R Z6702 u111 111) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4452 u96 96),(R (R Z7714 u99 99) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5227 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z5986,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3339,(R Z6832 u99 99),Z3339,Z3339⟩⟩,⟨⟨Z483,(R Z4727 u127 127),Z483,Z483⟩,⟨Z1361,(R Z5428 u93 93),Z1361,Z1361⟩,⟨(R u121 Z2541 121),Z6194,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,Z6953,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4882 u76 76) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R Z5597 u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6480 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3805,(R (R Z7168 u108 108) u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4239,(R Z7581 u99 99),(R u1 Z36 1)⟩,⟨Z990,(R (R (R Z5126 u84 84) u96 96) u127 127),Z990,Z990⟩,⟨Z1923,(R Z5795 u127 127),Z1923,Z1923⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6738,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z297 u72 72),Z4502,(R Z7768 u116 116),(R Z297 u72 72)⟩,⟨(R u71 Z1175 71),Z5282,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,(R Z6024 u116 116),Z2196,Z2196⟩,⟨Z3388,(R Z6863 u99 99),Z3388,Z3388⟩⟩,⟨⟨Z518,(R (R Z4762 u76 76) u84 84),Z518,Z518⟩,⟨Z1391,(R Z5472 u127 127),Z1391,Z1391⟩,⟨Z2605,(R Z6268 u99 99),Z2605,Z2605⟩,⟨Z3647,(R Z6985 u99 99),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z817 1),Z4935,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R Z5628 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2806 126),(R Z6524 u111 111),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3861,(R Z7253 u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4340,Z7604,(R u65 Z70 65)⟩,⟨Z1076,(R (R Z5156 u84 84) u127 127),Z1076,Z1076⟩,⟨Z1969,Z5832,Z1969,Z1969⟩,⟨Z3071,Z6767,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z330 71),(R Z4619 u127 127),(R (R Z7799 u99 99) u108 108),(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),(R (R Z5327 u93 93) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2256,Z6066,Z2256,Z2256⟩,⟨Z3454,Z6890,Z3454,Z3454⟩⟩,⟨⟨Z560,(R (R (R Z4813 u76 76) u93 93) u96 96),Z560,Z560⟩,⟨Z1408,(R (R Z5515 u93 93) u96 96),Z1408,Z1408⟩,⟨(R (R Z2660 u99 99) u116 116),Z6370,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3710,(R Z7025 u116 116),Z3710,Z3710⟩⟩,⟨⟨Z879,Z5017,Z879,Z879⟩,⟨Z1749,(R Z5650 u96 96),Z1749,Z1749⟩,⟨Z2842,Z6572,Z2842,Z2842⟩,⟨(R Z4010 u76 76),Z7323,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨Z164,(R Z4408 u93 93),Z7642,Z164⟩,⟨Z1113,(R Z5190 u84 84),Z1113,Z1113⟩,⟨(R u112 (R u104 Z2067 104) 112),Z5866,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u64 Z3220 64),Z6806,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4691 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1319,Z5405,Z1319,Z1319⟩,⟨(R (R Z2344 u110 110) u111 111),Z6120,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3531,(R Z6910 u99 99),Z3531,Z3531⟩⟩,⟨⟨(R Z651 u93 93),(R Z4844 u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5575 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2677,Z6416,Z2677,Z2677⟩,⟨Z3755,Z7097,Z3755,Z3755⟩⟩,⟨⟨Z926,(R Z5070 u84 84),Z926,Z926⟩,⟨Z1788,Z5699,Z1788,Z1788⟩,⟨Z2878,(R (R Z6638 u99 99) u108 108),Z2878,Z2878⟩,⟨(R Z4132 u84 84),Z7490,(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4144 u84 84),Z7501,(R u1 Z5 1)⟩,⟨Z954,(R Z5076 u84 84),Z954,Z954⟩,⟨Z1820,Z5705,Z1820,Z1820⟩,⟨(R u104 Z2920 104),(R Z6650 u99 99),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4420 u93 93) u127 127),(R (R Z7671 u99 99) u116 116),(R (R Z190 u72 72) u84 84)⟩,⟨Z1121,Z5196,Z1121,Z1121⟩,⟨Z2083,(R Z5872 u127 127),Z2083,Z2083⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6812,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z440,Z4700,Z440,Z440⟩,⟨Z1331,(R Z5416 u127 127),Z1331,Z1331⟩,⟨Z2417,Z6130,Z2417,Z2417⟩,⟨Z3547,Z6921,Z3547,Z3547⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4859 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1553,(R (R Z5585 u93 93) u127 127),Z1553,Z1553⟩,⟨Z2682,(R Z6440 u111 111),Z2682,Z2682⟩,⟨Z3776,Z7110,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4191,(R Z7537 u116 116),(R u65 Z25 65)⟩,⟨Z979,(R (R Z5111 u84 84) u93 93),Z979,Z979⟩,⟨Z1885,Z5777,Z1885,Z1885⟩,⟨(R u121 Z2956 121),Z6713,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z268,(R Z4462 u96 96),(R Z7732 u116 116),Z268⟩,⟨(R u7 Z1148 7),(R Z5238 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5998,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3357,(R Z6844 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z488 u76 76),(R Z4734 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1374,(R Z5433 u96 96),Z1374,Z1374⟩,⟨(R u121 Z2550 121),Z6212,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3609,Z6965,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z725 7),(R Z4895 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1611,(R Z5611 u96 96),Z1611,Z1611⟩,⟨Z2755,Z6494,Z2755,Z2755⟩,⟨Z3821,Z7204,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4259 u93 93),(R Z7590 u99 99),(R u1 Z41 1)⟩,⟨Z1038,(R Z5133 u84 84),Z1038,Z1038⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5810 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),(R Z6746 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4531,(R (R Z7778 u99 99) u108 108),(R u7 Z306 7)⟩,⟨Z1197,(R Z5291 u127 127),Z1197,Z1197⟩,⟨(R (R (R Z2237 u99 99) u108 108) u111 111),Z6036,(R (R (R Z2237 u99 99) u108 108) u111 111),(R (R (R Z2237 u99 99) u108 108) u111 111)⟩,⟨Z3424,(R Z6870 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R Z540 u76 76),(R Z4772 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1396,(R Z5498 u127 127),Z1396,Z1396⟩,⟨(R Z2612 u116 116),Z6292,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3663,(R Z6999 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z847 65),(R Z4965 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1724,(R Z5639 u96 96),Z1724,Z1724⟩,⟨(R u126 Z2815 126),Z6536,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3881,(R (R Z7274 u99 99) u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4367 u127 127),(R (R Z7616 u99 99) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5170 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z5853,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6777 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4645 u127 127),(R Z7822 u99 99),(R u7 Z337 7)⟩,⟨(R u121 Z1271 121),(R Z5343 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2264 u48 48),Z6080,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3501,Z6895,Z3501,Z3501⟩⟩,⟨⟨Z606,(R (R (R Z4825 u76 76) u93 93) u127 127),Z606,Z606⟩,⟨Z1413,(R (R (R Z5520 u93 93) u96 96) u127 127),Z1413,Z1413⟩,⟨(R Z2665 u99 99),Z6380,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3725,(R Z7035 u111 111),Z3725,Z3725⟩⟩,⟨⟨Z907,(R Z5055 u127 127),Z907,Z907⟩,⟨Z1755,Z5663,Z1755,Z1755⟩,⟨Z2854,(R Z6594 u116 116),Z2854,Z2854⟩,⟨(R Z4038 u76 76),Z7337,(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4156 u84 84),(R Z7510 u116 116),(R u1 Z13 1)⟩,⟨(R Z966 u84 84),(R (R Z5088 u84 84) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1827,Z5723,Z1827,Z1827⟩,⟨(R u57 Z2941 57),(R Z6664 u111 111),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4431 u96 96),(R Z7690 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1126,(R Z5207 u127 127),Z1126,Z1126⟩,⟨(R u121 Z2112 121),Z5960,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3318,Z6818,Z3318,Z3318⟩⟩,⟨⟨Z459,(R Z4708 u127 127),Z459,Z459⟩,⟨Z1339,(R Z5420 u93 93),Z1339,Z1339⟩,⟨Z2427,Z6148,Z2427,Z2427⟩,⟨Z3568,Z6926,Z3568,Z3568⟩⟩,⟨⟨Z683,(R Z4870 u76 76),Z683,Z683⟩,⟨Z1563,(R Z5589 u96 96),Z1563,Z1563⟩,⟨Z2686,Z6448,Z2686,Z2686⟩,⟨Z3783,(R Z7126 u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4203 u96 96),Z7568,(R u65 Z29 65)⟩,⟨Z983,(R (R Z5117 u84 84) u96 96),Z983,Z983⟩,⟨Z1898,(R Z5782 u127 127),Z1898,Z1898⟩,⟨(R u121 Z2960 121),Z6720,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z272,(R (R Z4467 u96 96) u127 127),(R Z7739 u116 116),Z272⟩,⟨(R u71 Z1163 71),(R Z5244 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,Z6006,Z2171,Z2171⟩,⟨Z3375,Z6850,Z3375,Z3375⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4752 u76 76) u84 84),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1381,(R Z5438 u96 96),Z1381,Z1381⟩,⟨Z2576,Z6240,Z2576,Z2576⟩,⟨Z3615,Z6974,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z742 71),(R Z4901 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R (R Z5616 u96 96) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2766,(R Z6506 u99 99),Z2766,Z2766⟩,⟨Z3825,(R Z7223 u108 108),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4271,(R Z7595 u116 116),(R u65 Z63 65)⟩,⟨Z1049,(R (R Z5137 u84 84) u127 127),Z1049,Z1049⟩,⟨(R u104 Z1954 104),Z5814,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3033 57),Z6755,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4551 u127 127),(R Z7783 u108 108),(R u7 Z317 7)⟩,⟨Z1205,Z5305,Z1205,Z1205⟩,⟨(R (R Z2241 u99 99) u111 111),Z6048,(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨Z3430,(R (R Z6881 u111 111) u116 116),Z3430,Z3430⟩⟩,⟨⟨Z545,(R Z4795 u76 76),Z545,Z545⟩,⟨Z1401,(R Z5507 u127 127),Z1401,Z1401⟩,⟨Z2623,Z6356,Z2623,Z2623⟩,⟨Z3672,Z7010,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4978 u93 93) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1735,(R Z5643 u96 96),Z1735,Z1735⟩,⟨Z2826,Z6548,Z2826,Z2826⟩,⟨(R Z3988 u76 76),(R (R Z7288 u108 108) u116 116),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4383 u93 93),(R (R Z7630 u111 111) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R Z5181 u84 84),Z1103,Z1103⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5857,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z3197 126),Z6796,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4676,(R (R (R Z7830 u99 99) u111 111) u116 116),(R u1 Z392 1)⟩,⟨Z1302,(R Z5349 u96 96),Z1302,Z1302⟩,⟨Z2310,(R Z6094 u116 116),Z2310,Z2310⟩,⟨Z3509,Z6900,Z3509,Z3509⟩⟩,⟨⟨Z621,(R (R Z4832 u76 76) u96 96),Z621,Z621⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5549 u93 93),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2670,(R Z6394 u116 116),Z2670,Z2670⟩,⟨Z3737,(R Z7049 u108 108),Z3737,Z3737⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z5060 u84 84) u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1760,(R Z5679 u127 127),Z1760,Z1760⟩,⟨Z2863,(R Z6604 u99 99),Z2863,Z2863⟩,⟨(R Z4071 u96 96),(R Z7368 u116 116),(R Z4071 u96 96),(R Z4071 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4171 u84 84),(R Z7515 u99 99),(R u1 Z17 1)⟩,⟨Z971,(R Z5096 u84 84),Z971,Z971⟩,⟨Z1834,(R Z5751 u127 127),Z1834,Z1834⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6672,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4447 u96 96),Z7704,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5221 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),Z5976,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3325,(R Z6827 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z472,(R Z4720 u127 127),Z472,Z472⟩,⟨Z1349,(R Z5425 u93 93),Z1349,Z1349⟩,⟨(R u57 Z2518 57),Z6184,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3574,Z6947,Z3574,Z3574⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4875 u76 76) u127 127),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1578,(R Z5594 u96 96),Z1578,Z1578⟩,⟨Z2719,Z6464,Z2719,Z2719⟩,⟨Z3799,Z7144,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4219,(R Z7576 u116 116),(R u65 Z33 65)⟩,⟨Z987,(R (R Z5123 u84 84) u96 96),Z987,Z987⟩,⟨Z1920,(R Z5788 u127 127),Z1920,Z1920⟩,⟨(R u121 Z2964 121),Z6731,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z294 u72 72),Z4490,(R Z7757 u116 116),(R Z294 u72 72)⟩,⟨(R u71 Z1171 71),(R Z5257 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z6018 u111 111),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3384,(R Z6856 u99 99),Z3384,Z3384⟩⟩,⟨⟨Z503,(R (R Z4756 u76 76) u84 84),Z503,Z503⟩,⟨Z1388,(R (R Z5442 u96 96) u127 127),Z1388,Z1388⟩,⟨(R (R Z2586 u54 54) u58 58),Z6256,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3642,(R Z6979 u111 111),Z3642,Z3642⟩⟩,⟨⟨(R (R u80 (R (R Z805 u72 72) u76 76) 80) u96 96),Z4921,(R (R u80 (R (R Z805 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z805 u72 72) u76 76) 80) u96 96)⟩,⟨(R u1 Z1678 1),(R Z5622 u96 96),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2771,(R Z6518 u108 108),Z2771,Z2771⟩,⟨Z3840,Z7247,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4308,(R Z7601 u108 108),(R u65 Z67 65)⟩,⟨(R Z1073 u93 93),(R Z5148 u84 84),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u104 Z1962 104),Z5828,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z3058 121),(R Z6762 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4603,(R Z7793 u108 108),(R u71 Z327 71)⟩,⟨(R (R Z1232 u72 72) u96 96),(R Z5312 u127 127),(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,⟨Z2250,Z6058,Z2250,Z2250⟩,⟨Z3449,Z6887,Z3449,Z3449⟩⟩,⟨⟨Z554,(R (R Z4800 u76 76) u96 96),Z554,Z554⟩,⟨Z1405,(R (R Z5511 u93 93) u96 96),Z1405,Z1405⟩,⟨Z2637,Z6364,Z2637,Z2637⟩,⟨Z3679,(R (R Z7020 u99 99) u116 116),Z3679,Z3679⟩⟩,⟨⟨Z866,(R (R Z4990 u96 96) u127 127),Z866,Z866⟩,⟨Z1743,(R Z5647 u96 96),Z1743,Z1743⟩,⟨Z2836,(R Z6564 u116 116),Z2836,Z2836⟩,⟨(R (R Z4000 u76 76) u96 96),Z7314,(R (R Z4000 u76 76) u96 96),(R (R Z4000 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨Z161,(R Z4400 u93 93),(R Z7636 u99 99),Z161⟩,⟨Z1108,(R (R Z5186 u84 84) u127 127),Z1108,Z1108⟩,⟨(R u112 (R u104 Z2061 104) 112),(R Z5861 u127 127),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u126 Z3208 126),(R Z6802 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4684,(R (R (R Z7849 u108 108) u111 111) u116 116),(R u65 Z421 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5371,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2321 u61 61),Z6108,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3524,Z6905,Z3524,Z3524⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4837 u76 76) u96 96) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5561 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2674,Z6408,Z2674,Z2674⟩,⟨Z3750,Z7084,Z3750,Z3750⟩⟩,⟨⟨Z915,(R Z5065 u84 84),Z915,Z915⟩,⟨Z1764,Z5696,Z1764,Z1764⟩,⟨(R Z2875 u127 127),Z6628,(R Z2875 u127 127),(R Z2875 u127 127)⟩,⟨(R Z4123 u84 84),(R Z7384 u108 108),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4184 u84 84),Z7521,(R u65 Z21 65)⟩,⟨Z975,(R (R (R Z5102 u84 84) u93 93) u96 96),Z975,Z975⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),(R Z5760 u127 127),(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨(R u121 Z2952 121),(R (R Z6704 u111 111) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z247,(R Z4455 u96 96),(R (R Z7716 u99 99) u116 116),Z247⟩,⟨(R u7 Z1141 7),(R Z5231 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z5988,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3351,(R Z6835 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z484,(R Z4730 u127 127),Z484,Z484⟩,⟨Z1363,(R Z5429 u93 93),Z1363,Z1363⟩,⟨(R u121 Z2542 121),Z6200,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,(R Z6955 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z719 7),(R Z4889 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5606 u96 96),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6484 u111 111),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3806,Z7175,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4242,(R Z7584 u108 108),(R u1 Z37 1)⟩,⟨Z992,(R Z5127 u84 84),Z992,Z992⟩,⟨Z1924,(R Z5806 u127 127),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6739,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z298,Z4506,(R Z7769 u99 99),Z298⟩,⟨Z1182,Z5283,Z1182,Z1182⟩,⟨Z2198,Z6026,Z2198,Z2198⟩,⟨Z3390,(R (R Z6865 u99 99) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z519,(R (R Z4766 u76 76) u84 84),Z519,Z519⟩,⟨Z1392,(R Z5480 u127 127),Z1392,Z1392⟩,⟨(R Z2607 u116 116),Z6272,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3649,Z6986,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z823 1),Z4950,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),(R Z5629 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2807 126),(R Z6526 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3864,(R Z7258 u99 99),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4348,(R Z7610 u116 116),(R u65 Z71 65)⟩,⟨Z1077,(R Z5159 u84 84),Z1077,Z1077⟩,⟨(R Z1975 u110 110),(R Z5834 u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u64 Z3088 64),Z6770,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4630,(R (R Z7801 u99 99) u116 116),(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),(R Z5336 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2257,Z6068,Z2257,Z2257⟩,⟨Z3455,Z6891,Z3455,Z3455⟩⟩,⟨⟨Z561,(R (R Z4818 u76 76) u93 93),Z561,Z561⟩,⟨Z1409,(R (R Z5516 u93 93) u96 96),Z1409,Z1409⟩,⟨(R Z2661 u116 116),Z6372,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3712,Z7026,Z3712,Z3712⟩⟩,⟨⟨Z882,Z5019,Z882,Z882⟩,⟨Z1750,(R (R Z5651 u96 96) u127 127),Z1750,Z1750⟩,⟨Z2849,(R Z6576 u99 99),Z2849,Z2849⟩,⟨(R Z4011 u76 76),(R Z7325 u99 99),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨Z165,(R Z4411 u93 93),(R Z7650 u116 116),Z165⟩,⟨Z1114,(R (R Z5191 u84 84) u127 127),Z1114,Z1114⟩,⟨(R u104 Z2068 104),(R Z5867 u127 127),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u64 Z3221 64),Z6807,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4692 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,Z5406,Z1322,Z1322⟩,⟨(R (R Z2345 u110 110) u111 111),Z6122,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3533,Z6911,Z3533,Z3533⟩⟩,⟨⟨Z652,(R Z4846 u76 76),Z652,Z652⟩,⟨(R u126 Z1544 126),(R (R Z5576 u93 93) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2678,Z6420,Z2678,Z2678⟩,⟨Z3756,Z7098,Z3756,Z3756⟩⟩,⟨⟨Z938,(R Z5071 u84 84),Z938,Z938⟩,⟨Z1789,Z5700,Z1789,Z1789⟩,⟨Z2885,(R (R Z6642 u99 99) u111 111),Z2885,Z2885⟩,⟨(R (R Z4134 u84 84) u93 93),Z7491,(R (R Z4134 u84 84) u93 93),(R (R Z4134 u84 84) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4147 u84 84),Z7503,(R u1 Z6 1)⟩,⟨Z958,(R Z5085 u84 84),Z958,Z958⟩,⟨Z1821,(R Z5706 u127 127),Z1821,Z1821⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6652 u99 99),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4422 u96 96),(R Z7676 u116 116),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1123,Z5198,Z1123,Z1123⟩,⟨(R u57 Z2086 57),Z5954,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6814 u108 108),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z452,Z4704,Z452,Z452⟩,⟨Z1336,(R Z5417 u127 127),Z1336,Z1336⟩,⟨(R Z2423 u48 48),Z6136,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3550,Z6923,Z3550,Z3550⟩⟩,⟨⟨(R u80 Z679 80),(R Z4864 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1554,(R (R Z5586 u93 93) u127 127),Z1554,Z1554⟩,⟨Z2683,(R Z6442 u116 116),Z2683,Z2683⟩,⟨Z3778,Z7119,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4197 u93 93),Z7538,(R u65 Z26 65)⟩,⟨Z980,(R (R Z5113 u84 84) u93 93),Z980,Z980⟩,⟨Z1893,(R Z5778 u127 127),Z1893,Z1893⟩,⟨(R u121 Z2957 121),Z6715,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z269,(R Z4463 u96 96),(R Z7734 u99 99),Z269⟩,⟨(R u7 Z1149 7),(R Z5241 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6000,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3359,(R Z6846 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R Z489 u76 76),(R Z4747 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1375,(R Z5434 u96 96),Z1375,Z1375⟩,⟨(R u121 Z2551 121),(R Z6224 u111 111),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3610,(R Z6967 u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4896 u76 76),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u64 Z1615 64),(R Z5612 u96 96),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2758,Z6496,Z2758,Z2758⟩,⟨Z3822,Z7217,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4263 u96 96),Z7591,(R u1 Z42 1)⟩,⟨Z1041,(R Z5134 u84 84),Z1041,Z1041⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5811,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3029 57),Z6751,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4539,(R (R Z7779 u99 99) u111 111),(R u7 Z308 7)⟩,⟨Z1199,Z5300,Z1199,Z1199⟩,⟨(R (R Z2238 u108 108) u111 111),Z6038,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3425,(R Z6872 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R Z541 u76 76),(R Z4774 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1398,Z5500,Z1398,Z1398⟩,⟨Z2613,Z6350,Z2613,Z2613⟩,⟨Z3666,Z7001,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4966 u93 93) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,(R Z5640 u96 96),Z1726,Z1726⟩,⟨(R u126 Z2816 126),Z6538,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3966,(R (R Z7276 u99 99) u116 116),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4371 u93 93) u96 96),(R Z7621 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5171 u84 84) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z5854,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z6793,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4646 u127 127),(R (R (R Z7827 u99 99) u108 108) u111 111),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z5346 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2266,(R Z6086 u108 108),Z2266,Z2266⟩,⟨Z3503,(R Z6897 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z609,(R (R Z4826 u76 76) u96 96),Z609,Z609⟩,⟨Z1414,(R (R Z5531 u93 93) u127 127),Z1414,Z1414⟩,⟨Z2667,(R Z6386 u108 108),Z2667,Z2667⟩,⟨Z3729,Z7043,Z3729,Z3729⟩⟩,⟨⟨Z908,(R Z5056 u127 127),Z908,Z908⟩,⟨Z1757,Z5670,Z1757,Z1757⟩,⟨Z2855,(R Z6596 u116 116),Z2855,Z2855⟩,⟨(R Z4039 u76 76),(R Z7339 u108 108),(R Z4039 u76 76),(R Z4039 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4160 u84 84),Z7512,(R u1 Z14 1)⟩,⟨(R Z967 u84 84),(R (R Z5089 u84 84) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1828,Z5741,Z1828,Z1828⟩,⟨(R u57 Z2945 57),(R Z6666 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4435 u96 96),(R Z7693 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1127,(R Z5208 u93 93),Z1127,Z1127⟩,⟨(R u121 Z2115 121),Z5964,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3319,Z6820,Z3319,Z3319⟩⟩,⟨⟨Z461,Z4711,Z461,Z461⟩,⟨Z1340,(R Z5421 u93 93),Z1340,Z1340⟩,⟨Z2507,Z6168,Z2507,Z2507⟩,⟨Z3569,(R Z6928 u108 108),Z3569,Z3569⟩⟩,⟨⟨Z686,(R Z4871 u76 76),Z686,Z686⟩,⟨Z1566,(R Z5590 u96 96),Z1566,Z1566⟩,⟨Z2689,Z6452,Z2689,Z2689⟩,⟨Z3784,(R Z7133 u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4206,Z7569,(R u65 Z30 65)⟩,⟨Z984,(R (R Z5118 u84 84) u96 96),Z984,Z984⟩,⟨Z1903,Z5783,Z1903,Z1903⟩,⟨(R u121 Z2961 121),Z6722,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z290,(R (R Z4468 u96 96) u127 127),(R (R Z7750 u99 99) u108 108),Z290⟩,⟨(R u71 Z1165 71),(R Z5245 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6008,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3376,(R Z6852 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z493,(R (R Z4753 u76 76) u84 84),Z493,Z493⟩,⟨Z1384,(R Z5439 u96 96),Z1384,Z1384⟩,⟨(R (R Z2581 u54 54) u58 58),Z6244,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3620,(R Z6975 u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4902 u76 76) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),(R Z5619 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2767,(R Z6508 u99 99),Z2767,Z2767⟩,⟨Z3830,Z7227,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4291,Z7596,(R u65 Z64 65)⟩,⟨Z1056,(R Z5138 u84 84),Z1056,Z1056⟩,⟨Z1956,(R Z5815 u127 127),Z1956,Z1956⟩,⟨(R u121 Z3046 121),(R Z6757 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4587 u127 127),(R Z7785 u116 116),(R u71 Z324 71)⟩,⟨Z1207,(R Z5309 u127 127),Z1207,Z1207⟩,⟨Z2244,Z6052,Z2244,Z2244⟩,⟨Z3443,(R Z6883 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z548,(R Z4797 u76 76),Z548,Z548⟩,⟨Z1402,(R Z5508 u127 127),Z1402,Z1402⟩,⟨Z2632,Z6358,Z2632,Z2632⟩,⟨Z3674,(R Z7016 u99 99),Z3674,Z3674⟩⟩,⟨⟨(R u65 Z856 65),(R Z4979 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1736,(R Z5644 u96 96),Z1736,Z1736⟩,⟨Z2827,(R Z6554 u108 108),Z2827,Z2827⟩,⟨(R Z3991 u76 76),(R Z7289 u108 108),(R Z3991 u76 76),(R Z3991 u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R Z4387 u93 93),(R Z7631 u111 111),Z141⟩,⟨Z1105,(R (R Z5182 u84 84) u127 127),Z1105,Z1105⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5858,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z3199 126),Z6797,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4679,(R (R Z7831 u99 99) u111 111),(R u1 Z398 1)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5350 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6098,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3517,Z6901,Z3517,Z3517⟩⟩,⟨⟨Z623,(R (R Z4834 u76 76) u96 96),Z623,Z623⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5550 u93 93) u127 127),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2671,Z6398,Z2671,Z2671⟩,⟨Z3738,Z7056,Z3738,Z3738⟩⟩,⟨⟨(R Z912 u84 84),(R Z5061 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1761,Z5682,Z1761,Z1761⟩,⟨(R Z2872 u127 127),(R Z6614 u108 108),(R Z2872 u127 127),(R Z2872 u127 127)⟩,⟨(R Z4072 u96 96),Z7371,(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4172 u84 84),Z7516,(R u1 Z18 1)⟩,⟨Z972,(R Z5097 u84 84),Z972,Z972⟩,⟨Z1838,(R Z5752 u127 127),Z1838,Z1838⟩,⟨(R u121 Z2949 121),(R (R Z6692 u108 108) u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4448 u96 96),(R Z7705 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5222 u93 93) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),Z5980,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3326,Z6829,Z3326,Z3326⟩⟩,⟨⟨Z473,Z4722,Z473,Z473⟩,⟨Z1355,(R Z5426 u93 93),Z1355,Z1355⟩,⟨(R u121 Z2535 121),Z6188,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,Z6948,Z3579,Z3579⟩⟩,⟨⟨(R Z703 u110 110),(R Z4879 u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1579,(R Z5595 u96 96),Z1579,Z1579⟩,⟨Z2735,(R Z6468 u99 99),Z2735,Z2735⟩,⟨Z3800,(R (R Z7154 u99 99) u108 108),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4223,Z7578,(R u65 Z34 65)⟩,⟨Z988,(R (R Z5124 u84 84) u96 96),Z988,Z988⟩,⟨Z1921,Z5792,Z1921,Z1921⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6735,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z295 u72 72),Z4494,(R (R Z7763 u108 108) u111 111),(R Z295 u72 72)⟩,⟨(R u71 Z1172 71),Z5274,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,(R Z6020 u111 111),Z2189,Z2189⟩,⟨Z3385,(R Z6859 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z514,(R (R Z4758 u76 76) u84 84),Z514,Z514⟩,⟨Z1389,(R Z5453 u127 127),Z1389,Z1389⟩,⟨Z2592,Z6260,Z2592,Z2592⟩,⟨Z3644,(R Z6980 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z811,Z4926,Z811,Z811⟩,⟨(R u65 Z1692 65),(R Z5623 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2800 126),(R Z6520 u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3854,Z7248,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4311 u127 127),(R Z7602 u111 111),(R u65 Z68 65)⟩,⟨(R Z1074 u93 93),(R Z5151 u84 84),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u104 Z1963 104),Z5829,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z3059 121),Z6765,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4611,(R (R Z7794 u111 111) u116 116),(R u71 Z328 71)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u96 96),(R Z5314 u96 96),(R (R (R Z1233 u72 72) u84 84) u96 96),(R (R (R Z1233 u72 72) u84 84) u96 96)⟩,⟨Z2251,Z6060,Z2251,Z2251⟩,⟨Z3451,Z6888,Z3451,Z3451⟩⟩,⟨⟨Z555,(R Z4811 u76 76),Z555,Z555⟩,⟨Z1406,(R (R Z5512 u93 93) u96 96),Z1406,Z1406⟩,⟨Z2652,Z6366,Z2652,Z2652⟩,⟨Z3707,(R Z7023 u108 108),Z3707,Z3707⟩⟩,⟨⟨Z875,(R Z5001 u127 127),Z875,Z875⟩,⟨Z1744,(R Z5648 u96 96),Z1744,Z1744⟩,⟨Z2837,Z6566,Z2837,Z2837⟩,⟨(R Z4002 u76 76),Z7320,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨Z162,(R Z4402 u93 93),(R Z7639 u108 108),Z162⟩,⟨Z1109,(R Z5188 u84 84),Z1109,Z1109⟩,⟨(R u104 Z2062 104),(R Z5862 u127 127),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),(R Z6804 u116 116),(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4686,(R (R Z7851 u108 108) u116 116),(R u65 Z422 65)⟩,⟨Z1316,(R Z5381 u127 127),Z1316,Z1316⟩,⟨Z2339,Z6114,Z2339,Z2339⟩,⟨Z3527,Z6906,Z3527,Z3527⟩⟩,⟨⟨(R Z649 u93 93),(R Z4839 u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5562 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2675,Z6410,Z2675,Z2675⟩,⟨Z3752,Z7086,Z3752,Z3752⟩⟩,⟨⟨(R Z916 u84 84),(R Z5068 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1773,(R Z5697 u127 127),Z1773,Z1773⟩,⟨(R Z2876 u127 127),(R Z6630 u99 99),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4124 u84 84),(R (R Z7392 u108 108) u111 111),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4186 u84 84) u127 127),(R Z7529 u116 116),(R u65 Z22 65)⟩,⟨Z976,(R (R Z5103 u84 84) u93 93),Z976,Z976⟩,⟨Z1871,Z5766,Z1871,Z1871⟩,⟨(R u121 Z2953 121),(R Z6708 u111 111),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z262,(R Z4456 u96 96),(R Z7717 u99 99),Z262⟩,⟨(R u7 Z1143 7),(R (R Z5234 u93 93) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2131,Z5990,Z2131,Z2131⟩,⟨Z3352,(R Z6837 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z485,(R Z4731 u127 127),Z485,Z485⟩,⟨Z1369,(R (R Z5430 u93 93) u127 127),Z1369,Z1369⟩,⟨(R u121 Z2544 121),Z6204,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3594,(R Z6957 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z720 7),(R Z4891 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R Z5607 u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6486 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3808,Z7179,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4243,(R Z7586 u116 116),(R u1 Z38 1)⟩,⟨Z1023,(R Z5128 u84 84),Z1023,Z1023⟩,⟨Z1931,Z5807,Z1931,Z1931⟩,⟨Z3018,(R Z6741 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z302 7),Z4508,(R Z7772 u108 108),(R u7 Z302 7)⟩,⟨Z1193,Z5287,Z1193,Z1193⟩,⟨Z2207,Z6028,Z2207,Z2207⟩,⟨Z3413,(R (R Z6866 u99 99) u111 111),Z3413,Z3413⟩⟩,⟨⟨Z531,(R (R (R Z4767 u76 76) u84 84) u127 127),Z531,Z531⟩,⟨Z1393,(R Z5487 u127 127),Z1393,Z1393⟩,⟨(R Z2608 u116 116),(R Z6280 u108 108),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3651,(R Z6988 u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z840 65),(R Z4951 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),(R Z5630 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2809 126),(R Z6528 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3866,(R Z7261 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z88,Z4352,(R Z7612 u99 99),Z88⟩,⟨Z1079,(R Z5163 u84 84),Z1079,Z1079⟩,⟨Z1977,Z5835,Z1977,Z1977⟩,⟨Z3091,(R Z6772 u99 99),Z3091,Z3091⟩⟩,⟨⟨(R u71 Z332 71),Z4632,(R (R Z7813 u108 108) u116 116),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),(R Z5338 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2258,(R Z6074 u99 99),Z2258,Z2258⟩,⟨Z3456,Z6892,Z3456,Z3456⟩⟩,⟨⟨Z562,(R (R Z4821 u76 76) u93 93),Z562,Z562⟩,⟨Z1410,(R (R Z5517 u93 93) u96 96),Z1410,Z1410⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6374 u99 99),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3713,(R (R Z7031 u108 108) u111 111),Z3713,Z3713⟩⟩,⟨⟨Z895,(R Z5020 u127 127),Z895,Z895⟩,⟨Z1752,(R (R Z5652 u96 96) u127 127),Z1752,Z1752⟩,⟨Z2850,Z6580,Z2850,Z2850⟩,⟨(R Z4014 u76 76),Z7326,(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨Z166,(R Z4416 u93 93),Z7652,Z166⟩,⟨Z1115,(R (R Z5192 u84 84) u127 127),Z1115,Z1115⟩,⟨(R u112 (R u104 Z2070 104) 112),(R Z5868 u127 127),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨Z3231,Z6808,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z430 65),Z4694,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1325,(R Z5407 u127 127),Z1325,Z1325⟩,⟨(R Z2347 u111 111),Z6124,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3534,Z6916,Z3534,Z3534⟩⟩,⟨⟨Z657,(R Z4847 u76 76),Z657,Z657⟩,⟨(R u126 Z1545 126),(R Z5577 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2679,(R Z6422 u99 99),Z2679,Z2679⟩,⟨Z3757,(R Z7103 u108 108),Z3757,Z3757⟩⟩,⟨⟨Z940,(R (R Z5072 u84 84) u127 127),Z940,Z940⟩,⟨Z1790,(R Z5701 u127 127),Z1790,Z1790⟩,⟨(R u64 Z2887 64),(R (R Z6644 u99 99) u111 111),(R u64 Z2887 64),(R u64 Z2887 64)⟩,⟨(R (R Z4136 u84 84) u93 93),(R Z7497 u108 108),(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4151 u84 84),Z7506,(R u1 Z7 1)⟩,⟨Z961,(R Z5086 u84 84),Z961,Z961⟩,⟨Z1822,(R Z5707 u127 127),Z1822,Z1822⟩,⟨(R u57 Z2939 57),(R Z6658 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4423 u96 96),(R (R Z7683 u108 108) u116 116),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1124,Z5205,Z1124,Z1124⟩,⟨(R u57 Z2089 57),Z5956,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6816 u116 116),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z453,(R Z4706 u127 127),Z453,Z453⟩,⟨Z1337,(R (R Z5418 u93 93) u96 96),Z1337,Z1337⟩,⟨(R Z2425 u48 48),(R Z6142 u99 99),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3563,Z6924,Z3563,Z3563⟩⟩,⟨⟨(R u80 Z680 80),(R Z4866 u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1557,(R Z5587 u96 96),Z1557,Z1557⟩,⟨Z2684,(R Z6444 u116 116),Z2684,Z2684⟩,⟨Z3780,(R Z7121 u99 99),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4199 u93 93),(R (R Z7562 u108 108) u116 116),(R u65 Z27 65)⟩,⟨Z981,(R (R (R Z5114 u84 84) u93 93) u127 127),Z981,Z981⟩,⟨Z1894,Z5779,Z1894,Z1894⟩,⟨(R u121 Z2958 121),Z6717,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z270,(R Z4464 u96 96),(R Z7737 u108 108),Z270⟩,⟨(R u71 Z1158 71),(R Z5242 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6002 u99 99),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3372,Z6848,Z3372,Z3372⟩⟩,⟨⟨(R Z490 u76 76),(R Z4749 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1376,(R Z5435 u96 96),Z1376,Z1376⟩,⟨Z2556,(R Z6228 u116 116),Z2556,Z2556⟩,⟨Z3611,(R Z6968 u111 111),Z3611,Z3611⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4899 u76 76),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R Z1627 u16 16) u30 30),(R Z5614 u96 96),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨Z2761,Z6500,Z2761,Z2761⟩,⟨Z3823,Z7218,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4264 u96 96),(R Z7593 u108 108),(R u1 Z44 1)⟩,⟨Z1044,(R Z5135 u84 84),Z1044,Z1044⟩,⟨(R u104 Z1951 104),Z5812,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z3030 57),Z6753,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4543,(R (R Z7780 u99 99) u116 116),(R u7 Z309 7)⟩,⟨Z1200,Z5301,Z1200,Z1200⟩,⟨(R (R Z2239 u99 99) u108 108),Z6040,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3427,(R (R Z6878 u108 108) u111 111),Z3427,Z3427⟩⟩,⟨⟨(R Z543 u76 76),(R Z4782 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1399,(R Z5502 u127 127),Z1399,Z1399⟩,⟨Z2619,Z6352,Z2619,Z2619⟩,⟨Z3670,(R Z7002 u99 99),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z851 65),(R Z4968 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,(R Z5641 u96 96),Z1729,Z1729⟩,⟨(R u126 Z2818 126),(R Z6542 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z3979 u76 76) u84 84),(R Z7277 u99 99),(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4372 u93 93) u96 96),Z7622,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5178 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z5855,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6794,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z387,(R Z4647 u127 127),(R (R (R Z7828 u99 99) u108 108) u116 116),Z387⟩,⟨(R u121 Z1277 121),(R Z5347 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2268 u48 48),(R Z6090 u111 111),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3505,(R Z6898 u111 111),Z3505,Z3505⟩⟩,⟨⟨Z615,(R (R Z4828 u76 76) u96 96),Z615,Z615⟩,⟨Z1424,(R (R Z5541 u93 93) u127 127),Z1424,Z1424⟩,⟨Z2668,(R Z6390 u111 111),Z2668,Z2668⟩,⟨Z3732,Z7044,Z3732,Z3732⟩⟩,⟨⟨Z909,(R Z5058 u84 84),Z909,Z909⟩,⟨Z1758,(R Z5671 u127 127),Z1758,Z1758⟩,⟨Z2857,Z6600,Z2857,Z2857⟩,⟨(R Z4044 u76 76),(R Z7360 u116 116),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4167 u84 84),Z7513,(R u1 Z15 1)⟩,⟨(R Z968 u84 84),(R Z5090 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1832,Z5744,Z1832,Z1832⟩,⟨(R u57 Z2946 57),(R Z6668 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4439 u96 96),(R Z7695 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1128,(R Z5209 u96 96),Z1128,Z1128⟩,⟨(R u121 Z2117 121),Z5968,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3320,(R Z6822 u99 99),Z3320,Z3320⟩⟩,⟨⟨Z462,Z4716,Z462,Z462⟩,⟨Z1341,(R Z5422 u93 93),Z1341,Z1341⟩,⟨(R u57 Z2509 57),Z6172,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,(R Z6929 u111 111),Z3570,Z3570⟩⟩,⟨⟨(R u80 Z689 80),(R Z4872 u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1574,(R Z5592 u96 96),Z1574,Z1574⟩,⟨Z2690,Z6456,Z2690,Z2690⟩,⟨Z3789,(R Z7141 u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4211,Z7572,(R u65 Z31 65)⟩,⟨Z985,(R (R Z5121 u84 84) u96 96),Z985,Z985⟩,⟨Z1908,(R Z5785 u127 127),Z1908,Z1908⟩,⟨(R u121 Z2962 121),(R Z6724 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z291,Z4478,(R (R Z7752 u99 99) u116 116),Z291⟩,⟨(R u71 Z1167 71),(R (R Z5246 u96 96) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6014 u108 108),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3378,(R Z6854 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z496,(R (R (R Z4754 u76 76) u84 84) u93 93),Z496,Z496⟩,⟨Z1385,(R Z5440 u96 96),Z1385,Z1385⟩,⟨(R (R Z2582 u54 54) u58 58),Z6248,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3632,Z6976,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4903 u76 76) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R Z5620 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2769,Z6510,Z2769,Z2769⟩,⟨Z3833,(R Z7244 u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4299,(R Z7598 u99 99),(R u65 Z65 65)⟩,⟨(R Z1070 u93 93),(R Z5142 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1957,(R Z5816 u127 127),Z1957,Z1957⟩,⟨(R u121 Z3047 121),Z6758,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4590,(R (R Z7791 u108 108) u111 111),(R u71 Z325 71)⟩,⟨Z1212,Z5310,Z1212,Z1212⟩,⟨Z2245,Z6054,Z2245,Z2245⟩,⟨Z3446,Z6884,Z3446,Z3446⟩⟩,⟨⟨Z549,(R (R Z4798 u76 76) u127 127),Z549,Z549⟩,⟨Z1403,(R (R Z5509 u93 93) u96 96),Z1403,Z1403⟩,⟨Z2634,Z6360,Z2634,Z2634⟩,⟨Z3675,(R (R Z7018 u99 99) u108 108),Z3675,Z3675⟩⟩,⟨⟨Z859,(R Z4981 u96 96),Z859,Z859⟩,⟨Z1740,(R Z5645 u96 96),Z1740,Z1740⟩,⟨Z2828,(R Z6560 u111 111),Z2828,Z2828⟩,⟨(R (R Z3995 u76 76) u93 93),Z7308,(R (R Z3995 u76 76) u93 93),(R (R Z3995 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨Z158,(R Z4390 u93 93),(R Z7632 u116 116),Z158⟩,⟨Z1106,(R Z5184 u84 84),Z1106,Z1106⟩,⟨(R u71 Z2019 71),(R Z5859 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3204 126),Z6798,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4682,(R (R Z7832 u99 99) u116 116),(R u65 Z415 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5351 u96 96) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6100,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3519,Z6903,Z3519,Z3519⟩⟩,⟨⟨Z625,(R (R Z4835 u76 76) u96 96),Z625,Z625⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5551 u93 93),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2672,Z6400,Z2672,Z2672⟩,⟨Z3739,Z7062,Z3739,Z3739⟩⟩,⟨⟨(R Z913 u84 84),(R Z5063 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1762,Z5693,Z1762,Z1762⟩,⟨(R Z2873 u127 127),(R Z6620 u111 111),(R Z2873 u127 127),(R Z2873 u127 127)⟩,⟨Z4116,(R (R Z7379 u99 99) u108 108),Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4179 u84 84),(R Z7518 u108 108),(R u65 Z19 65)⟩,⟨Z973,(R Z5100 u84 84),Z973,Z973⟩,⟨(R Z1839 u40 40),Z5755,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u121 Z2950 121),(R (R Z6694 u108 108) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4451 u96 96),(R Z7708 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5223 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),Z5984,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3328,Z6830,Z3328,Z3328⟩⟩,⟨⟨Z476,Z4724,Z476,Z476⟩,⟨Z1358,(R Z5427 u93 93),Z1358,Z1358⟩,⟨(R u121 Z2538 121),Z6192,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3589,Z6950,Z3589,Z3589⟩⟩,⟨⟨Z705,(R Z4881 u76 76),Z705,Z705⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5596 u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6472,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3801,(R (R Z7155 u99 99) u111 111),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z35,Z4231,Z7579,Z35⟩,⟨Z989,(R (R Z5125 u84 84) u96 96),Z989,Z989⟩,⟨Z1922,Z5794,Z1922,Z1922⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6737,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z296 u72 72),Z4496,(R (R Z7764 u108 108) u116 116),(R Z296 u72 72)⟩,⟨(R u71 Z1174 71),Z5275,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2194,(R Z6022 u116 116),Z2194,Z2194⟩,⟨Z3386,(R Z6861 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z515,(R (R Z4759 u76 76) u84 84),Z515,Z515⟩,⟨Z1390,(R Z5463 u127 127),Z1390,Z1390⟩,⟨Z2596,Z6264,Z2596,Z2596⟩,⟨Z3645,Z6983,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z814 1),Z4927,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R (R Z5624 u96 96) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2803 126),(R Z6522 u111 111),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3859,(R Z7250 u99 99),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4316 u93 93),(R Z7603 u116 116),(R u65 Z69 65)⟩,⟨(R Z1075 u93 93),(R Z5155 u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u104 Z1966 104),(R Z5831 u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z3060 121),Z6766,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4616,(R Z7796 u116 116),(R u71 Z329 71)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),Z5321,(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨Z2252,Z6062,Z2252,Z2252⟩,⟨Z3452,Z6889,Z3452,Z3452⟩⟩,⟨⟨Z556,(R (R Z4812 u76 76) u127 127),Z556,Z556⟩,⟨Z1407,(R (R Z5513 u93 93) u96 96),Z1407,Z1407⟩,⟨Z2657,Z6368,Z2657,Z2657⟩,⟨Z3708,(R Z7024 u111 111),Z3708,Z3708⟩⟩,⟨⟨Z877,Z5008,Z877,Z877⟩,⟨Z1746,(R (R Z5649 u96 96) u127 127),Z1746,Z1746⟩,⟨Z2839,Z6568,Z2839,Z2839⟩,⟨(R Z4004 u76 76),Z7322,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨Z163,(R Z4404 u93 93),(R Z7641 u116 116),Z163⟩,⟨Z1112,(R (R Z5189 u84 84) u127 127),Z1112,Z1112⟩,⟨(R u112 (R u104 Z2064 104) 112),Z5864,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u64 Z3219 64),Z6805,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4688,(R (R Z7852 u111 111) u116 116),(R u65 Z424 65)⟩,⟨Z1317,Z5388,Z1317,Z1317⟩,⟨(R (R Z2342 u110 110) u111 111),Z6116,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3530,Z6909,Z3530,Z3530⟩⟩,⟨⟨(R Z650 u93 93),(R Z4840 u76 76),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5565 u93 93) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2676,Z6412,Z2676,Z2676⟩,⟨Z3754,Z7096,Z3754,Z3754⟩⟩,⟨⟨Z917,(R Z5069 u84 84),Z917,Z917⟩,⟨Z1787,Z5698,Z1787,Z1787⟩,⟨(R Z2877 u127 127),(R Z6632 u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨(R Z4127 u84 84),(R (R Z7393 u108 108) u116 116),(R Z4127 u84 84),(R Z4127 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4187 u84 84) u127 127),Z7531,(R u65 Z23 65)⟩,⟨Z977,(R (R Z5107 u84 84) u93 93),Z977,Z977⟩,⟨Z1876,Z5774,Z1876,Z1876⟩,⟨(R u121 Z2954 121),(R Z6710 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z265,(R Z4458 u96 96),(R (R Z7728 u108 108) u116 116),Z265⟩,⟨(R u7 Z1145 7),(R Z5235 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z5992,Z2136,Z2136⟩,⟨Z3353,Z6839,Z3353,Z3353⟩⟩,⟨⟨Z486,(R Z4732 u127 127),Z486,Z486⟩,⟨Z1372,(R Z5431 u96 96),Z1372,Z1372⟩,⟨(R u121 Z2547 121),(R Z6206 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3595,Z6961,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z722 7),(R Z4892 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5608 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2745 u61 61),(R Z6488 u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3809,(R Z7185 u111 111),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4248,Z7588,(R u1 Z39 1)⟩,⟨Z1030,(R Z5129 u84 84),Z1030,Z1030⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5808,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3019 57),(R Z6744 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4510 u127 127),(R Z7774 u116 116),(R u7 Z304 7)⟩,⟨Z1194,Z5288,Z1194,Z1194⟩,⟨Z2210,Z6030,Z2210,Z2210⟩,⟨Z3420,(R (R Z6867 u99 99) u116 116),Z3420,Z3420⟩⟩,⟨⟨Z535,(R Z4768 u76 76),Z535,Z535⟩,⟨Z1394,Z5494,Z1394,Z1394⟩,⟨(R Z2610 u116 116),(R Z6284 u111 111),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3653,(R Z6990 u116 116),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z843 65),(R Z4952 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R (R Z5631 u96 96) u127 127),Z1712,Z1712⟩,⟨(R u126 Z2812 126),Z6532,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3868,(R Z7262 u111 111),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4356,(R (R Z7614 u99 99) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z5167 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z5836 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3095 u58 58),Z6773,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z4636,(R (R Z7819 u99 99) u108 108),(R (R u71 Z333 71) u72 72)⟩,⟨(R u121 Z1265 121),(R Z5340 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2262,(R Z6076 u99 99),Z2262,Z2262⟩,⟨Z3498,Z6893,Z3498,Z3498⟩⟩,⟨⟨Z566,(R (R Z4822 u76 76) u93 93),Z566,Z566⟩,⟨Z1411,(R (R Z5518 u93 93) u96 96),Z1411,Z1411⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6376 u99 99),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3715,(R (R Z7032 u108 108) u116 116),Z3715,Z3715⟩⟩,⟨⟨Z897,Z5045,Z897,Z897⟩,⟨Z1753,Z5661,Z1753,Z1753⟩,⟨Z2851,(R Z6588 u108 108),Z2851,Z2851⟩,⟨(R Z4016 u76 76),(R Z7329 u111 111),(R Z4016 u76 76),(R Z4016 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4418 u93 93) u127 127),Z7659,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1118,Z5193,Z1118,Z1118⟩,⟨(R u112 (R u104 Z2073 104) 112),Z5869,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6809,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4696,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1326,Z5413,Z1326,Z1326⟩,⟨Z2413,Z6126,Z2413,Z2413⟩,⟨Z3545,Z6919,Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4848 u76 76) u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1546 126),(R (R Z5580 u93 93) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2680,(R Z6424 u99 99),Z2680,Z2680⟩,⟨Z3763,(R Z7105 u116 116),Z3763,Z3763⟩⟩,⟨⟨Z942,(R Z5073 u84 84),Z942,Z942⟩,⟨Z1791,Z5702,Z1791,Z1791⟩,⟨(R u104 Z2907 104),(R (R Z6646 u99 99) u116 116),(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨(R (R Z4139 u84 84) u96 96),(R Z7499 u116 116),(R (R Z4139 u84 84) u96 96),(R (R Z4139 u84 84) u96 96)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30744 ok30744)
