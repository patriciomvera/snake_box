import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s18639 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1117024657037197336) (lf 90119) (lf 90119)) (node (lf 101717107859607) (lf 6567707497755597504520) (lf 101717107859607) (lf 101717107859607)) (node (lf 7449976939) (lf 1098987168514900038) (lf 7449976939) (lf 7449976939)) (lf 3285391)) (node (node (lf 3154239495) (lf 927843786141843514) (lf 3154239495) (lf 3154239495)) (node (lf 1581247) (lf 1098953083654438920) (lf 1581247) (lf 1581247)) (lf 7986667575) (lf 13087244312)) (node (node (lf 6107389979) (lf 1004400582565707784) (lf 6107389979) (lf 6107389979)) (node (lf 43435743043599) (lf 846758099712180244) (lf 43435743043599) (lf 43435743043599)) (lf 2023647) (lf 113262784905294)) (node (node (lf 1342130966160039946) (lf 1004418177570586674) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 778331) (lf 8560136024794692288562) (lf 778331) (lf 778331)) (lf 3506479) (lf 9150512881256066826256))) (node (node (node (lf 7158066364012550996100) (lf 927847081589604380) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362543129) (lf 747672312182259720) (lf 4362543129) (lf 4362543129)) (lf 7584210991) (lf 3416479)) (node (node (lf 1543675923) (lf 963875879816708160) (lf 1543675923) (lf 1543675923)) (node (lf 1597507) (lf 828760191729549324) (lf 1597507) (lf 1597507)) (lf 66527500640313) (lf 963865988708352046)) (node (node (lf 1319067) (lf 122606686879756) (lf 1319067) (lf 1319067)) (node (lf 63228026216531) (lf 6789203551122010554406) (lf 63228026216531) (lf 63228026216531)) (lf 8657838145) (lf 79166716444688)) (node (node (lf 11745452175) (lf 122607895412792) (lf 11745452175) (lf 11745452175)) (node (lf 1876163) (lf 7305757431078695960632) (lf 1876163) (lf 1876163)) (lf 3506497) (lf 8321728536))) (node (node (node (lf 11208417415) (lf 819750798014988334) (lf 11208417415) (lf 11208417415)) (node (lf 94905178124558541550665754) (lf 8560090965708674318344) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1657395039200723048) (lf 864770297789153296)) (node (node (lf 1946329107) (lf 1117002666804510792) (lf 1946329107) (lf 1946329107)) (node (lf 98531217821732469624815622) (lf 6567788569145960087572) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1153058410180968632) (lf 1116992774085738550)) (node (node (lf 2214797329) (lf 122605479165972) (lf 2214797329) (lf 2214797329)) (node (lf 48934106587159) (lf 8560136018197622521894) (lf 48934106587159) (lf 48934106587159)) (lf 3326221) (lf 1116971880478375952)) (node (node (lf 3959840787) (lf 1044943978019749958) (lf 3959840787) (lf 3959840787)) (node (lf 7047274535) (lf 101160975941688) (lf 7047274535) (lf 7047274535)) (lf 3244363) (lf 102262903357464))) (node (node (node (lf 2885787659) (lf 1116988373153349678) (lf 2885787659) (lf 2885787659)) (node (lf 4362575931) (lf 846751503984590856) (lf 4362575931) (lf 4362575931)) (lf 16577880243) (lf 105564055535640)) (node (node (lf 48930482233365) (lf 131948912312410) (lf 48930482233365) (lf 48930482233365)) (node (lf 48933166948361) (lf 7305712375291212873748) (lf 48933166948361) (lf 48933166948361)) (lf 1056863) (lf 1080969474624847936)) (node (node (lf 1035923583015338118) (lf 1004411579695415334) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 66526426882073) (lf 7748461266753439596586) (lf 66526426882073) (lf 66526426882073)) (lf 3522845) (lf 9150404794865009737744)) (node (node (lf 7852154901) (lf 134155384815704) (lf 7852154901) (lf 7852154901)) (node (lf 66528037642313) (lf 1044938474891575356) (lf 66528037642313) (lf 66528037642313)) (lf 3318163) (lf 963883575726948376)))) (node (node (node (node (lf 1106053) (lf 900815587817930780) (lf 1106053) (lf 1106053)) (node (lf 9076653869361651925158) (lf 666607517547266056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7181262891) (lf 3506545)) (node (node (lf 7600842263877932630150) (lf 7600959383852160712768) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1581121) (lf 747678904554258444) (lf 1581121) (lf 1581121)) (lf 16712130743) (lf 113260637044764)) (node (node (lf 18143888187405) (lf 860290892048072712) (lf 18143888187405) (lf 18143888187405)) (node (lf 16040714439) (lf 1044916484390289428) (lf 16040714439) (lf 16040714439)) (lf 1827007) (lf 1080981571400237142)) (node (node (lf 12550758539) (lf 1099000916571226162) (lf 12550758539) (lf 12550758539)) (node (lf 1827023) (lf 1044932977064706098) (lf 1827023) (lf 1827023)) (lf 3473719) (lf 1080943082923048976))) (node (node (node (lf 1543577607) (lf 105561438289948) (lf 1543577607) (lf 1543577607)) (node (lf 4362543129) (lf 6936741458422261956616) (lf 4362543129) (lf 4362543129)) (lf 16175194287) (lf 3383707)) (node (node (lf 5570256915) (lf 1116998268757999680) (lf 5570256915) (lf 5570256915)) (node (lf 680003) (lf 891813885987192844) (lf 680003) (lf 680003)) (lf 136905775554793) (lf 107214061436974)) (node (node (lf 1269911) (lf 14965833740) (lf 1269911) (lf 1269911)) (node (lf 12470404365078690807826) (lf 801731999043043366) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3162371) (lf 900799095143333904)) (node (node (lf 8781505959233624260750) (lf 1004411581171810364) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1892547) (lf 8560136028093227171896) (lf 1892547) (lf 1892547)) (lf 3195205) (lf 963865983540641816))) (node (node (node (lf 1140924423) (lf 864786792409727022) (lf 1140924423) (lf 1140924423)) (node (lf 138001394393267) (lf 7305739390291907379208) (lf 138001394393267) (lf 138001394393267)) (lf 17248952553) (lf 963859940119330832)) (node (node (lf 1237015) (lf 1117002667073142856) (lf 1237015) (lf 1237015)) (node (lf 7896134315035445444742) (lf 7748380189865518874644) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8255332443) (lf 102265520914490)) (node (node (lf 6509830161) (lf 122605479329812) (lf 6509830161) (lf 6509830161)) (node (lf 47834326425623) (lf 1098969576328691750) (lf 47834326425623) (lf 47834326425623)) (lf 3457297) (lf 7084333429808762830864)) (node (node (lf 133603213631667) (lf 122609640030282) (lf 133603213631667) (lf 133603213631667)) (node (lf 16040927463) (lf 1044936275868319800) (lf 16040927463) (lf 16040927463)) (lf 3457359) (lf 105559156588568))) (node (node (node (lf 11476885643) (lf 7379562420672666271798) (lf 11476885643) (lf 11476885643)) (node (lf 8389107771) (lf 1044909887320522760) (lf 8389107771) (lf 8389107771)) (lf 9224480056519836713138) (lf 109964249595928)) (node (node (lf 48930482233353) (lf 136347764326496) (lf 48930482233353) (lf 48930482233353)) (node (lf 12101532535098123534344) (lf 9002812830075578630164) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 909407) (lf 963880282359513160)) (node (node (lf 319497) (lf 1044957720237375526) (lf 319497) (lf 319497)) (node (lf 66526426767385) (lf 9002839863767970807850) (lf 66526426767385) (lf 66526426767385)) (lf 3490079) (lf 7600923328666862616592)) (node (node (lf 499733) (lf 1099005867393450088) (lf 499733) (lf 499733)) (node (lf 13282196226605860044872) (lf 1044943972181000260) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3473761) (lf 113258019799064)))) (node (node (node (node (lf 1597573) (lf 1080959575597105180) (lf 1597573) (lf 1597573)) (node (lf 1515577) (lf 6272640657369000624136) (lf 1515577) (lf 1515577)) (lf 68727060930667) (lf 3424633)) (node (node (lf 1224988445433233416) (lf 8855337980866691924032) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11806492703664705601568) (lf 81371108376588) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16577781943) (lf 131954482479132)) (node (node (lf 270351) (lf 1004418174752014344) (lf 270351) (lf 270351)) (node (lf 1695945) (lf 1098959680724205588) (lf 1695945) (lf 1695945)) (lf 8658067569) (lf 131952334995552)) (node (node (lf 1540266) (lf 122607895085112) (lf 1540266) (lf 1540266)) (node (lf 12987084341976450662432) (lf 9002902918560800620594) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3391803) (lf 95660598853656))) (node (node (node (lf 4764917767) (lf 109959484866588) (lf 4764917767) (lf 4764917767)) (node (lf 136902151184567) (lf 8560054936911655288840) (lf 136902151184567) (lf 136902151184567)) (lf 16040911023) (lf 100066497421366)) (node (node (lf 12013707411) (lf 927851480844189768) (lf 12013707411) (lf 12013707411)) (node (lf 178125716103234) (lf 1098979471933243404) (lf 178125716103234) (lf 178125716103234)) (lf 141303956283577) (lf 95668451377198)) (node (node (lf 1237135) (lf 127556167467020) (lf 1237135) (lf 1237135)) (node (lf 2007251) (lf 6936804525309719674918) (lf 2007251) (lf 2007251)) (lf 3285391) (lf 1080943082922508304)) (node (node (lf 12953444497) (lf 1099000917242314812) (lf 12953444497) (lf 12953444497)) (node (lf 1990851) (lf 101160036368440) (lf 1990851) (lf 1990851)) (lf 3342661) (lf 95665833492504))) (node (node (node (lf 4899151881) (lf 8855337970971087274030) (lf 4899151881) (lf 4899151881)) (node (lf 138001260109979) (lf 8560117987306438590472) (lf 138001260109979) (lf 138001260109979)) (lf 7852679219) (lf 1080953530431176720)) (node (node (lf 5838921751) (lf 9150666037728258162766) (lf 5838921751) (lf 5838921751)) (node (lf 1646665) (lf 6567806583544469602324) (lf 1646665) (lf 1646665)) (lf 16846250171) (lf 900827140743299136)) (node (node (lf 1400995) (lf 1098983322371915796) (lf 1400995) (lf 1400995)) (node (lf 1108007568553951382) (lf 9003056034351061729318) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3424537) (lf 783705506039840784)) (node (node (lf 1089971177395601554) (lf 134155384815690) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16040911047) (lf 103359999148092) (lf 16040911047) (lf 16040911047)) (lf 3424599) (lf 105561438289944))) (node (node (node (lf 147336437276682) (lf 1080963973644025910) (lf 147336437276682) (lf 147336437276682)) (node (lf 68723839311901) (lf 8560181037701221892104) (lf 68723839311901) (lf 68723839311901)) (lf 1675407239156768882) (lf 13086965784)) (node (node (lf 84628054252200188107210772) (lf 122606687084582) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 128106595147913) (lf 828743700263141396) (lf 128106595147913) (lf 128106595147913)) (lf 2105591) (lf 109964249792584)) (node (node (lf 7046750217) (lf 828755794152849450) (lf 7046750217) (lf 7046750217)) (node (lf 12691900407449987383320) (lf 6936804531906789441586) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3244331) (lf 8855301925681393827856)) (node (node (lf 1499191) (lf 846751500762972168) (lf 1499191) (lf 1499191)) (node (lf 136904835899593) (lf 127550328750148) (lf 136904835899593) (lf 136904835899593)) (lf 3162467) (lf 1117010363385823256)))) (node (node (node (node (lf 1597575) (lf 900822184887795740) (lf 1597575) (lf 1597575)) (node (lf 3825655833) (lf 747672309497905160) (lf 3825655833) (lf 3825655833)) (lf 1957999) (lf 3187075)) (node (node (lf 1187983) (lf 927847082797678656) (lf 1187983) (lf 1187983)) (node (lf 17248559293) (lf 846767993437601804) (lf 17248559293) (lf 17248559293)) (lf 70926621122649) (lf 864786796906020910)) (node (node (lf 188431) (lf 122604674187272) (lf 188431) (lf 188431)) (node (lf 1974473) (lf 6789167522324991524902) (lf 1974473) (lf 1974473)) (lf 8658034785) (lf 13087244384)) (node (node (lf 11142328850567594852390) (lf 105015709204536) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1594336947366314050) (lf 1098976173398622258) (lf 1594336947366314050) (lf 1594336947366314050)) (lf 3375425) (lf 117653515763736))) (node (node (node (lf 11208302727) (lf 8322285596) (lf 11208302727) (lf 11208302727)) (node (lf 16644513974) (lf 801715505026449416) (lf 16644513974) (lf 16644513974)) (lf 62129856946281) (lf 783715955024183312)) (node (node (lf 14161240211) (lf 963880279742267464) (lf 14161240211) (lf 14161240211)) (node (lf 47834058006599) (lf 108857557303308) (lf 47834058006599) (lf 47834058006599)) (lf 9445854497302812360888) (lf 100066497658934)) (node (node (lf 2214830105) (lf 1004393986301149204) (lf 2214830105) (lf 2214830105)) (node (lf 16376283284) (lf 8560118003799113007142) (lf 16376283284) (lf 16376283284)) (lf 3326217) (lf 837748699420655632)) (node (node (lf 16174817425) (lf 14965997636) (lf 16174817425) (lf 16174817425)) (node (lf 16443580645) (lf 101162318069816) (lf 16443580645) (lf 16443580645)) (lf 3342663) (lf 100062001020952))) (node (node (node (lf 109960827576454) (lf 8855364992568851546158) (lf 109960827576454) (lf 109960827576454)) (node (lf 9224227824150620029082) (lf 7305757404690416893960) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16577896691) (lf 95668450738200)) (node (node (lf 14429642887) (lf 1117010363385905238) (lf 14429642887) (lf 14429642887)) (node (lf 57730333745223) (lf 9002776801278559600660) (lf 57730333745223) (lf 57730333745223)) (lf 14020102025499227619388) (lf 963877535526600768)) (node (node (lf 100617059360903) (lf 860288695038050342) (lf 100617059360903) (lf 100617059360903)) (node (lf 66526963769431) (lf 9002812842170206535722) (lf 66526963769431) (lf 66526963769431)) (lf 3375389) (lf 783705508321542160)) (node (node (lf 3825623061) (lf 122609640243282) (lf 3825623061) (lf 3825623061)) (node (lf 15503777959) (lf 1044938474622894140) (lf 15503777959) (lf 15503777959)) (lf 3293529) (lf 109957605818392))) (node (node (node (lf 1140973575) (lf 8855301948771138011194) (lf 1140973575) (lf 1140973575)) (node (lf 532543) (lf 1044909887320571912) (lf 532543) (lf 532543)) (lf 2023543) (lf 131948912074776)) (node (node (lf 1946378259) (lf 127558314950719) (lf 1946378259) (lf 1946378259)) (node (lf 12175328513094792527882) (lf 9002839851673342902292) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2056431) (lf 113260637192270)) (node (node (lf 1333122668064718856) (lf 1004403883919212594) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 12765696389844703002650) (lf 828760195219259442) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3359023) (lf 8855337954478412857360)) (node (node (lf 93696104730989123407757334) (lf 1044909887320064008) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1117020816129425608) (lf 1099005860212703300) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3178861) (lf 8322236440))))) (node (node (node (node (node (lf 155655) (lf 131949717749784) (lf 155655) (lf 155655)) (node (lf 135802102669479) (lf 6789068426640514777096) (lf 135802102669479) (lf 135802102669479)) (node (lf 8255283307) (lf 1099005860212703320) (lf 8255283307) (lf 8255283307)) (lf 3375473)) (node (node (lf 5301723143) (lf 1116994970223116346) (lf 5301723143) (lf 5301723143)) (node (lf 1564859) (lf 1044909887589253128) (lf 1564859) (lf 1564859)) (lf 16712130803) (lf 95668450738204)) (node (node (lf 12550627475) (lf 828737102455177224) (lf 12550627475) (lf 12550627475)) (node (lf 61028197556239) (lf 8560136008302017871892) (lf 61028197556239) (lf 61028197556239)) (lf 2023615) (lf 117660831137878)) (node (node (lf 1342130966965346314) (lf 122607492595762) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 778327) (lf 9002857882564526833714) (lf 778327) (lf 778327)) (lf 3277107) (lf 8855401004873196158992))) (node (node (node (lf 10000343173) (lf 105559156588572) (lf 10000343173) (lf 10000343173)) (node (lf 466969) (lf 9002758780282980319240) (lf 466969) (lf 466969)) (lf 7449960495) (lf 3506557)) (node (node (lf 3422724115) (lf 8855401031261475225664) (lf 3422724115) (lf 3422724115)) (node (lf 565315) (lf 1098976173398310924) (lf 565315) (lf 565315)) (lf 113643749955258445950943288) (lf 963877534318641198)) (node (node (lf 1319063) (lf 122607492284428) (lf 1319063) (lf 1319063)) (node (lf 50033618214931) (lf 6936777503711955402790) (lf 50033618214931) (lf 50033618214931)) (lf 17249018097) (lf 783705503086870544)) (node (node (lf 16040452267) (lf 1098979471933300792) (lf 16040452267) (lf 16040452267)) (node (lf 1876131) (lf 846777889981956152) (lf 1876131) (lf 1876131)) (lf 3522881) (lf 837765192095219736))) (node (node (node (lf 13355901063) (lf 7379535394676855488558) (lf 13355901063) (lf 13355901063)) (node (lf 94905178124558541550600218) (lf 9002812823478508863496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1657395039200706664) (lf 878307490117713936)) (node (node (lf 1946361877) (lf 109959485063240) (lf 1946361877) (lf 1946361877)) (node (lf 118211393167559) (lf 6789149498030877360148) (lf 118211393167559) (lf 118211393167559)) (lf 2056315) (lf 1116999922186387510)) (node (node (lf 4362346521) (lf 1004411578487455764) (lf 4362346521) (lf 4362346521)) (node (lf 65426915254343) (lf 846767996659007526) (lf 65426915254343) (lf 65426915254343)) (lf 3375377) (lf 79173158928400)) (node (node (lf 7718002739) (lf 1044957722384859206) (lf 7718002739) (lf 7718002739)) (node (lf 7449927751) (lf 1044936275599753272) (lf 7449927751) (lf 7449927751)) (lf 3293515) (lf 900825483422728216))) (node (node (node (lf 5033271307) (lf 95665833902126) (lf 5033271307) (lf 5033271307)) (node (lf 35738222026781) (lf 9002857859474782650376) (lf 35738222026781) (lf 35738222026781)) (lf 16846315731) (lf 105557613084696)) (node (node (lf 31337759285257) (lf 136347495694426) (lf 31337759285257) (lf 31337759285257)) (node (lf 57729259970569) (lf 801722103438393364) (lf 57729259970569) (lf 57729259970569)) (lf 1007727) (lf 1080971125838446656)) (node (node (lf 1035927981061849222) (lf 122606687174694) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 66526963769417) (lf 828755795830571050) (lf 66526963769417) (lf 66526963769417)) (lf 3359007) (lf 7084387473004291375120)) (node (node (lf 499769) (lf 127556167499880) (lf 499769) (lf 499769)) (node (lf 8121098345) (lf 9003056046445689634876) (lf 8121098345) (lf 8121098345)) (lf 3375457) (lf 113256140750872)))) (node (node (node (node (lf 1138821) (lf 927837185984806940) (lf 1138821) (lf 1138821)) (node (lf 9076653869361651925142) (lf 8559955857719852957704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040943787) (lf 3539313)) (node (node (lf 1187857) (lf 7896107289032050409536) (lf 1187857) (lf 1187857)) (node (lf 11806208975238779568160) (lf 801722100888010764) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16577880279) (lf 113262784528412)) (node (node (lf 33537050976269) (lf 1004406080123928584) (lf 33537050976269) (lf 33537050976269)) (node (lf 13893165199) (lf 1098959680724041748) (lf 13893165199) (lf 13893165199)) (lf 9445859000902036996286) (lf 117660831416406)) (node (node (lf 15772115115) (lf 846777889243758648) (lf 15772115115) (lf 15772115115)) (node (lf 1585337444088922200) (lf 1098976173398458418) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 3506487) (lf 1116971880478933008))) (node (node (node (lf 2617319431) (lf 963880277192015900) (lf 2617319431) (lf 2617319431)) (node (lf 8120705081) (lf 765686708007419912) (lf 8120705081) (lf 8120705081)) (lf 16040943823) (lf 3408255)) (node (node (lf 5570453523) (lf 105561438552128) (lf 5570453523) (lf 5570453523)) (node (lf 1630403) (lf 101160975794188) (lf 1630403) (lf 1630403)) (lf 136905775554745) (lf 1080971124630487086)) (node (node (lf 1269903) (lf 122608834625548) (lf 1269903) (lf 1269903)) (node (lf 12470512451469747699730) (lf 8560090982201348735014) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 3187075) (lf 963849490866044944)) (node (node (lf 1581231) (lf 122608163569724) (lf 1581231) (lf 1581231)) (node (lf 1892515) (lf 846777892263657528) (lf 1892515) (lf 1892515)) (lf 3227973) (lf 95663954444312))) (node (node (node (lf 1677860873) (lf 8855301942174068244526) (lf 1677860873) (lf 1677860873)) (node (lf 138001394393243) (lf 828737103193374728) (lf 138001394393243) (lf 138001394393243)) (lf 1974505) (lf 963877532305375248)) (node (node (lf 3691192343) (lf 963883576398102606) (lf 3691192343) (lf 3691192343)) (node (lf 8486430125394151096454) (lf 8560036929110215540756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8255332411) (lf 107214866743354)) (node (node (lf 6510092321) (lf 1044940126843371540) (lf 6510092321) (lf 6510092321)) (node (lf 103367511432038939215052822) (lf 8560181054193896308774) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3490065) (lf 7379481334988652527632)) (node (node (lf 133603213598867) (lf 14965997642) (lf 133603213598867) (lf 133603213598867)) (node (lf 16577798375) (lf 9003056044246666379320) (lf 16577798375) (lf 16577798375)) (lf 3490127) (lf 105559559241752))) (node (node (node (lf 93468824289419) (lf 900819987475267638) (lf 93468824289419) (lf 93468824289419)) (node (lf 68723570860061) (lf 74774039003144) (lf 68723570860061) (lf 68723570860061)) (lf 2007157) (lf 113262784528408)) (node (node (lf 48932092846089) (lf 1117024657305698416) (lf 48932092846089) (lf 48932092846089)) (node (lf 12101532535098123517960) (lf 6936804515414115024916) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 909375) (lf 963880284506996808)) (node (node (lf 860199) (lf 122606687453222) (lf 860199) (lf 860199)) (node (lf 12691900407449987498056) (lf 93464394498090) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3522847) (lf 7896071233846752313360)) (node (node (lf 958525) (lf 666607512983797768) (lf 958525) (lf 958525)) (node (lf 136905372803303) (lf 108858899480644) (lf 136905372803303) (lf 136905372803303)) (lf 3490145) (lf 117653784674328)))) (node (node (node (node (lf 1138823) (lf 1116988373152940060) (lf 1138823) (lf 1138823)) (node (lf 466999) (lf 6567788562548890320904) (lf 466999) (lf 466999)) (lf 200118633341034) (lf 3449251)) (node (node (lf 1224996691971784716) (lf 9150485886046581620800) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11806492703664705568800) (lf 1098959680723648524) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16577650871) (lf 136352529055772)) (node (node (lf 778273) (lf 122604674023432) (lf 778273) (lf 778273)) (node (lf 1974479) (lf 9003056024455457079316) (lf 1974479) (lf 1974479)) (lf 8658067553) (lf 131954482479200)) (node (node (lf 1433647) (lf 1004411580903374904) (lf 1433647) (lf 1433647)) (node (lf 876647) (lf 1044932977064755250) (lf 876647) (lf 876647)) (lf 3506491) (lf 102258473926680))) (node (node (node (lf 4765048839) (lf 117654187327516) (lf 4765048839) (lf 4765048839)) (node (lf 12886417590) (lf 9002776794681489833992) (lf 12886417590) (lf 12886417590)) (lf 16040714415) (lf 89619861536784)) (node (node (lf 12013723795) (lf 927851482723237960) (lf 12013723795) (lf 12013723795)) (node (lf 178125716103234) (lf 1044938474622779404) (lf 178125716103234) (lf 178125716103234)) (lf 136905641238713) (lf 837769597188259894)) (node (node (lf 1826967) (lf 127558314950668) (lf 1826967) (lf 1826967)) (node (lf 1728661) (lf 828753595465138214) (lf 1728661) (lf 1728661)) (lf 3293443) (lf 1116971880478343184)) (node (node (lf 1581201) (lf 122608834625604) (lf 1581201) (lf 1581201)) (node (lf 1990819) (lf 945857082321043512) (lf 1990819) (lf 1990819)) (lf 3162439) (lf 864791188308672536))) (node (node (node (lf 9740205143287027277830) (lf 9150485876150976970798) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 138001260044443) (lf 828737105475076104) (lf 138001260044443) (lf 138001260044443)) (lf 7986896979) (lf 1080971122617221136)) (node (node (lf 12282159251) (lf 117654187360342) (lf 12282159251) (lf 12282159251)) (node (lf 48933166964805) (lf 6789167512429386874900) (lf 48933166964805) (lf 48933166964805)) (lf 138004951548090) (lf 927847087293972544)) (node (node (lf 1466531) (lf 1099000914557960212) (lf 1466531) (lf 1466531)) (node (lf 1108007568553853078) (lf 1098969576329019430) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3473689) (lf 783705506442493968)) (node (node (lf 1089973376418857106) (lf 122609640079442) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16040911015) (lf 1044938474622844988) (lf 16040911015) (lf 16040911015)) (lf 3178841) (lf 927851479636181016))) (node (node (node (lf 147336437301261) (lf 9150666024534118629430) (lf 147336437301261) (lf 147336437301261)) (node (lf 8389107741) (lf 891787500258377736) (lf 8389107741) (lf 8389107741)) (lf 16712114419) (lf 10939531288)) (node (node (lf 84628054252200188107210760) (lf 122607492390962) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 15638012041) (lf 828743701202665492) (lf 15638012041) (lf 15638012041)) (lf 2105583) (lf 1080973869248479299)) (node (node (lf 466953) (lf 1004403883382341674) (lf 466953) (lf 466953)) (node (lf 50033349713947) (lf 828760192534904882) (lf 50033349713947) (lf 50033349713947)) (lf 3260715) (lf 9150449830861283524624)) (node (node (lf 31339772796967) (lf 74771354189832) (lf 31339772796967) (lf 31339772796967)) (node (lf 9150666052579048063176) (lf 127550328864836) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3309923) (lf 117656066375704)))) (node (node (node (node (lf 1204363) (lf 102261024309276) (lf 1204363) (lf 1204363)) (node (lf 8120639543) (lf 7305658325498614562824) (lf 8120639543) (lf 8120639543)) (lf 7584211051) (lf 3219847)) (node (node (lf 1187977) (lf 8855365002464456196160) (lf 1187977) (lf 1187977)) (node (lf 12953526433) (lf 1044926379994693644) (lf 12953526433) (lf 12953526433)) (lf 66528306077785) (lf 878307492130979886)) (node (node (lf 516119) (lf 1098983321566609416) (lf 516119) (lf 516119)) (node (lf 1646737) (lf 765703200681836582) (lf 1646737) (lf 1646737)) (lf 8658034753) (lf 1117024662070427760)) (node (node (lf 11142328850567594852366) (lf 122607895248952) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1892581) (lf 9003056040948131495986) (lf 1892581) (lf 1892581)) (lf 3408193) (lf 6442680344))) (node (node (node (lf 13355786375) (lf 7600878309163263246382) (lf 13355786375) (lf 13355786375)) (node (lf 136352328261814) (lf 7305712368694143107080) (lf 136352328261814) (lf 136352328261814)) (lf 70926084186217) (lf 819744752043212816)) (node (node (lf 14161436819) (lf 109957605965896) (lf 14161436819) (lf 14161436819)) (node (lf 47834057990151) (lf 127550328864780) (lf 47834057990151) (lf 47834057990151)) (lf 1153058410315284664) (lf 107214598307894)) (node (node (lf 2214830097) (lf 1004400583371014164) (lf 2214830097) (lf 2214830097)) (node (lf 1761367) (lf 828753598149492774) (lf 1761367) (lf 1761367)) (lf 3178765) (lf 864770297587531792)) (node (node (lf 131954281660560) (lf 127558314950724) (lf 131954281660560) (lf 131954281660560)) (node (lf 16376463589) (lf 1098979471933341752) (lf 16376463589) (lf 16376463589)) (lf 3424585) (lf 1080963973643681816))) (node (node (node (lf 109960827576452) (lf 9150512897748741242926) (lf 109960827576452) (lf 109960827576452)) (node (lf 9224227824150619963546) (lf 846751501702889480) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16846332147) (lf 100066497314840)) (node (node (lf 14429905047) (lf 117656066457686) (lf 14429905047) (lf 14429905047)) (node (lf 48933166964745) (lf 6789203541226405904404) (lf 48933166964745) (lf 48933166964745)) (lf 14020102025499227553852) (lf 107215269347392)) (node (node (lf 127005875364007) (lf 1004403883113906214) (lf 127005875364007) (lf 127005875364007)) (node (lf 53332287348761) (lf 6936804527508742930474) (lf 53332287348761) (lf 53332287348761)) (lf 3391773) (lf 7379517363785671557136)) (node (node (lf 499763) (lf 1099000918718709842) (lf 499763) (lf 499763)) (node (lf 9076870068535266164902) (lf 8560235109484052758588) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359067) (lf 1080973869248479256))) (node (node (node (lf 3154255887) (lf 864793391358541882) (lf 3154255887) (lf 3154255887)) (node (lf 516155) (lf 945830694444744712) (lf 516155) (lf 516155)) (lf 8121147479) (lf 131954482479128)) (node (node (lf 3959660571) (lf 1004384089891045384) (lf 3959660571) (lf 3959660571)) (node (lf 12175328519691862294538) (lf 846758098370002964) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 2056415) (lf 113262784675918)) (node (node (lf 1400875) (lf 1004406082942500914) (lf 1400875) (lf 1400875)) (node (lf 12765696389844702937114) (lf 9002839868166017318962) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3408175) (lf 9150485859658302554128)) (node (node (lf 101717107957927) (lf 1098953083653816328) (lf 101717107957927) (lf 101717107957927)) (node (lf 1117024664621465800) (lf 108857557336134) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3244397) (lf 131948912312344))))) (node (node (node (node (node (lf 155659) (lf 136347764326424) (lf 155659) (lf 155659)) (node (lf 100617327796375) (lf 6936642379230459625480) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315742795) (lf 1099005860212736104) (lf 7315742795) (lf 7315742795)) (lf 3457393)) (node (node (lf 5301985295) (lf 102262903668794) (lf 5301985295) (lf 5301985295)) (node (lf 1564855) (lf 9003056017858387312648) (lf 1564855) (lf 1564855)) (lf 16712130791) (lf 100066497314844)) (node (node (lf 12550627467) (lf 860288693024784392) (lf 12550627467) (lf 12550627467)) (node (lf 12322920488879339945998) (lf 846758101054357524) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 1958111) (lf 117660831187030)) (node (node (lf 10994736881380318601226) (lf 1044940128856637490) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 778319) (lf 891810587452407858) (lf 778319) (lf 778319)) (lf 3408183) (lf 9150548910053085855760))) (node (node (node (lf 9933226117) (lf 105559559241756) (lf 9933226117) (lf 9933226117)) (node (lf 991289) (lf 6567806576947399835656) (lf 991289) (lf 991289)) (lf 7449927727) (lf 3539325)) (node (node (lf 5570207763) (lf 105561438502976) (lf 5570207763) (lf 5570207763)) (node (lf 581699) (lf 846777889042399244) (lf 581699) (lf 581699)) (lf 113643749955258445950812216) (lf 95668451098670)) (node (node (lf 1319055) (lf 122607894986764) (lf 1319055) (lf 1319055)) (node (lf 63228026183699) (lf 801731997700866086) (lf 63228026183699) (lf 63228026183699)) (lf 17249018049) (lf 819734300642705424)) (node (node (lf 11745419407) (lf 1099000916973879352) (lf 11745419407) (lf 11745419407)) (node (lf 1925351) (lf 7748479288848530505784) (lf 1925351) (lf 1925351)) (lf 3547567) (lf 900815587817930776))) (node (node (node (lf 13356032135) (lf 7379562416274619760686) (lf 13356032135) (lf 13356032135)) (node (lf 103916399648939) (lf 6936804508817045258248) (lf 103916399648939) (lf 103916399648939)) (lf 16175194345) (lf 900827137522073616)) (node (node (lf 1243008891927830546) (lf 9150666034429723279432) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 118211393151111) (lf 6936723450620822208532) (lf 118211393151111) (lf 118211393151111)) (lf 8389615707) (lf 100066497888310)) (node (node (lf 6509830169) (lf 122605479215124) (lf 6509830169) (lf 6509830169)) (node (lf 48934106488855) (lf 9002857875967457067046) (lf 48934106488855) (lf 48934106488855)) (lf 3408145) (lf 6715398548333900709904)) (node (node (lf 63225878470707) (lf 122608834936902) (lf 63225878470707) (lf 63225878470707)) (node (lf 7986798663) (lf 101162318233656) (lf 7986798663) (lf 7986798663)) (lf 3342667) (lf 927847081589604376))) (node (node (node (lf 5033517067) (lf 9150666020136072118318) (lf 5033517067) (lf 5033517067)) (node (lf 68723839311931) (lf 891787497708224520) (lf 68723839311931) (lf 68723839311931)) (lf 16846315699) (lf 107215269134360)) (node (node (lf 48929945329673) (lf 1117024657037197408) (lf 48929945329673) (lf 48929945329673)) (node (lf 57730333745161) (lf 8560090972305744085012) (lf 57730333745161) (lf 57730333745161)) (lf 1007679) (lf 1116999922857476160)) (node (node (lf 8486322024707295297670) (lf 1004418176765280294) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53332287234073) (lf 8560118005998136262698) (lf 53332287234073) (lf 53332287234073)) (lf 3408159) (lf 837748703850086416)) (node (node (lf 466965) (lf 127558314983528) (lf 466965) (lf 466965)) (node (lf 7584161865) (lf 1098981670956924988) (lf 7584161865) (lf 7584161865)) (lf 3408225) (lf 1080977167783411736)))) (node (node (node (node (lf 1204357) (lf 963865983540641820) (lf 1204357) (lf 1204357)) (node (lf 9076653869361651826838) (lf 666607518889443336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16846250155) (lf 3277173)) (node (node (lf 9346855575561) (lf 900825484630753344) (lf 9346855575561) (lf 9346855575561)) (node (lf 11806492703664705601592) (lf 828743699054886924) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16577880247) (lf 117660831105052)) (node (node (lf 10478020867438799962132) (lf 122604673859592) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 16040714383) (lf 9002902902068126203924) (lf 16040714383) (lf 16040714383)) (lf 2105473) (lf 13087015002)) (node (node (lf 8633913991695749628042) (lf 1004406083345154104) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12987084341976450662432) (lf 891810588660383794) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3522871) (lf 9150666003643397701648))) (node (node (node (lf 4764803079) (lf 109957605818396) (lf 4764803079) (lf 4764803079)) (node (lf 66524816023577) (lf 7305676339897124077576) (lf 66524816023577) (lf 66524816023577)) (lf 16040943791) (lf 3506559)) (node (node (lf 10134659219) (lf 9150666030031676768320) (lf 10134659219) (lf 10134659219)) (node (lf 1728707) (lf 1044936275599491084) (lf 1728707) (lf 1728707)) (lf 136905775456441) (lf 1116988376039227438)) (node (node (lf 1564827) (lf 122609640030220) (lf 1564827) (lf 1564827)) (node (lf 14430134419) (lf 801732000385220646) (lf 14430134419) (lf 14430134419)) (lf 3219847) (lf 79170877194256)) (node (node (lf 1433745) (lf 1004418178241675324) (lf 1433745) (lf 1433745)) (node (lf 1990891) (lf 9002857885863061717048) (lf 1990891) (lf 1990891)) (lf 3260741) (lf 1080959575597105176))) (node (node (node (lf 40133852274697) (lf 864786794288775214) (lf 40133852274697) (lf 40133852274697)) (node (lf 102816351084699) (lf 7748461248061741924360) (lf 102816351084699) (lf 102816351084699)) (lf 1990771) (lf 89619862126608)) (node (node (lf 5838675991) (lf 113256140849230) (lf 5838675991) (lf 5838675991)) (node (lf 8486466154191170060422) (lf 747678909252026388) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8255135803) (lf 1080966176089964602)) (node (node (lf 12886220944) (lf 1044957719029415956) (lf 12886220944) (lf 12886220944)) (node (lf 1108007568553951430) (lf 1044926379995103270) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3522833) (lf 7600842263873569800208)) (node (node (lf 837769598262853778) (lf 127556167467082) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15638257863) (lf 1098979471933669432) (lf 15638257863) (lf 15638257863)) (lf 3162451) (lf 1080969471201902616))) (node (node (node (lf 15944059559947) (lf 900819989354315830) (lf 15944059559947) (lf 15944059559947)) (node (lf 4362575901) (lf 1098953083654275080) (lf 4362575901) (lf 4362575901)) (lf 8389566579) (lf 117658683621400)) (node (node (lf 84626873552489231146975240) (lf 122604673818632) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 15638012103) (lf 828743699860488212) (lf 15638012103) (lf 15638012103)) (lf 115457138689183988937637950) (lf 109964249743432)) (node (node (lf 3825524745) (lf 1098983323579875366) (lf 3825524745) (lf 3825524745)) (node (lf 12691792317210438467608) (lf 1044928579018358826) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3424553) (lf 864770299332657168)) (node (node (lf 7852236821) (lf 747672307484426248) (lf 7852236821) (lf 7852236821)) (node (lf 136904835915977) (lf 1098987168514752580) (lf 136904835915977) (lf 136904835915977)) (lf 3514795) (lf 117654187327512)))) (node (node (node (node (lf 1204359) (lf 95665833492508) (lf 1204359) (lf 1204359)) (node (lf 3825655833) (lf 6789149491433807593480) (lf 3825655833) (lf 3825655833)) (lf 200119438647402) (lf 3506553)) (node (node (lf 1224996691971784712) (lf 900825486912454720) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12953559225) (lf 801731996492808204) (lf 12953559225) (lf 12953559225)) (lf 2039929) (lf 819750800632234030)) (node (node (lf 221207) (lf 1044940126038065160) (lf 221207) (lf 221207)) (node (lf 1695889) (lf 1098959680724369428) (lf 1695889) (lf 1695889)) (lf 8658067521) (lf 136352529055840)) (node (node (lf 25841409253391) (lf 122607895134264) (lf 25841409253391) (lf 25841409253391)) (node (lf 942183) (lf 1098976173398507570) (lf 942183) (lf 942183)) (lf 3522875) (lf 105557411463192))) (node (node (node (lf 9597689991) (lf 1080981565829988380) (lf 9597689991) (lf 9597689991)) (node (lf 136352328261814) (lf 6789203534629336137736) (lf 136352328261814) (lf 136352328261814)) (lf 8855513644349823500462) (lf 107212047581200)) (node (node (lf 14161207443) (lf 963880277863219272) (lf 14161207443) (lf 14161207443)) (node (lf 21743837250) (lf 5906137100) (lf 21743837250) (lf 21743837250)) (lf 141303956185273) (lf 864791194952532022)) (node (node (lf 1826959) (lf 134155384815628) (lf 1826959) (lf 1826959)) (node (lf 16443400341) (lf 7305739406784581795878) (lf 16443400341) (lf 16443400341)) (lf 3318163) (lf 79173158895632)) (node (node (lf 1974465) (lf 122609640030276) (lf 1974465) (lf 1974465)) (node (lf 1597603) (lf 101160975892536) (lf 1597603) (lf 1597603)) (lf 3227975) (lf 900819985864507416))) (node (node (node (lf 79174032212100) (lf 900815591307804718) (lf 79174032212100) (lf 79174032212100)) (node (lf 7010609527555859234970) (lf 9002839845076273135624) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 8255332435) (lf 10938974232)) (node (node (lf 14429642899) (lf 1117010363385856086) (lf 14429642899) (lf 14429642899)) (node (lf 57729259987013) (lf 6936741465019331723284) (lf 57729259987013) (lf 57729259987013)) (lf 68727732084845) (lf 927848738507571264)) (node (node (lf 1368103) (lf 860285396503117862) (lf 1368103) (lf 1368103)) (node (lf 9076798001593970114710) (lf 6789203553321033809962) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490073) (lf 8855220860888101011472)) (node (node (lf 8929061901273685835922) (lf 1044950575089516626) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16577781959) (lf 1098981670956597308) (lf 16577781959) (lf 16577781959)) (lf 3211609) (lf 963880277192015896))) (node (node (node (lf 1171471) (lf 1080963974449463350) (lf 1171471) (lf 1171471)) (node (lf 12953559227) (lf 9002902895471056437256) (lf 12953559227) (lf 12953559227)) (lf 16712114405) (lf 13087014936)) (node (node (lf 84628054252200188107194376) (lf 122609640030271) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 127556839325832) (lf 8560117993903508357140) (lf 127556839325832) (lf 127556839325832)) (lf 2105567) (lf 1117002671837872200)) (node (node (lf 860217) (lf 1004411579963850794) (lf 860217) (lf 860217)) (node (lf 12765696389844703002698) (lf 828760193877082162) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3309867) (lf 864770301614358544)) (node (node (lf 93694038668630720082395158) (lf 891787497707765768) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1117024664621465828) (lf 7248478276) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3342691) (lf 6443188248)))) (node (node (node (node (lf 1335443) (lf 102262903357468) (lf 1335443) (lf 1335443)) (node (lf 66524279136281) (lf 747672310840082440) (lf 66524279136281) (lf 66524279136281)) (lf 7584211047) (lf 3375485)) (node (node (lf 1319057) (lf 9150512907644345892928) (lf 1319057) (lf 1319057)) (node (lf 17248559289) (lf 1098969576328445964) (lf 17248559289) (lf 17248559289)) (lf 66528305946681) (lf 900827139535339566)) (node (node (lf 778255) (lf 1099000913752653832) (lf 778255) (lf 778255)) (node (lf 131955221397648) (lf 8560054953404329705510) (lf 131955221397648) (lf 131955221397648)) (lf 8657969249) (lf 131954482577520)) (node (node (lf 11142328850567594819598) (lf 1044940129259290680) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1925349) (lf 1098976173398786098) (lf 1925349) (lf 1925349)) (lf 3440961) (lf 131948911755288))) (node (node (node (lf 11208351879) (lf 819750796135940142) (lf 11208351879) (lf 11208351879)) (node (lf 16644571321) (lf 801715505429102600) (lf 16644571321) (lf 16644571321)) (lf 1657386792662171752) (lf 837759150552727568)) (node (node (lf 1220629) (lf 1080973869248626760) (lf 1220629) (lf 1220629)) (node (lf 98531217821735768226848834) (lf 134148204101644) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1121531563521933496) (lf 1080963977066709046)) (node (node (lf 4362346525) (lf 1004403881905946644) (lf 4362346525) (lf 4362346525)) (node (lf 48934106587207) (lf 9002839861568947552294) (lf 48934106587207) (lf 48934106587207)) (lf 3244301) (lf 963849490866077712)) (node (node (lf 1466419) (lf 134155384815684) (lf 1466419) (lf 1466419)) (node (lf 1892455) (lf 891813887195267128) (lf 1892455) (lf 1892455)) (lf 3457353) (lf 864793387331960856))) (node (node (node (lf 1006739467) (lf 927837189072076846) (lf 1006739467) (lf 1006739467)) (node (lf 9224227823600260169882) (lf 846751502642413576) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16443662547) (lf 107214597963800)) (node (node (lf 963870385950048390) (lf 9150666042126304673878) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 57729259986953) (lf 6936777493816350752788) (lf 57729259986953) (lf 57729259986953)) (lf 1056891) (lf 105564055797824)) (node (node (lf 819750800901554310) (lf 1004406082137194534) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 66526426882121) (lf 828755794488393770) (lf 66526426882121) (lf 66526426882121)) (lf 3473693) (lf 7600878292670588829712)) (node (node (lf 417813) (lf 127558314950744) (lf 417813) (lf 417813)) (node (lf 1908841) (lf 1044938474623008828) (lf 1908841) (lf 1908841)) (lf 3391835) (lf 1117002666804314136))) (node (node (node (lf 5301739535) (lf 900822186498523194) (lf 5301739535) (lf 5301739535)) (node (lf 516151) (lf 1044909887320686600) (lf 516151) (lf 516151)) (lf 8121147447) (lf 136352529055768)) (node (node (lf 6107144219) (lf 1004393985495842824) (lf 6107144219) (lf 6107144219)) (node (lf 1695823) (lf 7305757411287486660628) (lf 1695823) (lf 1695823)) (lf 2056383) (lf 1080977171206242382)) (node (node (lf 1342104577880973322) (lf 122607492431922) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1826911) (lf 846774591044419634) (lf 1826911) (lf 1826911)) (lf 3440943) (lf 900799098633388048)) (node (node (lf 101717107957911) (lf 6124985639985762959368) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117024664621449416) (lf 1044943972181147718) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3309933) (lf 136347495694360))))) (node (node (node (node (node (lf 1161964988953346054) (lf 819750793317302300) (lf 1161964988953346054) (lf 1161964988953346054)) (node (lf 135801968418983) (lf 666607516205088776) (lf 135801968418983) (lf 135801968418983)) (lf 7315742763) (lf 3482023)) (node (node (lf 13892968591) (lf 1080966173472718906) (lf 13892968591) (lf 13892968591)) (node (lf 1564847) (lf 1098953083654602760) (lf 1564847) (lf 1564847)) (lf 16712130775) (lf 107215269134364)) (node (node (lf 15944730714125) (lf 1004403881100640264) (lf 15944730714125) (lf 15944730714125)) (node (lf 12322920488879339913230) (lf 9002857866071852417044) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 1958079) (lf 1080981569252753494)) (node (node (lf 12550791339) (lf 1044957721042681906) (lf 12550791339) (lf 12550791339)) (node (lf 1827031) (lf 97862441009202) (lf 1827031) (lf 1827031)) (lf 3424567) (lf 79171280388112))) (node (node (node (lf 1105927) (lf 1080969471201902620) (lf 1105927) (lf 1105927)) (node (lf 8120639513) (lf 6789167505832317108232) (lf 8120639513) (lf 8120639513)) (lf 7449731119) (lf 3359103)) (node (node (lf 5570224147) (lf 1080969471202164800) (lf 5570224147) (lf 5570224147)) (node (lf 614467) (lf 101159633616908) (lf 614467) (lf 614467)) (lf 113643749955258445145505848) (lf 95668451147822)) (node (node (lf 1826977) (lf 122608163454988) (lf 1826977) (lf 1826977)) (node (lf 12470512453668972421186) (lf 801731998103519270) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 141303889133760) (lf 864770297587499024)) (node (node (lf 16040452263) (lf 122608163520572) (lf 16040452263) (lf 16040452263)) (node (lf 1990887) (lf 846777890921480248) (lf 1990887) (lf 1990887)) (lf 3178821) (lf 927837185984806936))) (node (node (node (lf 1122313) (lf 7896071250339426730030) (lf 1122313) (lf 1122313)) (node (lf 103916399648923) (lf 828737102790721544) (lf 103916399648923) (lf 103916399648923)) (lf 1974511) (lf 927848735286345744)) (node (node (lf 10000416900) (lf 1080973870054113352) (lf 10000416900) (lf 10000416900)) (node (lf 8486466157489772093634) (lf 747678906567671828) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 8389615675) (lf 927843788759089210)) (node (node (lf 4362346513) (lf 1004418175557320724) (lf 4362346513) (lf 4362346513)) (node (lf 65426915254295) (lf 1044926379994939430) (lf 65426915254295) (lf 65426915254295)) (lf 3440913) (lf 6862972500923845558288)) (node (node (lf 11289920815357227327506) (lf 1099000917913403462) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 6912794663) (lf 1098979471933505592) (lf 6912794663) (lf 6912794663)) (lf 3359055) (lf 963875879145439256))) (node (node (node (lf 11476787339) (lf 1080959576402952238) (lf 11476787339) (lf 11476787339)) (node (lf 4094124061) (lf 74772696825864) (lf 4094124061) (lf 4094124061)) (lf 16309182643) (lf 109962102112280)) (node (node (lf 48932092846101) (lf 131949717749856) (lf 48932092846101) (lf 48932092846101)) (node (lf 12101460469257547055112) (lf 801722104780570644) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 974959) (lf 107215269625920)) (node (node (lf 466983) (lf 122606687289382) (lf 466983) (lf 466983)) (node (lf 66526963769369) (lf 828755797172748330) (lf 66526963769369) (lf 66526963769369)) (lf 3473695) (lf 7379562399781945344016)) (node (node (lf 958521) (lf 1099005865245966440) (lf 958521) (lf 958521)) (node (lf 8121032777) (lf 108857557303364) (lf 8121032777) (lf 8121032777)) (lf 3440993) (lf 1117005965339246616)))) (node (node (node (node (lf 1335429) (lf 95663954444316) (lf 1335429) (lf 1335429)) (node (lf 9076653868811560468630) (lf 9002677715489687502856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 137454927306922) (lf 3252619)) (node (node (lf 18143082815497) (lf 900825485033406528) (lf 18143082815497) (lf 18143082815497)) (node (lf 96718788228421268288241696) (lf 846758097832804364) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16577781975) (lf 13087014940)) (node (node (lf 10478020867438799962124) (lf 1004411577682149384) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1071978770998018190) (lf 1044916484390453268) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8658067577) (lf 136352529055834)) (node (node (lf 1548459) (lf 101159633674296) (lf 1548459) (lf 1548459)) (node (lf 1585337444088922144) (lf 8560181060790966075442) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3359035) (lf 1080943083728535568))) (node (node (node (lf 4764852231) (lf 1080973869248479260) (lf 4764852231) (lf 4764852231)) (node (lf 8120639513) (lf 765686709349597192) (lf 8120639513) (lf 8120639513)) (lf 16040911055) (lf 3539327)) (node (node (lf 10403094675) (lf 1080969472007602240) (lf 10403094675) (lf 10403094675)) (node (lf 178125716103234) (lf 101162317971468) (lf 178125716103234) (lf 178125716103234)) (lf 141303956283625) (lf 1116999921649516590)) (node (node (lf 1826971) (lf 14965997580) (lf 1826971) (lf 1826971)) (node (lf 1089988771729391762) (lf 9002812839971183280166) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3227907) (lf 79171279847440)) (node (node (lf 1974447) (lf 122608163684412) (lf 1974447) (lf 1974447)) (node (lf 1925315) (lf 891813885987291192) (lf 1925315) (lf 1925315)) (lf 3293509) (lf 1116988373152940056))) (node (node (node (lf 4899086345) (lf 900815589428756526) (lf 4899086345) (lf 4899086345)) (node (lf 138001260109995) (lf 828737104132898824) (lf 138001260109995) (lf 138001260109995)) (lf 7852679251) (lf 107212048171024)) (node (node (lf 5838659603) (lf 1117005965339394126) (lf 5838659603) (lf 5838659603)) (node (lf 8486466157489704943750) (lf 9002758786880050085908) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16846315707) (lf 1080971125435793466)) (node (node (lf 1368227) (lf 122605479493652) (lf 1368227) (lf 1368227)) (node (lf 999917328870719638) (lf 1044926380263669798) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326229) (lf 7895990169053459496976)) (node (node (lf 1089973376620322978) (lf 127558314950730) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15638257831) (lf 891816085010546748) (lf 15638257831) (lf 15638257831)) (lf 3277139) (lf 1116998268757737496))) (node (node (node (lf 147335631970314) (lf 927841585239539766) (lf 147335631970314) (lf 147335631970314)) (node (lf 8389140541) (lf 891787498916200456) (lf 8389140541) (lf 8389140541)) (lf 8389599349) (lf 117660831105048)) (node (node (lf 84628054144109948558278664) (lf 122605479125012) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 13490512009) (lf 7305739396888977145876) (lf 13490512009) (lf 13490512009)) (lf 2105595) (lf 109962102308936)) (node (node (lf 7046897703) (lf 1099000915765919782) (lf 7046897703) (lf 7046897703)) (node (lf 12691900403601495359512) (lf 1098971775352274986) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3162411) (lf 864770299735310352)) (node (node (lf 958485) (lf 828737101985054728) (lf 958485) (lf 958485)) (node (lf 136905372803301) (lf 5906186308) (lf 136905372803301) (lf 136905372803301)) (lf 3539297) (lf 1080981565829988376)))) (node (node (node (node (lf 1335431) (lf 864793387331960860) (lf 1335431) (lf 1335431)) (node (lf 4362543159) (lf 6936723444023752441864) (lf 4362543159) (lf 4362543159)) (lf 200119438671981) (lf 3539321)) (node (node (lf 1224996691971768328) (lf 927847082395025472) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12953559201) (lf 828753594659684364) (lf 12953559201) (lf 12953559201)) (lf 66528440295513) (lf 837765199141748782)) (node (node (lf 221199) (lf 1044957718224109576) (lf 221199) (lf 221199)) (node (lf 13893181585) (lf 6567806593440074252326) (lf 13893181585) (lf 13893181585)) (lf 8658034801) (lf 10939760736)) (node (node (lf 11142112669538808283150) (lf 1004418177973239864) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 942187) (lf 1044932977064869938) (lf 942187) (lf 942187)) (lf 3350935) (lf 109955994845208))) (node (node (node (lf 10134560903) (lf 136347495694364) (lf 10134560903) (lf 10134560903)) (node (lf 136352328261814) (lf 6936777487219280986120) (lf 136352328261814) (lf 136352328261814)) (lf 1974385) (lf 89619861569552)) (node (node (lf 12013756563) (lf 9150548940839411433544) (lf 12013756563) (lf 12013756563)) (node (lf 1630279) (lf 127550328700940) (lf 1630279) (lf 1630279)) (lf 1153058410315284712) (lf 878307492667850806)) (node (node (lf 8191210140627507527822) (lf 860278798225293332) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 2007189) (lf 828753596807315494) (lf 2007189) (lf 2007189)) (lf 3326211) (lf 783705503086903312)) (node (node (lf 1974417) (lf 5906137151) (lf 1974417) (lf 1974417)) (node (lf 8929278100447367282850) (lf 1044936275599589432) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260743) (lf 963870381587218456))) (node (node (node (lf 900799099506311300) (lf 927837187193028654) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9224227824150620029098) (lf 846751501300236296) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7718199347) (lf 13086457880)) (node (node (lf 12282159239) (lf 1080981565830070358) (lf 12282159239) (lf 12282159239)) (node (lf 40136939708425) (lf 765693307761541140) (lf 40136939708425) (lf 40136939708425)) (lf 68727329366077) (lf 963875884313002048)) (node (node (lf 3691372583) (lf 1004400584578973734) (lf 3691372583) (lf 3691372583)) (node (lf 53332287348809) (lf 801734199408476202) (lf 53332287348809) (lf 53332287348809)) (lf 3522841) (lf 9150368766067990708240)) (node (node (lf 466995) (lf 1044957723190165586) (lf 466995) (lf 466995)) (node (lf 16577781927) (lf 8560181066288524214332) (lf 16577781927) (lf 16577781927)) (lf 3277145) (lf 109957203165208))) (node (node (node (lf 1140973579) (lf 7379562422871689527354) (lf 1140973579) (lf 1140973579)) (node (lf 12886450362) (lf 74772696875016) (lf 12886450362) (lf 12886450362)) (lf 136355885498596) (lf 131952334995480)) (node (node (lf 1269787) (lf 14965997631) (lf 1269787) (lf 1269787)) (node (lf 50033081278475) (lf 828743702544842772) (lf 50033081278475) (lf 50033081278475)) (lf 2056439) (lf 113262784626766)) (node (node (lf 860169) (lf 122606955724842) (lf 860169) (lf 860169)) (node (lf 12765570287405265141786) (lf 8560118010396182773810) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326251) (lf 900799096754339856)) (node (node (lf 93696104730989123407855638) (lf 74772696367112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1080992019110461640) (lf 134148203937860) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3211625) (lf 136347495645208)))) (node (node (node (node (lf 1597587) (lf 900825483422728220) (lf 1597587) (lf 1597587)) (node (lf 532537) (lf 8560036922513145774088) (lf 532537) (lf 532537)) (lf 7584211023) (lf 3391869)) (node (node (lf 1204243) (lf 927847084676726848) (lf 1204243) (lf 1204243)) (node (lf 9445602264933595545760) (lf 828755793682972684) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 70926621024345) (lf 927848737299611694)) (node (node (lf 86441664369572614215221262) (lf 122605478772748) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728595) (lf 9002776811174164250662) (lf 1728595) (lf 1728595)) (lf 8657969217) (lf 136352529088632)) (node (node (lf 11745452199) (lf 1044957721445335096) (lf 11745452199) (lf 11745452199)) (node (lf 1990885) (lf 846777889579302968) (lf 1990885) (lf 1990885)) (lf 3473729) (lf 136347495137304))) (node (node (node (lf 13355835527) (lf 8855256906177794457646) (lf 13355835527) (lf 13355835527)) (node (lf 1531963) (lf 801715506368626696) (lf 1531963) (lf 1531963)) (lf 1657395039200723052) (lf 864780748316999696)) (node (node (lf 1677893651) (lf 1080973869248675912) (lf 1677893651) (lf 1677893651)) (node (lf 98531217785703672605851654) (lf 6272640663966070390804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1153058410315186360) (lf 1080971125167358006)) (node (node (lf 6509830173) (lf 1004406080929234964) (lf 6509830173) (lf 6509830173)) (node (lf 65426915254355) (lf 846767993974652966) (lf 65426915254355) (lf 65426915254355)) (lf 3293453) (lf 1080943082922541072)) (node (node (lf 3959873587) (lf 122608834658374) (lf 3959873587) (lf 3959873587)) (node (lf 7047274567) (lf 8560181064089500958776) (lf 7047274567) (lf 7047274567)) (lf 3162443) (lf 1080966172666970136))) (node (node (node (lf 1812045835) (lf 1080959575597514798) (lf 1812045835) (lf 1812045835)) (node (lf 1548349) (lf 8560136001704948105224) (lf 1548349) (lf 1548349)) (lf 16443662515) (lf 102265520603160)) (node (node (lf 48929945346069) (lf 1117010363654537302) (lf 48929945346069) (lf 48929945346069)) (node (lf 57730333745221) (lf 801722102096216084) (lf 57730333745221) (lf 57730333745221)) (lf 1056879) (lf 107215269396544)) (node (node (lf 1035927981531652258) (lf 122606687125542) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48934106505241) (lf 7305739408983605051434) (lf 48934106505241) (lf 48934106505241)) (lf 3490077) (lf 8855256889685120040976)) (node (node (lf 958515) (lf 14966161496) (lf 958515) (lf 958515)) (node (lf 7584161895) (lf 1098981670956761148) (lf 7584161895) (lf 7584161895)) (lf 3490139) (lf 109959484866584))) (node (node (node (lf 5301723147) (lf 900822188377571386) (lf 5301723147) (lf 5301723147)) (node (lf 516143) (lf 74774039166984) (lf 516143) (lf 516143)) (lf 7986896983) (lf 8322048024)) (node (node (lf 6107127827) (lf 860285394489851912) (lf 6107127827) (lf 6107127827)) (node (lf 61028197556295) (lf 846758098772656148) (lf 61028197556295) (lf 61028197556295)) (lf 2023663) (lf 1117005970372755534)) (node (node (lf 1342130966965370923) (lf 1004411580500721714) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 794719) (lf 846774592386596914) (lf 794719) (lf 794719)) (lf 3457327) (lf 8855364976076177129488)) (node (node (lf 135802102669491) (lf 6272559592575707807752) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925227) (lf 108858899628102) (lf 1925227) (lf 1925227)) (lf 3342701) (lf 8322285592))))))
set_option maxRecDepth 524288 in
private def p18639 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17de13c8c748bdb102463645e1854a17da149c2790525066e13f819a8bbf051c60a438f86fe0e3a15ec2a505790b0615282c083f309f40fc419d84fe06720cbc27f032d0be615382f883eb09f40fa419984fe06622d2c279180d0a3e13c828e851b09e4146428b84f20a2a195c2a906550afe15282be864f0aa4193432985520ca21bbc38106ed0dee1c0837a860b0e14182437587020dd22b1c5a50ac5168e2d285a28b2b16942ca458d8b4a16322abc5a50aad15362d2854c823f17b408f455f8bda157a2e5c5ed0b95165e2f685de8a9717b42a545558bda1552003c597000d15062cb85408a73165c29c45338bc214ca2ecc5e10bb114fe2f0853e8c0b181c30245c98c0e17222dec6070b7915fe303857e8ba3184c2e845bb8c2616ea306c6210c3d177631085dc8b2318842c845f18c5217c229bc6290a6d176e31485da8b8f18a42e3458f8c52163a300c6010c19175e30085d68b83183c2e0453d8c1e14f22eac61b0ba90e6630c83988a53186429445cd8c321732276c62f09d917d631584ec8be718b427645f18c4e13b21ccc5f1073115ae2fa83988ad317cc1cc411f8ad2047a2b3c567023d158e2b5811e8a6f158c08f40078a6e001a299c533000d14be29780068a5314a4003455b827e0dfc1c785e50c42156c07d810d0c3e131c26c85e30c52163c0f0824184f60902121c27b04850de61c0837886970e0c1a54307870a0c1a17dc2a705f50e2e1bf838a871b052c1c64caf829231ca629c52118a531f62048c7c98d3119c6344c5184f63142626c2a5189906a614381a8861f0e241874c1182a63042104c28504110836142820c841f0a14107425d8506097212bc28304ad0956141825482c7053c0b1415f829e057a0b2c14f02c907360a981cc83a3054c0e8432f855a0cba0aec14f02b90b3615582cc86ab0e1c1aa4353870e0d4a1a8c38706a1082e142820a83ab054c0ea41cf82a6073a0e9c15303a506360a8818c859f0aac16742cb85560b2a163c2ab058d0b2615582c8869b0e1c1a6434f870e0d3a14fc281053d328e1558cae876b0ed46514c37870e30da627c153189d310e1428c42985b053c6164cb78bce154630985508acb159408f4cb587720fd4659c3a708ed15b6309856c8b0f184c2c34cb18072011417a4caf808a0f641674019875200640b0438d86fe14841c64cad827e17bc08685618b4a15821c8c37f07211846309861099570f3c1fa4ca980460152653c2ad067132963ee804b0ef5328e1d4801902c509661418258994300e402a45778b2e15da64fc0110032015264ec01500a9326e1eb83d30a15326633582290da9325e0a783cf02bd30a603d827d0842147462c84410af330a42bc4c9580f6067212dc28304b5324e6418c8a992301840be4c8f886210b41db4c8d867a0dba645c06103052ff65fe8bf305ba2f9a5fec2e305ae2ff2644c3691169321e1b0835b06be2302642c0611841320e612853a990313dc27784be98ff144426c4c21854e10246108c7d80ca060a15ac4070546018415a45af8bc216ba63dc449088a142a2a7c5970a9d31e61d283a709a5304e1ec8c1298ef108413f807b033531d628a828e98e70dfc28e838e98e30aac1c48387059d31be25684b50a1531b6032818098d705cc0b48b3298d302ec19741f784fa07da629c27918a5319e155803f010e0b3a632c59918c718a42bc4c618c42156a62fc51d06fe107c18384411852171a0b0c14f02c1304e0a78c1298bb0ee425983f498b710842204c598842055c0ce4c5786fe052c629838f18ab16842f5c5ed0bd5314e0a5829298a313340808240989f119c05d81d0989b0f1c01982c0988f0bcc02b42b385662f0c1dc8bc5176a311c55544c182ee293a25ec4c109e212f2625c3990bf218642f84c49880a104a61cc407082517ee26b841685630ac420a85bf8b5615be30785fa8a5705ac59b42b38b7e2ed41518bc507460e6c0b58177166e293c01c8c3902c22d8c0c984070566169c2958aab0ade01840c04c3b987615ba2dfcbb505462f141d0839b05a20b541718bbd149e00ec16582fd178216fc5b18c3987460e6c0b58c388b7f101403282f90b7e0f9429585f90825311e5e383a3073e0a8c1dd8c4703de2dd457981eb0162074c5d3823f048a2d8c0308407056b060c2b7852b0b4e0ad2623c3b9188b077c5e34c438926036c1054c418136015a61fc2a3056930f62df8c3b8c32169a61ccb37033e058261bc49301b60d4261ac13f023e0e342b186290bc530ce03e8415082614442a2c4d9012a187c31085449863047c2ee86210ac930be2df86190a75185625484af0a15016e2aa85ed0c29016602d800900b130b61e782010082058a057c405082902b605780ad026d30ae1c48433061d303e0a98c0e985318a43014c278c3216fa2d9c52b0b65309630c856e98470a5411e45cf880e0602298c5310b9d17de1df82be8a5b14b42fb45838a62160a610c2f9183f14d42ba4c1d8a2211022e1c44b07ed14d629a85c28ae3183c2b84c1b8bd2152630385489833035406c8020982f035c0698020982b01ec04a4c13808a058a148c2790521304605881d0981f02c422f81d0981b0b5417182df14dd302e0fd82369813302c60481e703ae2e0a605c1e3181530266048c0b83d6076c5bd4c0996e2077c5d642af85460aba603c14b051d) (ReplayFast.packedGroup 6 0xb24177891689bf0e243f140838fce253424e88f906fa0e243fc867f0fd21ffc3d080fd027e1fdc19889bb13ae277461f80a5067a0d042d3807f0a6e159c2f185c9060e137c1c7407f80fe020c29447f789ea140425b87ff070e34bc4ee47e789ea0e1c28083370ffe277425b8d2e8fc71f8c1ac87e68feb1fd424e84f50a02277425b87f69b370e1c6c147f786b21fda6c6c7fd04561f2a3f8c7ff08de1ff224ec3871b1a267c27a850113ba12fc3f8849d13d20cdc0f2894c99ff021467f4d99827e365e6c8838e8bab17542d44d958a3e107c0a38ccb99960a4a6c9c51d195e364666184409b1f147c1464d8d870e1fb41088d8d0fde06d43e386138a42184a6c6c3870fda14741c487e1083e084422086090c1617ac2d18c530f8e06cc657872a9997332c2cf4cf599ea13626c5c0391b13008c6c3c09b00a936160fd82329b070ab46344d81836608f211bc295046d24ae4958ca3124135fe01d82c88f7b09c413587bc9afb10144e04cdd808a33726bdc523097d35e61e78c409adb067c0b04a0183be07bc5004d69879a0b2a6a9c32b00060b026a8c06300dd31b6031840505f131060fd816293c7077452189e313cf05ac51149e383ca07440fd8a5493ab07ec0e8435589260d524e6c51b052526760b3899c87f30e9c1cf83f8938330fc2df8412930b0abc636832a92970a0c1428d1c926f06dc1fb49318c56059c0b4890491ff003400a8c408c5724c4315893702ee35440b288fe926318ac0bb893703b635446a989088c5724dc6a88d6d0c56278a48ac06305f118ae6b68931122a27340318d6d1af224dc6b489c1005a0a94142828702be05941de898503be07744f3894b066a275422b862a9af310144e64d778aea14fc6ae4d758b66169c1574c3b98760aba6b9c3ad08ed05961418285050e073c0e683a7002a05926b8c06100dd35be20383989adb359c49b4cfb88120be22c5ccfb0b15234e1b388d29ad714c42db48e386b6238a6b4c285050e0f6402281649acf0a141438c969acb0b4c1574d6380c601c211dc4b30475358622f81ce9abf340c0384d5d80c201c26adc4071915356617082ae9aaf0b741df802d0581355622b80ab0655354e141828104ed25b614382810136256622581ba92ab0a141408232926f24dc4aa82850502075c1198958926f0a0c14281cf1a3a117c49b81ef12d9354614282871a9f00e40ae4d4d84f6131c2f84d4b84d209bc43b446188ca118268acd1505e935262b585f2860b0214182458d898a144c09f8cf904e616326a3c14501e215442f383909a8b051402680f499a333441494d4381f6131c1204d418922083a69fc149072134f624080d103f1237e1b3835b11bd34ee20f843e8abb18142ae4d3786c60d9c1ac834d0fa902e610e80b899130874065847d03f1321e46c87fd06bb1f641ae87ec91b3321c64488d89a6734cc69b4cc787c6331a699c3651a6534e620f85f086ab036c1aa4cef828a33ba69bcd35116e0d9c3ea4d3586b20d6c3ee4d3386c60d5c3f84d3188f6129205cc0cb0b2102d605c80b5026d34be40283590fe5333e1f282e88b2314640a2836719dd0a3e0a1826f0a2a088414741f781a207da266c5910b350ff60a58cce8203133408043fb87f60e6c1fe4d2d830e096a695cd05012534a60a4837f012a150c2a485370bd2037c1c84d27809a03ca692c0c302720432691c13f19f1164e2c9810c9a4317242f44d1f822e090268ec0b10399308606d83528b1b308426c44ed8b1a13b268dc07d00f6216a61ac513186907de24081f69a3300540634d178abe043268ac04701293306660809498eb025463a810c8b27157c2c94c5198a215ee2c8857a8acb1594086417982aa05e2689c06f1a2315042d840f9818203e2687c4d10316096a2cbc59701fa131408f834106f134362ee85e48c5702ac3154d0b8282342602580949a0f157c2d0424381f609ac1214205826e08140d44d058a92159a676c3e5009e325265bcced012903d61c88cb701e9340e2a085fe9a0333dc6574305884e0c12230c4610a1533fe213819a99fb168467dc5eb0721337e1388cde99f3144c1c74cf78bd218142a485e318c601ec2108c5b0c0e05c404a4ce584e23392121c4c7048533d6306859a8b7b16f42f44cf3809a0252317c14b0c5d33c60a4804d06ca33be1c88cb701e533b62a885469837306c1c84ceb98c6150a674cc170419339e042830699cb04f431740f981f204321a5c48101a20d2a2b2cc610ac915862b08624820304041bd4ce38072058261acc35071d33861e7816099bf14541484cdd87b20b3266dc0fd19b313141bd444380fa107c04a8177088110f622184df0879335e09e8cd58a3e0a42669c09519a3152c2d04ccf8a420a42317c5210c5d33362a48094999718142204cc999860e422aac5550b41331e20f8440998b0e3c661c5eb0c1133062e38542997f06cc02c4cbd8136016265dc3e518b532e6213819c992b0254313844098eb15242ae4c6d8a6216b262bc4c506f130d626d8c218c1a179260accaf180f306c04a462d8c5a0a3a317c2910c5b16842b5c5eb071d00de2bb856a806b00d401b81368c5714cc2b44629823e17ca313c54d0c15188616183528c3f01f404a45958b2a17ba30dc0bb08ce074a30cc37f18690ac615182b08c2709e462b460f80ca3082303c27f1929)) (q (ReplayFast.packedGroup 6 0x260422f81d103ca07ec4cb402f846e127448b82af0b5214b41e083e90a3a02fc02985a70b6604fc1a48117005e1784180807d071e1cb42f185db06ed0d2609f804706fa0e3c2f185e90bb6152404a872d01fa0de42728536857b12741e082c106de0db4001802f093e031409f8387071e17a42a480950e550aee1c3845d065d02fe1b98053070e02fc22e832f001a238a05fc237093a245c15785a90a5a169c2e685b3184a0f0405f89d3014a0d2415d82bd05820ca419588d3083e0004017845703d226bc0c789770302060c628819c86930f041f48495045e266c61181e9135d0aee05f89d3014a08dc24e8917055e169c61382a5125e272c4ef8c6d00c61fda05fc237093a245c15785a706920cf44968c27054a27244ec8c6d00c60aec05f85288693014c11b849d122e0abc2d685d7070e0d2445a836b07c60c6446b4349922e0abc2d4852d008e03842d385b307820b04017838706ce0fa428e838f0bd2152404a8349018620aa1a4c31b070e030c39e40538662014c24e82b707ba0bd411b8917055e16a429685a70b9a16cc1c387e901ca244419e80a5116a051415b83c106fa140469b80e506b60fa448888ed057a0cac20f851d08a611546a44053893a0adc1ee82f5046e245c15785b10a72153c2d3837309ea0e1c28083890faa1f5c3e987d90662014c04f80a50146274c4c08d3508be275425f405385760a941be80c500fe14a409f80fd05ee23d447b891313a6014c1a4806d1a5523d61be8345067a23d46188376846f127448b82b7070e0f744dc8933046e243417a80e50faa0cf419889b4846f08dc499c3dd08a224a2490c45f08ed1fe60ee81e912f5132627d812f08be07ec60581d1039e0a5400a897486e7259c1c383dd06e60ab463489570666247c0f0833112dd0dce4af849d05b20dcc29885ad055d0dce24e8965067a257c1ee896305b223c41e0837d1242114403187f9014a169c2d885a906560ca42d985410a5a114c264837305820af4018802f05fe25ac0388109023e17cc24f843b07d108de27a850107ba07bc0f481e503ba24cc4b789b1134a26240fd84b7046d24ce0ee81e512be26444be81fb08be0744006893292eb05744a7c19f04b524ce01c81fb00aa05740d8823292570a546c2449d930e24ac1d3893312c200e44ca89a9133e0b444d9849d055e169c6128175128a07744a781fb039e0574122819312ea17b44df499f813624cc1c4831d086e27144d98d7d137d26560f4849c92670bbc499496983d22572495c92b129e267c4b4492b83ba12761ee892a87830f741de83c1077e05dc4a6849d132a24ae228892a933f12744cf499587820efc0bb894d077a25840ee81e5129e26544a249bb865e0ce24d5c1fb03a20054620494f870e0e244a7499f92c2265601c8c40930f05dc4a6496982ea25124a7c97f1946255a4a6c3870712243c65188fc928b0e1c1c489931946256a495c387071224aa499c387071235fa48fc451123d245e16c82d5137123e62d885411ae123be12f819091c700e46c348b78162031a3f1c7e3187d126e09d8c7488a3114447789170a0213d425b802706660e1c1c4817711c605ac488891d11fa24344898ca309360b7c48782f5067a22da471c04711c6101403182a7004e05ac47c8c3f1afa169c2d885ab07ca0f7c61383990a8215bc1588c6d05f6354403884c508da04ec1398c329233309c6364917866e114247cc90d1b16257a477c33713a207ac4d588ef09ea140414a84b7047923be01381751329238e01388d502ee246246ac0231a3236223fcc2df055d11464a288e31282009c16a82af0b4e0a9c46a894f080a114449d8d9b128e009c16a82af0b4e309c031894f080a0bec1b988d50b62150463682a711de01bc3fc802705aa0abc2d38c2718da0c042d885410b66018c1be82c1005a00c4038813b1a0a0252228c39908ae11444a3833112a5238e4a08945004e30fc2d8854112860e241c38ca31272018c4a7806f1afa022c21b831d05de05c447d48d5870e0e241e083bf1272328c4a148d3872e0e4c6a947f986461fde15d85288feb306c04a47f1807207ec0cf815c8fd305dc489455988be0c0e05881d2804f15640138337129a030c4dd89330606273c15785b10a82358a3f3c2af0fc716c42a0807086070c0c4dd479f9aba344461f43c780660f1c15f45598ab226ea2e4c52f0b8231b22acc5c9063e156433fc0bd067115662ac89e908de009c1c389dd06c215961b388da8ab325344f485c9089e156461f85ad0c02169c2e682a3004e23e427a837d0a020e2423889e509ae277425b867f013e0cac066835b119e20dc03f813901fa159233fc1e7133e031c011891703be261c0b4823903f625a22e4c9e9070e275c15687e28ab3009c27a83870a02277425b855911c623522acc38706c2234a26fcc3d187d127601d8c70860727742e482d31385020e22f81d2804f2774041849d11f213d41be8501004e27a43fa84b7098a137c33f851306b21e7c33e80fd027e09cc3f389d706720d0419f80bd021a15642ed85370be20c0c1bd47e7870e1f8e6348333130e07844a6467f804e27a428084f5096e1fc2013c9bb093a0cdc198894d13ae0cf44e185c9055e009c2d345c9870e0e2416882e1059200ec48b4027939e0e241c38ca312d202944dd82a31266018c29480270056) (ReplayFast.packedGroup 6 0x31b269fc1470096334666880949a4f332462d4c458282349a45ac51d1a7d15e662d8579116908b61168c5296eb31145ba4dad890e0d4a6d5c42100f633b26d4c2c717fa369e1ea850a98032fdc6008a809b4b053c0d4403f807e0b226d1c147052134d628b8d34860b109c1828d9f0339368627784f7097531a66348c429267036c3ea8c370b2e24ca67ec51b0296314c1b18cfc9b3f172c2c0402f805e009a6cec3cd05e20fda6ccc51d1b3134de28e8513115d339e461888f04e220b221ec3e50879314628b8c50932b109c6734923892626522cbc3d912450a1e1c0859680ff017403f4205850e0812336cd37137d14ae2958bc286130c243364d9b82ea059c5a648f991f20aba5a1cb4302d62f821e4c3c90869365e16187d48aab03cc2aa828a9adb00e46b64d9197c605ac5a24b3f967e05ac5e94cc5958e05ac5844409966205a45224037881200dc2f6443f8a3a331421f4a219b2205cc0b38a209b23294c0b48b3a9b1329f40b58a1c950736245a78169150536260bb816b14413086598817117512f466108bd099f7019467d4d8582d22a6a59ec17302d22cf26a9c9ed02d627e2383c6770e0e0d6c3884a1f9b0a354c0ba8167143d354e6a98a509b0b05cc0bb8169167135b61e981609ad30f4c0d381609aa705ac50a4a31946205ac5084d459a8a297c0b58a169a8b05a40bb8b409a87293c0b48b369a7b14746cb4d1182ee05a458e4b0d9a222c3269bc51d1b212c366198b0c9a6b0f842204d338296050c3ec48d78296050c339487191ae07dc4384d318a3e0a4a697ccc3087934ae67e8c52991307e4644819898ab0d9c1b4888e87fb052c290839118aa0ff2690c0e515d534466198143027a1e6a682c0bb0671337e26280fd06f1165669185950485169639c87748a0f0b5c55a45058a0e1414205818d0b4a019c09b4cad84e61dd239cc7390e7609ac3b1482984ce09a44144c898afe1622442c27311091ce613282710e71306e0618c1a990f2bac0ee8b7098eb052c1c84c7184de09b43a14c0185ae3002634c61b186d3196091820c983706fc217496b977a2f0c16a8bb48313062403545a580d2306a174c5a505d107d606581f49033099440c47fb92d631a463287fa98d30d9c1b088d698cb0d643f74c5988be0742628c5190a36229a620c1df15cd30ce0a5813f028a1e52610cc2105be0b9452b4c2197a60b8452f4bd197ba2f441718a5c9837102c0c64c0d8faa2faa5fec3d1058d2b861cd8ae097db1e5413987d097d734cc643481d84c209b4137881c961b1f2c09c882495c30e7421a4a7f8012002c04449b5998626d2539c3dd05e929ae17189f68c3303f430c4a0182ae34f24f4c5cb0b4127961e483f693bf0e9c1d6843493bb082c10480d702c1276628980c301e1014e237805292eb053c0a9820881e304e41c885e70bca1544630897501e11ff630e84d88b270f241fa442f8ffa09ac07d8592857b10bc15e49d7855a0aac1a649d3986e08ca4e8c043041d273e23383388ac3131407e84d90ac204324e5c0cb06ca144c67749c98a320e42087c0db041d03be06182731a46179c2f2855118c203bc08a810e938b13cc27f84b6938732b41c744ed84fa12042768d3c918b231445f836911c918b6290862c8b1714640a2858a937f14741c849b58a3a0e2a4d9c58703f1162e64483670b15245e5fe8916933f141c28284ff041e093409b499d86ca0d9c44944d589aa17c2252c0a50655016e079805b0949265606d820c91ef0d9469f45f7816e23da2eec13d04e217da2cdc5dd0b35261e4c38a7f14e60b4c5354987930e2fac16d8bf4930f0b5c1708bfe930b030c07649779402283c0ee8a4292eb0454086455b8a26156a4b5c8e510020d6c46e4963845e1f324abc04102c524ce30d820e924701140b0491794fa303453348f7848e074a462c36506ce231247ac47d019618a2476c519028a0d9c1c845bd8a8235422d2c5bd07210e361c68c550b4900ee178803b1ad1238e179805891b30e7c1cd81fb188200540ea40f5828a03d2272c14709c9234e1b28d448ab709a42ad48b584fe31623fec26b1a851fde09e8cde8b4b14842d247e980c2173a3eac49318411f4e1e483cb0a151cf61e78d6c860f0e3c69083068cdf010c164466d87a20b2a29cc03f026d13961458c650c0d132626481df03ba2c32264cae103de2e42250c4a1173607bc57244a183be0774589449d97da077c5c2445d8c5605ac4ce437788c2074a1b9c66d0cde0eda1b6c13d028e050c390435d892a23641ae405386b2014a1a4c1430ff90d1651f81db14b90cd6430807b0f150af621583b6857701f420f8306846f107c6c940a381fa028a087c13f021902fe0a48cf8814704fc087407f80fa01fc29d806e80a71464698402f87ba00bc228892f00a60f74017891f066a114411b849d122e248c496845701560cf44c2405387ba00bc48f845106e6303c0fd8175124900be017805303ba260a029c37300a600e411b849d122e0abc2d38c2508be07940f4899b135e07ec0ae81cf032609144bb85ed139500be05f837300a600e40238237093a245c15785ad0bae16c42a785a70b66026c15e833d005e0dc424a84a10146132419881dd1301028e4cb8055001a0aea017c373046e127448b82af0b62153c05f833d01460d141ac802e8147031404f80a30576))) (q (q (ReplayFast.packedGroup 6 0x34341a0853700ea0c3c380869f0ca61c72086c35b0c69021618d865c8023004470680850d26195c1b3868e810b0aac4eb84ff055a0d3c098830f06aa09f423c8e0d021a0a3c1b983191ad2021438a870f0e3e1c6c30c837f098a19942f9408582720aac187827d06ce087438686fb0e261c641c080fd083e131447a85f1010a166432386a886e71bc41b386f4851f19d433e86710cd6384c34086690a32131418c8df30cf634e42f1410d9c1a04341b283690e290436706867506c619f2008c705021a1c2c12f83b107420ebc1d483730022329c235868d028a144c06185610e050436346864b050e1c2c1d883a1075e0ea4138837301860a3c683810c8d3709c46928d07051d192e385864b0d2305ec0c8464b83661c1432582890e3a1a8c1d783a907420ec41b9868d06ca1bac69185e318c631dc18c87088d0f05040258dea8ccb17ac6f9465d87420ea449b465384e2148409f80fd13860e3c05e85e5194e183423583c68c8f273438e435585560ab470683550cba1b0c1b386ba8c8b122425d410d8e0604f407e810c878f131428a84d8876b04ec217438d825e142a1a3c48904110c8e6128dc480330c8c04d80188647327c00cc34707420ea415580190b86245a150c17702d22d3200fcc3b0fd100661a3801914ce05dc1c68bf280330d1c150801f0032076c0bb838d17ba063c55d8b6d064623e200fc3470542007c0bb817302d20e345e181fb16990e361d083a9126e1914191c04b0cd100661d083a902ee05a45cb8b2907ee06bc00c401f8762007c0e8832302d20ed4594432383ae076c0ee801115e62c0414a8287071a1bc2008c01f0022031a150c3b1003e0a840e883228543194c52782a1064728fc0ef81dd0c8d0a861a382ab055a0d543758a7714f629bc15081fb143a00cc3768323055e169c2d9852905ee0f1a329c1e503ce191e504833715011866210841f0dfe381c35745bf882616fc157434785560bd422583470e26191c32986190e3a0a1c3558de100321494332867b009628740ab86bf04621224632829e8ccb09d436786908c330aac17a844b068e1864389464783660a1c30cc52118ea17bc2d18c53045219ea1a3c2ab05ea0f741a38619036606b414386a90a3e316c30585a30cea050c1148d308c330d1c30c86438a221c6230cc3470c9e0de4144864f05560bd422581bb1c0e1bec03e8cb90ce90de615582f507ba1c74354842100f61104304854b1a1619d21a3c51d068e31d445a8391050e05140d98634868f147415582f507ba17a43028441083e10842f785a306360c44323869f02921c740d58c991a610cfe34587f70e010a1e37386870dbe0d1c14386e50a1e1adc38e869b04fe0dfc09f833f072217ac70585f2868f1c7434d8421084e1b8c18986d4867f0d9c33242878c861c7434d827f0dbe0dfc289813f1c1a1b6436d80fd098a186470782870da20c4436a84270be60cfc1a38c3106f1186670686d90e3a1a6c13f8619019a1992321c71d0d3601ec0428643062a1b5238ec1ad0e392e0e56e8b82992b145c03e841f07c63252709c3850cd53846066835b19dd36160bb8d849ad335a438a851d0e3535a628b85190e251c760d58d688d9f1c74367855b0e251ade15582ad08fa11ec35b83550db135a60d78d689c1f0d943324e0d890e275a6b4ce070daa1b8c3218d691c121b7a703c4331c0d382e26286da9c1301f460ac1491829381e1558087061d35a6321804b0cc930ae0438c2a81af08c424482850416082409980d71ad2142a702c81f112a380e2ca8876899b13342ee418983d62e0a082c1050311380609f89c285d30d8c1f382e895c72c440ef8ae29bff079c0f18bde9bfb13bc2344d73873a35ca6fdc4ff09e612fa6f4c5251bd121ee139887a9bf3121c24982389a27344c61f4cfb8912083a60fccfb183e17b26fbc187035137d607e8d0c9be704fc1c74ccf937e179c2dd8cce9a4f0f9428e83651a4d330e6618c5a939305244e4410f8926043a6bbcd771ab537766ee8ca29be3112c1fd4def879e170a56ec1df03d607bc56e4b839bde07740f48b829bdf2c1c0ed8ae89a1b04fc6398d0d06f1205e40e8829102d044623081d4812f06940b040918122044404b4cc180fa330415d437b871e34341bd4ded82da05c42534d2f9a5e32ba6f5c15700f610843038ceb99d602526f4c231091212fa1d6c3a5075a074c4ee4de782a206426ddcdbb1716077458549638456258a6f2c801045222b26f1c3a5073a0fd26f0c3a907420fd26efc3ab07460fd26d2c1511b49377661b8c129bb71f542cb89229bb312241054dd7821601c26eac4070829374e03085289ba3344c1574d57867a355a62ec44b18b9373e243834c9b9b112c25f4dcb88ea11cc1db4dc9879a0b1a6e3c82d01861f62312c6250b460a42310c4870c4137162fc8c389b87067c2cb4dc1835a165a6d8c5231b6136fe15785d506d5174e2e685d29b7b101417d4305810a0c12316c14b0c590fbe14284890a150f6602283d887d70fbc1f583b69b7707bc0ef8ade87b30f64165448f891e0d4a6dcca3f14760b4c51c445b879e058a22cc45b08b2142a65cc2290a3e34fa4cdc085197126664cd8999026d34ae2908d2a9b6f139c2534d2b829634aa6dac48509060eda668c14719a136ce0a3807d0a3e107c64a4db1890e12da6d7cd51185e) (ReplayFast.packedGroup 6 0xbcc6cd8b2b163a2d3c17783ab168e35945a5428d82de005c0a7800f02e605d44f68c4715350716045816f02a6005c0a78151001e2c8458c8a9716760a3402b81c5166d0eae2d381bf984a06fc6ad41c585e60bbc59c8b3516660efc1528d650b4e30946b781c51ab50a360b7814f1676054458c840700b601ec50a8177009e2ccc15885bf0a2215e2143c3a30756170a0b7c14f02a60a340878de702de0a54108805b08861b5c36e8555036e1b8428e8661050e191c0668cef072205c466145559bce05bc14a8443029e054c146810f0dba18fc0a4805b00f61b5c10886610c8e012c0668cb701e5110e6f3816f052a110c146814f02a6043c1088de704be016c143828b0b42152c2aa863302d2177a2aac05b0aaa012c2ef45559bce097c326864906b60ff2221c28d1bce05bc14a821104be016c0db823d050e195c14580c90b3e181422183fd0ce61c442aa81710ca9110e0a78153051a043c0db87071bce097c0b78211052a0a1c145859f0c0a016c32a83e5063618f4377428d9bce19740b7c05b02ae19ac146863b088605bc10f86b5036a1af42108d930d71110e335828d0886054c0b58b7703be07745e5833715e9196e0b58af48ca718ec0a9801d002e003c32d8055009628d40ee80c71405110e1ee805b02ae379c35c86530d6a06d413a86850886156c362465380b6064c1448958851b19ac02d815703661ad410f814f0cce379c12f81b30d6a06dc35e851f051a167c302805b0842194a335c153029e0d1c3218669836e377c333c09b143d190e0a9814f001e005c02a8a1f07460d1c32146658426088c32d465f9a2228c22aac1430aa9197614a82328cb32c640b58b64871b2a5c0b58aac825b04b41c6465782a6053c67d465588420ab20c4c25f0311035e29280d68ca30514693464f8a4234da077c13f01dd13b613989d887070e0c276464b84c220a231ec66706b61ba2221c05b0d9218f43668c290d6510a604d8d44850f235c36e81450cc10956091829e80b7016c214825503561b7212ac25500b60a1c21486f9035a19340a381af0e22147c66a85a10b3e152c22142558852016c12f82550d92195436e82650e2d10a602d81ad0851110e30284428c870eac31bc44b07e910a632a805b02a6005c0a78151001e18dc321852100aa193c21481a9089604c43258a1e8c8718dc02d81af0dc118de328805b050e10dc18e86370c7e1964369463780b60a1c12f82550c86097c12a86368ca3016c143862f0cae19543698651063a1b8432cc41f0a3a01f400b800f00aa198468585430a96171c30482bb08820adc53946578c5e18fc32ac1ab00b5194e1ee84408ca306bc02d464f80b60a1c37e865100fa0c8c33b464b846633ec11e46478dba19841ad86d68c87147432182630d1201f419186548c871474363807d0646197a31bc63f0c7a098c31b4639967605ac5e44635828e34c212ac15302a2095412b812b09f2369230cc14f0c0736146a945d5952e05a44f745cb826206a2191c2291a7d0a1e04384331b49089e0b58ab283730c8c3f4405b8d4e1a0c02d869919ca1ac202dc6b10d06196409c805b0d2a0a1c60d869680b7180c02d82310b960e8c1d98477052a0e8c0a783ab0baa364202dc153029e043c3508347041211e435886590d5a0d8406685cb0766007400b83a3029e003c287805b036611dc06380551bbe089c59e8af913c62a1202dc6590b9606e431c8141009608bc02d4603850e1a5c13386828be7050402580ec8b97172c34145d5836a0fd22e5c6b1003a003c2ea8659018e0a1c34b85f3052a172a2f9c153029e0d1c34a8215037e030c56d45d588de1ab2143c683050e030c32c428784ea1ac42e5868304e61a9414386a68ba72d140b48a628b97054c00e800f018e2b722c1c42d0351121628d8cd087d7107c1bc43db890a0f6a1d8c51519ea0a321d7c18f04b90ea600884cf09a20faa09ec13f027a04ec3b743a186da0a2a1bcc51f19950dce1b98a5705ba2f4a1b9c2d705aa297a1aac2dd175d0d0e52482d514a10d0616b82e3177d07ce51281f314210cfe244820c85732b440ef8ad885570a5458341c78b06071a00cc149180d00460088018851f084c5004287827e144c2b0427d843e184a10ecc8d067a02ac22b85d3065504361b880858baa0aba008c0850632004415c801104fa0c64042c011051e0214086821d04fb1bc41af8674843b0a3c042810d05560bd418d8311008e193c37d871900221a3c03e813b043a1c7466987f6843b04ec288807d043a0e0c35480950a86152463185c70b3e066c4ca87f702f60d0c14381911a9a09d4365410d80220aac1ab82b905ea0c6c1888047021a052465785e90bde15242d1809500fa01ec13e833f0e390ae61ab835b0cd10a3e008871306b619ea042c3dd0022021414786a906821824301860b0b96318c2d1835505720dcc32742b986360c5437886fb057226521b9c51f18ee368c0bd88ee86ab02141d083a9050e190c0d9864f07ee0bcc1bc4341843a190c22042ad8a3e1102147c08507420ea4147864f06360fda147c71d1c0e1bec1ee8d951b6603ac33a421d883e108437d8e070d5102161ee8011010a04340a48caf0bc6364c210823706ae087413e8e070d1508761ab8d990842087413e8e070ded09f634f83110d390876210841909d6138c1c182ab01fa)) (q (ReplayFast.packedGroup 6 0x5a44af4133929a243c3338560818f06c44c18133129200ec48980bf0c4624bc2288d7902d2259a01dc1b1026a00ec4c18681129100ee01d8127005e0ce4093802f03620e1c1c48023018e22dc04f8989130225f4227832b0a6216b415782d105a635fc4bf403b824e06c41c383890076008c45b86231306146c17782c8807704d44a4802f071215e448f833d0076250a09ac127005e19fa099c643005f00bc097863b017d04be097802f02660a340c28389026a00ec09381e9135a26a44d382d31aea1772146c0bf026a06143fc839512d106160978337071204d401d80bf024e06c44a48943128e24ec4a082d3055e169c2d985dd072a24e209ac12f026a242c0f4833711f504d609a80270cd604ba09ac12f077202fc25983370c62192411e4133825e0cdc4d781e9129104be0c289b1051a27840d88989026602fc1c489bd025e247401d89c705a60abc2d385b30bba0e544b7412f830a26c414681e912a606c44c480bf09f604bc0b4813512dd0a360f48451126906160f589af03d606140d8897b026602fc1c4828d007626a44d382d3055e169c2d985dd12ba0e5601c8d78851b07ac0d8897b017e0a340fd8632851b07ac0f7893f036225ec05880bf03a208cc1d381ab02be18ca0c2c1ef08a2249a09ac1fb192e253c68e4133824e276c0f589ac824f0c7c19883330af102fe05f8185134a049c0f5898c824f02fc4d080bf030a26940f7893d0a0206c44bc8133024e083468e823f1322063c4b982b51249049e05f818f12e606144d281ef127a0a341e78395032624944d087e90aea16bc0aa8945026a04cc093812f133235944c843958c460582146c0bf030a26940f784511249061601780bf036225e41dc8921017e0e1c0d889791b06265c19b893d025e04d409981271332029428484fb09ea0e2424a89910cd214bc01d8993067a0b4c15785a7184a16cc2e685dd0656256c1cb8395051a0b0467180010326061404182f311fd061611f8245030a25ca297c9070a5e0b846ac85ad0bae32340b489448363076c0d84649836a32aa0d8c1dd0361166e16d8660836306f405f81b10b3624f448f863b0915188e0048d188b370cdc05f81df134a06f432441b18b360cdc49f40bf8cf6194c33a83370cea0cc405f816703ca0e1c1c486771946251c19e8942817f084c111821102660e1c28080bf02aa08343db40bf8cea11ac10f822304220e1c1c4867b0cd2097c3f687eb0fc21f1c3f984c50a261364311861d0bd6318c05f899b0e5606c43d4467b866e19d633a867b0cfa1a0601188b68cfb079c0b9891c8cf7075c0f389888cef079449c467583ca079c4a946739962058a017c561005d19c60bb80268cd705c401746698cd224f40f1893e8cd307940f4898c8ccf0e1c1c483cd059d199604d88e28cc30cf42ee8d6b1aa9195e111821f0f85191e323891305ae26e2329c1e51291193601180c68b37166c4d881db1311192627d812f052a0ebe1d782768c8f0b6c169890c8c8707bc4f0463f879e0fda31ec8c30aaa1f7a31dc4b3184518c631881e90c6725740b4890a8c6324e40b488fa8c33244c47e89110bbb0cf4626459b83be07ac4bd4579870e122c6c184a3128d15ce46d85550fe515860b5802688c7118c418455586b60d9445c4539831e06a2297c0e501ce241a28dc981067a25fa272c0cd1a8d128e0f789da8917122c4a981df1275122e0f781dd131112162898cf088c7206440f42658f7a1e4c132879484ab149412a8dd888af07bc620444383de2a420f9c5970fa903560f980d5069d0f4655881df15410ede0f78ada8767121c25d43ab81fa34921d1c51d08810ba609d85608087010c29c42bd87e20fb4040422d8bde168c116428d82aa326c1e7802e83eb161c0fa428781fa315c2cd85dc849703f409f837a83e70d343ea848b03a1053e1258276802f0f3c0a7801683e30f446d341c78a32051402882e8802300446e541c5802236d20dfc01119d105be00882bc82a7004464741478022305a055c011183100860088020810300441db405788c60cba00bc0110c2a10346e5400f801e07c402b865d1bcd003e04080ab02de053c0a98b2d00ae005c00781df16a612cc6c38a828157053c0a9816f010202ac54a814703be2a720a3c057002e003c2598d870c3102ae6f3805702de197414a8147029e054c0878de7076600740a88277047e0cbc0df8ac1157e2b246ad80ab08ae071c2b941bf82a6053c0a881dd162e0ad45924147803a003c06340819bce308c02bc16f02a6053c0a880570102084c5908b19152e2cec1d581be80af015c0a786688103190c02b816f0766054c1d1814f0d8202040da86bd1bbe11dc1f18b2b03be08945e5408180b618ec03d80570d82379c0b7825f02a6053c35a822b028e0a2c28d8b2109ca1674273861103be128c0bb848480af054c0a783470cca05bc0a78153068e015c040808b0ca506fe61f8b328103379c0a78a9702a22c640308b3b02a62c84318825f00b618ec0db81b3038a1af435a853b0a7a10846c78c250b32356c63181c1033a0204297405782de054c0a7815100ae084c5908b19152e2cec6b881bf0a7507160a781511ae22c6202bc08b038a0a340b78153029e05440b980571426287c0f98a2107560a1c1768a1d1436359450c405782ea0a340b78153002e053c0a8800f00ae) (ReplayFast.packedGroup 6 0x73c1428232839f073c11e41e183ba2df20e7c09b00b20bbc0078665063206ec24581e10d1608cc0e780110d2e134413b819083c3026c02c831903760bbc33f82330faa19340c982ef05a219944dd8681089a2e0c0c78277047e13246dd84a1054a0efc15785a7184a07846b782b9857207740f78b588d43224c1f18890878309bc1368830850f20b445d8287118502b605689ba83c3078464883c08d3f07f4123812e8d3b07ac0ed8b8a891b13fc24644cd873632ca059c0b309991a6624484b68d2f03ac00846898d1225aa1edcaf503ba2dda0e7c15b07b502de62c845f016b02dc05980b5039d1a5630f86271a751a4e111821f04261eca347c9df0655113e203844e82c70c9c0b1468d816234122f9c5510be503ae206840b01d51a2e4aa80ea8d131a245db82d3177d1a2616c82df175d1a161f383e511591a0e4b18de4873b0e941ce83f68d03273c4dd44f789ee13bc25b402f874e00ba138c27110ed19fe0068c9c8c8f191c0f481db15c9191e5c081dd16050e26291838889cb0d6c272446588ca191a165c5170595095611882548ae711942b9418582aa061233ec09b054119ee28b8cc689b7144c26d4037854e00da33bc4931265062e0f481eb15f10226044812e8207040c0c546678cce19a613786688ceb087c11187ca8ce31f0c061881e8cd73634114822f115119a613988248ccf20e413688aa837f25d40df425b85b62eba0c5cde70316096a266c0b7025d0d7e6a88d031891090e461882d111e1334416824310f909663e5835f1141072e3cd835f1065062e0c581cb04b1192e325887a815702ac1a8465384c621fa287c99d0a1e1f0a324c06903190e0e445884510d2222428984270705191e12481ce8c8701040b0463384920dda318c597143d0a861508d888c3305cc0b38a168c2b18540ba817314bd18565d48177148918065028169158916e60b38a188b6f31ac52344c189822f0a2bcc17302ce2872281c15502be06163158184845719bc11542cd8b2e0f344e882cc8457165c6a082c683e707cc08741478a061f0c11587dc80d704a403581468ae7094405b81d481bb0374097456582ae266a2b0c223043e08943e74531966605ac5db40b5850604ba056c0ad016a0ce20f0cb5716de078456b4227844e2a62281c22f0452224a194c523096e140c29184b71b6213dc194405780ae0ce2297c2650f41146e3e58c551151143e1b187ce893b0b8416d849c870f0e1c6dd82e112ed133e26884cf0579129e28b84a68597146428788e684bb097426782ca8a0f27dc2838ab889e713fc27984ba8a170f34247448d89ee1232284c1c5096d1236207848c81bb004c06e450198863372001c003059913ee020815c89eb13dc124820a88b3116457b4163830a058a251c2030265035662780d4842b1f7c10a886c893312846dd82df070d12460a287268597134404041f183e20b2a246c491091a0202245c19300b610c42168011138911660ee8b7881d712ac258813281bb006c06e40e7840a3042013c027111d038e07380eb01c50dce1b98459179d11c655d8a6b1569039e50280e714b9038e0718b0088cf29146908ba688c313dc27784b888b32f5c1718a5888a32eb40f78aea8397072c040444f992635c21e5c083039e034c1e543f38316103a1e5c33f041a0f2c1f944438022049a1f7c3ef06be0d5c3cd87ff04e21f2a1f7c3ef088609c42b944438f8e211c451865111410fbe3cc8833101a194441a43c5848e09340c843c188862af21d4c20503a10e5e1af88da872b11144f2425384a606321c4c283075204ca1c3cae303de07745cc422d845a23b2122c2450c350106020803d025d02ee05d846713a90df603e841f19d9010e24384be8007000c02140178006005a0f8c00303e10446001811086ef000c1bb432b80061162194c0031b510c9e00183ee8593000c3e9428d800631ea102c00308c102d600180b48363000c1024035800600d20c2c003193504de0018c6e826b000c30a40ad800602b2099c0030a1504be0018136824f071425d40c78072338205fc3a7073e0fda054c0fd1c0100ee0cf8190805f0e7c1fa402791160d6c3e140038006049c0178338800700ec00186230266000c31180bf036219c4333897f1af205a44b040038076049c01780bf0362000c4c0857909462444311892d08a235e40b48964800700ec323803b018e04d409380030152009c6ab890c815304d406385dd024e00ec00180bf036202a4311897d1af2257a054c135018e049c01d8003005e26f40f78940800700bc19c82d3055e169c2e685dd067a02fc0d880bd0c460614227832b00060b041e08027015224046bc861881530b4c19e82af0b4e1734227832b00060b041e0802701520c9c2d685d70c021774097825f017e06c41c3828d01d20ca46bc88f305920b041e283c306fa0e22194c2d305820f141e1837d11e20ca41c4c36b08e213142898d4886530e1c164c46f0ac90a3619e83870fda1e6464684991c01061601780bf0362262448e896f1aae35e40134135818e00ec2d985a7030a359409a41858b6e175c29885b90a9e031c19e82a5007600bc1c38389091606144a9891d014a0394062802d05b6001c19583290fda1f8464682f708aa14641254185825e02fc0f788fb02d224ac49c4135817e06c405e8623121a25f449484511af2)))) (q (q (q (ReplayFast.packedGroup 6 0xe7c0c48dad13750626108818880af0f3c0af81fb19c200542cb8c2d0422015c0c4c71103120aaa388cd810375015e4a881371b5a015a387c19f15b22a4c3328a0f1ab615d42d78b111ab22c2a088c1fb1af2236400a8111096a1124655470d855e2c2a385ca0f0cca2c4a384c19f03261fa456c469d83ae015201fccdd06de00fc34e470799460822382c5230975166e5d38b71148a2cc45d2859b174111764aa845c8e072ecc1988bba8e0331240318d5e8d9305d4298464583460f222e1ca5503be28d2102c6c9163502d610280b489e3101c6258c3883ff13c40ff818c8a7f149411886448a7b14641b1804f0fe912366408dfb02c5031e035848d041901be35e83fa80ab0154597816902d6290c3328b9a80ab2e7402a8a43154601bc0634055818e06b401c853d16f6015401181e515d114f606381ab039d031e0638b9b0a7a05d45bd453d818e2e6c0bb8a430072073c29e818f036632a45c1453d83221bd40bb8a42818f2a8c0638a430a7a170c0b98b7a8a7b2e74037c19f0a7a2d642ba80610a7e16bc037804f055e2e2a2e1c5c30e020a544ac470199c2188c5c145c3835a165c5c88b9905b6170c0318b948b87022c6e88b8a8a7b064c0cf853c8ae30f342e1453d8fd22d62135c0610ae214f42b78d5b00e209ac6ea46ff8dfe2a1453682df15011bfe37f82e105c6300a37fcbf905ca2fda020c04109f509465a281df164502d612880b484870e7c1cd89aa830b0614121862d1c09046e28984850236234a37ec5e90232333208dc119022a046c69446fb8462376a33dc51d199219ea37cc231039d1bde22f80808deb0a540e74183880e060a35bc6b70ac1164e279859285570aac57c46f185c20b4c5384685982613ec0948dac821f165c0874509932a367c67f44d389e237f2143c613050d127610284d302650eee1dd850884a71274342412d82ea05cc534406980d204b420682528ddf018c6de445788ae2e740ee8b14800f001c2e282f88ddb2b844f243fd91220ff445f46eb91860ff444a46e9905a0ff440f44a3834e128a162c2c50fa91b1e0ed81eb14851a166dc82670d0a077c1698c008d43059c5a3469d99ba06a41b78bfc8d0b28ec0ef8a748c93300c0ef8b9689ab1a14350436d887213520e6c36d039912461b680ab815605043b7432d8ec2055c3ab40ab86da07343e5401b80360cb405540d58faa03521d4c69d0d8d07360a48490831b07341d440dd9502077c51f4067831a192403380dc8b4b05dc581426384ca012c1314443838a12fc1f6844289df13bc2d246338a3a32ea1f7c2d107dd0f2e22f83ca8b4b13e43194451883610741cc420b83163044604418180c235746418180828b01ac105413f828a04fa0c5c5a5031611420b0c161143d18c631882f48dcf0bb418746e5830e0c0a2d2c1e503c6079c58342638b4a1ce43b282630e851b8e6338ca3035117ce28f82930646167408c85f28d1b107c21087a68a5f27ac0f789fa8397072c297882b06b61e5a340c68d0d01091e12382768dc307fc124813285072bec0f78bd4839b0a0c0e6414f84ee0a0c0a746df9b722e1c16b8b8c84570b5451d414f825e053c099410f821e08aa36ec3d906e509a6127847084cf29b40ef8a38811309a413388848083010410080888db3012c3d546d5989e0ce2231c2e105b62e12128c1fd03fe0944096812e84e31b5436c418588c60614138823f04d6118a36dc16b14311b660f586d7950a05a45a846d583d61b4e0bb89e68da305ac4fe46cf86660092325c817103a192a0e5c1cb06ca0d5c3cc44e589ca222a366c15d192e32c2165c2cb0a26147447546cb943205ac53446c982d228aa363cb7d03be2f52128c12f04a202ca329c7b500961d6a0c2c653112905960b281848ae7052467b418582be13ec2b981848d8b32fc0e746c382d62b02134c83904d2206a0e8c1d10b9707ac0ed8b9883a32f7c0ef8b7e816b02d40e8447181620dda1aac45f068d0cfe2e5833e868711c41a189f905be27ca1a1c2e105ca2ada1a0c35506820d0a12dc25b149e1b0c5da44d3849e134a1c4c523001e0e241bb46c385ae2ef2360cc71195a1cea1aacbb706aa291a12cc407138101ae098806a827f052409f8720804f009c12c836506ae1f1a1acc7f30ffe0d6440246bd88961af426046bf976e05dc52346bd88961aec0d786bf01b21af45f546bf8a4637ec64083270a051af635d844b05ea06bc2cb46b98d722f0c52782e317691aee2258a1e8d731ae45db82e5148d1ae616f82e114a11ade1a386928d6b29540f78a028d67079c0eb8a4289432dcc0ef8bba84b7128412d8a468a5f072c416426584ca14bc3e882630f811ac658c8169144d134e20684d2858f0f6416343c19bfe0f02357c2e514c9000e1e680028cdf27bc0bb8aac8a3715e46a142c792460b1c33783d504190dbe219836e898313040ba851a86df021c0d44085810a0dba356c9dd192d1aae1dc83f48d530af4353c40b081a04d2352c7d509911a8e025814119290d86474836111b51a5e67c8c150bc6045c2ed8c568a3705cc53e450f808233821d6cce1002a0eb2264cc1312ae36b21a7ccdd069b30dc609834d069e0f5c4ab44a185c20b4c52440d99bb605742cb815f01b2123a226c3cd07ed0f065d381eb178d02ce05981d2877f143c28d42a587822254139881e839f) (ReplayFast.packedGroup 6 0x8c0e1c1e900b103fe0168665149d03060168a4f018219945e140c196c60f7407f8aab178a101c61c85f90a5630943f48193176a165c06040ff95562d8c0308bc5032210e412f816b07ca0f7c5da82a3055e1f9c2d385b1184a35bc2a08d5b0fd2070c2658d710c0e15ec12040c18d1216fa016cbc5008e2ed428d8aab008e113415785ab0ade16c42a085a708ee2f0c159844b0c7e0bb45de802d1782309c151840500c6354462480af18da358c17d8529011e107c60e8273018203fc68b860888ef0f7402384c0889b0b445278bb50d7a0acc16b82e3177a11345e143d78666134a1e4c0290f3d080e63c820286af1fcc1ab87fe870f04cc124832a85ab07a40f5805685970b2c1c841c183ce1a7204fc149070d02360bb8bca80b32bb457b8a8d011a2bc4501809b013e2bd40e0825f05aa2bbc177805885ab018c16a82af0fce169c2d88c270a8236f46368d5101fa0c0424d409f8cca280c04f81c1811a280c3328af5038202345018aeb055e076c2d5849103162b6c135809b08be2b4c0cf8ce31a9e0e6c1eb84771bd21722046c00f02ee05a40468af51586112c1dc809f19562bac0c883c902d207ac0ed8ac300ae2b6c1e786f6811b062c04685f48c53069c6b641c185be2bca04fc09f031e2b4c0468af6813f011c35e83b915da0a8c0c78a8d15a62bdc0308169158618fc16882af1ba2169c0248c251ba6356c04f823f0382020c56d45f5831e2b4a046caed076e06f461f85b10b5615042b78dd5011a2a320fcc1570c0e139c0fc43d584d21ad2167cc43059e0f5438345f1831e0dba2c8cc2b06390e8e4da83a289730c540db81ad0dd9118625c84610912140a2c7c2df05ca1b6a2b3c0d9143d118e6dc84630dbd14de29b8c8a84d3079413444eb98c6163c68f80a0822b052428c804b06ce08bc336859101ea13ac08c81151a51054e1dc820307ed044e0c9805b02a500a6089802886db044c1b64563822618a229bc1131a9913a6089856689c3044c29b43858226158a1c0c1130be90dfe08985f0823b0ee4164808082270e041bf864311760e1446684e90226047427083150626238467687868ae30ee42b84643870a0e041bf83111199047e08f86068c6b087c013462b8fbe08a444a434b856e0d2a313cc0b034e04da16dc63513d20aea16cc91705b20b7c37842d98c4e0b6c16c8a688c4f1abc5f44601809a05042f385e90aa215240798119046917b605f84830e0917266bd81ba876f0edc02b858b83ba01521dbc1df076d090607d824089f313e4558438d81860a9a11dc23b071914c629886c90d4114160b38175169d08ee0b381751535067611d819c815b08ec056404184760102246c23b091902d611d80b489ff08ec34f44a384761a1224ec23b094511c611d86e088bb08ec32140678476019a059c23b0165000e11d8002879308ec35340eb847603aa1bbc23b0d1d058e11d816283e308ec0f840178476005a195c23b06ed0b2611d832a840708ec1644035847600d209bc23b026d04d611d8134826708ec099412f847604ba034c203033e01a20a8c23b02a21aa21c4c1d703ca2b92146c1e5161109a60f38056846b050467940e781ce02c404b8389096a117411a829b013a06ea11ac0e7046a02c404b8389003612d422e830d04d2304418880be846b12d411a426983fa07ec4cf8504846b08ec05880970939039e11d80b1012e11c407381fd046a1174134802f1bc60c0c127824d026604bc18683c884d308ec2228269051908d66c08449053a00bc37281ba81cf039c14e823488e30a6c11e4389847611141c4445d8476061c0d1847081cf30440738445005d0a9e57d845d1606162c57e82d5054e281427f8b05055e169c2d885ab02ea309c2a0856f15d606440cf8d4f151e07ec56e8aff080a31240578d5100c610ec17d82e900e1169661d85ec8b170a9c50284ff0b2e0bbc1ec8dc303262bfc17e8c1f15a913fe562845d02d62c0a22ec2a70cca2812153c5a5008e05cc3008aeb079e31741e78b8303f635e40af8015048606bc0d3818d096a32aa142c31b05490a0615380630b9108ee22e82850502189c11d858b09fe25b448481e31209189e2c584ff12da24240f5891a8b1705a4315450f880e16fa27fc96d050a197449844fd9ace143a27dc3cf0d5913e60f781df151a304455044918cb62b0a1dac5af187d067610084fa823f26cc2be40b991da179c30883670a32162c23e8ded01710286210819c811b0ad43cf83b51ae100a603082a3080e042408382b10b7e0abc6e885110b4e023461287e908421104304811f014200a46e941ff83f63162073c94b01cd006e2058644801b003400d409789fe07fa01ec03d012d07360e6849089df13f427743ad875a325a1e5c3b9079505164ba814486eb13141ba44758dfa16421fac61908110b1e16387d4870f025431383a2831311d41f884bc822307bc5fc40d7990237ec207405781ae015c58940d782ee05d40b58a0f15f22b3c06b8d4f03f61bd45c140d79616035c58a8a93055e169c612870881af2c4458582e105be1c2a02bc665141e05a40b98acf15f2015c0d780d680af112c02b40d792a2069c0cf8ad901ae08fc0888b150326199454987e90aea16bc1c3870c81af2c543878057879e057c0fd8ce1002a165c616805709f206241fa83f701ae0aae18d81ba8313)) (q (ReplayFast.packedGroup 6 0x1f0a037ca4700de27ba081cb0d0dd2182430585eb0b4626fc66b888e81ff1f0c30987d881d307bc506406b80d608ca071c35911be0d82069c1fb05360a740b240c7852a00a2033c33106a101960f281d715cd016e232866e80530024014818b046200a400486d5005200245c140298052002429f85250976120c105402980121994108853f066612546f383dd08960a6c0d981ab032205ec09b80e7003600a40e883a905c20abc2d685d700b6194c02587a50fb630a41b8405b85c21d2c3bc8729084203a469e8dbf0ca6055c0658481191100a617682bd1b9e0564267806680371b1c51b81df14c5005e16a82a703de174a009c31b0025002622580091969004e0048df08017004c0058d868013112c00440158fbe1f5c07f87c2801300540328009002e016a004c009002f088c0324009819e003c25780290312002400b80cf0366006c01480c7095e0a7c09283b9072a0fdc1e6830e818f003c2578377057a0c72014c4af002e033c00d829f024a048400481b307ba0e74687802908561b9a032c0cf004612bc00b801b053e048c0048015192e0ee403283f70a16072c0678023197a0d5c139840880cb033c0328089866e0162032c009002a325c0678017001e006c257829f024211340c483ff1a1e358424a82d1011207a416880cf00460f745988b5b16e22eac5d1806506622e7c5d282af0b7e19842d285a7032a309c62f82f881133584067808916622dc405e80cf00460ee41988b9f174a043433080e31b3a2e8200dc01704ea12bc1dc811d0036005c0048275036600541ee8311044600a402dc2130f7100a609f80290f3a200c2ad87be80531a3469e401b8012063c00a8c970036033c16883dd066e0bcc02c803314421ac42ea8c6b0f3e0ad413d80288037005c13a82fe802f005c00481bb0136022c00a8c97019e1a4c24885d4802f00240dd83b9002e0c6c1fb84af0405005e00481bb0136005464b80cf0772005c1fb83cd0d26008c00d83311b9d006e1ab802704de102200bcde7001206ec00a83b907da133c081813518b2095c18b801a802b033c2548009002a0fb44ee897508be0af415584a9019e277422f84af002e08340918131053e09d40594017895212bc06783ad04ea0a7c0908d0e802b12a406783b90c7e08340698347095e054c1ca83cb070e093c0c840098952033c1dc8015002e002431f8347041a04c40d481870795005e08981a706a9002600a8009002e117c0a88190802f033c2548209034e005c0c84009802a12bc1dc84a90326016c067800905e60cdc01281ab031e031c0a281a702c6092413b40158326016c0678301002a133c0ea40158cca00520eac1bf0269005618083ed095e06ac1c081a708b61324164801503aa0cbc22d8c13019e0b4424a8693004600cc311805901ca099413b8ba5174208745b843818602033c0d5819300b60fb42268011037e1a4c6b0836f0b0604c41c086e30662192c13b859a87030bb46d64301877206b431f82ff05c60c7217fc4af0772047610183f6819f18ec2598cb5096635cc2668de7023901be3cf8a268067240c2358a4713de008c5298a4b00c6101401982d105da0abc15885bf1492169c2d88511184e17342a08c6d1b7a0bfc2628337066201645268dd7067a129463f8453070100ce52989ef006615c412d40339496112c1dc863f142a291c15785a7184e018c6de8c6d080a16ac2b785b10a8216cc151890300de0e541fb8135077a0f34261839914921f9c6a88c49015e0c0417f8033189a03f409d85110a52033c23f856289b72da40ef8b5489b3158415944d380f63422236c0cb03f111a626d84d908da13c2220c4dd09c611021cbc1bb052a06421abc63d06ae15541cb4449908a34ac42744318536053208ec44902390e36139838c85c7061c1b741c58a4a071216bc525024d08ae16b822b14810b5e16b82e3171d027e03e841f013d06fe21684f3086200420acc48308d10026004801302b206fa268c1ab10a908b6268877d036608b446144d191861344116c22d1129134646181b5022a231a265c0950a9213a2233ccbd0996119c5e644cb85e605d4602446785e63014233816b16a5119e6c5805703d21bd45f240e381c6119a232c17502e627e2113c295044d0ede0fd84650c4d07661db81e703b107160e284be896f0a740e74491831e09dc51086b1047e113a23bc1771411111666281e9167d0e0630683808297052c0a487728453052429e41438452050a1f9c1c116e90eae26883f2833b09cc1d5411587c6045200ec1290339006e222801a801b00740064143828617ca239c1490d2d118e0e084a08887141431c420784221ada0c4c189088506360c68207070d103602c817502ce2b2a0ecc05700aa07641db43d183820f4201ac0351b0d0db6235851107ba0db423c84b6881714041a341378816103409b444d88e6054221cc46303be30021e3c25f0c960bee0c38190823b111408e416f88e605bc09a42b397d6008a120c3650c0223da07fc5150c4a0f1a060c2a703ca321a040c61902e6084430a80ff0482075c51b80c1010109060f38a6281ff0844225861481030f3c1dc8de708be0204355813509a2156405540c1879e0ee46f3845f0102102c0c840ab83ca0a9a016cc330155008e0168a4f013603fc060818f174e00b45278023194214aa011c02d149e) (ReplayFast.packedGroup 6 0x82e001875c8413000c3c0420780061d32101c0030efd07f6001876883db000c39a41d580061e2a0e6c0030ecd072e001877c8387000c3ad41b780061d2a0d9c0030eed06b600187848353000c3c1419580061dc20c4c0030ef50596001874e82c7000c391415980061d5a0a9c0030e5d0546001872a828b000c392413780061cca09ac0030e750496001873e8243000c390411d80061d02089c0030f19043e001875e821b000c3c7410380061d5207fc0030e4d03f6001876a81f3000c3b740f780061dca078c0030ee903ae00187888183000c39640af80061db204cc09900c502b60f98bea811707bc5dd40818976002425f4013943e002459e801314a90196032845880c7295c4f880810c2a29846a2806b0006022c21b843b0d220f9451482af033e169c2d885ab0376309c2a0856f01a628dc0ef81dd14b6018c6b18d51015e0ba46de4081810203044f880eb14ae0b44067844b14c2298c15781ef0b4e0a9c0ef802f184a02b451b40eb9be20306060808181022912060c00914c600a4001895903be064451b819f01ce005a059c0d50d0102b6181823f1ab6039c51440a9979a077c5bc40a78096024a04ec22b17122e1416e8a38805b06d4016409388ea23b2016c003012600b43b387c30096027430f831311110276049881f111e15242f48d231129024e0018289013a024c10881cd0eee1f64416804b014e15242cf826d0515029e30f83131161024e14480a7092a051c04e8003039a27342d0854b0eee1f6402585df0125029e04e88c1014e148c6e640a7851212240a384930565027614486570c2501b6036877c812706bc427406d86261f7c191807d116500ae464822d0fbd001e00188bf0ef2052445e88c7098a144c379831d19f20bf42f185e90bde20bc63185db0a92168c07e824b0ab6337c3fb860f112206ac428827f00f6065c1c28093012a066c01580a700da108c003409b88a611541bf408b811602660bb806a811706446e183730b7e101452d406b813a022c52f8ab317c22f4c15180990136012461f808f0b4e16c42d58c270a8215bc5ec80631afa31b46b180af0a52107c03580f8813b022c6a2409b9566026c5ec85bd0b89026e0458ab317c22f4c5ec806318da374417e86dc81332f4c5598be105a20abc2d5856f0b6215042d38c270116297c1518bd900c635f46368d631aa202bc20f813b0092307429486090abe03e2045c09917522f4c46a808b17c62f7461f85a70c8e16cc04d82d105de2f5c1988bdb0bba2d043f88190813702643628ba8813302ac0f3833717c5022e0f782a680d7157460e4027977235dc5ae40258182078c0e1401584e602a2009c1671445000e00181b3013602b400a80130636195c007818f021a0cdc012806b00b1004e0d980ad04ee08fc04d818f0006004c04582d90686370432f844f1505005605681b304ee000c009809d0132026c09783c501d606cc056809d013204bc07b825f161a000c009846b035a026c6e082f505b2005408680b3004e03646fc83528167000c009809b066e11dc5874027804e0d5c34d81ca815b000c00981b3013602b409480b30c960f140758dc105ea0b6415240eb943e08f411984ab041d02ce0598003002610a2059c0030026026c05681ad036606dc0c88615047a08cc07584b100d20f4c18a8434815b000c00981ad013a02640d9809b025e02b46e0801d05ea0b641528614815b027404c812f0006004c0d681b3013602b406d82330acd02b60018013035a06cc04d81b71a8a0a841f782848007040c0d980f10466000c04d823d0d32143405980ad017a06b404e80991b82007417a82d90faa04bc07b80ff021e223c461869b1059043e13e84e48207043c18d8102821f000c33e4103813606cc078823d0466122400184f7035a027404c810f02063514089812903fa0eba089c12f048e083a087c1f301b619dc1e2812e8207009c137835681e306cc00180b3035a026c08e40b3842212f42b04003835a06cc0db831b07f6000c05982110d26081c24484fa8167000c0d681b3013602cc0f98233004603c407ac4a105c2170a078c1b3013606b400180b303e608cc04e81b706360fec25180bf011613e460484a1031e374403086b08167000c0db831b07f6026c1ee81ad036602cc0118233095a0b3421c84490b961bac1fe85110206316a059c0030636026c05983151b92094a059c1b30636009c1ab8515036e0f740d68d330526167c3028613117e19544274003836e0c6c05f83fb015a06b404e80990366026c0458c11016612241e2812f09fa032406d81fd000612ec28680f10046096c01382791a660a4c2db85d50b32344c02f805d09c103c604e80ad036e0c6c05f809901660f14608812f01b606b427e81b3013618d42bc40ad863606cc089823d01e212d411981ad013a026425c80ad016a07ca078c1b3022608cc04d823d04220ce418f809d01321a64286831b01e2186c27f810f0dfe2f4433381ed0c262fb41b2805101e9043e14380ff112a0e3440f40f1863606cc0898233013608f434c850d04220ce418f81ad03e60c5408782d9050e0434152888f004e03c2089c1ad0366026c08984bd0ac2047618d84bd0ace0aca089c3390226313c0ec4113835a376c18d80ad813202740db80bf015904361528dc70ce2195c31640b783fa02da078c81f01e2))) (q (q (ReplayFast.packedGroup 6 0x9c15781e91756169c612818f03de2d9c18d806500c203ec11f8275023205f2000c047004e235402c81e9000207bc1798aad00d62f2c1ed818f16ca096415a4001808e009c16882af0b5214b400085ab0ade30e446a805903d2008c0f7841708260e4c200840307d2125c24f80051316063c4b8400586fe1ff2000c3e307be0bbc023802705a20abc46a805903d216b42eb85a70b66008c018800500ba000402a805f031e009202fc8d500b207bc0f4824506622eb202ec18f17410006646833d01860b0400087e280ab063c5d24005808e009c46a805905a20abc2d585a7184a16c42a081ef00aa16b42eb802312e22d7c5b48005018632341988b608063235402c82d1008e009c0ee82af03de05ac0f485a70b6630945548aa515622a840c7845f153e0af40e9823f18fa00c2002c2d1055e16c42a0854f008e1f8c039800500be017406280e101be132a02ac56f080e0ad461c879f04d635c420a843b02120154037416f85b208641b0411182222c2208cc19303750206461802b837e1f7c003851d039605bc00c811919de084401581b30a4a0204244821482df00ac0d985250fbe155424383b5042208541d984bf058e036c634802909ea05ba1daccbd00661f7c00381cb036600ac118886d0d0e13420d9c62b112a32f40df80330422184a0adc007036631dc42740038006056a003c003000d0ec600188708603000c18042cb80060b2a174c00305d10ebe0018592875b000c26a40bf800602fa1d5c0030d0500be001802e8743000c4b1439d8006193a1ccc0030ff50e5e0018c50872b000c46241bb800606ea142c00305090e36001852684fb000c13e438780061efa1c2c00310950e0e00187ac8703000c44d4377800623421b9c0030fc90da600188588407000c1014361800620020d4c003035106560018194824b000c092435f8006209a1acc00311590d5e00188a686ab000c43c435380061fba1a8c0030f750d1e001879c8687000c43241138006044a087c003021d0436001810c8207000c081433580062372194c00310bd0c6600188108627000c41f42f9800619e2172c00311c90b660018872859f000c3e642a58006200a0dac003115d06be0018874830b000c44341838006219a075c00301d5023e15785ab0ade16c42a085a7184a23e46ad8d5d1baa023c217417f8006031c0dd415580b207a430a405580f601dc2e7402d83b60152001c31900050076028804f0142054c67e80fe800700740d78155000603640164155803a32f435d401d836a0072016c1b509b1007611e8003836a112c21b8cbd00060a843018a83003a163c0bf8182803b112c65e8003003a0a946a2401d997a0b3c35e4003888e06142258cbd0d7a1a2c261821108d60c4c0aa83d905b200b400181af02be007424782e50762184c67342e58706223a0c2c44b0a4632f4189832905b212f410884f7088e0be420783ab02f60612167c02d0cb90aa636986d6830729a46be8a7883031be4266417f85c20b94027835f17e1042e0278a7c820f014407f40a58c02272203cc07901290286028804f026d000e44a88c30a42000a03fc2cf182500c6203817f03060c140504027804e19940194027804e060402c81ef0e05009e0198bb9004e2a9c0c0805902162e7c0c78b5d00c2041c084898f063e0aa40528bb10a62022c0ee8b7301f608fc0c18c85089e15d417e807f0c3e14cc6ee8543175e00c42704181830200ca013caa70066009c0c0cd8b0a61009e02c8bb9176e0cd42e285ff1762101438086ef082a05ac26281e903de07745cf8c7f031e18745ae802709d6060219ac0590aee07a404581dd173e2dcc0c78b5d1ab6096611f80fb857a020a050c0010bc102260f780588067294c01980890142004a037c4c70a8900ce0378a550066022450f406f83de289c52389ef00c230fc15a806f1a26169c2d580fb184a09ac3f4807b0935022652389ef04b202240048a5503de01640508a2704b6064c197c62319c1096e3f483b50ae902860c781eb00c502260aa8a4704b60abc2d385b1184a15040508a27031e018c0f5808881431fa46b88d5d00f6028409d8cea84b70f945284259948e09645138dc3031e018c12d85fb011329540f4808884b7291c2fe85af04b60aba0c6c62903190cb615388d500c50c8e0bb8b46813b075c04e41f98a8e150c2c38c6303f108d61f0851706d208d430586171b6e34d211ac54d0aae08d408c8c4484430884309431d8db20872019c0cf00650076091801c8637119c54341398272261218bc6b30b85046e2f683f8809b013408d416f877205ba18ac1a7031903d60e080f507e5056e0ad81ba8033006445a41bf8fbe012c0e5406d83b62b7a001c00300d9003e00781be838b003c0e242d7801e0b5a180c003072d0bfe00184308297000c0a542f9801e0eea0b7c00f02dd049e007812685d3000c2c8404180060102131c00304c50b76001832c827f000c09f425d801e0972166c0030d810b260018ca4857b000c33f42b3801e133a155c00f057904f6001813c8547000c1d04011801e0042145c00314fd0a2600183348377000c0dd428580060c720a6c003029909f6001873084f7000c3a3426580061902010c00f0041095e001876284a7000c3b2424b80061d42124c0030e6d091e0018744845b000c3ac422b80061d2210ec0030ea5) (ReplayFast.packedGroup 6 0x12c3d8405d8492012c3c84031806200241f683f100ba13cc0c782ed00ea06ec0388dad0d4a04c429c407187e20024038803100ba063c03a8b0d001a13cc12f83dd0622103c15581270a1a0a442ce85870c5e0f5c00681bd04ee072410f83b107d6232c0fb886e80eb13cc20782d6806300c401480b6806300a402e800909e601dc179803100e901de0dd80c5025634b203ac6930066098c1fa403185e60024279802907da122401880c50c960fd2038c00903b20bb4059405f84d2008a028c16f045e086c1a8404f813a0d02022c08d006500761688df1008a0f9c65e8021003a0894528401d803a01140d582d100420a1414e829b047201441b1835d181a02b4162804e80a30b446f883e70181013e184805e8043013c0288064803b0b440108cbd003a08f4019404585a20114038807507ca01ca03ac02105a237c465e80a1047a2942038c1ab008a0b440388073872a0d82038c3e500e20a2443081d5106e108409d8ced0a2223a2038c51d06ca01c408e8813029236aa038cd9908421eba022c04500920f941688df1197a028453e404985ca0d0c089807b009e052404a85490bd20b2a022c04505ca06ac00683ab1a5501160388049008a06ac010404985a201240cf8df11b3501c60d5800d02960d22024cdf10356067c0d181a107ca003406285391a56220c130806a808b0f9402281ab0149011628f82931a560fac2ce81d5119e15b4027817906dd00de074831a805704b435f4021843e003200cc06506b606a2006c00d006e05241ce801900420e3c2f185e90b8e15240158045059e03843e24045801a00dc0a4839d071e17a42a485e518c2012c30f8897113e0674410402b8292021c30f87c506ca2222010c00d006e05241ce82fd0622021c1c785e30bd2176c2a4860500920254048811700561f443e482cf0cc61f0c2398cd907ca10f40108d92805700dc188800d02920e741c785e518c200641b2802b111a067440f4037815e04d400680f1027a33e42f28c61033a019200cc00d006e006441188a50f92012c0774019801a0e7458683910bd2152401b801900e600640da800d073a2c341c885e30bb60d7c66f831f006e156c1aa85e90a920c44003804f012a01ec1c28c2b069e0b8a00cc037001a0e7458683910bd215242f185c700320bf40708284803301d40228037001a0e7458683910bd218142a485e30bb6179c2dd807700e210f41f2804f05d630fc00c85a71232336a03bc00d073a2c341c885e90a9200dc02480770b6a16cc2e085a7055e2fbc5fa8c6d055e2ad203bc2bf0bc20f0c1d14075808a2c34006839d072200dc2f185c7057601d403b8bff08222f9c55c8bfb016a0aba03bc00d161a00dc03a839d0722178c2e382bb008a33dc2ed80771112207c4228cdf063e0d3c1b782e302f6380a03bc00d161a00dc1ce83910bc6171c15d80450bb60c444108cdf063e377417782ed0541011601b800d073a2c341c885e30b8e01dc15b800d008a00dc1ce8b0d072217a42a487d10096187c615889e80ef0aec03a889f062200aa03ac04f199d00de09a800d073a2c341c885e30bb602bc0788cdb032a17a430285e518c200dc17e8311039a10f46d78074806f04d4006839d161a0e442f185db015e03c466f8cdb032a179463081fd083e0bdc6cc83df0376064c03a8d13136e026c01b859516d6061c12b4075859a028a039c38100fa34241674071809e024200cc00d073a0e2c2f485490bce16ec00c8195009e187c04a838100ea01ec03b838508660c3c15b87e305cd0066006839d071617a430285e30bb60f94319843d0cda107c00c826501e201cc11581fd0a76309c2288c6d06ea040418f832104ae03f41a682e280330f94336841b083e0e2c2f486050882013c00c811700ee0dec0388c2f1229021e02780de808b0e740da80f1109a15cc45a402198da104420e82810a6a0c942b4400d814e32f405280f9014e223c45588250cd204f41ab851106fa22646d58849010e013c03182770be20ba466e834f008a0414243800d0d9e0082053c0ed0cea03e4053800081db1f2c10880f90622226403e8825027a0d5c02580c31a1608cc6608547056e15443ea80ed019a2282053c04b0f95029605380f707c6029407d80ff00ca08dc3e240ff814e03dc05280fb161a0d9c08a867b03f903ee07c87cb0d462262052c311014903de05380a5115203dc3e7804b01f6382407b40fb86222272070c2370576187c1ee80d7856e011c17a40a786b20d5c0ca81490742029c16740a5877e035c0ca8357000e0d641d080a5059d035e65e83bf075a37c406b80f70216224a06bc0d701f219ac44782350f95035e1cb8b0d197a0efc1d68df1072219b42f384e70c22129c0a380d714f9037e02587c281af013c08340c59bee06ea060ccbd14f902de01d81ba816b30f448a40a9838202a2044c26901122f3203cc39b074a0f3c0e284cc8023035c008406f805237c2032c1530242019407f826d0c5d01960f6815304fa06ac0b1842104fe0304262813f04fa14740908df31bea178c18f837f00ca04dc2928d3d087e0db42c6406588fa11ec0a28c3702a1017e18580b480bb32040048da08093012403c4055819607e2000c001006500f60198001197900c6098803d0419009e0638df0804b04c405b40058842364a000c00105a223545578059008e)) (q (ReplayFast.packedGroup 6 0xae005802a804b07bc2c5402383c602aa00cc38907b5002e023800b0032235416a826905061bd401e4019857a1934004800b008e006401e817505190066004800b057a1bd422281ff003207a40f0401980da0a9a005c2bd008e002c12f81e303d2076c01e81cf096e0a6c46a82d5001200640118097004a020c0c8824f049a04cc097830d03460a2c01a40238d86191a00cccbd05a20af40ff8a8b15ce0abc2d5826b15a2067c366818119c5002e15e864d008e006401181e503de077401e86f5008601ac0b58049197a073c14d86f5096e002c188804d164618a40cf86cd00d20102026c1cf05361bd415e8083004a09341278035025e34b4145404997061fc46c84043997a073c37a82bd00120bc4063802f170603544dd4023831e0a9a00cc0470032079401e86f50321006615e8047065a1bd401e8175043e075c134800d00120a64206818d15c9005609f8001002a006401186510376108428e805318e634f42f18c6300920844000815702e23844180817b19fe010c0c482dd035a365c104404980ee0662021c23103860c441054023802a0194000813f00331474680401580a606ec00c8361054a0054108821306a237a4018804300dd005600c81bb00a60d841528525002a0004011803d00420d1c0038273006200e46f48c810a063082011c2a50a26019403d835305f208c41a8815701a21204147811f0b0a162427184250c1a15fc0cb834704e611a200cc01500920064111810d0046013409240498376000409f804b0092088c01e823100a1012611180150732014c19a80cd0002012c09f80f30aa61524269401580ba0054110800c802b012402e8001027e1bec1118051021a144c09280c3002a03aa028c4d30a9217a402a8cf9035d0126000805300ba04fc08984d30a8e161c2a18c6300a2171c3ea82b7132a0ddc16180730092001a028c11300a211b416c405d80ba00343098211042e376c1a8405d80a60d84030800700ba0dcc000813f0df60a941a885650b0217ac67c40618002019403d813f004202542a485e919f20a9202ec05306c2000431082c31b2e032409183510376019403d813f0a4a0a940218029053e08440fc8d1480a70174000813f00c208bc05c88ed0bd21524269810f00e2080c02981a90faa365c15b81c7000d014e47685e70c22014c08640718172043c47685e30b8e318c2f3861106ce08bc28c899b132a0adc3ea81a908f637b4708406180ba1254000806500f608a4003807100c20e646ed80d900a20d440ab8b3b06220dcc1828d7d166501860388065000201ec114805d027e272401185e30bd2318c2a4809502da266c030837280e3017403883730002146403a807782f60c0203ac42700ca01ec09f819b0ad61602038c05d00ca000403d822900c30c44003405d827e000421083e31a79013610884ec807301742928cbd097e11e4168825f035600e4026818f00ee018422184070002011c29887e711f20abc28782b1027601ec04a85a7084214442a18c250a6d00e629280390919017629281ab143e11846f4807902bd0136113823a808709d41c3855b068d000603a800110c604fc02187b100e2013401e81bb0462210406588630306147412080810622217430f85470aa204e440a404d8002088c3d8400180ba010c000804d07061eac2088caf0bd201f42a487a7010e02441888cbd0f4a0f9453c8a6909be2452043c04d00fa1e9c01083110f4901f602687ab027e010c1c1851100ba0df420f807d0f4a0c1c06b8c14809b06ec021804b044600f414a8087009a010c0258223007a01d40dd8295037600f411880930622032c41d8e09062501360218223009a06ec025803d052a32f403182731011024e18880931c12202c139809c812705041b4861f0a8e154409c8318810f021c4074001837601d40218093009600041188223007900060218093009606ec000883d101e086401e8295010f021c04ec0c3065900060218093009606ec02e809d06260c640658219090a001c00082950d9a09cc5a1409d8a26010c049814100961a5404e843f09c609cc61a409d9016201c10c89cb06222022049c04307061eac09f8d2f087e0f9420f80a10f4901d603a8861008601d41a187af0096007404e8c150622346a02ec04300ea0f7402e83430f5e37c40258861013e0c4442d405d8376024c063805d197a0c7405287aa80bb06ec01482750126031c65e80a701461e4402e80a4814f01c43d880a5844600ca051c5130ab6010c3d1884304460902021c0750376056410e822d008600a413a82490ab609ea021c065037601d40ac821d027e010c081851d071e179c2a88de9048e032c10c81390491010e01081b7043a04fc03280710496011c081821d0a3a010c07280150491010e0dd807502b2087404981030a3a14941c885e70ba2028c0b280431bd20a6c25182a0814737a417a834b048d024e063803080eb024c18e80930146024c24a8021013a04fc03a806506ce19ec1888206814701d40258495004202741f1823701430c443d34093892a024c00e809c81270c4404983e3014204fc0518367022a19ec10340a380ca027c3d340a18f56087435188568127040c1c18329029208bc049409d8f4a214c0db8007022a213a04dcacb02d2282a043c86304e6203a03bc65902ea059c58e40758206012c1c14071845a) (q (ReplayFast.packedGroup 6 0x2c1978630801f000c00582f5196201fa006c00b0026077c0f38010800308440028003001600540c88001035600ec0c3800d002e033c00780210035005e005802f05ea09841378311056e220412982db0309000600e8015032200141688003001606ec0bf8255005e0bd436681db056e00f45418603055e30f40004015803a00140c782950602005425a865d002e12741598276802f19740c780150006007400283ed07e212b414a820f0252097413b4015831e0c040c9801d000a0b440058015096212ac17a8017034a069c6098201052a0bfc0a740178016197c01e8a83003e180a00ac30103260a54006849505a2002c00a8017055e0bd401483110b5a328c2eb833b010a08841b5401d8006002c6118191003a033c007801b170605a412886230e7900766118191000a0b44005802f03b60bd415b8dc3007a2a0c30182af0b4e309c01b800182f6000c00580010a1231b45c98b2702e228f200bc0030016099c0bb802c802b002c32f803d1506096c301400798120024001800b000e008a002c0150006002c0028c0900460024003c615004a05cc00b400580160054001818f003a001c0128031092a009c004831701520f4423183f3055e169c2d885ad184a15042eb802b0fd235c4002804b06e100ae00181c109b5009e012818f001600ac02d8039055e00340dd85a7043e064c61280268063009400c818f001637c4015805b09820abc2d38c25006606ac01840339be206ec0a38193004f00d45e4401d802a000c005801d01ea11ac0048013009e102c6094025801605d40bb8032802b0094001800b002a033c013800f003602dc010c16904a100560108025007e02040c8817b002a06ac0c38d4b005d00561088003000206ec12a801510d6056c01787d902ae15f40ed81f4807f008401280371be2002c0018239002a00bc0f981db007e2fac1a2403f9be2000c0bb82c906ba2e5a01bc1ab047900860128003001600840d58037019e0ea400d82e103a100de00583c717a1008600e8003001605fc010802f03b60d1452082df1471009614a818f0082033c1808193004a00fc01b4025800600946dd82b908ae015c12d81df151500fe01f833313a5010614a800d031e0c041088037007e010432e8c37063e0a1a020c18f060200dc01f865d186e036c00e84870006019c1998498806f063c17483008053000c00580dd02ee00a201ac7e916c900b60018b8903be2fe2014c0030c91006600181d900120062011c00b00c6078c019401783b62dda007c00303d600b2001c00f000600ec011400f8006003c0048029002e039c0c840178016005a014c00b07ea07ac009400f801e008c0d58028805f002c04c40298046000c005823303f635140f48271006a002c017400f8046000c0d5800f005200d617d855880530034005821f006618540f5808c8047008c01a802901ce0c02014c023006a06ec069800300520cdc01b403d807a05a4191403d80161b2a01bc00b04e100d601181bb01a6000c00580350012005a01ac0230376034c001800b005207a4017c09b02ee1b42014c00b1a89008e0058023037600a460780091bd200c426040298046000c0dd800b078200d4014802f1822376c31180e319c2288400984d707e900d61e084bd0063002c3118a1f0c62165c606815c8047000c0c58009001f002c01181548007000c32e80031846003c0018037052a06ec05884ef096a0c9c21680310556072413b403180060a540dd8037016213bc00784b5064e10640fd8b0d0c460f74108825f001a0a8c2cf86050be2064c0c781f100620ab40034031801600844c38379006206e41028a2d05a628ba018c9f3006a141a007c003184600dc005800f05a2000c10880bd052a00340dd81fb0326063c24a8277047e180c541865f0542356c0dc844f0aea050c2ec861306e1003e0018295037607ec2f88284800700dc058800b00060a6413a81ab0ab20c0c19583a7073e0ebc3118160800700dc0068003181e30441d3839f001e00f40188636807b002c3398a1e801f002c08d84bd00820112001c1bb001a00dc0c780b1017a06f4001800f05a200c410f80470023002c019803d0baa288404786b0801f000c0dd818f017e37c42fb800f067e06940a681b0800706ec01b818f0162010c18a800300220e32023c38d0629011610f80450066020423782c88087002c50f404180161bfc0f386b88023004425e403780820a5411e80410cba010401b8295096206ec067848b08e209da020c0370012002c22f85f708d6010414b80390356004c266845c808300dc004800b031e003410f805b0056130401982e1001609e410f803300b205dc5e483c916c900f600585b718d616e201bc041007a0a5402182d1008e0f740dd800d031e064c13c803702d20edc0244043807a0a540208043008e0f740dd800d031e00dc0c9827902d201241218dee809301245448acd04b62afa024c1ef153a2d4c1e48b1e808f00f414a8041006e05dc0b4804700160aa40f78aca806f06ec0c78193006d010e01e8295008206ec0c78193004200de00580370a5e30fc2d38c250fd227fc0f78a32808300f414a804102ee05a40dd8111076e010a023c0bb0671010e5a481ef158d01060058a0703de29b201ec00b07aa09a402c808903de022c55889a300be0b840bb818f07922da201ac2d313e9) (ReplayFast.packedGroup 1 0x18001000e0004012818f000a0b440018019017a00340058193001e002405483d108c6007c015400f8622003a005c0250032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18639 : (runProg 6 (evenMask 217) (s18639,get4 s18639 0) p18639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h26 h76 h82 h84 h86 h88 h102 h104 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u26 (R u20 (R u18 Z875 18) 20) 26)
  have u2 := (R u26 (R u20 (R u18 Z878 18) 20) 26)
  have u50 := (R u26 (R u20 (R u18 Z879 18) 20) 26)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u110 (R u104 (R u102 Z1952 102) 104) 110)
  have u98 := (R u110 (R u104 (R u102 Z1961 102) 104) 110)
  have u118 := (R u110 (R u104 (R u102 Z1964 102) 104) 110)
  have u70 := (R u110 (R u104 (R u102 Z1965 102) 104) 110)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u102 Z2379 102) 106) 110)
  have u112 := (R u110 (R u106 (R u102 Z2385 102) 106) 110)
  have u126 := (R u110 (R u106 (R u102 Z2391 102) 106) 110)
  have u78 := (R u110 (R u106 (R u102 Z2392 102) 106) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s18639 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5054 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1375,Z6735,Z1375,Z1375⟩,⟨(R u49 Z2701 49),(R Z7790 u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3823⟩,⟨⟨(R u15 Z317 15),(R Z5686 u126 126),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6877 u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u63 Z3037 63),(R (R Z4120 u76 76) u126 126)⟩,⟨⟨(R u15 Z634 15),Z5980,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1990,(R Z7123 u108 108),Z1990,Z1990⟩,(R u127 Z3258 127),(R Z4648 u126 126)⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z6428,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7585,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3542,Z4881⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5140 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z1406 26),(R Z6777 u118 118),(R u26 Z1406 26),(R u26 Z1406 26)⟩,(R u63 Z2815 63),Z3875⟩,⟨⟨(R u1 Z408 1),(R Z5739 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1659,(R Z6959 u70 70),Z1659,Z1659⟩,Z3091,Z4346⟩,⟨⟨(R u79 Z742 79),(R Z6040 u70 70),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2095,Z7320,Z2095,Z2095⟩,(R u63 Z3274 63),(R (R Z4733 u76 76) u78 78)⟩,⟨⟨(R u88 Z1158 88),(R Z6488 u118 118),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u113 Z2528 113),Z7634,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3618,(R (R (R Z4920 u76 76) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5442 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1470,Z6815,Z1470,Z1470⟩,(R (R Z2884 u24 24) u40 40),Z4007⟩,⟨⟨(R u26 Z465 26),(R Z5784 u112 112),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1789,Z7055,Z1789,Z1789⟩,(R Z3123 u108 108),Z4462⟩,⟨⟨(R u15 Z763 15),(R Z6132 u98 98),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2193,Z7350,Z2193,Z2193⟩,Z3380,(R Z4766 u78 78)⟩,⟨⟨(R u26 Z1241 26),Z6590,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u49 Z2598 49),(R (R Z7662 u101 101) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3665,(R (R Z5001 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5504 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1501 26),(R Z6837 u118 118),(R u26 Z1501 26),(R u26 Z1501 26)⟩,(R u113 Z2953 113),(R Z4078 u76 76)⟩,⟨⟨Z578,(R (R Z5863 u109 109) u112 112),Z578,Z578⟩,⟨Z1833,Z7098,Z1833,Z1833⟩,(R u63 Z3235 63),Z4542⟩,⟨⟨(R Z966 u84 84),Z6260,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2252,Z7428,Z2252,Z2252⟩,Z3458,Z4836⟩,⟨⟨(R u26 Z1298 26),(R Z6688 u108 108),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2664,(R Z7730 u118 118),Z2664,Z2664⟩,Z3756,(R Z5030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5092 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1389,(R Z6743 u108 108),Z1389,Z1389⟩,(R u49 Z2719 49),Z3831⟩,⟨⟨Z349,Z5709,Z349,Z349⟩,⟨Z1606,(R Z6885 u70 70),Z1606,Z1606⟩,(R u127 Z3051 127),(R Z4158 u78 78)⟩,⟨⟨Z682,Z5986,Z682,Z682⟩,⟨(R u104 Z2009 104),(R Z7134 u98 98),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u127 Z3262 127),Z4684⟩,⟨⟨(R u86 Z1057 86),Z6448,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7594 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3577,(R Z4895 u109 109)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5147 u78 78) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1411 20),Z6782,(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R u127 Z2841 127),Z3881⟩,⟨⟨(R u1 Z424 1),(R Z5748 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6973 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3099,(R Z4356 u112 112)⟩,⟨⟨(R u79 Z747 79),(R (R Z6064 u70 70) u98 98),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2105 u42 42),(R Z7327 u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3317,(R Z4741 u76 76)⟩,⟨⟨Z1181,Z6500,Z1181,Z1181⟩,⟨(R u113 Z2532 113),Z7640,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3633,(R Z4960 u76 76)⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z5460 u112 112),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1480,Z6820,Z1480,Z1480⟩,(R u88 Z2903 88),Z4026⟩,⟨⟨Z512,(R Z5788 u126 126),Z512,Z512⟩,⟨Z1813,Z7062,Z1813,Z1813⟩,(R u63 Z3136 63),(R Z4498 u112 112)⟩,⟨⟨(R u15 Z767 15),(R Z6152 u108 108),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2204,(R Z7361 u98 98),Z2204,Z2204⟩,Z3395,Z4802⟩,⟨⟨Z1274,(R Z6608 u101 101),Z1274,Z1274⟩,⟨(R u113 Z2621 113),(R Z7685 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3684,(R (R Z5007 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5598,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1507 26),(R Z6845 u98 98),(R u26 Z1507 26),(R u26 Z1507 26)⟩,Z2961,(R Z4084 u76 76)⟩,⟨⟨Z583,(R (R Z5871 u112 112) u126 126),Z583,Z583⟩,⟨(R Z1843 u40 40),Z7106,(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R u63 Z3244 63),Z4566⟩,⟨⟨(R u20 (R u18 Z973 18) 20),Z6284,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨Z2262,Z7433,Z2262,Z2262⟩,Z3465,Z4851⟩,⟨⟨(R u26 (R u18 Z1305 18) 26),Z6708,(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R Z2668 u50 50),(R Z7738 u98 98),(R Z2668 u50 50),(R Z2668 u50 50)⟩,Z3761,(R (R Z5035 u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5099 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1394,Z6764,Z1394,Z1394⟩,Z2755,Z3860⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z5714,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1630 u24 24),(R (R Z6899 u70 70) u118 118),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u127 Z3062 127),(R Z4180 u78 78)⟩,⟨⟨(R u15 Z728 15),Z6008,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z7166 u108 108),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,(R u63 Z3266 63),(R Z4710 u112 112)⟩,⟨⟨(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u118 118),(R Z6456 u98 98),(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u118 118),(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u118 118)⟩,⟨(R Z2479 u40 40),Z7604,(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3591,(R (R Z4906 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5156 u78 78) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1427,Z6790,Z1427,Z1427⟩,(R u127 Z2850 127),Z3923⟩,⟨⟨(R u65 Z440 65),(R Z5764 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1735 u2 2) u38 38) u50 50),(R Z6981 u70 70),(R (R (R Z1735 u2 2) u38 38) u50 50),(R (R (R Z1735 u2 2) u38 38) u50 50)⟩,Z3110,(R Z4366 u126 126)⟩,⟨⟨(R u79 Z751 79),(R Z6090 u70 70),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u110 (R u106 Z2168 106) 110),Z7332,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,Z3324,(R Z4748 u76 76)⟩,⟨⟨(R u88 Z1216 88),Z6532,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u113 Z2537 113),(R (R Z7644 u98 98) u101 101),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3641,(R (R Z4965 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5470,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1492,Z6826,Z1492,Z1492⟩,(R u49 Z2921 49),Z4038⟩,⟨⟨(R u15 Z531 15),Z5835,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1818,Z7069,Z1818,Z1818⟩,(R u127 Z3165 127),Z4516⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6166,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2238 u108 108),Z7396,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3434,(R Z4808 u109 109)⟩,⟨⟨(R Z1285 u90 90),(R Z6628 u101 101),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2632 113),(R (R Z7692 u98 98) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3719,(R (R Z5011 u76 76) u126 126)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u22 22) u38 38),(R Z5647 u112 112),(R (R (R Z272 u2 2) u22 22) u38 38),(R (R (R Z272 u2 2) u22 22) u38 38)⟩,⟨Z1516,Z6853,Z1516,Z1516⟩,(R (R Z2986 u42 42) u50 50),(R (R Z4104 u76 76) u109 109)⟩,⟨⟨Z588,Z5890,Z588,Z588⟩,⟨Z1854,(R Z7110 u101 101),Z1854,Z1854⟩,(R u127 Z3249 127),(R Z4576 u112 112)⟩,⟨⟨(R u20 Z980 20),Z6301,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2268 u42 42),Z7567,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3521,Z4856⟩,⟨⟨Z1341,(R Z6720 u70 70),Z1341,Z1341⟩,⟨Z2687,(R (R Z7745 u98 98) u101 101),Z2687,Z2687⟩,Z3765,(R Z5045 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5128 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1402 20),(R Z6769 u98 98),(R u20 Z1402 20),(R u20 Z1402 20)⟩,Z2806,Z3866⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z5728 u112 112),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 Z1647 88),(R Z6921 u70 70),(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z3083,Z4326⟩,⟨⟨(R u15 Z735 15),(R Z6024 u118 118),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z7295,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,(R u63 Z3270 63),(R (R Z4720 u112 112) u126 126)⟩,⟨⟨(R Z1151 u24 24),(R Z6474 u108 108),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R u49 (R Z2524 u17 17) 49) u50 50),(R Z7626 u108 108),(R (R u49 (R Z2524 u17 17) 49) u50 50),(R (R u49 (R Z2524 u17 17) 49) u50 50)⟩,Z3614,(R (R Z4915 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5189 u78 78) u112 112) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6808 u98 98),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2860,Z3990⟩,⟨⟨(R u65 Z450 65),(R Z5778 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1770,(R (R Z7004 u70 70) u108 108),Z1770,Z1770⟩,Z3119,(R Z4454 u112 112)⟩,⟨⟨(R u15 Z759 15),Z6108,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z7340,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,Z3359,(R Z4756 u78 78)⟩,⟨⟨(R u88 Z1228 88),(R (R Z6552 u98 98) u108 108),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u113 Z2569 113),(R (R Z7650 u98 98) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3651,(R (R Z4987 u76 76) u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z5485,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1496,Z6830,Z1496,Z1496⟩,(R u113 Z2940 113),(R Z4062 u76 76)⟩,⟨⟨(R u79 Z556 79),(R Z5858 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1826,Z7081,Z1826,Z1826⟩,(R Z3200 u46 46),Z4532⟩,⟨⟨Z960,Z6246,Z960,Z960⟩,⟨Z2248,Z7422,Z2248,Z2248⟩,Z3451,(R Z4812 u126 126)⟩,⟨⟨(R u26 Z1291 26),(R Z6668 u118 118),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u113 Z2636 113),(R Z7709 u101 101),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3730,(R (R Z5017 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u15 Z305 15),Z5660,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6860 u101 101),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z3018,(R Z4111 u76 76)⟩,⟨⟨(R u15 Z619 15),Z5942,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1894 u38 38),Z7117,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3254 127),(R Z4634 u112 112)⟩,⟨⟨(R (R u20 Z995 20) u24 24),Z6404,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z2318 u46 46),(R Z7576 u118 118),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3536,Z4865⟩,⟨⟨Z1366,(R Z6728 u70 70),Z1366,Z1366⟩,⟨(R Z2697 u84 84),(R Z7767 u98 98),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3810,(R (R (R Z5050 u76 76) u109 109) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5055 u76 76) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1376,Z6736,Z1376,Z1376⟩,⟨(R u49 Z2705 49),(R Z7847 u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3826⟩,⟨⟨(R u15 Z318 15),(R Z5703 u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6881 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z3045 127),(R Z4130 u78 78)⟩,⟨⟨(R u79 Z656 79),Z5981,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1993,Z7125,Z1993,Z1993⟩,(R u127 Z3259 127),(R Z4676 u109 109)⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R Z6432 u108 108),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7587,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3559,Z4891⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5143 u78 78) u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 (R u20 Z1408 20) 26),Z6778,(R u26 (R u20 Z1408 20) 26),(R u26 (R u20 Z1408 20) 26)⟩,(R u63 Z2821 63),Z3878⟩,⟨⟨(R u1 Z414 1),Z5740,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6970 u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3093,Z4348⟩,⟨⟨(R u79 Z743 79),(R Z6052 u70 70),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2096,Z7321,Z2096,Z2096⟩,(R u127 Z3295 127),(R Z4736 u76 76)⟩,⟨⟨(R u88 Z1159 88),Z6489,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u113 Z2529 113),(R Z7635 u101 101),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3619,(R Z4954 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5444,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1471,Z6817,Z1471,Z1471⟩,(R (R Z2885 u24 24) u40 40),Z4008⟩,⟨⟨(R u26 Z471 26),(R (R Z5785 u112 112) u126 126),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1796,Z7056,Z1796,Z1796⟩,Z3124,Z4464⟩,⟨⟨(R u15 Z764 15),Z6136,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2197,(R Z7351 u118 118),Z2197,Z2197⟩,Z3392,(R (R Z4767 u78 78) u126 126)⟩,⟨⟨(R u26 Z1242 26),Z6592,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u49 Z2606 49),(R Z7679 u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3668,(R Z5002 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5505 u112 112) u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1503,Z6838,Z1503,Z1503⟩,(R u113 Z2955 113),(R Z4079 u76 76)⟩,⟨⟨Z579,(R (R Z5864 u109 109) u112 112),Z579,Z579⟩,⟨Z1834,(R Z7102 u108 108),Z1834,Z1834⟩,(R u63 Z3238 63),Z4544⟩,⟨⟨(R Z967 u84 84),(R Z6264 u101 101),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2259,(R Z7429 u108 108),Z2259,Z2259⟩,Z3460,Z4838⟩,⟨⟨(R u26 (R u18 Z1299 18) 26),(R Z6702 u118 118),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R u20 Z2665 20),Z7731,(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3758,(R (R Z5032 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5094 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1390,Z6745,Z1390,Z1390⟩,(R u113 Z2739 113),Z3832⟩,⟨⟨Z353,Z5711,Z353,Z353⟩,⟨(R Z1627 u24 24),(R Z6888 u70 70),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u127 Z3056 127),(R Z4160 u78 78)⟩,⟨⟨Z688,Z5988,Z688,Z688⟩,⟨(R u104 Z2010 104),(R Z7136 u98 98),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u127 Z3263 127),(R Z4692 u126 126)⟩,⟨⟨(R u86 Z1058 86),Z6449,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2475 u40 40) u46 46),(R Z7596 u98 98),(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,Z3578,(R Z4899 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5151 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1412 20),(R Z6783 u98 98),(R u20 Z1412 20),(R u20 Z1412 20)⟩,(R u127 Z2846 127),Z3882⟩,⟨⟨(R u1 Z426 1),(R (R Z5749 u112 112) u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6977 u70 70) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3101,Z4360⟩,⟨⟨(R u79 Z748 79),(R Z6068 u70 70),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2107 u42 42),Z7329,(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3318,(R Z4745 u76 76)⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R Z6504 u101 101),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u113 Z2533 113),(R Z7641 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3635,(R (R Z4962 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z5461,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1483,(R Z6821 u101 101),Z1483,Z1483⟩,(R u104 (R u88 Z2904 88) 104),Z4028⟩,⟨⟨(R u15 Z518 15),(R Z5824 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1814,Z7065,Z1814,Z1814⟩,(R u63 Z3137 63),(R Z4500 u112 112)⟩,⟨⟨(R u15 Z768 15),Z6158,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2214,Z7367,Z2214,Z2214⟩,Z3397,Z4803⟩,⟨⟨Z1280,(R (R Z6612 u101 101) u108 108),Z1280,Z1280⟩,⟨(R u113 Z2622 113),Z7686,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3686,(R (R Z5008 u76 76) u112 112)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u101 101),(R Z5613 u112 112),(R (R Z244 u70 70) u101 101),(R (R Z244 u70 70) u101 101)⟩,⟨Z1510,(R (R Z6846 u98 98) u118 118),Z1510,Z1510⟩,Z2965,(R Z4092 u76 76)⟩,⟨⟨Z585,(R Z5872 u126 126),Z585,Z585⟩,⟨(R Z1844 u40 40),Z7107,(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R u63 Z3245 63),Z4568⟩,⟨⟨(R u20 (R u18 Z974 18) 20),(R Z6288 u118 118),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R Z2263 u42 42),(R (R Z7448 u98 98) u108 108),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3467,Z4853⟩,⟨⟨(R u26 (R u18 Z1306 18) 26),(R Z6713 u70 70),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2678,(R (R Z7739 u98 98) u118 118),Z2678,Z2678⟩,Z3762,(R (R Z5042 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5100 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 (R u20 Z1396 20) 26),Z6766,(R u26 (R u20 Z1396 20) 26),(R u26 (R u20 Z1396 20) 26)⟩,(R (R (R Z2776 u22 22) u38 38) u50 50),Z3861⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5715,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1631 u24 24),(R Z6900 u70 70),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u127 Z3063 127),(R Z4184 u78 78)⟩,⟨⟨(R u15 Z730 15),(R Z6012 u108 108),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z7171,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R u63 Z3267 63),(R Z4712 u112 112)⟩,⟨⟨Z1129,Z6460,Z1129,Z1129⟩,⟨(R u49 Z2514 49),(R Z7609 u101 101),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3595,(R (R Z4909 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5179 u78 78) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6792,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u127 Z2852 127),(R Z3974 u76 76)⟩,⟨⟨(R u65 Z446 65),(R Z5767 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1736 u2 2) u42 42) u50 50),(R Z6989 u70 70),(R (R (R Z1736 u2 2) u42 42) u50 50),(R (R (R Z1736 u2 2) u42 42) u50 50)⟩,Z3112,Z4422⟩,⟨⟨(R u79 Z753 79),(R Z6092 u70 70),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z7333 u98 98),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,Z3325,(R Z4749 u76 76)⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R Z6536 u98 98),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u113 Z2538 113),(R Z7646 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3642,(R Z4980 u76 76)⟩⟩,⟨⟨⟨(R Z163 u2 2),Z5471,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z1493,(R Z6827 u118 118),Z1493,Z1493⟩,(R u49 Z2926 49),Z4040⟩,⟨⟨(R u79 Z550 79),(R (R Z5853 u109 109) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1820,Z7070,Z1820,Z1820⟩,(R (R Z3175 u109 109) u126 126),Z4522⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6168,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2240 u108 108),(R Z7397 u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3436,(R Z4809 u112 112)⟩,⟨⟨(R Z1286 u90 90),(R Z6656 u108 108),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2633 113),(R Z7694 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3725,(R Z5013 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z273 u2 2) u22 22) u38 38),Z5650,(R (R (R Z273 u2 2) u22 22) u38 38),(R (R (R Z273 u2 2) u22 22) u38 38)⟩,⟨(R u26 Z1519 26),(R Z6854 u118 118),(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u106 Z2994 106),(R (R Z4106 u76 76) u112 112)⟩,⟨⟨Z590,Z5902,Z590,Z590⟩,⟨(R u104 Z1863 104),(R Z7113 u108 108),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u127 Z3250 127),Z4579⟩,⟨⟨(R u20 (R u18 Z984 18) 20),Z6304,(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨Z2313,(R Z7568 u98 98),Z2313,Z2313⟩,Z3522,Z4857⟩,⟨⟨Z1343,(R (R Z6721 u70 70) u98 98),Z1343,Z1343⟩,⟨Z2694,(R (R Z7760 u98 98) u108 108),Z2694,Z2694⟩,Z3773,(R (R Z5046 u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5134 u78 78) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1403 20),Z6770,(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R u63 Z2808 63),Z3868⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z5729,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u88 Z1649 88),(R Z6929 u70 70),(R u88 Z1649 88),(R u88 Z1649 88)⟩,Z3085,Z4328⟩,⟨⟨(R u15 Z736 15),Z6026,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z7297 u98 98),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,(R u63 Z3271 63),Z4724⟩,⟨⟨(R Z1153 u24 24),(R Z6476 u108 108),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u113 Z2525 113),Z7631,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3615,(R (R (R Z4917 u76 76) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5435,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6809,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2870,Z3998⟩,⟨⟨(R u65 Z452 65),(R (R Z5779 u109 109) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1783,(R (R Z7028 u70 70) u108 108),Z1783,Z1783⟩,(R Z3120 u108 108),(R Z4456 u112 112)⟩,⟨⟨(R u15 Z760 15),Z6120,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2189,(R Z7341 u118 118),Z2189,Z2189⟩,Z3372,(R Z4757 u78 78)⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z6560 u98 98),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R Z7651 u98 98),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,Z3654,(R Z4988 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z5486,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1497,(R Z6831 u101 101),Z1497,Z1497⟩,(R u113 Z2943 113),(R Z4070 u76 76)⟩,⟨⟨(R u79 Z557 79),(R (R Z5859 u112 112) u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1827,Z7095,Z1827,Z1827⟩,(R Z3201 u46 46),(R Z4536 u109 109)⟩,⟨⟨Z961,Z6248,Z961,Z961⟩,⟨Z2249,Z7423,Z2249,Z2249⟩,Z3452,Z4828⟩,⟨⟨(R u26 (R u18 Z1293 18) 26),Z6672,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2645,Z7720,Z2645,Z2645⟩,Z3733,(R Z5018 u76 76)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z5662 u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6869 u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z3024 63),(R Z4112 u76 76)⟩,⟨⟨(R u15 Z621 15),Z5960,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1896 u38 38),(R Z7118 u98 98),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3255 127),(R Z4636 u112 112)⟩,⟨⟨Z1023,Z6408,Z1023,Z1023⟩,⟨(R Z2319 u46 46),Z7577,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3538,Z4866⟩,⟨⟨Z1369,(R Z6730 u70 70),Z1369,Z1369⟩,⟨(R Z2698 u84 84),(R (R Z7771 u101 101) u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3813,(R (R Z5051 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5056 u76 76) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1381,Z6737,Z1381,Z1381⟩,⟨(R u49 Z2706 49),(R Z7852 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3829⟩,⟨⟨(R u15 Z320 15),(R (R Z5704 u112 112) u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6882,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z3049 127),(R Z4138 u78 78)⟩,⟨⟨(R u79 Z658 79),Z5982,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z2001 u40 40),(R Z7126 u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z3260 127),(R Z4680 u112 112)⟩,⟨⟨(R Z1049 u17 17),Z6438,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7588 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3574,Z4892⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u82 82) u98 98),(R (R Z5144 u78 78) u112 112),(R (R (R Z87 u70 70) u82 82) u98 98),(R (R (R Z87 u70 70) u82 82) u98 98)⟩,⟨(R u26 (R u20 Z1409 20) 26),Z6780,(R u26 (R u20 Z1409 20) 26),(R u26 (R u20 Z1409 20) 26)⟩,(R u63 Z2824 63),Z3879⟩,⟨⟨(R u1 Z415 1),(R (R Z5746 u109 109) u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6971 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3094,(R Z4350 u109 109)⟩,⟨⟨(R u79 Z744 79),(R Z6056 u70 70),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2102,(R Z7322 u98 98),Z2102,Z2102⟩,(R u127 Z3297 127),(R Z4738 u76 76)⟩,⟨⟨(R u88 Z1161 88),Z6492,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u113 Z2530 113),Z7637,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3620,(R Z4956 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5454,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1478,Z6818,Z1478,Z1478⟩,(R u88 Z2892 88),Z4012⟩,⟨⟨(R (R Z481 u2 2) u42 42),Z5786,(R (R Z481 u2 2) u42 42),(R (R Z481 u2 2) u42 42)⟩,⟨Z1809,Z7057,Z1809,Z1809⟩,(R u63 Z3127 63),(R Z4466 u126 126)⟩,⟨⟨(R u15 Z765 15),(R Z6140 u101 101),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2198,Z7352,Z2198,Z2198⟩,Z3393,Z4800⟩,⟨⟨Z1248,(R Z6596 u118 118),Z1248,Z1248⟩,⟨(R u49 Z2608 49),(R (R Z7680 u108 108) u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3670,(R Z5004 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5506,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1504,(R Z6839 u98 98),Z1504,Z1504⟩,(R u113 Z2956 113),(R Z4080 u76 76)⟩,⟨⟨Z580,(R Z5869 u112 112),Z580,Z580⟩,⟨Z1838,Z7104,Z1838,Z1838⟩,(R u63 Z3240 63),Z4548⟩,⟨⟨Z969,Z6272,Z969,Z969⟩,⟨Z2260,Z7431,Z2260,Z2260⟩,Z3462,(R Z4848 u126 126)⟩,⟨⟨(R u26 (R u18 Z1302 18) 26),(R Z6704 u118 118),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R u20 Z2666 20),(R Z7732 u118 118),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3759,(R Z5033 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5096 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1392,(R Z6746 u118 118),Z1392,Z1392⟩,(R u113 Z2744 113),Z3847⟩,⟨⟨Z354,(R Z5712 u109 109),Z354,Z354⟩,⟨(R Z1628 u24 24),(R Z6889 u70 70),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u127 Z3057 127),(R Z4168 u78 78)⟩,⟨⟨(R Z694 u46 46),(R Z5992 u98 98),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u104 Z2013 104),Z7144,(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z3264,(R (R Z4696 u109 109) u112 112)⟩,⟨⟨Z1075,Z6452,Z1075,Z1075⟩,⟨(R Z2477 u46 46),(R Z7600 u108 108),(R Z2477 u46 46),(R Z2477 u46 46)⟩,Z3579,Z4901⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5153 u78 78) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1413,Z6784,Z1413,Z1413⟩,(R u127 Z2847 127),Z3885⟩,⟨⟨(R u65 Z434 65),Z5750,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6979 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3106,Z4362⟩,⟨⟨(R u79 Z749 79),(R Z6080 u70 70),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 Z2113 106),(R Z7330 u118 118),(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3320,(R (R Z4746 u76 76) u109 109)⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z6512,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u113 Z2534 113),Z7642,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3637,(R Z4963 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z5463 u126 126),Z159,Z159⟩,⟨Z1490,Z6823,Z1490,Z1490⟩,Z2912,(R Z4034 u112 112)⟩,⟨⟨(R u15 Z519 15),(R (R Z5828 u109 109) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1815,(R Z7066 u118 118),Z1815,Z1815⟩,(R u63 Z3140 63),Z4502⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),Z6160,(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨(R Z2236 u108 108),(R Z7389 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3399,Z4805⟩,⟨⟨(R Z1282 u90 90),(R Z6618 u101 101),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2623 113),(R Z7687 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3697,(R Z5009 u76 76)⟩⟩,⟨⟨⟨Z249,(R Z5616 u126 126),Z249,Z249⟩,⟨(R u26 Z1512 26),(R Z6847 u98 98),(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R u26 Z2972 26),(R Z4098 u76 76)⟩,⟨⟨Z586,Z5874,Z586,Z586⟩,⟨(R u104 Z1850 104),(R Z7108 u98 98),(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R u63 Z3247 63),(R Z4572 u109 109)⟩,⟨⟨(R u20 Z978 20),Z6290,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z2264 u42 42),(R Z7480 u108 108),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3510,(R Z4854 u109 109)⟩,⟨⟨(R u26 Z1307 26),(R Z6715 u70 70),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2681,(R Z7740 u98 98),Z2681,Z2681⟩,Z3763,(R (R Z5043 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5101 u78 78) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1397 26),Z6767,(R u26 Z1397 26),(R u26 Z1397 26)⟩,(R (R (R Z2778 u22 22) u38 38) u50 50),Z3863⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5716 u126 126),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 Z1643 88),(R Z6919 u70 70),(R u88 Z1643 88),(R u88 Z1643 88)⟩,Z3071,Z4318⟩,⟨⟨(R u15 Z731 15),Z6018,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z7172 u118 118),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,(R u63 Z3268 63),(R Z4716 u112 112)⟩,⟨⟨Z1141,(R Z6464 u101 101),Z1141,Z1141⟩,⟨(R u49 Z2515 49),(R Z7611 u101 101),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3596,(R (R Z4910 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5180 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6806,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2855,(R Z3976 u76 76)⟩,⟨⟨(R u65 Z447 65),(R Z5775 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R (R Z1737 u2 2) u38 38) u42 42) u50 50),(R (R (R Z6996 u70 70) u98 98) u108 108),(R (R (R (R Z1737 u2 2) u38 38) u42 42) u50 50),(R (R (R (R Z1737 u2 2) u38 38) u42 42) u50 50)⟩,Z3115,Z4426⟩,⟨⟨(R u79 Z755 79),(R Z6100 u70 70),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u106 Z2172 106),Z7334,(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3326,(R (R Z4750 u76 76) u126 126)⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R Z6548 u98 98),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u113 Z2539 113),(R (R Z7647 u98 98) u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3645,(R Z4981 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5472 u126 126),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1494,Z6828,Z1494,Z1494⟩,(R u49 Z2929 49),(R (R Z4050 u76 76) u78 78)⟩,⟨⟨(R u79 Z551 79),(R Z5855 u109 109),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1821,Z7071,Z1821,Z1821⟩,Z3182,Z4524⟩,⟨⟨Z917,Z6242,Z917,Z917⟩,⟨Z2241,Z7411,Z2241,Z2241⟩,Z3437,Z4810⟩,⟨⟨Z1287,Z6662,Z1287,Z1287⟩,⟨(R u113 Z2634 113),(R Z7696 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3726,(R Z5015 u76 76)⟩⟩,⟨⟨⟨Z300,(R Z5651 u126 126),Z300,Z300⟩,⟨(R u86 Z1528 86),Z6855,(R u86 Z1528 86),(R u86 Z1528 86)⟩,(R u106 Z3005 106),(R (R Z4108 u76 76) u112 112)⟩,⟨⟨Z591,Z5930,Z591,Z591⟩,⟨(R (R Z1868 u98 98) u108 108),Z7115,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u127 Z3251 127),Z4584⟩,⟨⟨(R u20 (R u18 Z985 18) 20),Z6316,(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨(R Z2316 u46 46),(R Z7573 u108 108),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3524,(R Z4858 u126 126)⟩,⟨⟨Z1362,(R Z6722 u70 70),Z1362,Z1362⟩,⟨(R Z2695 u84 84),(R (R (R Z7761 u98 98) u108 108) u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3774,(R (R (R Z5047 u76 76) u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5137 u78 78) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1404,(R Z6774 u108 108),Z1404,Z1404⟩,(R u63 Z2811 63),Z3873⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z5730,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u88 Z1650 88),(R Z6931 u70 70),(R u88 Z1650 88),(R u88 Z1650 88)⟩,Z3087,Z4332⟩,⟨⟨(R u15 Z739 15),Z6028,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R u104 Z2081 104) u112 112),Z7304,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,(R u63 Z3272 63),(R Z4728 u126 126)⟩,⟨⟨(R Z1154 u24 24),Z6482,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u113 Z2526 113),(R Z7632 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3616,(R (R Z4918 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5439 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6810 u101 101),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R (R Z2882 u24 24) u40 40),Z4002⟩,⟨⟨Z459,(R Z5780 u109 109),Z459,Z459⟩,⟨Z1786,(R (R Z7036 u70 70) u118 118),Z1786,Z1786⟩,(R Z3121 u108 108),Z4458⟩,⟨⟨(R u15 Z761 15),Z6124,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2191,Z7342,Z2191,Z2191⟩,Z3375,(R Z4762 u78 78)⟩,⟨⟨Z1235,(R Z6568 u98 98),Z1235,Z1235⟩,⟨Z2594,(R Z7655 u108 108),Z2594,Z2594⟩,Z3656,(R Z4991 u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5487 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1499,(R Z6834 u108 108),Z1499,Z1499⟩,(R u113 Z2946 113),(R Z4072 u76 76)⟩,⟨⟨(R Z562 u76 76),Z5860,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1828,Z7096,Z1828,Z1828⟩,(R u63 Z3232 63),(R Z4538 u112 112)⟩,⟨⟨(R Z964 u84 84),Z6252,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2250,(R Z7424 u98 98),Z2250,Z2250⟩,Z3455,Z4830⟩,⟨⟨(R u26 (R u18 Z1296 18) 26),(R Z6680 u108 108),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2647,(R Z7724 u108 108),Z2647,Z2647⟩,Z3735,(R Z5019 u76 76)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5668 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6875 u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z3025 63),(R Z4116 u76 76)⟩,⟨⟨(R u15 Z622 15),Z5968,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1977,Z7119,Z1977,Z1977⟩,(R u127 Z3256 127),Z4638⟩,⟨⟨(R (R Z1044 u17 17) u22 22),(R Z6412 u98 98),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2401,(R Z7578 u98 98),Z2401,Z2401⟩,Z3539,(R Z4867 u126 126)⟩,⟨⟨Z1370,Z6732,Z1370,Z1370⟩,⟨(R Z2699 u84 84),(R Z7788 u108 108),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3816,(R (R Z5052 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u17 17),(R Z5089 u78 78),(R (R (R u1 Z18 1) u2 2) u17 17),(R (R (R u1 Z18 1) u2 2) u17 17)⟩,⟨Z1382,(R Z6738 u98 98),Z1382,Z1382⟩,(R u49 Z2707 49),Z3830⟩,⟨⟨(R u79 Z346 79),(R Z5706 u126 126),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6883 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z3050 127),(R Z4148 u78 78)⟩,⟨⟨Z676,Z5984,Z676,Z676⟩,⟨(R Z2002 u40 40),Z7127,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3261 127),Z4682⟩,⟨⟨(R u86 Z1051 86),Z6440,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7592 u98 98) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3575,(R (R Z4894 u109 109) u112 112)⟩⟩,⟨⟨⟨Z88,(R Z5145 u78 78),Z88,Z88⟩,⟨(R u26 Z1410 26),Z6781,(R u26 Z1410 26),(R u26 Z1410 26)⟩,(R u63 Z2826 63),Z3880⟩,⟨⟨(R u1 Z421 1),(R Z5747 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6972 u70 70) u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3096,(R Z4354 u112 112)⟩,⟨⟨(R u79 Z746 79),(R Z6060 u70 70),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2104 u42 42),(R Z7324 u101 101),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R (R Z3316 u112 112) u126 126),(R Z4740 u76 76)⟩,⟨⟨(R u88 Z1162 88),(R Z6496 u98 98),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u113 Z2531 113),(R Z7638 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3632,(R Z4958 u76 76)⟩⟩,⟨⟨⟨Z141,Z5458,Z141,Z141⟩,⟨Z1479,(R Z6819 u98 98),Z1479,Z1479⟩,(R u104 (R u88 Z2895 88) 104),Z4020⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z5787 u126 126),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1812,(R Z7058 u98 98),Z1812,Z1812⟩,(R u63 Z3128 63),Z4482⟩,⟨⟨(R u15 Z766 15),Z6148,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2199,(R Z7359 u98 98),Z2199,Z2199⟩,Z3394,Z4801⟩,⟨⟨(R Z1261 u17 17),Z6600,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R u49 Z2610 49),(R Z7681 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3680,(R Z5006 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5507 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1506 26),(R (R Z6843 u98 98) u108 108),(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u113 Z2958 113),(R Z4082 u76 76)⟩,⟨⟨Z581,(R (R Z5870 u112 112) u126 126),Z581,Z581⟩,⟨(R Z1840 u40 40),(R Z7105 u118 118),(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R u63 Z3241 63),(R Z4552 u126 126)⟩,⟨⟨(R u20 (R u18 Z972 18) 20),(R Z6276 u108 108),(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z2261,(R Z7432 u118 118),Z2261,Z2261⟩,Z3464,Z4849⟩,⟨⟨(R u26 (R u18 Z1303 18) 26),Z6706,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R u20 Z2667 20),(R (R Z7736 u98 98) u108 108),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3760,(R Z5034 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5098 u78 78) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1393,Z6747,Z1393,Z1393⟩,(R (R Z2750 u101 101) u118 118),Z3854⟩,⟨⟨Z364,(R Z5713 u112 112),Z364,Z364⟩,⟨Z1629,(R Z6890 u70 70),Z1629,Z1629⟩,(R u127 Z3061 127),(R (R Z4176 u78 78) u112 112)⟩,⟨⟨(R Z695 u46 46),Z5996,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z2029 u101 101),(R Z7164 u108 108),(R Z2029 u101 101),(R Z2029 u101 101)⟩,(R u63 Z3265 63),(R Z4704 u109 109)⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R Z6453 u98 98),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R (R Z2478 u40 40) u46 46),Z7602,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,Z3589,(R Z4902 u126 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5154 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1414 20),(R Z6788 u108 108),(R u20 Z1414 20),(R u20 Z1414 20)⟩,(R u127 Z2849 127),Z3886⟩,⟨⟨(R u65 Z437 65),(R Z5751 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1734 u2 2) u38 38) u42 42),(R (R Z6980 u70 70) u118 118),(R (R (R Z1734 u2 2) u38 38) u42 42),(R (R (R Z1734 u2 2) u38 38) u42 42)⟩,Z3108,Z4364⟩,⟨⟨(R u79 Z750 79),(R (R Z6084 u70 70) u108 108),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2135 u109 109),Z7331,(R Z2135 u109 109),(R Z2135 u109 109)⟩,Z3321,(R (R Z4747 u76 76) u112 112)⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z6516 u108 108),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u113 Z2535 113),(R Z7643 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3639,(R Z4964 u76 76)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5469 u112 112),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1491,(R Z6824 u108 108),Z1491,Z1491⟩,(R u49 Z2920 49),(R Z4036 u112 112)⟩,⟨⟨(R u15 Z525 15),(R Z5833 u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1817,Z7067,Z1817,Z1817⟩,(R u127 Z3163 127),Z4504⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6164 u118 118),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2237 u108 108),(R Z7395 u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3420,Z4807⟩,⟨⟨(R Z1283 u90 90),(R Z6620 u101 101),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2624 113),(R Z7688 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3703,(R Z5010 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u22 22) u38 38),(R Z5628 u112 112),(R (R (R Z270 u2 2) u22 22) u38 38),(R (R (R Z270 u2 2) u22 22) u38 38)⟩,⟨(R u26 Z1513 26),(R Z6851 u108 108),(R u26 Z1513 26),(R u26 Z1513 26)⟩,(R u26 Z2978 26),(R Z4100 u76 76)⟩,⟨⟨Z587,Z5882,Z587,Z587⟩,⟨(R u104 Z1851 104),Z7109,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u127 Z3248 127),(R Z4574 u112 112)⟩,⟨⟨(R u20 Z979 20),Z6292,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z2266 u42 42),(R Z7488 u118 118),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3517,(R Z4855 u112 112)⟩,⟨⟨(R u26 (R u18 Z1308 18) 26),(R Z6719 u70 70),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2684,(R (R (R Z7743 u98 98) u101 101) u108 108),Z2684,Z2684⟩,Z3764,(R Z5044 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5127 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1399 20),Z6768,(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R (R (R Z2779 u22 22) u38 38) u50 50),Z3864⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5727 u109 109),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 Z1646 88),(R Z6920 u70 70),(R u88 Z1646 88),(R u88 Z1646 88)⟩,Z3079,Z4322⟩,⟨⟨(R u15 Z732 15),Z6020,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2063 104),Z7294,(R u104 Z2063 104),(R u104 Z2063 104)⟩,(R u63 Z3269 63),(R (R Z4718 u112 112) u126 126)⟩,⟨⟨(R Z1150 u24 24),Z6472,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u49 Z2518 49),(R Z7624 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3613,(R (R Z4911 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5188 u78 78) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6807,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,Z2859,(R Z3978 u78 78)⟩,⟨⟨(R u65 Z449 65),Z5777,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1765,(R (R Z6998 u70 70) u98 98),Z1765,Z1765⟩,(R Z3118 u108 108),Z4428⟩,⟨⟨(R u79 Z757 79),Z6106,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z7338 u108 108),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,Z3327,(R Z4753 u78 78)⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R (R Z6549 u98 98) u108 108),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u113 Z2540 113),(R Z7649 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3647,(R Z4985 u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5484 u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1495,(R Z6829 u98 98),Z1495,Z1495⟩,(R u49 Z2932 49),(R (R Z4052 u76 76) u78 78)⟩,⟨⟨(R u79 Z555 79),(R Z5857 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1822,(R Z7080 u118 118),Z1822,Z1822⟩,Z3195,Z4530⟩,⟨⟨(R u20 Z922 20),Z6244,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2247,(R Z7421 u118 118),Z2247,Z2247⟩,Z3439,Z4811⟩,⟨⟨(R u26 (R u18 Z1290 18) 26),Z6664,(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨(R u113 Z2635 113),Z7702,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3729,(R (R Z5016 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u15 Z302 15),Z5653,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R Z6858 u101 101) u108 108),(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R (R Z1549 u78 78) u90 90) u126 126)⟩,(R (R Z3013 u90 90) u126 126),(R Z4110 u76 76)⟩,⟨⟨Z618,(R Z5934 u108 108),Z618,Z618⟩,⟨Z1886,(R Z7116 u118 118),Z1886,Z1886⟩,(R u127 Z3253 127),(R Z4632 u109 109)⟩,⟨⟨(R u20 (R u18 Z986 18) 20),(R Z6332 u108 108),(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨(R Z2317 u46 46),Z7575,(R Z2317 u46 46),(R Z2317 u46 46)⟩,Z3525,(R Z4864 u112 112)⟩,⟨⟨Z1364,(R (R Z6726 u70 70) u108 108),Z1364,Z1364⟩,⟨(R Z2696 u84 84),(R (R Z7762 u98 98) u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3794,(R (R Z5049 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5138 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 (R u20 Z1405 20) 26),Z6776,(R u26 (R u20 Z1405 20) 26),(R u26 (R u20 Z1405 20) 26)⟩,(R u63 Z2814 63),Z3874⟩,⟨⟨Z406,(R Z5731 u126 126),Z406,Z406⟩,⟨Z1655,(R Z6934 u70 70),Z1655,Z1655⟩,Z3088,Z4340⟩,⟨⟨(R u15 Z741 15),(R Z6032 u70 70),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2083,Z7306,Z2083,Z2083⟩,(R u63 Z3273 63),(R Z4732 u126 126)⟩,⟨⟨(R u88 Z1156 88),Z6484,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u113 Z2527 113),(R Z7633 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3617,(R (R Z4919 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5440,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1447,(R Z6813 u108 108),Z1447,Z1447⟩,(R (R Z2883 u24 24) u40 40),Z4006⟩,⟨⟨(R u26 Z462 26),(R Z5783 u112 112),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1788,Z7053,Z1788,Z1788⟩,(R Z3122 u108 108),Z4460⟩,⟨⟨(R u15 Z762 15),Z6128,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2192,(R Z7343 u98 98),Z2192,Z2192⟩,Z3378,(R Z4765 u78 78)⟩,⟨⟨(R u26 Z1236 26),(R Z6572 u101 101),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u49 Z2597 49),Z7657,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3661,(R Z4999 u76 76)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5503 u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1500,Z6836,Z1500,Z1500⟩,(R u113 Z2947 113),(R Z4074 u76 76)⟩,⟨⟨Z569,(R Z5862 u126 126),Z569,Z569⟩,⟨Z1832,(R Z7097 u98 98),Z1832,Z1832⟩,(R u63 Z3234 63),(R Z4540 u112 112)⟩,⟨⟨(R Z965 u84 84),(R Z6256 u98 98),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2251,Z7425,Z2251,Z2251⟩,Z3456,Z4835⟩,⟨⟨(R u26 (R u18 Z1297 18) 26),(R (R Z6684 u108 108) u118 118),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R u20 Z2654 20),(R Z7726 u108 108),(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3739,(R (R Z5020 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R Z5671 u126 126),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6876 u108 108) u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u63 Z3030 63),(R (R Z4119 u76 76) u126 126)⟩,⟨⟨(R u15 Z631 15),Z5978,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1989,(R Z7120 u101 101),Z1989,Z1989⟩,(R u127 Z3257 127),Z4644⟩,⟨⟨(R (R Z1045 u17 17) u22 22),Z6416,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7583 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3540,Z4880⟩,⟨⟨Z1371,Z6733,Z1371,Z1371⟩,⟨Z2700,(R (R Z7789 u108 108) u118 118),Z2700,Z2700⟩,Z3817,(R (R (R Z5053 u76 76) u112 112) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18639 ok18639)
