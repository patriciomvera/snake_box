import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s34741 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 1044950576230367314) (lf 57349)) (node (lf 188431) (lf 119860459233370) (lf 188431) (lf 188431)) (node (lf 128106595131529) (lf 918836590645035060) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590605) (lf 91268592222216) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 110511187370119) (lf 3277173) (lf 110511187370119) (lf 110511187370119)) (node (lf 15771984011) (lf 1135006070465789968) (lf 15771984011) (lf 15771984011)) (node (lf 114912791199944) (lf 9298122893429356281928) (lf 114912791199944) (lf 114912791199944)) (node (lf 8121147495) (lf 1044912086343712780) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570256915) (lf 837759151089598488) (lf 5570256915) (lf 5570256915)) (node (lf 11437512781245968597014) (lf 9297996766251510611992) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 104576584825608357357961242) (lf 1062930883168428052) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020088513050138345532) (lf 127555295051826) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10330320810210796666888) (lf 136352529055790) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 21475328032) (lf 1117004868243882012) (lf 21475328032) (lf 21475328032)) (node (lf 7852564549) (lf 122607895281720) (lf 7852564549) (lf 7852564549)) (node (lf 3178773) (lf 882798990016872490) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597575) (lf 3162451) (lf 1597575) (lf 1597575)) (node (lf 1318945) (lf 1135024766928781398) (lf 1318945) (lf 1318945)) (node (lf 120410282221707) (lf 9150512901047276126260) (lf 120410282221707) (lf 120410282221707)) (node (lf 202317522370664) (lf 801715506637062152) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 13624254603) (lf 3441023) (lf 13624254603) (lf 13624254603)) (node (lf 32439284424723) (lf 1008919572671741968) (lf 32439284424723) (lf 32439284424723)) (node (lf 8929206034056095482002) (lf 1135026966556016730) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 115458653700116) (lf 2039929) (lf 2039929))) (node (node (lf 29138736029701) (lf 107212853067804) (lf 29138736029701) (lf 29138736029701)) (node (lf 66524279136281) (lf 9298086838244058185752) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492374438441861148) (lf 14966882372) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105591) (lf 14093533244) (lf 2105591) (lf 2105591))) (node (node (lf 6789122479188201341064) (lf 981891933230809140) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1459221259480481796) (lf 112162266054702) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577798375) (lf 1099000917779185732) (lf 16577798375) (lf 16577798375)) (node (lf 3408159) (lf 936856486981173304) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 319523) (lf 963853888912556048) (lf 319523) (lf 319523)) (node (lf 130306155323533) (lf 9298059833138968330294) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846315731) (lf 7748524298456525225992) (lf 16846315731) (lf 16846315731))) (node (node (lf 112710479093899) (lf 107212852920336) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929061900174174208146) (lf 9150287705672744402968) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14430134471) (lf 12818907144) (lf 14430134471) (lf 14430134471)) (node (lf 17249018089) (lf 936856484565254164) (lf 17249018089) (lf 17249018089))) (node (node (lf 10268876933) (lf 927848736091652124) (lf 10268876933) (lf 10268876933)) (node (lf 1531963) (lf 1116978477548290076) (lf 1531963) (lf 1531963)) (node (lf 17248821457) (lf 15570821224) (lf 17248821457) (lf 17248821457)) (node (lf 17249018081) (lf 127556637229126) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698111123) (lf 112162401181750) (lf 14698111123) (lf 14698111123)) (node (lf 118211393167559) (lf 1135009369000722478) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712016103) (lf 1062960575552520266) (lf 16712016103) (lf 16712016103)) (node (lf 3408175) (lf 114362363183164) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 11208351879) (lf 11208351879)) (node (lf 1515687) (lf 98959536537616) (lf 1515687) (lf 1515687)) (node (lf 114912858300559) (lf 1117004870257147962) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905641320629) (lf 97865930522636) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13892706443) (lf 119859854393360) (lf 13892706443) (lf 13892706443)) (node (lf 134702322573461) (lf 918833290231054360) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843353) (lf 12818939916) (lf 1843353) (lf 1843353)) (node (lf 16846315739) (lf 97867943788586) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268893331) (lf 109964249595950) (lf 10268893331) (lf 10268893331)) (node (lf 9224227823600260169882) (lf 9150404801462079504412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 1044926379995160614) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 134154512400466) (lf 3211529) (lf 3211529))) (node (node (lf 85837127537679366701088780) (lf 1116994973108994106) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57729259970569) (lf 1135020364117164078) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 127550328922204) (lf 16846266603) (lf 16846266603)) (node (lf 3326269) (lf 7453376426261984362564) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 90119) (lf 3375433) (lf 134154378182748) (lf 90119)) (node (lf 1319055) (lf 136353133650040) (lf 1319055) (lf 1319055)) (node (lf 15638012041) (lf 9297996781644673400884) (lf 15638012041) (lf 15638012041)) (node (lf 1135037413930598604) (lf 9127297032) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13490004101) (lf 3424633) (lf 13490004101) (lf 13490004101)) (node (lf 1941645) (lf 1008908577555300368) (lf 1941645) (lf 1941645)) (node (lf 1728595) (lf 9150593976835685220424) (lf 1728595) (lf 1728595)) (node (lf 7986896951) (lf 1098992667683880972) (lf 7986896951) (lf 7986896951))) (node (node (lf 10403094675) (lf 112161126023192) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 8043681219631762702360) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126021967331868874) (lf 12819185706) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153060609606975724) (lf 107764488110136) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10330428900450345582600) (lf 819754099167117364) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 581699) (lf 9298086840443081441308) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 108864469516348) (lf 16443613413) (lf 16443613413)) (node (lf 3293461) (lf 1098992669697146922) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335443) (lf 3293523) (lf 1335443) (lf 1335443)) (node (lf 6509830173) (lf 1117015865977405536) (lf 6509830173) (lf 6509830173)) (node (lf 8043708269824413548682) (lf 9150566944242804670516) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 24696946792) (lf 936849886690082824) (lf 24696946792) (lf 24696946792))) (node (node (lf 13624369291) (lf 13086515216) (lf 13624369291) (lf 13624369291)) (node (lf 102816619602099) (lf 1135026961187029008) (lf 102816619602099) (lf 102816619602099)) (node (lf 14161584277) (lf 8265105228598277226574) (lf 14161584277) (lf 14161584277)) (node (lf 1693419988264583272) (lf 134150351650836) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10182836931262867980292) (lf 878300893853155356) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8120639513) (lf 9150593950447406153752) (lf 8120639513) (lf 8120639513)) (node (lf 794719) (lf 13557555274) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 16375513148) (lf 2056439) (lf 2056439))) (node (node (lf 3959660571) (lf 1008913530995081268) (lf 3959660571) (lf 3959660571)) (node (lf 15369609413) (lf 1008905279020367918) (lf 15369609413) (lf 15369609413)) (node (lf 16040911015) (lf 1004418178912763974) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 8560181064089500958776) (lf 3522847) (lf 3522847)))) (node (node (node (lf 882786900221427845) (lf 3473761) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1400995) (lf 1134990677302771728) (lf 1400995) (lf 1400995)) (node (lf 8707800064226900869260) (lf 1117004869988712502) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007157) (lf 945870280084570120) (lf 2007157) (lf 2007157))) (node (node (lf 13758603405) (lf 107214463729680) (lf 13758603405) (lf 13758603405)) (node (lf 31339638579221) (lf 837753097467314200) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843415) (lf 1004400582565707784) (lf 1843415) (lf 1843415)) (node (lf 2056315) (lf 114359142154260) (lf 2056315) (lf 2056315))) (node (node (lf 12147990677) (lf 1008895937198424092) (lf 12147990677) (lf 12147990677)) (node (lf 32439015923739) (lf 7379508363183486566428) (lf 32439015923739) (lf 32439015923739)) (node (lf 942181) (lf 15838576735) (lf 942181) (lf 942181)) (node (lf 3195139) (lf 115462277578826) (lf 3195139) (lf 3195139))) (node (node (lf 8043618171440365453450) (lf 981891933365026870) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118211393151111) (lf 981894675969933358) (lf 118211393151111) (lf 118211393151111)) (node (lf 16712016073) (lf 13960208476) (lf 16712016073) (lf 16712016073)) (node (lf 3227955) (lf 114362497417276) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13356032135) (lf 3309933) (lf 13356032135) (lf 13356032135)) (node (lf 15637733513) (lf 117653515911184) (lf 15637733513) (lf 15637733513)) (node (lf 113813078204559) (lf 9298167921729048674362) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980582645) (lf 108861046964236) (lf 16980582645) (lf 16980582645))) (node (node (lf 18143082815497) (lf 136352529055760) (lf 18143082815497) (lf 18143082815497)) (node (lf 1098979476296319124) (lf 8264952076524132401176) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711950537) (lf 891817738975625228) (lf 16711950537) (lf 16711950537)) (node (lf 16846119099) (lf 108863060230186) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 113262784528430) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504349) (lf 8264979100320919928860) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990891) (lf 891817740988891178) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 129757942218856) (lf 3326217) (lf 3326217))) (node (node (lf 88521223348365) (lf 112163608395843) (lf 88521223348365) (lf 88521223348365)) (node (lf 110514274869385) (lf 1008926169741606958) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 5460866824533992112136) (lf 16040943787) (lf 16040943787)) (node (lf 3440961) (lf 1044949475913433156) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 9003074072938827055186) (lf 1106053)) (node (lf 1269903) (lf 1008919579315667022) (lf 1269903) (lf 1269903)) (node (lf 12175256455500754599946) (lf 8265042163909842763828) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 909391) (lf 13959757832) (lf 909391) (lf 909391))) (node (node (lf 2885787659) (lf 3539321) (lf 2885787659) (lf 2885787659)) (node (lf 1360112928808026126) (lf 1008916274136809488) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 12470404365078690807826) (lf 1008919579919646798) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130791) (lf 91269397528596) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 963877532842246168) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 963882480644571160) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 14966734898) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140754468897004) (lf 12348784696) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 12416393367) (lf 878304193998700596) (lf 12416393367) (lf 12416393367)) (node (lf 1630403) (lf 9150566931048665137180) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 127556167467068) (lf 1892455) (lf 1892455)) (node (lf 3473689) (lf 882803389674061874) (lf 3473689) (lf 3473689)))) (node (node (node (lf 872488965) (lf 3490135) (lf 872488965) (lf 872488965)) (node (lf 270353) (lf 702645106632753168) (lf 270353) (lf 270353)) (node (lf 114912724082885) (lf 9298276004821570879540) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986896947) (lf 891787497708158984) (lf 7986896947) (lf 7986896947))) (node (node (lf 15944059559947) (lf 100066497421366) (lf 15944059559947) (lf 15944059559947)) (node (lf 133603213615283) (lf 702645107840745496) (lf 133603213615283) (lf 133603213615283)) (node (lf 2007189) (lf 9298167932724164952142) (lf 2007189) (lf 2007189)) (node (lf 1693419988130267192) (lf 7305739396888977145876) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 10268876947) (lf 878304192388087836) (lf 10268876947) (lf 10268876947)) (node (lf 136901614297269) (lf 819740897712652316) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843423) (lf 1704031) (lf 1843423) (lf 1843423)) (node (lf 2023663) (lf 115461874925636) (lf 2023663) (lf 2023663))) (node (node (lf 6107127819) (lf 1116999922052169780) (lf 6107127819) (lf 6107127819)) (node (lf 47834058006599) (lf 900819985864507438) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266164902) (lf 1044943972181205062) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260711) (lf 1044949475108126776) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 2617319431) (lf 2617319431)) (node (lf 56628003266567) (lf 837755296490422288) (lf 56628003266567) (lf 56628003266567)) (node (lf 1695823) (lf 9150593966940080570422) (lf 1695823) (lf 1695823)) (node (lf 66528306044981) (lf 8560235080896750436360) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1140973575) (lf 107214866432016) (lf 1140973575) (lf 1140973575)) (node (lf 64324987412501) (lf 963853888912736280) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101255881) (lf 909832137216704520) (lf 15101255881) (lf 15101255881)) (node (lf 8389615675) (lf 11140562982) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677910035) (lf 1135014318951071772) (lf 1677910035) (lf 1677910035)) (node (lf 11585104750433446215706) (lf 8043591149838238384156) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 942187) (lf 16376389748) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 14094565458) (lf 3285391) (lf 3285391))) (node (node (lf 33537051025421) (lf 1135014320695902262) (lf 33537051025421) (lf 33537051025421)) (node (lf 7896134315035445444742) (lf 117661435084846) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255283307) (lf 122609640112210) (lf 8255283307) (lf 8255283307)) (node (lf 3359031) (lf 13959397436) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40133315338247) (lf 3441009) (lf 40133315338247) (lf 40133315338247)) (node (lf 127555698213000) (lf 138546786975760) (lf 127555698213000) (lf 127555698213000)) (node (lf 8781650092566125265038) (lf 981896882375311432) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712114357) (lf 9395994636) (lf 16712114357) (lf 16712114357))) (node (node (lf 1224996691971784712) (lf 89620398587928) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339772796967) (lf 918834389742698520) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 747678908379611156) (lf 1794139) (lf 1794139)) (node (lf 68727732084797) (lf 11409260586) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 7896026202252887867526) (lf 119859854393390) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107765) (lf 7600959364060951412764) (lf 8389107765) (lf 8389107765)) (node (lf 1990819) (lf 122609506598962) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 882796790993616934) (lf 3293453) (lf 3293453))) (node (node (lf 87971467575436) (lf 981894683016511560) (lf 87971467575436) (lf 87971467575436)) (node (lf 15638012103) (lf 1135030259721961518) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023324234301610) (lf 630578720796672008) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3547567) (lf 114362497597510) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3440975) (lf 1597573) (lf 1597573)) (node (lf 1564823) (lf 1008923975214694486) (lf 1564823) (lf 1564823)) (node (lf 120410416455883) (lf 981896881033134132) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943823) (lf 129751499767816) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 3416479) (lf 5033517067) (lf 5033517067)) (node (lf 11142328842320922066958) (lf 119860458373136) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16309215443) (lf 1117010369023246422) (lf 16309215443) (lf 16309215443)) (node (lf 16577781975) (lf 107762072190996) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 1116982327987077144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655861) (lf 1135019266484961304) (lf 3825655861) (lf 3825655861)) (node (lf 68725987057693) (lf 778300) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 13153894460) (lf 974959) (lf 974959))) (node (node (lf 12416393365) (lf 112162266964020) (lf 12416393365) (lf 12416393365)) (node (lf 1459221259681833026) (lf 9298275991627431346204) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7047274535) (lf 1004418178778546244) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 101161244262456) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3178845) (lf 4630618117) (lf 4630618117)) (node (lf 15100813469) (lf 837753097467133968) (lf 15100813469) (lf 15100813469)) (node (lf 112713566560397) (lf 918844287360761910) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846332147) (lf 7305793433487435923464) (lf 16846332147) (lf 16846332147))) (node (node (lf 1206980094371930122) (lf 89620398407696) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 133602945163411) (lf 7379400274593406222360) (lf 133602945163411) (lf 133602945163411)) (node (lf 65426781003847) (lf 9298276025712291807322) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956283625) (lf 114359141892116) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 86321931657349) (lf 112161126055964) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416622745) (lf 927827290380156956) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 14966997074) (lf 1843297) (lf 1843297)) (node (lf 1958079) (lf 134153572876356) (lf 1958079) (lf 1958079))) (node (node (lf 10537361547) (lf 1135014320561684532) (lf 10537361547) (lf 10537361547)) (node (lf 98530627489893313900199942) (lf 900822184887795758) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121032805) (lf 945866978798223434) (lf 8121032805) (lf 8121032805)) (node (lf 3195179) (lf 1098979471933538360) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 9597689991) (lf 9597689991)) (node (lf 15503646887) (lf 981870486713761808) (lf 15503646887) (lf 15503646887)) (node (lf 12322920488879339945998) (lf 8265042167208377647162) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724936101522781798452) (lf 6789068428839538032652) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5301723147) (lf 113262784528400) (lf 5301723147) (lf 5301723147)) (node (lf 64325524299797) (lf 1134990677302951960) (lf 64325524299797) (lf 64325524299797)) (node (lf 14430052505) (lf 1004418174752014344) (lf 14430052505) (lf 14430052505)) (node (lf 16980599027) (lf 11140825126) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691175955) (lf 107214597963822) (lf 3691175955) (lf 3691175955)) (node (lf 855786745484361882) (lf 6863008536317934354460) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925349) (lf 945847187588923430) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 16376266868) (lf 3350935) (lf 3350935))) (node (node (lf 51129237020685) (lf 981886984287633466) (lf 51129237020685) (lf 51129237020685)) (node (lf 1646665) (lf 138552156323886) (lf 1646665) (lf 1646665)) (node (lf 8255266891) (lf 1062972121699680338) (lf 8255266891) (lf 8255266891)) (node (lf 3359035) (lf 127550328897596) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852274697) (lf 3539313) (lf 40133852274697) (lf 40133852274697)) (node (lf 10994736874783047434250) (lf 112162266054672) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 123709085573321) (lf 8043708267617806041160) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443547829) (lf 828739301277106188) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812111379) (lf 810731500307120152) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 8264961083723387158552) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398212635) (lf 891794096455729172) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329235005) (lf 108863597101106) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 18143619751945) (lf 123158389325870) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564859) (lf 9298059818845317169180) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 891817741928415288) (lf 7852597349) (lf 7852597349)) (node (lf 3457297) (lf 936857585284857894) (lf 3457297) (lf 3457297))) (node (node (lf 270359) (lf 1135017065582231619) (lf 270359) (lf 270359)) (node (lf 128107132035269) (lf 918834391621746740) (lf 128107132035269) (lf 128107132035269)) (node (lf 1639378441399517284) (lf 7305577260705321746440) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3260741) (lf 1044943972181180486) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 1098993771758911570) (lf 90117)) (node (lf 10551960966120767406094) (lf 123158993305635) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 15638077641) (lf 7896044232040197341236) (lf 15638077641) (lf 15638077641)) (node (lf 16980484325) (lf 93467615510536) (lf 16980484325) (lf 16980484325))) (node (node (lf 13490004103) (lf 3309941) (lf 13490004103) (lf 13490004103)) (node (lf 1053944578863022218) (lf 900819985864507408) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 123159329751244) (lf 8265123239698251857992) (lf 123159329751244) (lf 123159329751244)) (node (lf 8121147479) (lf 1098955282677465100) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 878304192119652376) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957927) (lf 918844285347495960) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 12819152934) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245805) (lf 129754318340146) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10330428900450345598996) (lf 138549404860462) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 21475295264) (lf 1135019266753396764) (lf 21475295264) (lf 21475295264)) (node (lf 15906709733) (lf 1044940129259290680) (lf 15906709733) (lf 15906709733)) (node (lf 3195157) (lf 936856486041649194) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3195219) (lf 1204363) (lf 1204363)) (node (lf 2214830105) (lf 1008926176385433690) (lf 2214830105) (lf 2214830105)) (node (lf 129207314800843) (lf 9298086853637220974644) (lf 129207314800843) (lf 129207314800843)) (node (lf 202317522370664) (lf 828737102253850632) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 11476787339) (lf 3473791) (lf 11476787339) (lf 11476787339)) (node (lf 63225878437907) (lf 1117005965339246608) (lf 63225878437907) (lf 63225878437907)) (node (lf 1728709) (lf 1117015866581385312) (lf 1728709) (lf 1728709)) (node (lf 66528440393833) (lf 9932865556) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182728842672787832836) (lf 810733698323603484) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3825639449) (lf 9150548914451132366872) (lf 3825639449) (lf 3825639449)) (node (lf 1567320846287716380) (lf 13289119814) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2105583) (lf 753724) (lf 2105583) (lf 2105583))) (node (node (lf 1269787) (lf 1008905279020367907) (lf 1269787) (lf 1269787)) (node (lf 13758963909) (lf 927840484519739438) (lf 13758963909) (lf 13758963909)) (node (lf 15638257863) (lf 1004413780866187334) (lf 15638257863) (lf 15638257863)) (node (lf 3440927) (lf 8560172056890246201400) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (node (lf 352291) (lf 981868287690473488) (lf 352291) (lf 352291)) (node (lf 130305886822541) (lf 963882482657837110) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846315699) (lf 891787499184635912) (lf 16846315699) (lf 16846315699))) (node (node (lf 13758472331) (lf 10939121680) (lf 13758472331) (lf 13758472331)) (node (lf 8929061901273685835922) (lf 9297861658262689251352) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16577650887) (lf 9127583752) (lf 16577650887) (lf 16577650887)) (node (lf 17249018041) (lf 8560172037099036901396) (lf 17249018041) (lf 17249018041))) (node (node (lf 12147957909) (lf 963877533110681628) (lf 12147957909) (lf 12147957909)) (node (lf 33539064487979) (lf 1134992876326207516) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101206689) (lf 15570108511) (lf 15101206689) (lf 15101206689)) (node (lf 141304157634784) (lf 129755660517446) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 12550627467) (lf 963870386754863158) (lf 12550627467) (lf 12550627467)) (node (lf 127007486189767) (lf 112163608395822) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257865) (lf 1099000918181838922) (lf 15638257865) (lf 15638257865)) (node (lf 3506479) (lf 945863679390810172) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355835527) (lf 3506539) (lf 13355835527) (lf 13355835527)) (node (lf 1368201) (lf 102258474074128) (lf 1368201) (lf 1368201)) (node (lf 131405666967751) (lf 1135019268766662714) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980549875) (lf 101164465455116) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892706439) (lf 123156241842192) (lf 13892706439) (lf 13892706439)) (node (lf 134702591025301) (lf 7600869289869380583448) (lf 134702591025301) (lf 134702591025301)) (node (lf 2040009) (lf 9396019212) (lf 2040009) (lf 2040009)) (node (lf 16846315707) (lf 101166478721066) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893319) (lf 13691543598) (lf 10268893319) (lf 10268893319)) (node (lf 4094124085) (lf 9297978754052024352796) (lf 4094124085) (lf 4094124085)) (node (lf 1990887) (lf 1062940778773078054) (lf 1990887) (lf 1990887)) (node (lf 3227913) (lf 15570108508) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736280084) (lf 1116999922454822970) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1477237857281687560) (lf 1008923970718318638) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 15906726091) (lf 129749620613212) (lf 15906726091) (lf 15906726091)) (node (lf 3350935) (lf 936857587298123844) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3424585) (lf 1099008065410072684) (lf 155655)) (node (lf 1564833) (lf 138552156323875) (lf 1564833) (lf 1564833)) (node (lf 8560226109437932765320) (lf 918844287226544180) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1957999) (lf 107761266884616) (lf 1957999) (lf 1957999))) (node (node (lf 13490135177) (lf 3449251) (lf 13490135177) (lf 13490135177)) (node (lf 15839084684) (lf 1116994970222805008) (lf 15839084684) (lf 15839084684)) (node (lf 50033618214931) (lf 9298167929425630068808) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986798679) (lf 1044912086343974924) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 112163273506840) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 8265042148516679974936) (lf 135801968418983) (lf 135801968418983)) (node (lf 999919527894007962) (lf 11409285162) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 140754468946164) (lf 108863999754296) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 84122774184073) (lf 819754092724666420) (lf 84122774184073) (lf 84122774184073)) (node (lf 614467) (lf 9150548916650155622428) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 14966980668) (lf 15906676933) (lf 15906676933)) (node (lf 3326229) (lf 828760191998033970) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3342675) (lf 1597587) (lf 1597587)) (node (lf 2214797329) (lf 1135030262339436640) (lf 2214797329) (lf 2214797329)) (node (lf 8634004080183119200394) (lf 9298140896832749518900) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1990771) (lf 828737104401334280) (lf 1990771) (lf 1990771))) (node (node (lf 13624500363) (lf 107212584542232) (lf 13624500363) (lf 13624500363)) (node (lf 100617462112403) (lf 1117015860944044048) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443400341) (lf 9298122896727891165262) (lf 16443400341) (lf 16443400341)) (node (lf 13872496543863466164280) (lf 8560054943508725055508) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10182836931263069331460) (lf 819744752848519196) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11511308765289750364184) (lf 9298167903037351002136) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 778331) (lf 13556768842) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 108864805060676) (lf 2056431) (lf 2056431))) (node (node (lf 6107144219) (lf 1116991671687872547) (lf 6107144219) (lf 6107144219)) (node (lf 13758931077) (lf 1116991671687872558) (lf 13758931077) (lf 13758931077)) (node (lf 16577781959) (lf 108864469696582) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 936859785516105784) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 85764994203664) (lf 1466531) (lf 1466531)) (node (lf 1062963875027697804) (lf 9150512902146787754038) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 68727597867123) (lf 114358336847880) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 918820095354028164) (lf 100066497314832) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64325255864371) (lf 900803493190025240) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761481) (lf 105012487749640) (lf 1761481) (lf 1761481)) (node (lf 8389615731) (lf 1044949472692207636) (lf 8389615731) (lf 8389615731))) (node (node (lf 12147925125) (lf 1008913529384468508) (lf 12147925125) (lf 12147925125)) (node (lf 67623924949035) (lf 918833290499489820) (lf 67623924949035) (lf 67623924949035)) (node (lf 827459) (lf 15839518828) (lf 827459) (lf 827459)) (node (lf 3219847) (lf 13556744266) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 1008913531129298998) (lf 1286173) (lf 1286173)) (node (lf 127007486173319) (lf 1008916274136809518) (lf 127007486173319) (lf 127007486173319)) (node (lf 1117020816129425608) (lf 14966980700) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309875) (lf 1044943972181000252) (lf 3309875) (lf 3309875)))) (node (node (node (lf 7305658333200028598407) (lf 3342701) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1515657) (lf 119852807602192) (lf 1515657) (lf 1515657)) (node (lf 8781650092566125297862) (lf 9298276008120105762874) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104933028021) (lf 111060070252556) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10035172900632860393480) (lf 138549404860432) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134152566751380) (lf 9150395792063801491480) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101141145) (lf 12819005460) (lf 15101141145) (lf 15101141145)) (node (lf 9298289549712696230074) (lf 111062083518506) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159239) (lf 117658683621422) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860085) (lf 9150422815860589019164) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925315) (lf 1004418177033715754) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 134155988795496) (lf 3178765) (lf 3178765))) (node (node (lf 720662262378037388) (lf 112163609403464) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14027399367) (lf 1117012562409111598) (lf 14027399367) (lf 14027399367)) (node (lf 16846250187) (lf 76974940848136) (lf 16846250187) (lf 16846250187)) (node (lf 3473729) (lf 945863680062013508) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 1062977062656868444) (lf 1138821)) (node (lf 1564827) (lf 1117005970372755534) (lf 1564827) (lf 1564827)) (node (lf 12175328513094792527882) (lf 9150485879449511854132) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 909359) (lf 115457848393736) (lf 909359) (lf 909359))) (node (node (lf 5033271307) (lf 3187075) (lf 5033271307) (lf 5033271307)) (node (lf 1360147563759878182) (lf 1117002666804314128) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 12470512451469747699730) (lf 1135020369486250062) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130743) (lf 97866467393556) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 981891931351760920) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 981896879154085912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 12819300408) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 127555697705016) (lf 1007735) (lf 1007735))) (node (node (lf 88520954912905) (lf 900818886352863267) (lf 88520954912905) (lf 88520954912905)) (node (lf 1663171) (lf 9298140883638609985564) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 134153237332028) (lf 7449944167) (lf 7449944167)) (node (lf 3490073) (lf 882806686598266936) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409359877) (lf 3539287) (lf 1409359877) (lf 1409359877)) (node (lf 6509830161) (lf 83565970915344) (lf 6509830161) (lf 6509830161)) (node (lf 130306155323595) (lf 918836590779252790) (lf 130306155323595) (lf 130306155323595)) (node (lf 8255332403) (lf 114358336585736) (lf 8255332403) (lf 8255332403))) (node (node (lf 15944059559941) (lf 136352529055779) (lf 15944059559941) (lf 15944059559941)) (node (lf 133602810945683) (lf 6641530511643681980440) (lf 133602810945683) (lf 133602810945683)) (node (lf 16443285653) (lf 9298276019115222040654) (lf 16443285653) (lf 16443285653)) (node (lf 136905775554793) (lf 936849887495389204) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 99516339626131) (lf 900805692213190684) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639129) (lf 837755296490569756) (lf 12416639129) (lf 12416639129)) (node (lf 1827035) (lf 1827024) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 13154091076) (lf 2023647) (lf 2023647))) (node (node (lf 6107389979) (lf 1135006070465789987) (lf 6107389979) (lf 6107389979)) (node (lf 47834057990151) (lf 1008906378532012078) (lf 47834057990151) (lf 47834057990151)) (node (lf 1908841) (lf 1062958370959122502) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 1098992670636671032) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 4764803079) (lf 4764803079)) (node (lf 10847144907794593103878) (lf 900805692213133328) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 61028197556295) (lf 9298167919530025418806) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250681444) (lf 8707809033486695284744) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3154255887) (lf 109964249595920) (lf 3154255887) (lf 3154255887)) (node (lf 33538930286613) (lf 981868287690653720) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711950551) (lf 1004413776705437704) (lf 16711950551) (lf 16711950551)) (node (lf 8255332411) (lf 107763280150566) (lf 8255332411) (lf 8255332411))) (node (node (lf 1677910023) (lf 98966985670702) (lf 1677910023) (lf 1677910023)) (node (lf 102816351084699) (lf 8264952078723155656732) (lf 102816351084699) (lf 102816351084699)) (node (lf 876579) (lf 1004403883113906214) (lf 876579) (lf 876579)) (node (lf 3293443) (lf 1704028) (lf 3293443) (lf 3293443))) (node (node (lf 18143888187405) (lf 900827140340645946) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486430125394151096454) (lf 119860458373166) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742795) (lf 1044950575089516626) (lf 7315742795) (lf 7315742795)) (node (lf 3424567) (lf 127557308317756) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40133852209159) (lf 3457393) (lf 40133852209159) (lf 40133852209159)) (node (lf 1400875) (lf 819754091852234768) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 1008918480139583560) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549861) (lf 127552744914956) (lf 16980549861) (lf 16980549861))) (node (node (lf 1224996691971768328) (lf 107212584632344) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339772698647) (lf 7600878297068635340824) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398278219) (lf 801722103908155412) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732019261) (lf 101167015591986) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1253401) (lf 123151745138723) (lf 1253401) (lf 1253401)) (node (lf 8389107741) (lf 8043681221830785957916) (lf 8389107741) (lf 8389107741)) (node (lf 8929278100447367282850) (lf 945860937054306354) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326221) (lf 891803990382575654) (lf 3326221) (lf 3326221))) (node (node (lf 86321998758028) (lf 1008916280780783688) (lf 86321998758028) (lf 86321998758028)) (node (lf 13490512009) (lf 1135043453861691438) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 81372987424776) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 1044949476047650886) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 1138823) (lf 1138823)) (node (lf 1826967) (lf 1008923977362178134) (lf 1826967) (lf 1826967)) (node (lf 129206509478091) (lf 1008918478797406260) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911055) (lf 134149546344456) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 123158993305616) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1135024767532761174) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 108861583835156) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 1116999920173121560) (lf 1220629) (lf 1220629)) (node (lf 66524279136309) (lf 7896134288639582126104) (lf 66524279136309) (lf 66524279136309)) (node (lf 1567320846489067610) (lf 1826876) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 909407) (lf 13288128572) (lf 909407) (lf 909407))) (node (node (lf 10805780617) (lf 927848737702264884) (lf 10805780617) (lf 10805780617)) (node (lf 1459205866317692932) (lf 819754091852234798) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7986798631) (lf 122608700588100) (lf 7986798631) (lf 7986798631)) (node (lf 3490077) (lf 1062950674377441336) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3244381) (lf 4630683653) (lf 4630683653)) (node (lf 15100813465) (lf 900803493189845008) (lf 15100813465) (lf 15100813465)) (node (lf 130305886871693) (lf 7896107283534492270646) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443662515) (lf 936856483759947784) (lf 16443662515) (lf 16443662515))) (node (node (lf 1206980094170578948) (lf 83567380201488) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 6863008549520194945170) (lf 918820096091324440) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 47834326425623) (lf 9298276029010826690656) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018101) (lf 945837291111677972) (lf 17249018101) (lf 17249018101))) (node (node (lf 99516339658901) (lf 112160655564828) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622837) (lf 963856087935991836) (lf 16711622837) (lf 16711622837)) (node (lf 1585320401457348640) (lf 1564764) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 9445859000902036996286) (lf 13960265798) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550643867) (lf 837769597188259894) (lf 12550643867) (lf 12550643867)) (node (lf 98531217785703672605851654) (lf 112162668757038) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258185) (lf 1004418179181199434) (lf 7047258185) (lf 7047258185)) (node (lf 3244331) (lf 9003074058645175894072) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 10134560903) (lf 10134560903)) (node (lf 15503515783) (lf 1008892084880637968) (lf 15503515783) (lf 15503515783)) (node (lf 12322920488879339913230) (lf 9150485882748046737466) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936103172250566708) (lf 936830095748923404) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 3154239495) (lf 117658683621392) (lf 3154239495) (lf 3154239495)) (node (lf 11363716799950966136852) (lf 6715425574329711493144) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16711868569) (lf 74773166784520) (lf 16711868569) (lf 16711868569)) (node (lf 16980599019) (lf 127554489745446) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838659603) (lf 102265520603182) (lf 5838659603) (lf 5838659603)) (node (lf 1126004372998078634) (lf 7379517370382741323804) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990885) (lf 1004418176765280294) (lf 1990885) (lf 1990885)) (node (lf 3408135) (lf 14093615186) (lf 3408135) (lf 3408135))) (node (node (lf 51131384569877) (lf 981891933633462330) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729259987013) (lf 963883575726948398) (lf 57729259987013) (lf 57729259987013)) (node (lf 7181262891) (lf 1098993770618060882) (lf 7181262891) (lf 7181262891)) (node (lf 3391803) (lf 134148203970620) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205138888510980100) (lf 3178869) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994736881380117200906) (lf 981883680853491728) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123709085556937) (lf 9150512912042392404040) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298276040563618513076) (lf 936849886958518284) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3422724115) (lf 878300893584719896) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258023) (lf 9150404799263056248856) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626072694859) (lf 122609506353172) (lf 67626072694859) (lf 67626072694859)) (node (lf 68726792364093) (lf 111062620389426) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 31337759285257) (lf 136347495284771) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564855) (lf 963882480913006620) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 1004411580903374904) (lf 7047258181) (lf 7047258181)) (node (lf 3490065) (lf 8707755006783841157158) (lf 3490065) (lf 3490065))) (node (node (lf 270351) (lf 1135017070347386952) (lf 270351) (lf 270351)) (node (lf 114912455598217) (lf 8264961099116549947444) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639757) (lf 936830095480487944) (lf 139104127639757) (lf 139104127639757)) (node (lf 3293509) (lf 1044949476316086346) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 127557308317788) (lf 155653)) (node (lf 1319067) (lf 123158993854560) (lf 1319067) (lf 1319067)) (node (lf 14027399305) (lf 8264979113515059462196) (lf 14027399305) (lf 14027399305)) (node (lf 15906676941) (lf 97865662087176) (lf 15906676941) (lf 15906676941))) (node (node (lf 10268778629) (lf 3252619) (lf 10268778629) (lf 10268778629)) (node (lf 1400973) (lf 1116992771199516688) (lf 1400973) (lf 1400973)) (node (lf 123159329751240) (lf 9150566955237920948296) (lf 123159329751240) (lf 123159329751240)) (node (lf 8121147447) (lf 114358605283340) (lf 8121147447) (lf 8121147447))) (node (node (lf 82814444134824463330082835) (lf 900803493189935128) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107957911) (lf 7600959361861928157208) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 11140849702) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719085) (lf 134152364916786) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330428896601853558792) (lf 138551552344110) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1597507) (lf 8265069172313467502620) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 1098983324787834936) (lf 16443580645) (lf 16443580645)) (node (lf 3227925) (lf 882798991627550762) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335435) (lf 3227987) (lf 1335435) (lf 1335435)) (node (lf 2214830097) (lf 1117012567442522202) (lf 2214830097) (lf 2214830097)) (node (lf 120410416439435) (lf 9298122882434240004148) (lf 120410416439435) (lf 120410416439435)) (node (lf 24696963180) (lf 7231952413996934955016) (lf 24696963180) (lf 24696963180))) (node (node (lf 13624270987) (lf 3506559) (lf 13624270987) (lf 13624270987)) (node (lf 92487031301390908245950482) (lf 1117010363385823248) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2007251) (lf 1135030265090900064) (lf 2007251) (lf 2007251)) (node (lf 66528440295481) (lf 127553281785876) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10182836931263069331474) (lf 810737553593761820) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 8120639541) (lf 8265123213309972791320) (lf 8120639541) (lf 8120639541)) (node (lf 1567320846489067548) (lf 13288333382) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 2105567) (lf 15570108476) (lf 2105567) (lf 2105567))) (node (node (lf 1946378259) (lf 1008905283517022260) (lf 1946378259) (lf 1946378259)) (node (lf 15369576645) (lf 963869282075574318) (lf 15369576645) (lf 15369576645)) (node (lf 15638257831) (lf 945864786217418822) (lf 15638257831) (lf 15638257831)) (node (lf 3473695) (lf 936857586492817464) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 13221601413) (lf 13221601413)) (node (lf 417827) (lf 1008889885857349648) (lf 417827) (lf 417827)) (node (lf 1062963875027697860) (lf 981896881167351862) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16309182643) (lf 909801897694150664) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537246853) (lf 13086605328) (lf 10537246853) (lf 10537246853)) (node (lf 1482805) (lf 810731499300438040) (lf 1482805) (lf 1482805)) (node (lf 14430036119) (lf 14966390792) (lf 14430036119) (lf 14430036119)) (node (lf 16712016057) (lf 8560181044298291658772) (lf 16712016057) (lf 16712016057))) (node (node (lf 99516339626117) (lf 981874339434151964) (lf 99516339626117) (lf 99516339626117)) (node (lf 33539064422427) (lf 6715425576528734748700) (lf 33539064422427) (lf 33539064422427)) (node (lf 1153045214564843680) (lf 15571083368) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3162371) (lf 134153707094086) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 963877534855512118) (lf 14698111115) (lf 14698111115)) (node (lf 113812943986823) (lf 927851479636181038) (lf 113812943986823) (lf 113812943986823)) (node (lf 16712016101) (lf 115462681124946) (lf 16712016101) (lf 16712016101)) (node (lf 3522863) (lf 107758314094652) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11208417415) (lf 3178861) (lf 11208417415) (lf 11208417415)) (node (lf 1908903) (lf 109955994992656) (lf 1908903) (lf 1908903)) (node (lf 114912858267791) (lf 8265069188806141919290) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104664576181) (lf 9395732492) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 113259295359110) (lf 123158389325840) (lf 113259295359110) (lf 113259295359110)) (node (lf 101167217918100) (lf 7896017195049270280216) (lf 101167217918100) (lf 101167217918100)) (node (lf 1646745) (lf 14966423564) (lf 1646745) (lf 1646745)) (node (lf 16846250203) (lf 11408998442) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282175639) (lf 13691805742) (lf 12282175639) (lf 12282175639)) (node (lf 4094124061) (lf 7379535384781250838556) (lf 4094124061) (lf 4094124061)) (node (lf 1892547) (lf 1099000915765919782) (lf 1892547) (lf 1892547)) (node (lf 3260681) (lf 15838576732) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663781805736280076) (lf 1135009371618508858) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 114912455614661) (lf 1117010363385823278) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 134155384815708) (lf 15906726059) (lf 15906726059)) (node (lf 3375425) (lf 909834883042984004) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3162443) (lf 1062964968028864594) (lf 155659)) (node (lf 1826977) (lf 138552156643452) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 7600959377255090946100) (lf 1663051) (lf 1663051)) (node (lf 909419) (lf 108860778528776) (lf 909419) (lf 909419))) (node (node (lf 900803497552822404) (lf 3473785) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 25841409253391) (lf 1135009369000722448) (lf 25841409253391) (lf 25841409253391)) (node (lf 63227757748243) (lf 9298276015816687157320) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986667575) (lf 1062926485121892364) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 927848735823216664) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 9150485864056349065240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967331868826) (lf 14966669354) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 140754468946156) (lf 13960151096) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 10268893333) (lf 878301994975412276) (lf 10268893333) (lf 10268893333)) (node (lf 680003) (lf 9298122869240100470812) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 12818546748) (lf 16443547845) (lf 16443547845)) (node (lf 3375385) (lf 936849889508655154) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 270361) (lf 1135030264486920288) (lf 270361) (lf 270361)) (node (lf 8634058123378647646346) (lf 9150593965840568942644) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679251) (lf 8560117987306438590472) (lf 7852679251) (lf 7852679251))) (node (node (lf 7453250302387237781643) (lf 10939293742) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945179827) (lf 1135030259721961488) (lf 133602945179827) (lf 133602945179827)) (node (lf 2007237) (lf 8265123242996786741326) (lf 2007237) (lf 2007237)) (node (lf 1693419988264583224) (lf 828743699323617300) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 86321931657363) (lf 878301993364799516) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416639157) (lf 9298275989428408090648) (lf 12416639157) (lf 12416639157)) (node (lf 778327) (lf 14966931530) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 111063828348996) (lf 2056415) (lf 2056415))) (node (node (lf 3959644179) (lf 1116991674574110772) (lf 3959644179) (lf 3959644179)) (node (lf 8412634141899923931268) (lf 1135006070465789998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 108858027245638) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 945870283305795640) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 810733698323546128) (lf 1368103) (lf 1368103)) (node (lf 1062962225558880396) (lf 8265123229802647207990) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 66528306159669) (lf 1044949471886901256) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1171471) (lf 107214597963792) (lf 1171471) (lf 1171471)) (node (lf 33538661834773) (lf 112160386957336) (lf 33538661834773) (lf 33538661834773)) (node (lf 2040023) (lf 882810539452432392) (lf 2040023) (lf 2040023)) (node (lf 8389615723) (lf 1062930883168403476) (lf 8389615723) (lf 8389615723))) (node (node (lf 6641530511650192507012) (lf 1116982328255512604) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 67623924883483) (lf 7600869292068403839004) (lf 67623924883483) (lf 67623924883483)) (node (lf 876647) (lf 16376127604) (lf 876647) (lf 876647)) (node (lf 3227907) (lf 129755928952906) (lf 3227907) (lf 3227907))) (node (node (lf 15944730714125) (lf 1116999922186387510) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023044231) (lf 1117002666804314158) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925227) (lf 127557308317791) (lf 1925227) (lf 1925227)) (node (lf 3326259) (lf 114362765885500) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 1908921) (lf 123151745138704) (lf 1908921) (lf 1908921)) (node (lf 8191291231262545068174) (lf 927853686846767176) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712114405) (lf 13959790604) (lf 16712114405) (lf 16712114405))) (node (node (lf 1224988445433233416) (lf 138551552344080) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134152768102548) (lf 9297969744653746339864) (lf 134152768102548) (lf 134152768102548)) (node (lf 16711950489) (lf 9932890132) (lf 16711950489) (lf 16711950489)) (node (lf 2072701) (lf 13960036394) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 117660831105070) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 9297996768450533867548) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925283) (lf 1004410480989077554) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 134156257230956) (lf 3244301) (lf 3244301))) (node (node (lf 720662262378037388) (lf 927851487487967304) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 128107132035271) (lf 1135026961187029038) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846250155) (lf 630578718649188360) (lf 16846250155) (lf 16846250155)) (node (lf 3506497) (lf 1044942872669552708) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1099005860212703324) (lf 1204357)) (node (lf 1826971) (lf 1135020368882270286) (lf 1826971) (lf 1826971)) (node (lf 12175328519691862294538) (lf 9298059832039456702516) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449960527) (lf 9127559176) (lf 7449960527) (lf 7449960527))) (node (node (lf 2885804043) (lf 3219847) (lf 2885804043) (lf 2885804043)) (node (lf 1360147563759878158) (lf 1135017065582231568) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 12470512453668770955282) (lf 981902380201885782) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880279) (lf 101165002326036) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161240211) (lf 1008895936929988632) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1008918476918358040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 14966784056) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007727) (lf 129754720993336) (lf 1007727) (lf 1007727))) (node (node (lf 10805780629) (lf 900818886352986164) (lf 10805780629) (lf 10805780629)) (node (lf 1728707) (lf 9150593952646429409308) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 134148203995196) (lf 7986815079) (lf 7986815079)) (node (lf 3522841) (lf 891813885987225656) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 794657) (lf 810731499300257808) (lf 794657) (lf 794657)) (node (lf 114912724082829) (lf 7896044233139708969014) (lf 114912724082829) (lf 114912724082829)) (node (lf 7718199347) (lf 74772965195784) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887580933094851559428) (lf 138551552344099) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816619585683) (lf 6715317487938654404632) (lf 102816619585683) (lf 102816619585683)) (node (lf 134154513055892) (lf 8265123247394833252438) (lf 134154513055892) (lf 134154513055892)) (node (lf 16712130805) (lf 891794094777925652) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537312403) (lf 900827138327379996) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 900805692213280796) (lf 16711622839) (lf 16711622839)) (node (lf 1827031) (lf 14094426194) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 127556503011396) (lf 2023615) (lf 2023615))) (node (node (lf 85232590957988797898440714) (lf 1135006073083625524) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 56630687883271) (lf 1116992771199516718) (lf 56630687883271) (lf 56630687883271)) (node (lf 8121032807) (lf 1099000917913403462) (lf 8121032807) (lf 8121032807)) (node (lf 3326247) (lf 1044936275599786040) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3228003) (lf 4765048839) (lf 4765048839)) (node (lf 10847144912192639614982) (lf 112160655245328) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 43435743043599) (lf 9298276005921082507318) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936103172250681396) (lf 1044909887320719368) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5301739535) (lf 13691543568) (lf 5301739535) (lf 5301739535)) (node (lf 64325524332597) (lf 1008889885857529880) (lf 64325524332597) (lf 64325524332597)) (node (lf 15101255833) (lf 114358336872456) (lf 15101255833) (lf 15101255833)) (node (lf 8255266907) (lf 108862791794726) (lf 8255266907) (lf 8255266907))) (node (node (lf 3691192343) (lf 107214463729710) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109995) (lf 9150395794262824747036) (lf 138001260109995) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 1004413778718703654) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 15570960488) (lf 3318163) (lf 3318163))) (node (node (lf 51129505521677) (lf 112162669617210) (lf 51129505521677) (lf 51129505521677)) (node (lf 8486466154191170060422) (lf 123158993305646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742763) (lf 1044950569250971730) (lf 7315742763) (lf 7315742763)) (node (lf 3506487) (lf 129756331606076) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13745036271621) (lf 3482023) (lf 13745036271621) (lf 13745036271621)) (node (lf 32438747488267) (lf 837768490630152208) (lf 32438747488267) (lf 32438747488267)) (node (lf 114912858317001) (lf 1117004871196672072) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104664461493) (lf 129751768203276) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1204243) (lf 810731499300347928) (lf 1204243) (lf 1204243)) (node (lf 65424767508519) (lf 7896026202248525037592) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133398278171) (lf 860288693830090772) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727329366109) (lf 11945869362) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13745439023113) (lf 123156241842222) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723570810909) (lf 8265042150715703230492) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876069) (lf 105015708975160) (lf 1876069) (lf 1876069)) (node (lf 3375377) (lf 114360349851686) (lf 3375377) (lf 3375377))) (node (node (lf 87971467526284) (lf 1117002671837872200) (lf 87971467526284) (lf 87971467526284)) (node (lf 128106595147913) (lf 6863008549512073887796) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389501035) (lf 666607515668217864) (lf 8389501035) (lf 8389501035)) (node (lf 3195205) (lf 8560235114981610897478) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 1204359) (lf 1204359)) (node (lf 1564815) (lf 1117010368419266646) (lf 1564815) (lf 1564815)) (node (lf 113813212455051) (lf 1117004869854494772) (lf 113813212455051) (lf 113813212455051)) (node (lf 131407344877774) (lf 936842190108573704) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10403029131) (lf 3359103) (lf 10403029131) (lf 10403029131)) (node (lf 32439284441139) (lf 136353133035536) (lf 32439284441139) (lf 32439284441139)) (node (lf 16309248211) (lf 1008926176989413466) (lf 16309248211) (lf 16309248211)) (node (lf 16577650871) (lf 111060607123476) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944596496403) (lf 1135014318682636312) (lf 15944596496403) (lf 15944596496403)) (node (lf 3825655833) (lf 8043708241229526974488) (lf 3825655833) (lf 3825655833)) (node (lf 1567305453124927516) (lf 13154902084) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1720442135784570974) (lf 13556596796) (lf 1720442135784570974) (lf 1720442135784570974))) (node (node (lf 12416458905) (lf 963869287243235380) (lf 12416458905) (lf 12416458905)) (node (lf 11953940559313576148996) (lf 837768490630152238) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912794663) (lf 1044942872669577284) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 1098979471933276216) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3277149) (lf 9463472261) (lf 9463472261)) (node (lf 123156108116120) (lf 112160386777104) (lf 123156108116120) (lf 123156108116120)) (node (lf 130306155323589) (lf 8265042165009354391606) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577880275) (lf 7453376393276635529224) (lf 16577880275) (lf 16577880275))) (node (node (lf 1206980094371930116) (lf 107212584452112) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 8929061901273753084066) (lf 8043483061248158040088) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12618104422856248672278) (lf 1564767) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114409) (lf 81370034962452) (lf 16712114409) (lf 16712114409))) (node (node (lf 10537345173) (lf 112163273539612) (lf 10537345173) (lf 10537345173)) (node (lf 16711622809) (lf 981870486713909276) (lf 16711622809) (lf 16711622809)) (node (lf 1585320401457348640) (lf 778332) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 17249050873) (lf 115462009143366) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698127515) (lf 878304194132918326) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821732469624815622) (lf 1008908577555300398) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121032777) (lf 111057050501194) (lf 8121032777) (lf 8121032777)) (node (lf 3309867) (lf 891820483057057852) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208302727) (lf 3178857) (lf 11208302727) (lf 11208302727)) (node (lf 127005875298439) (lf 1116978477548142608) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912858300615) (lf 9298059835337991585850) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104933028083) (lf 91268860657676) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301723143) (lf 117660831105040) (lf 5301723143) (lf 5301723143)) (node (lf 101716973740181) (lf 6862999526919656341528) (lf 101716973740181) (lf 101716973740181)) (node (lf 1843401) (lf 122604674056200) (lf 1843401) (lf 1843401)) (node (lf 16980599003) (lf 129753513033766) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838659591) (lf 107214866432046) (lf 5838659591) (lf 5838659591)) (node (lf 1126004372998078618) (lf 918834390011133980) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876163) (lf 91265841201190) (lf 1876163) (lf 1876163)) (node (lf 3457287) (lf 127557442535506) (lf 3457287) (lf 3457287))) (node (node (lf 51131384569869) (lf 1008908582051905594) (lf 51131384569869) (lf 51131384569869)) (node (lf 40136939708425) (lf 1008919572671741998) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261412394) (lf 1099000918718709842) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3440955) (lf 1062977062656868412) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740205143286557491204) (lf 3195253) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12550758539) (lf 1008905279020367888) (lf 12550758539) (lf 12550758539)) (node (lf 1008921229322191048) (lf 8265105225299742343240) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023543) (lf 882782497342455820) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 819744752580083736) (lf 5570207763) (lf 5570207763)) (node (lf 65424633159703) (lf 7379535382582227583000) (lf 65424633159703) (lf 65424633159703)) (node (lf 50033349713947) (lf 81370236551188) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020088513050675347516) (lf 13960101938) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 31338296188937) (lf 136350381572142) (lf 31338296188937) (lf 31338296188937)) (node (lf 21475328056) (lf 981896879422521372) (lf 21475328056) (lf 21475328056)) (node (lf 7852630117) (lf 945860937456959544) (lf 7852630117) (lf 7852630117)) (node (lf 3522833) (lf 828755793951522858) (lf 3522833) (lf 3522833))) (node (node (lf 221207) (lf 117661435715670) (lf 221207) (lf 221207)) (node (lf 15638012101) (lf 9150404814656219037748) (lf 15638012101) (lf 15638012101)) (node (lf 16980484331) (lf 666607517815701512) (lf 16980484331) (lf 16980484331)) (node (lf 3342661) (lf 1098992671844630602) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 129756331606108) (lf 286725)) (node (lf 1319063) (lf 123158993305667) (lf 1319063) (lf 1319063)) (node (lf 128107132035209) (lf 9150422829054728552500) (lf 128107132035209) (lf 128107132035209)) (node (lf 16980484301) (lf 101164197019656) (lf 16980484301) (lf 16980484301))) (node (node (lf 110511187370117) (lf 3375481) (lf 110511187370117) (lf 110511187370117)) (node (lf 1941675) (lf 112162668757008) (lf 1941675) (lf 1941675)) (node (lf 123159329734856) (lf 9298140907827865796680) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986896983) (lf 1044949472155336716) (lf 7986896983) (lf 7986896983))) (node (node (lf 10134659219) (lf 900827138058944536) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 7896107267041817853976) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407790235) (lf 14966636582) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606975724) (lf 12348522552) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10330428900450345598984) (lf 819754091852234787) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 565315) (lf 9150512887853136592924) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 107758515421244) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 1044949474168602666) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3277139) (lf 1597579) (lf 1597579)) (node (lf 270365) (lf 1135026965952036954) (lf 270365) (lf 270365)) (node (lf 8634058124478226456770) (lf 8265123228703135580212) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 24696963176) (lf 7305739390291907379208) (lf 24696963176) (lf 24696963176))) (node (node (lf 11476885643) (lf 3539327) (lf 11476885643) (lf 11476885643)) (node (lf 92487031319405306755432466) (lf 1008926169741606928) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728661) (lf 1135043459230433400) (lf 1728661) (lf 1728661)) (node (lf 66528306077753) (lf 129752305074196) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182836929063844724740) (lf 810733699330375708) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279119897) (lf 9298140881439586730008) (lf 66524279119897) (lf 66524279119897)) (node (lf 1826911) (lf 14966898758) (lf 1826911) (lf 1826911)) (node (lf 2105535) (lf 15838576700) (lf 2105535) (lf 2105535))) (node (node (lf 1946378251) (lf 1008905279020490804) (lf 1946378251) (lf 1946378251)) (node (lf 13490495621) (lf 981883680853491758) (lf 13490495621) (lf 13490495621)) (node (lf 16040911047) (lf 945864779774967878) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 891813887463702584) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 1368227) (lf 1116976278524854288) (lf 1368227) (lf 1368227)) (node (lf 936861435992506508) (lf 1008918478931623990) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9224480056519836713138) (lf 8560199052099731406856) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13758472325) (lf 98966985670672) (lf 13758472325) (lf 13758472325)) (node (lf 33538930286643) (lf 819738698689396760) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798001593970114710) (lf 747672311309844488) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360888) (lf 8560199058696801173524) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537312389) (lf 981891931620196380) (lf 10537312389) (lf 10537312389)) (node (lf 67624059232299) (lf 6862999529118679597084) (lf 67624059232299) (lf 67624059232299)) (node (lf 843877) (lf 15839256684) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 13960298570) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 981884785264377910) (lf 14698373275) (lf 14698373275)) (node (lf 127008023109831) (lf 963880277192015918) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241481) (lf 122609641062482) (lf 15638241481) (lf 15638241481)) (node (lf 3162419) (lf 1044942872669356092) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 13355901063) (lf 13355901063)) (node (lf 12416508041) (lf 13690585104) (lf 12416508041) (lf 12416508041)) (node (lf 131405532717255) (lf 9150566947541339553850) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662517) (lf 107761535320076) (lf 16443662517) (lf 16443662517))) (node (node (lf 9346855575561) (lf 136350381572112) (lf 9346855575561) (lf 9346855575561)) (node (lf 134152768102578) (lf 8043591147639215128600) (lf 134152768102578) (lf 134152768102578)) (node (lf 2039961) (lf 76972189777932) (lf 2039961) (lf 2039961)) (node (lf 16846250171) (lf 107763548586026) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 113260637044782) (lf 12282159251) (lf 12282159251)) (node (lf 8389107771) (lf 918836589034422300) (lf 8389107771) (lf 8389107771)) (node (lf 1892515) (lf 93464864194602) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 16375513180) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 112163608395811) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490512069) (lf 1135024762163740718) (lf 13490512069) (lf 13490512069)) (node (lf 16040943819) (lf 1062977062656868447) (lf 16040943819) (lf 16040943819)) (node (lf 3408193) (lf 114362363379780) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 8707908153360427843666) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 963883583041880142) (lf 1269911) (lf 1269911)) (node (lf 12175328519692063694914) (lf 8043681235024925491252) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 909415) (lf 111059801817096) (lf 909415) (lf 909415))) (node (node (lf 1812045835) (lf 3506553) (lf 1812045835) (lf 1812045835)) (node (lf 61026049810471) (lf 112163608395792) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512453668972421186) (lf 981897982155374670) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130803) (lf 1098955282677727244) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013723795) (lf 963859940656201752) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 9298059816646293913624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331803290) (lf 12819251250) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 139105000128748) (lf 115461069619256) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10268893321) (lf 837768497676632116) (lf 10268893321) (lf 10268893321)) (node (lf 1614019) (lf 8265123215508996046876) (lf 1614019) (lf 1614019)) (node (lf 1099008067021611204) (lf 6376095804) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3424537) (lf 882803388063383602) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (node (lf 6509830169) (lf 1135043458626453624) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 9298167918430513791028) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 882780298319200264) (lf 7852679219) (lf 7852679219))) (node (node (lf 1155085) (lf 107214463729699) (lf 1155085) (lf 1155085)) (node (lf 102816485367955) (lf 1135043453861691408) (lf 102816485367955) (lf 102816485367955)) (node (lf 1613973) (lf 9150593980134220103758) (lf 1613973) (lf 1613973)) (node (lf 1693419988264484920) (lf 7231952420594004721684) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 99516071190675) (lf 837759151358033948) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107974297) (lf 810733698323693596) (lf 101717107974297) (lf 101717107974297)) (node (lf 778319) (lf 1704127) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 13960249412) (lf 2056383) (lf 2056383))) (node (node (lf 6107127827) (lf 1116991671687995444) (lf 6107127827) (lf 6107127827)) (node (lf 1630279) (lf 837769590141796398) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 122608834805830) (lf 15503777959) (lf 15503777959)) (node (lf 3227943) (lf 114361558073400) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1543577607) (lf 3539297) (lf 1543577607) (lf 1543577607)) (node (lf 56628540203047) (lf 819740897712504848) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062963875027648652) (lf 9150566945342316298294) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 68727597867061) (lf 945830694713180168) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1140973579) (lf 102265520603152) (lf 1140973579) (lf 1140973579)) (node (lf 64325524299827) (lf 927825091356901400) (lf 64325524299827) (lf 64325524299827)) (node (lf 1761433) (lf 891817738707189768) (lf 1761433) (lf 1761433)) (node (lf 8389615707) (lf 101166210285606) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237015) (lf 1116999920441557020) (lf 1237015) (lf 1237015)) (node (lf 11585104750433446281242) (lf 7896017197248293535772) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 942183) (lf 16375513183) (lf 942183) (lf 942183)) (node (lf 3260675) (lf 134153975529546) (lf 3260675) (lf 3260675))) (node (node (lf 33537051025429) (lf 1135007172595253302) (lf 33537051025429) (lf 33537051025429)) (node (lf 8486466157489772093634) (lf 1135017065582231598) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449976939) (lf 115455097012306) (lf 7449976939) (lf 7449976939)) (node (lf 3424565) (lf 115462680231996) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13745036271623) (lf 3375473) (lf 13745036271623) (lf 13745036271623)) (node (lf 1908873) (lf 136347495284752) (lf 1908873) (lf 1908873)) (node (lf 8781650092566125297806) (lf 963882483865796680) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905641205941) (lf 115458116829196) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1224996691971784716) (lf 878287699444989976) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1499191) (lf 7379517368183718068248) (lf 1499191) (lf 1499191)) (node (lf 1117015867253129368) (lf 14966489108) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 68727732084845) (lf 115460130095146) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429905047) (lf 119857706909742) (lf 14429905047) (lf 14429905047)) (node (lf 4094074909) (lf 918844285615931420) (lf 4094074909) (lf 4094074909)) (node (lf 1990851) (lf 891817741525762098) (lf 1990851) (lf 1990851)) (node (lf 3260685) (lf 828753594928267302) (lf 3260685) (lf 3260685))) (node (node (lf 87971467575444) (lf 963880284506996808) (lf 87971467575444) (lf 87971467575444)) (node (lf 114912455614601) (lf 1117015860944044078) (lf 114912455614601) (lf 114912455614601)) (node (lf 15772246187) (lf 936825697433911304) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 8560199086184591867974) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 9003074085033454960744) (lf 1335429)) (node (lf 1237135) (lf 981902379597906006) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 963882482523619380) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 127552476479496) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885902347) (lf 3391869) (lf 2885902347) (lf 2885902347)) (node (lf 1360147563759845390) (lf 117661435084816) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 14698602707) (lf 1008923977966157910) (lf 14698602707) (lf 14698602707)) (node (lf 16577880247) (lf 9932603412) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161436819) (lf 1008913529116033048) (lf 14161436819) (lf 14161436819)) (node (lf 1515577) (lf 1117004867975446552) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 1564732) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007711) (lf 134152767569976) (lf 1007711) (lf 1007711))) (node (node (lf 10268876937) (lf 900827139937992756) (lf 10268876937) (lf 10268876937)) (node (lf 1613893) (lf 9298167905236374257692) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 891820491177246788) (lf 7047274567) (lf 7047274567)) (node (lf 3244315) (lf 114361557811256) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 1409392645) (lf 1409392645)) (node (lf 10805813401) (lf 819738698689216528) (lf 10805813401) (lf 10805813401)) (node (lf 130305886871749) (lf 9150422830154240180278) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577896691) (lf 1044909887320457224) (lf 16577896691) (lf 16577896691))) (node (node (lf 1206973497100812292) (lf 83565232717840) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 133603213631667) (lf 6862891440528599253016) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 9150593986731289870426) (lf 1761367) (lf 1761367)) (node (lf 16712130793) (lf 909808493555843092) (lf 16712130793) (lf 16712130793))) (node (node (lf 12147925139) (lf 112160655302684) (lf 12147925139) (lf 12147925139)) (node (lf 136901614297241) (lf 112160655392796) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827023) (lf 14093639762) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 129755526299716) (lf 1958111) (lf 1958111))) (node (node (lf 10537361555) (lf 1135006070465912884) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821735768226848834) (lf 1135007169977434158) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274569) (lf 122609506795594) (lf 7047274569) (lf 7047274569)) (node (lf 3162411) (lf 1062950674377703480) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79187223900077411688054791) (lf 3260771) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 12282290311) (lf 963856087935844368) (lf 12282290311) (lf 12282290311)) (node (lf 61028197523471) (lf 918844287629197370) (lf 61028197523471) (lf 61028197523471)) (node (lf 13724918087124272316468) (lf 81373255860236) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3154239499) (lf 13691805712) (lf 3154239499) (lf 3154239499)) (node (lf 64325255864341) (lf 1116976278525034520) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711868617) (lf 945830694914506760) (lf 16711868617) (lf 16711868617)) (node (lf 8255135803) (lf 13960003622) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838675991) (lf 100066497314862) (lf 5838675991) (lf 5838675991)) (node (lf 138001260109979) (lf 9297969746852769595420) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 114360350138406) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 15839395948) (lf 3326211) (lf 3326211))) (node (node (lf 33537050976269) (lf 927843788759089210) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489704943750) (lf 136353133035566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960523) (lf 1062964968028889170) (lf 7449960523) (lf 7449960523)) (node (lf 3178809) (lf 134154378182716) (lf 3178809) (lf 3178809)))) (node (node (node (lf 40133852209157) (lf 3506545) (lf 40133852209157) (lf 40133852209157)) (node (lf 58827831894059) (lf 900818886352863248) (lf 58827831894059) (lf 58827831894059)) (node (lf 123709085573325) (lf 1135019269706186824) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980549813) (lf 134149814779916) (lf 16980549813) (lf 16980549813))) (node (node (lf 1543675923) (lf 810737553325326360) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508503) (lf 8043600154838469885976) (lf 65424767508503) (lf 65424767508503)) (node (lf 67626206978123) (lf 891817739512496148) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329366077) (lf 107764085456946) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31337759301641) (lf 123151745310766) (lf 31337759301641) (lf 31337759301641)) (node (lf 11658900734477227950108) (lf 9150485866255372320796) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7315726437) (lf 1004410481391730744) (lf 7315726437) (lf 7315726437)) (node (lf 3440913) (lf 7305793449980110340134) (lf 3440913) (lf 3440913))) (node (node (lf 270363) (lf 1135017065582231587) (lf 270363) (lf 270363)) (node (lf 14027399365) (lf 7379517383576880857140) (lf 14027399365) (lf 14027399365)) (node (lf 8389501029) (lf 7231790284410349322248) (lf 8389501029) (lf 8389501029)) (node (lf 3227973) (lf 8707809067571555745862) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335431) (lf 3539279) (lf 1335431) (lf 1335431)) (node (lf 8191210140627507527822) (lf 1135024764781297750) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314784459) (lf 1135019268364009524) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449976937) (lf 765686709618032648) (lf 7449976937) (lf 7449976937))) (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (node (lf 32439150206995) (lf 138552156323856) (lf 32439150206995) (lf 32439150206995)) (node (lf 14698569875) (lf 1117012568046501978) (lf 14698569875) (lf 14698569875)) (node (lf 9150697582724241866934) (lf 13959856148) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29139004497941) (lf 89620667023388) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639543) (lf 9150512885654113337368) (lf 8120639543) (lf 8120639543)) (node (lf 12839492374438441861148) (lf 13154115652) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105595) (lf 1703996) (lf 2105595) (lf 2105595))) (node (node (lf 12416393353) (lf 963877534721294388) (lf 12416393353) (lf 12416393353)) (node (lf 11953940559313576148996) (lf 900818886352863278) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927463) (lf 1062957271447494724) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 7305793459875714990136) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3342685) (lf 10000343173) (lf 10000343173)) (node (lf 1335331) (lf 927825091356721168) (lf 1335331) (lf 1335331)) (node (lf 114912724033677) (lf 9150485880549023481910) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880243) (lf 936857583271591944) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246859) (lf 89620666875920) (lf 10537246859) (lf 10537246859)) (node (lf 8929043885775664726162) (lf 8264843990133075312664) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248573974) (lf 666607518017028104) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114361) (lf 7305793440084505690132) (lf 16712114361) (lf 16712114361))) (node (node (lf 99516071190661) (lf 927831143905607708) (lf 99516071190661) (lf 99516071190661)) (node (lf 1116994424628740248) (lf 1008892084880785436) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 193520556818464) (lf 1826908) (lf 193520556818464) (lf 193520556818464)) (node (lf 17249050849) (lf 13288308806) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550627475) (lf 900827140072210486) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821735768159698950) (lf 1116994970222805038) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196222757368004680) (lf 122609103241290) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359023) (lf 909834881834975292) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355786375) (lf 3211625) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981061849222) (lf 1134992876326060048) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405666967755) (lf 1008918479200059450) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712114419) (lf 93467883945996) (lf 16712114419) (lf 16712114419))) (node (node (lf 5301985295) (lf 119857706909712) (lf 5301985295) (lf 5301985295)) (node (lf 134702591025331) (lf 7379508360984463310872) (lf 134702591025331) (lf 134702591025331)) (node (lf 2040033) (lf 1044909887320743944) (lf 2040033) (lf 2040033)) (node (lf 16980598971) (lf 134151559610406) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838921751) (lf 109962102112302) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998013082) (lf 7896026204447548293148) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876131) (lf 122606687322150) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 129756465823826) (lf 3178761) (lf 3178761))) (node (node (lf 85835946946058649289785356) (lf 1008913531397734458) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729259986953) (lf 1117005965339246638) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 127556167467100) (lf 16040960235) (lf 16040960235)) (node (lf 3309885) (lf 1099005860212703292) (lf 3309885) (lf 3309885)))) (node (node (node (lf 10268778631) (lf 3228021) (lf 10268778631) (lf 10268778631)) (node (lf 15772115115) (lf 1116991671687872528) (lf 15772115115) (lf 15772115115)) (node (lf 1008921229322191048) (lf 9150548940839411433544) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147507) (lf 114358605021196) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570224147) (lf 878301993096364056) (lf 5570224147) (lf 5570224147)) (node (lf 11437512781245968695318) (lf 918836588765986840) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 67626072694811) (lf 1044916484390510612) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020088513050675216444) (lf 11946131506) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 84626873552489231146975240) (lf 136347495456814) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 175925887434784) (lf 1008918477186793500) (lf 175925887434784) (lf 175925887434784)) (node (lf 7315693637) (lf 1004418177973239864) (lf 7315693637) (lf 7315693637)) (node (lf 3391763) (lf 936849888971784234) (lf 3391763) (lf 3391763))) (node (node (lf 221199) (lf 117661435977814) (lf 221199) (lf 221199)) (node (lf 13490495625) (lf 7379535397975390371892) (lf 13490495625) (lf 13490495625)) (node (lf 15906726093) (lf 8559955857719852957704) (lf 15906726093) (lf 15906726093)) (node (lf 3162439) (lf 115462680313938) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p34741 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43161c990c4a18f0e4c86350cf8c8a433a855c3932155420e1c39082a103092c84050b1872642c284fc38f213d41ee1c7907aa15314cc854506d86f241b2239c53708e50eb61c783ac8a1314cc284442f872610ba214c3930851109e1c98426a077092c81d446d8a6e11b2235c53708d511c629b8470861f0dec187431386f60c4a18ac37b06290d861bc836086b70de41ad435986f20d6212fc24704bd0aee12582ba857f092c15f44a1872a12821eac39107a9131e29a84c6861b0dec186431186f60c42161c24b05850af612582bc8583092c160428384920a0a1e9c39107a50f3e1c883ce87a30e441e8442b872610aa216c3930859144629985108a1b14cc286450b8a66142a287c5330a1d40be1c9902e8a8b14c42a243d787220f5a885c337221507d612581f4a10b0dec8424813808a204a894c5850cf5449e423878f91161e3a3d0c7a10405449601d839ea24700ec07e912182521eec1cf511f81fa43f288ec5630cf520c642688308fa7222c3e9511ba22a195a88cc1bb03d5445e32b839f222b1fec441511381f643f2888c7891105443e0e2907287af01a42d783d6a21b092c36f86d905850e7e1c3839ea2170dec3498165062140a60e19028a213089c1b291078352078a882c229109e078c3cec7f10f39440e11a853aa2031b7c1ad453f8a5214fa6fec37b02ca0c326fac8471113222c4444df19bea37a66f881db03ba37a26f8cdfd03ae37c26facdf51bda076471a50ff8e421ca438350fd870e00ec09387bb073d43e687c894ea1f706e405f81ea8a7714a429d90a5070143e61b289e2a1ef0e4c2f7857286bb0de41ae50f5840a083c0d050f3a1e208dc10781ee8b5b16b42d4873a854b091415250f1846e0682877c6df06b931865c0836518c1419e2ea824321251d9e42087668f7f419c3df50ed81a60a5a2cdc59b0c620bec2aa82550eb2216a1afc37906bd43ae1bc86df06bd43a60dd81f0a1cf193c37f50e58af616fa871c243012209ea5fec3e10af60e7a575c42d085e117c2274adba0722b6c18e832917f92b6e81c8aeb063e2b6a870c0390741437e1bc86390c760d6a86ec243013209ea1d0c57f07411d1e2bf85d5070e090c04880390e8d1fee42087fa8f1321043c450db870e076484188950f771ff43c5c7e30f151ebe2b085630dd51de62c185a521691a2611985290c26034c1a088431092227c43a879f0f7e22743bc887321b20a5c07780f10c4a189c139859900a2024401885d50aee09ec3de87bb108222143a988550f5e003c2aa825502b21a24101871d03461b241af50d98c26034c14a50d78a5214f2388c0c9017e1c44030802c873b0e1c2bf839ca12b15f484a50d58f8e1e02869d0b50e7a1cea3e3c8930f8d43462b9865d0c11433e08b84a0a19b1d843fa50cb806a0e72864c02d20820ae418850c7814210a2862c1bd037210a2861c7e52183227c3df50bf8a5214f40f090bd908a42ee44c8798a173189c85bd067102d42d636d86d90ae542ce2f3861ca163028421550af8dba1c32856c6130c4d42ae050842ca1531b8424e850ca14f14a411a90a30a7a42963f6884b909a212a851c2350705428636b81b3069d427e02383aca13b19a438541f58c8a045c15f41f383e608140fa50938aaa424c2fc489585a203ec0944761912a1d8284dc03d019542663f9839ea12f1ffc3f94399870e0e6284ac6f70bf1424e432889310a1424637a8658a11f0e1c1d0508da0922192845c39d211317e4843c7f710cf221443347b78dee19623a8c751110219623a3c27b0f6e1d1c3f983a0a10b1a740b78310901b203444987f2a107160401d83a0a103190c37482c0a0ff03f4094507d8452080c29d879f113e210a3c3c86d0f0d1ae640688930ed51ace35986b90e7541ee02283aca0f3076405e50778d5e41d63c9884d111d41ce36e850ca0e31adc360873aa0df174c2fc506d8dce0d6a831c5730c3a18e439d47b5800e00143da501d8212041c10f47ab8b7e418c3d5471183ce07a405f821f020e4072387c70f0e3e1c4280ec247019600b40f381e9203940d612582e120691ed631782a488df14dc23747598eb21ed2835c7b3100b210440250698e3a189c44e9067913e21ba832c89310191ffe3a387fea0c7224c42e5061888610fc7ab505f8baa174c775505d91261eda82dc6f50bf1416637d85f8a0a3175482848278ea2209a82bc5970775217e2df874b8e96217a409c587102520063a58800a0ab0a147765053901e2214412505190ca17e2827c5f9209b203444988648f5b22543d64813871e0fe421f83ac8eab1d54409504b9cce161c739504991261eaa3ebc7ab11261f5a3e4c7c9208f22143dd50459092410e43a877882d305a40b6802ca08305ac0b3802c82c3058c0b0802ca07f1b740de850ca07b034c078503b85ba042c15f5039864a0c641918afaa06f0f5423a83d6a06b042c31d82bea067081c10781f0a06306ec15b8358a05f06e40de842ca05b15e43538652a04b082410881f0a047091c2b182b704bd40868109025204540ae7868f1f058e3bf2812d0251e5140a6393871f04fa0d7a810d02105aa0b1c78250278e4e1c7c0dd835ca04b0b2c77a50239e0e408678b82cf1de5407e191832512354076032821e87370e1c1cd501ba03640740188e56a03b37cc80dc033006e37aa80cc23506fd) (ReplayFast.packedGroup 6 0xe40819056a2870e040f2908d8f361fb25aad1b122860a145aa4bab81aa03ba5aac0af186229fc5aa8225136226b45d580d3235e40c430991770eea410c3bd836521821fac43b8c0721b243b41c1862721d6175412683170b6615dc2cc81a3038e06fc0e18271185200f4295802d0eb6012c17985f9211a09528a1cc1d236230c43038c1322861c3a8d8cb55236202bc8ed51b194fe08948d987ed0ef646c28edc373182639fc60e8fd103b23ae48ec9171175547667e885f30dea113c2598fd6a3af1cfc8b251d5856a00b28e5c1b7037200b28e2c155030d304e6098c1ca34b410c3cb50b7a16e1162609ca7f0462304a8c7d18f01e1304e8e28477234a03248e58c131861472e11c80c903e206e40de873f0c0e1c3c38686db085e472a8e9c1bb21d547460db813503dd449e29f91270311472e0f984b3089947168e28c2d14fe46945d582330396472c29f51cf84e60a2a8e6c7210e521c328e5c61310862124860904310b643648d788410c4a189c04885d5006215dc05d85f923931dcc43551c785060a2a8e2cc2d238729fc11989af13562eac29f884f0d121fbc60383670701470634a873aa37f185c22c51bd8c7e1cea8ddc617052944c6898844ca3731d543cc51b7807202ea8dac05f0119304e8d2823914fe304c1c090e906ce301a818c0d30c2640c28d9c373070146968d28c1ca36303bc0698baaa35f034c07751a5a34a2d528d6c51921ad469653f91a5044a304c1c0836506e6301c61891ab8c0e469e36f873f0e19469653f8c2d044a26bc4d591a9186246941b291a7180d46a61b9917ca34f2eac06986892256077428a80ef18521dd40e390c121d609cc86c51a594fe30b41129198a3471c048d0c8590fcd04b609c812d0059467e41784bea33b01e40784c138fd6216c3f6881d0ef6304a8cdc6dd037a456a89dd13b0c4946668c98380a32f17cc22651358a7e449c0c34c13982644d28cac40d08b1464e3f6884b0a7d46461089072a31f1e3c3bb518d80f203cc8c5d0450a7d46268608774a30f085c0d0518586fe460e89c8186a3034104189517f81be116a8bec2270a3214ea8bdc6e90a21451e0b28310984318448a34c1388f611dc6098c210c2245e606a845b07be189a8bbc0d322e545d602180caa2e70e048a680eea2e3184c8b7d15122db44f4312479d8f3a226a8b5c165062545a61e18572a2cf055c0c35165847215128b1c61108b145862d783d4a2bf06ac28b915d8d9e140a8adc4190a1d456611b813d03d9455e20e80aca2ab10648a9c1c70dd2143a8a8c2270701453e1d1844ea29b1dec3f646018c0219cc38350bda17a07928a5c7450f02049a8a4c84b0f85451e06a8458a28b410c0785143895a113a8a0c85b0c4d44fe30883b108b544f63f78878a277436c29f51398f261fb289bc3b107c544d607880d5184211dc60e5133a1ae436e4258876a1a31df407850cb8c2e0a5a864c0f10efa189a85fc8270ff142763678500a13321644225091a256422e82280f0a0fb1fec3cc50798eb6210a82dc05900b6087a82bc7530f3140de1018852a06303bc312877d8efa21e25fec581222d2bae06a80f0834f069c3a248a790b61892452c1170c8a0b02344c3790d111c4602187109147160484c48a187262baa44fc37b219122762c490d0913314a483e4897870e422a2cdc2410b35225611490be912700dc83c488b8afa4242442c57d20b5220601a8bfc8ef3091c3bc43a1870e0e8243ac387219521ce01d90da90db0e2482b486380762252426c73d213909ee121827a84f3090c13c44178716105a420c231207920de1bd9030876f0e241db43bd87120ef212ac24104a9094e120825288270e2c20942a7848a0a9a3f8c391206d124e1c6849287730e241dc43bb87120eea1dfc389077d123e1c6848e89230e3424845038a56140a22cc52f08b11dfe3f8877e8fdf1fc43f747c58fe21f123cac7f10f291df63f8877c84072134101479b909a1e6a40ec84d10391f8e42688368ef721343bd4793909a1e4a007c7e3001d1f863f187e08ee71f8c3b947698fc61da23e6c7e30f991d4e42087528ee321043b84829908220a23abc8750ead216e43a8872903721d440d47cf91161f3a417c88b105d202e445880a820b226408248599132225a41ac89910691f6e44c87da8f53227c3d4475b913e1d6a416c89f1059205e44f88168fb3227c3ec47d1913e1f4242bc86d110120f6436883c836b22140da483b910a20ea407c885101d1db6442876c8f47224c3d1474591261d12410c89310411c76451871c90ab229c38e4853914a1c72428c8a10e391ea644e871c8bbb218c2ee455590ae15523d3c8550aa91e9642985548f4721442aa479f90b615523ccc8590aa9080e3d382028f2f1e94101477f8f52080a3aec7a304051d6e3cf8202836b1e5c0da41058efe041202bc75b00ad1d5e3ae8056801f1d5c00747538ea6003a3a7c74f001d1d363a6800e8e931d2400747458e8a003a29ec2290a5214f442288990f3206a40f188970da21bfc421889f0fb20b441a75131885e10b4897c45d089d14062958500897b14b425e44bf8a5a12fa22dc52f08b510461c58410882b0e2c20a440f8716103a24ac38d0929443e299910ea25b08d486b510186f24402839c53320e543de12490f6a1df0de4877512b8466435a86ec5db21b9)) (q (ReplayFast.packedGroup 6 0x374c6cb83df1999374e95d83db07c2374a319c6331a81027e04f8282999b098c6664dd384c6333a319c6331b93098c6604633a576348c68e8cbd1a8e360c3198d289b0700d42cb83df00a60e2412285d3073e1fcc3fe87f50ffe1e8c3b48d828c6700d465e859707be014c1c482451b4a34242ea8dc510c21e642df86350c6618c430f885310620e7c3f987fd0ffe1da41de924d00f9371601a83df0ff60e7a6e0c4831b5713742404da586f236162f780ab0505360e3a5886d077a18d4319863100fa16fc3088d7da49a20c44294d738b2e0e246be43019a064aec18085750b0e16342c5837b0aae097c1bc85590036156c00e82c31a82348c1bc82831a12165c1c482431a9a351c6878d73095e17543d18ceb1a7621ec168888a9afb1ffc3d1886d0bb61754228842b1b8135ce317862d094635ca6bcd1dd0b7d33de2ea87a299a30994681460180220eb2180c60119ee13943008cf70c02340c95d83ff07ee087439c847109464af427184dd256a0c046684cf7875a01046604ce98f1204a2622c5db08252c4658b831d1891180668192bb0e72087458883f708e2180495e92b498871584215460196220fdc25184e5257a138c26e8d2906030dec6218b13193a327c622822f063e0c043e88600988737242798dc496232c4468192bb06f21ce410e820b04260dec84f907b075a004400984a3257a097c0f685610b4a10b42398d2919d2310c62b8bc3187231c45b78c6d02be06cc113861701be4b143e1829699d3082c10981ed1b5636946748cf589e62df2621c3b107be323c6e984f31bbd2c4668192bb0416084c58884e5213e41ec95e84cf09c207b464a8c6f192e09945bd8ce90a2a4afa588cd03257608641bd8735094612bc25684c718862c4418e826504c233d2674cce9258233da67acd831afa33d46bc8d8507be165c07e80530c5a0ef4249882710054b1629780df04054b0e18f8a36a58307646d552bf87be377a95ec72f0426128c28652bb86f64ae62d792b780d2097a95ac37b084e10a42b0801b04bd4ace2f190aaa5630234957c01b01954ab684681e2a557165c1db52a989824a9e02f83d4a54b02642ed8414a547024c05d52a186f20dec94fc1170c8a0b0a94ec5e30c111006200929b80820eb294cc58707fa41ea94bc44307594a5609391110cad4a4e31d82bca5230d94604528f812202ea946c5d521c54a2e1bd81990d7e0cfa5a3cb4706ce2d5a944c6a1067d4a1e1ef859700a60ef2942c7270e6a4a0e25686c6a5030f6c2cb90e4a4ff1fec847527d8b460f5293dcae70a262bb293cc37b24ef2fdc18e8adea4eb184c312527386e20dfa938c6d10f5147ee104821123f549be1b8836717fd49b61b3815f0d1a0a7418c82ff06fe1f443f25173846245ca935c7ef10a949a65a48c1506da2ffa8dec6432379499e2c6907aa4cb1a0c35451bf81be46fa900c23301aa480429f526380a200d403e90cd073549860ab822f24bf060c92ec78f108e14fa92dc1c70dd21432893c22f00f2449a92cc23b14fd495e8a68382a4ab06a4368834ea4a71a6c18a4bab84662eaa928c3a30969493e119853ea49b055c34184bc8fbb1f4c3ee524b853619241755249908e2124444885b0d5e1c643105247a08200b41558310a48b0abc1ae50bd845206ac28a90bd21ad0c0619081550d0a0c02921c16f098d49062898ac2a47f1a0c356523d836e07aa088c1150222087a91dc47308f948e60aa8157188544d61179134a46f08b41b8832306fd48d61bc81bb043d48ce0dd835ea38b01e48e252318372455e0709156a3db057c8f6522f81821074223522d858a47d4810522b86a2489c1c0522986a2489e3ed87e6a36346c41cf5225846a0e02911c1bb21dd488618c8a84a43f06640cb8270a43b08e4874521b846243648b4d0c10c031f941c145fb87461b7420c8c070c0214242228211093a17ec8b4846ca433411407747d582be1a3410187d505fd485e0988141005946968d280eea42b08cc8c580f0a42714a40ab9079a0f214fa903d20703820aea908c5890cf5483e0288254a41b01e40c3520783ea481c15e520b823e088c0f147018d9e1c02904cca30a322e02903c6430a19481639490810621480e01f808ca40311648ffc81b109147f606490e8a3f703240f551f9853a42828fbc29d069d47d608582baa133435c84c86fea3e703540698bdea3e30e541c9850aa3df06ec0f751ed8d1a0bfa8f4c01d0299467e20c91e89033467c40c481f8efe207a8f5c06d01e147a638f87230a1e08442374c678da21b3c63351e78f3a07928f2c78f0eb9478e028859920ad14f628c853ca3c31f643ad834f029e0a6c18851df8422143a8eec74b0f4946e622d84590b2e46e420a51db835a0d3a8ecc0b723ab1dcc3fe51c384f601443a987bca36316fc8c1c74b0fe9456e8c1838298631b9c616c27f06bd30a601f905b005930763c78c138fd20e0a603c6dd22b52d560de81f094ff1cfc2a249b184fa47524d7c82f108d26ae5aa89ab019230724d5cb55182626ac60e860703e61c3c259844e935b20d442249ab986229fc1188b55238630b460e8239182626c44d689af135607cc0f890e9034606f40db81b9180e30a41b386d1070239fc3f287e70fd61f6442c885b21420d440a391d9095e129c048802d0dfa18947e08fcf00961604317860d0c1e) (q (ReplayFast.packedGroup 6 0x9ac9688d4119820f8444090fd0fea05cc3a5833f0d4216fa2a5cd17059a03ec2a547b587ea347467082a5013e344c68787b51a2e0b3c9458d4c8f6b0fd468787b50c5e18d46c18d4c8f6b0fd468e8ce1054a344c04f837b04da35041358cc107c24b74968819925160cfc88b8d4c813f345c6898d0f058a1ed467582e31a9a160431787c71a12369404f8d470b9a21fa3e3cd1305c635343178581058a345c3e380050f9a196493f88828f8f0d0c31782a70f8e21ec32c87cd8df234ea3dac7b51a1d1e7e15387cd0f3d1f7e40287de999b1ab444887ef07051ed607d82c50f6a152497d47b59a2e0b1407d854b1a120d0c01d82a70f961e24979454b9b4a351c2bf908289572d741b28c32854b343c18082f119c21cbc109854b0a9215fc2c08d471a9a36946848ccd0f6a0ca46ed8ceb095634d408192f71a76143415292b30f9634a441490d589e612526edc0fb0076049c86a82a48f6b369468487b50686345a3dac37906f62fd43388c368a97343c2a58ccd19d61ed408184a71a691ed66758ddb25ba12c46a6830105e218bc3da87c710f6195c353826f1a81376e18082f1094e34d431a82a524fe1f2a2a5cd0f01f600ec164854b024e33a63c387f9211d152e01d830105e233840bd8cc1007a33a42a58d2e99d30c04025805f1a4616741378d4107b60e7c12a87598eb21ff22a5c40525e90fd61fa8d1d19c2152c1628ce91a9a0b846758ddb19d64bee8418d16a5eb05cc0bd808d1981420e01d908f0ffa1e2c9794ce999c233a49508d3507ea33842a582c51a3a4bd49608ceb21061edc68b5083a106220a97cc7450f014bde21d8d3b1a5202642ed84f3092a414c20a52f5a5ea33a2434d27f10d14bd62b4809f1a1217549508d350c5a0b1468b887f8dee196443f88672129152e950837906f60aec8fa82bd01ea18ec2a54c09a10621a643485f88a97353469a8d1d19d6345c604854b19d30a246a34c098e5e1c9c14487088a9700ec1bc82d90dee1edc604888306ca33a21fac3f50b0234721fad2a106f20dec68e8d4d0c760b0c15e82e101ea34d4675803b0af615fc2a4854b060209041bc837b0c760b0c15e801d058a345c6a08ce11a8e369468492f30f0220842498495096e13c495f8d2901321d1402880551982348c2d183f507a94bce09481db1a75420e3fd9082a5e3158c2ad85caa56300f49584ddb81ea376a977c52d09254bb62c185ca8f6f18b43db4ac7863e0ca4563409f86f2027a975c3e110e94ba602f9112a5cf1a9c32b52e5802a007404652c7802a008c06552bf88764aca6d2c3790bca027a681c5d51109334604984f3082918ce1ef92888603340c13183010c6633040188ce086034b1c319830125ba3692319ccd10c660c046d2cd1d087e34ba668d2bf19c2351c18086331a3a33446a08d032576348c6d28d090baa34bc21882130e5e143c04882430aee165c13182611982344c02983df25ca1d7c42e9289065216fa972c3890ffe1e8c3a283bd0c56123407a84b7094234d26d2ccd11a8215dc6d28d29012634ec68b81dd0df602ec8e4906ea5c7017488952e18ed6419420952bf8c660c0468e843d1a5d1dc63de8771251d18ce6688d410af6340c95d82630c660e7c3fa874b0ffa1da41308d231982344c94092890d4e05ec95f8d4ca5bf03f409343019a06099418052dd806a330296dc56905054b6635e85ca9bb703f41bc837b25420b0c31d8ddaa5af03ec07e8d0f254234d296ac035073e433403d51178d42445a969c7511005333e01a87fd0fea1da43a5807d06424392319c3db07c2333a180c3010c664b466a0857b1a3918ce18086331a054b3e3e9875ca59b158430452cb87b60e7a964c2ed25820b9a963c2631a054b061bc837b256b042c1615113807e065c202808ca0eb055c91f8dd3a0ea060a6e0d2750f7e43b2319cdd30c6634746a092bb1a460f6c1bd8dc119820174133825f1a26155c2b0911324f321843fd8398a2274a043538d4d0cee18226e0c59700a60f6c1c388810fe61ffc1dd84511b8234ba6e9cdc51a3a4ad46e984e71b8a347495a8dd30d7e371468e92b51ba61a8495d8d231a820f6c689927909d2098c6918d1d1a820f6c68992790b2e33042058053250221743ff83bb08a2120a6e9c37b1ba62b6c19f8d129ba7371495d8d231a3a35041ed8dd31a1e05cc88992bf896233aa95ad2bb1a4635041ed8dd31a1e0dec6a692b513561a9c689833f02e606648898ceaa56b1c9c39a82610d8d4a26029807ca0fb1a9c4d54ddf8ad219ea6e2c2c51ba6343c6e28d4d059e345a6e4c173251137161628dd31a1e3334689928b19d60b3468b4d83895634d2666c2c71a2d32f68ea928e8c67347431992bb199a348c65e8d469ae71d2c9404cbd9a8218bc1318cc1197a165c12283871b0634a46d28d090baa37143cc4ccd8c66350495d8d231a1e351c95083db0b2e0e1c1bc837b1a6a18b4666825f0ac2158c161802302160a0c6758d090076090c2ea907d073d33361ed838706f20dec025801b003a01741618cc10ad2220414187f31a12090c6b9463386f20dec3198d41199a343c6e4801d058618ec6a64dc99bbe343c6e48d1ca3bb014c0bd807c9b930de41bd825f0ac60b0c08580f5058a353467582df21fa344c0bd8dc89bbf343c6e9c37906f60af415d85631b2f007412f4ccda576) (ReplayFast.packedGroup 6 0x368c02883d71aa912ee30a80af0a62149c2ee8c7309c6328c3518d9b10a512e630a86d5007215ec84787f910ae154428986530d461ea442988431b3607ec29f415ba68e175c6e188a71a4200e46a2857b211e1fe442b87f310421ffc2a98551070e02bc298853500da065c0ad86d5163a368c1ed8cad0c2a359424584b909760ecc06c80910bba1e542898daf0ca5177630a844d0be617726cdc81d08b11e56298852718e62c542718ca30d4e06143ca88549acb15442a692f68767122c1d98744995b2c746d193391aaa366c0cb87250a6214d439984ef04ce1b1a58ec5350a6e4c4a0adc19700da00e42bd908f0ff220f442b87fd0ee61fcc41085310a6614dc2478495001a03d40ad8d65195a2c746dac22f24ba06026b2c197007e01b429885351aca36be35084ef1b3710146db45d7a68e175c6a84d81864e41d26b2c657058a05340e580b50a3a035490a45d78aa2229c69080391a8a15ec84787f3104213cc24a8101091e056c07a9065012610443fc883d10ae1ff43b985270bae00fc0cb8d650cae0b140a681cb016a147406a823320f135960cb85310a6a1a8427784051a65175e69080391a8a15ec84787f50e9614c429a85d7198a0f846c086a10d4e35942774d818a9a16fa2ebc8a71a4200e46a2857b211e1fcc41087f50e9615341ec85d70b7d35960cc8d148baf35143518551198a175c29385d910a620c442583d909e6024c29885330a6e123c24a800b02b6040425f8d650a7e03746564d6583aa03a498480b490fb217c43e474f87164d14081874e89f313e427b90369abf14d429b8d6507ae36d2086c5350a66043266ec10b0581229e45384a71ba1229e25788a709c602bc298853719ba12142234cdd8a6214dc23f8dca914f4d1c6a28de5269212bc6cd8579211e1fd43a585310a6a4d343538d81033213bc45384051b95229e2988535268e35146f29349095e366c2bc908f0fea1d2c9a686a71b020664277934b114e0fac6e548a79a8a4d1c6f285791abe36fc6cd908f19ba1ff43b487f30ffe02bc6d7840b00a6450c1de845309764b5403e931901d2060c22687910be6229a9a6cd451b364d2c6af85790b7d4d2e298853507b20f84277819719b94d2601c84af1b35357e29a85370b32165c6af83d71b5d177622c881d0bb94d1e2588ceea68b13cc1fa53438c76042c17082c0a683077405d533f8ffa1dcc05d533d807a023299dc6a911122142984d30900f54ce602a859d07754446316911120fd1d3e413874ea66f1d344079116a66b046c25a53339bea1aba998c80d07414cbe2e984f3081d1d463a887f8a65b306c5a5851518314cae1fd929aa65315a425053278a6614dc992c0ab0bde10ba22ac63b0581037625d84b908aa114c81b40d981b203743a251a1a3421bf2991c5350a66433a990c51516254c7e33b870aa223444432c531d86220c4c1568b2784b215ca128c251263a2c9428c8b26a63b145428b8b2aa63705240f753198a6214dc24151bb81be46ea98bc5350a6632542898c9aa62b433c25a531387e62af2988c229261f436c86b530d8f76048a985c0fd0c5a415a984c76d0ec54c1e308930384624c068a08382a5ff44ac86dd0db0c4d4bf63b6874ca28345043f552f5a3421bfa086c10d0941433e1ca90cea48314cc29b91618bc6109a55ec05f07a120ae341815706520e0c3f4878f105e22240c38785897e0f7c35747578dd2071c1af43b580d24582128cabd24822afa0e9c3330625015e020804725fe015c6f981d305b238220e9c041008e37cc07e862d075600bc00981d31c1e10b4278849510561e2c12841d38082011c6f9802f03a5094697a8e0880af0104023805701fa37ca02bd2ff0082015c2e6862d1c1e0944412880f19a23852128c041092a13cc70a41d3a5fa385202bc5cd0c5a0e9c0208047005e00441c685e30bde074c14d8df31c32380c07e857d04860244841930121c609e412880570f45094602088650ead015e1c688210e8a1254249815d01b609441da90a10fb6015a0e9c011002a00bc0238041074e4c0c2f785e30b9a18b46618df31c32380c70280fd0afa090c048930706924c0413c81d310ce1d5e4428e1483a703f4316838d104a1e143d3874d092641fc0ae80db04a20ed40e98756a60315842e6838d0f7a411c41487530f4e124c25b83b526014c1e15387c925194c0e98193059c0a0b446f95303858a17bc2f185690ac218b41c682c1057e0d046f98e191c0603f416b824301224a3470387bd060620a43a98e010926015425b930187aa383297fc0411c354bf604980fd03b213cc094878120ca208420a92fb8aa212523cbc7870edd1d5e3ab87968f9720a43e552f78926002c1de52f585b2075c83f52f38dba142296ec5e308554b462f7842ca567024c05b527f833a064410f52438dea146a88bc093222d450e2cb83df00a60eea88bc5d30825420e16c87b703ae220c3c4907ea09f16649074ddb8b2e0f7c2df46758e521c8433a87089b4b02a4055835e9b071a749214bf58ab2155c22e83d31123006c215487f8126174c82784128f9b09f40e183588f8f093c35647b5a3661d6c3f2454b844e450a1fac1030c6a1252152d2c510a5093e3f78890813f0fd46878d1d19c20a94689809f0f6a33ac68b82cd01f634741c3830106f20dec2a58d0906862e745fa824f04da)))) (q (q (ReplayFast.packedGroup 6 0x740724f87855242127c1cf8707c23e0a9d2c16f0629441688290d6a73b3a949ce8f6aa747014c943881f903e01ea9d0c6fd0e261ab29cfce870d4e3a229cec2d11e01206640c845aa73743547aa53998a320dcc9a85397865a0bb2310c22f0c414e5623d9164a72710148eb50d5a1aa3cba9c8c20f06294e3e0aa82fe8ec301ec3a4c7610e914e3634184bea71716f4310538987ae102a9c3c36f26ad4e16100845aa7070f841ef8f2aa703384479783e11ea91886310853ea6ff19e42c751e5a3ca060a30ac22d023e0dbc30a81849f731bec37b8fb88ddf1bbc3d4537d8b3a0efa9bdc16f06254de6119853f208a03aa8f3cfa11c520f747d24835844e1c061b9837e83f320d43f341898356479c3804185831207e40c252798fa60bfa872d27921c94dde581832918e94dd67b48e1907c23cda8c2c22d23094c1602d84c6a0ef1a1483b9176905b4c1470d474d9c2220b479741b5836a1d329b9c067098a0f529b8c64f0d594dbe3428155206d4db6117853ea6d73d641658efca6c33c249b08e06a6d33da47a183db1e6d4d9e3ac8d7aa6cb1d9c3de536388c601a41e9531380264c4a89bce1b07ba3d12416c3dd1e7520261d89137097e20b4404536187ba3c2a9afc7230e6219bc2e286c6a6bb00cc705534f845a4d3a9adc23526654d661149332a6af08d49a7535582160afa9a9d01d02994d4689690a520314d3e8c99018a69b137c2718484a697014496a53498222128299fc14305d94cce999853e817b1a1435740b9817a000c05c50cda19a21d26facdf50a7d4c9e44488708c43212442d8620a633193c1928f9ca627006c046530980be0f4a973c8870d591c46123871091470e1c45143f5871a0fd23a7c2450e9d1f5629687d4a42708bc909518d84564632450c5e71141227e2b7889e912f15fc44b51c58af24b9a329c57d0ca51ede16c87b6a10715f48414dc18c2637028bbc22b238944e611891768a7b0dac29e4ff38b3e44e271fcff31c7d421e0899086922308a44884dbf846636fa6bdc57b1af54bee01c908ea5ef15fc83751af846246ba29dc2330a7538ee0b58e3a83a705940e9525586da4952945c2e3251546ce11391b296ab08e45aa51ad845246b2870c38721c1370e23b8dc2a07f14cc81f52eb8b2e16647bc52978af64baa940c41d01c211b292ec59f0b421cea200c58708010bfe34282fea483125c90cc1bd0a19477616b8e1aa3ab15942ae85caa307019c1e85179841e081c0f651398bbe160c2b94fe98b4e0f4a7f1c063043d38ee12b83129c7338e471d8ff307be3fa271dce3f1c7538e67f18e3f1c713f8e7f98fe2a1ab0f6c79d4ff387c20f747f94e3f9c9a0f6c71f5087842a084c83cd1bd058141d611681829223145486b490f921e24442b94de5844e08c41168a309bbb0d8c1b28b529bb30d8c1b28b4e9ba3184406a87ed0fd61dec40e885b22f203c26e5c6190ae5370e20c919f0a8a0814104850f0e5611ba6dfc0d31b7748648954daf81aa184422d4da98452078a6d1c31f063a2ca26cdc84f0fde428a6bec2d11a2135ee1ed91249ad714d429985151929359629a8b7a9ab7144c58c4d5581fa43526a9c2df057d340e1318d0699ef18ec33d4cd399a612b46904cd399a609846834cd99a7e076c68d4cd389720f6c2bd85310a6e12c4677803b073e1ff43b48d151a66121420291dd1989333e27992fb19a132b601991dc991f0b6464744b98a6a14dc25c4c8f83b61be48884c798ec21e0a453c5350a6e35ec1eb8d52897714d429b84ba910314d429b8abc903f1da4403480d8b16011494b479f8b2e424a3cac2430aee33da3a3c3230dab060c30ad13906fd0fd608186350f3d036606c83f5248210cc69943f599de352c06c8d45264e343469f83f5095e34821fac5d5012215dc1c380390c2a35442538d3921c21d1c3f987fd0fee0d04410877310ce4d0c05d85f91a22145c1fa46a3a3064392329c6f50ca518561c38d03210e43822eec62d0cad175e011814c8aa7042c0a644f982060a9a27bd33f211d094e2cc805104a513d61f08cce897716642cb84b99a0e0f5c6934453a3aa0e7a1d9c19f09dd036606c8cee83ab2e0428a8ca282b72ddc28a8c8881b312bc45393471a42036469680391a8a15ec1c384a70a6a149c29b80930976377425c83e11102056c3f987fd0fea1ffc82490650ed21dcc3a584150826075427b83b31b520f5c6ad859900a2413c12992630b7e1a14309815509f10ece2cb805308a60ecc1de44bb80723344406908e897335142bd84a70a6214d466c8197163a423c6d487f50e96371c20284ef0d424a0206cc4a701b236ec2e985db1bb20a1c6b543b38b7e01f43518d7c82b700e42bd908f0ffa1dcc25d40d98aa2229c9a38d21007235142bd80af0a4e423c3f987fd0ffe20843b985d71b86056c66983e101b2125400680ff02020ecc30a81d5097212ee07380b68973207c22c41d58072075407480b4876714cc29b8c8f2286177463c40d987c200e42bd908f0fea1d2c3f990490ffe153429a85270a6e1b5427a80d92286368c1eb8d5500a2413c12992630b7e4b54342861302aa039c074903681b31b541f080390af6423c3f988210ffe1ff42a98387015e149c25c879509160ecc06c809109751e5629885351aca325c63e85dd9b460fac22343b38a6a14dc24583b3001e) (ReplayFast.packedGroup 6 0x535692788471092222442d86a929a71c6431354d18652428a30ac3230c29533e2f1842ea7ff0f3c9ff94cd8b561ceaa65d25d0b9552fe93794bea99318443098bc4a98f08c4a3f54c58c2651aaa61c2310701530609d81f2a95316f430994a924c952fe1b18c5ca97b08c46e88380a977184c14b87bf28d552e630b91bf22da0a5a9c2c6110b7a189c4388877105e4e12a5bc8890eed52d692b80eea92316f4a4854b382ca0682a58c26f04da06829c2c81d270952be30987a8a95b16f435754ab8c760b0aa48d4910c4d52a69938626a94f0f3c1ea806308dd5296303870ea94719a436354a18cd21c3aa4fc6770e1d48ae1308314a32719ac38747db846a464a3e0c6130f820a540fd81ff24551f063e090c10fb61f941a881f7070152768dd91bf22db20743e14cd399a63512095d16d06f904960958005024949160558d85248a00b2a4dcc8b06e62dd2a48d3270d511ede2be87b6a10700dc841548384fa52422f4c5e929054ebe34b93aea71f0c849c746458d3a19128bfc61722fd4ee637093b8a6f71a749bd40dd8a5e03722fdc4750bf54c1602f9304a93319dc1765497a1b614fa7f4c4631fd1525633b82eaa92720ec3fb549183860d7aa47c03b1d3d52361b28c5e8c47188c1c15133a2661892a45c677267d52268b68382a90f0aa4880548582960122a41c5a90c3952062d384630c39188e89e8622a8ff45b41c0482b845a20aa622c0991889443e88792dca8fb075c888547b8b023daa7d8c05100a63b527d0c57f0af63da27c1c62d17f938a67d08e2907c23ec270ecf831c3951e67198fd307c23f02a3bc31f15e542ce23390b29ef7014c0288f7a9ef3014c0288f78a8eb0ca458a5141a2824542a39c40304e1515e0a190f49ba70c846e94ab5956a515aa38c22d28df0ca41c1544ba8960e0a55ac329156951b629f85bd21b551ae2de8626a8a708d411689149b47368ca29832915f15066116822715712736a0c89cca8d306ac28a8da8a8cf0c7c1948af0a8330ca4a0c5193a326428aa32c14905d9518e11a9198a8c319ac363545f8c46517689e8380a63b0cb49e0931c964f0cb49e0816f26f64ebc593545b96c247b45c54abf846a08b41138abea8b351641b3837316d151666348365172d515e5b0831d1581515616182eaa8a7368c62849cd939a246a5b5d45306ce0dcc5b5545397320d946355451a8762f1aa27c58919ed37d66fa923e83fb0bfc0fe834ea89b193c91b944b849e1ac2a24c1ab2425511e02a8254a88b01e40c25443829207ca404c0790b7a1a0c0ab8808a88314b43419036a87f19941754a5186de0d8c528479d86ea1e72a1ec36706e62942a1dc64f04620c94939824f247d50e62ef8608a86f08d429f429984e60a62a1ac6030ae550c6a18943386460c94523543193560ca451a542f864a0c7c5cd542d86322ed2910d221064a0c7c5395221a44226aaa15c13b21e150a608d82e8a84f1cac39893e385524f8c1ae537d80aa4df2961d42706524b0aa13ca47063a2a12a12d42506e20dcc526542594be0dbc5405423840a1512a10c3c900d5507e2e99092a83b0f1403552af80224abaa0dc36b16c913e631784f8956b0c7c55a5419863e23fa4e6c31d13993abe1ed8eaea82f0aa43e654158cca0ab417354138e561c8c386541184fa02b2133c31104ce0c52a07c29d188d502ea058b83281b0d9c5b3540ba7320d946315209a412329aa04c36716c9501e824904ea80b18ec15f54039c76491aa00cc151822144c60753c98a5a4f229ffc5a7079d4ff600f801b0022095c820806aa7f71cac39186630e1130ee0ab81551875227e71d889ea03f407c4d5832911f52db61b1836f06e22db236ac1570da94fe6194832515bd4fde0a684b4a7eb0c9461f53f38b064efa9f8c57f25a94c661b89318a7d30dbc1b88b989ff32cbc1b98bac9fdb0dbc1b88b428e6f1ce439587370e464fa272ac5bd1caa3fe41ee8fec9143228422653ef813a026c10f53ed8022004c07253858d060ec49c284be897b122425e53eb853a47b29f4c5ad04bd4f9e11b813b067243cc0f7808500fe06dc0dc802d04960b929f2c2a921de4f8e10783108f0b0ca43c253e18356080a3cec6cf0a2e06ac3ce53df8a26306244cc515035622629eec8310fd94f6e18b830ea7b3093c80c53d784960c529eac81d0fd94d8e2d39362a7a70ec429f91ff22fd4f46113836f06fd4f3e2b185690c391e160ab8683045a0dcc1bf91850fd220bc44487848f3b078c3ce90e69ba705543428dd2a79b0c8c4d552798cf640823aed2790eb94f2e19492370f8f193c3e353c98d0649c29d6c22927590fd612283f4a78f127420c8508a78b010c0a653c383760aa41ae53c1848e092c18753ad86ea146432793ad21ad4efe2cf85ca9b97186c6e553bd85620d72322c16f0c8a360a9ddc3230da94ee624e92188dab08b436a53b78c9248fa322c64506294ed618c9386817b16f405e46d5823e0dbc36a53b38e461cc419d86610d8d4ec612583950c8a15ca9d7c2ad062102f618f80bc9fdf3d041ee8f349c7b38f47f783e11fc14eb6423884511122164356871321cd4eae06f881982be20629d4c40d237d4e86444885927414d3e194934ea743193c9d0481987621a3440c4fa59f4a0f6c7d0535f86764d7a7c3c32d1f0d4bf697e80ba9ba7374c35653a78046)) (q (ReplayFast.packedGroup 6 0x2124821811b03e602bca6888e9235e260206ec0dd02923ad2500d58b14023ade06481f29d6b07ccac580c91d4628062898a0081bb12c406e4931aa62426411788ee81bb14e41c88393072a24c475b8eb51d763af428c959711de47c4284822f0346083c10887290d921cac2638473128603744a04931926214e4ace8ea292630e4c1ca86e506ce0dcc49855d38c2251fa2a5c3730a950a9e31a82a693b71b4436789daaba3288c37289deab9f184c4bc508d86e6482c8469236a55b4ab4a6155cd844e06ac0f155cb8d9e1bfa913d22724a9572610a873a931b26346c1899eab8f137c4d447c98d260c3a153c10306860a9c3e490dcab8b1d441cc55c383760d62addc76b20ca33425b6d5bb12a92d1e5a38b6cab83008400c808cab7f137c33d55bda1021422addc0d311915556154830f061a1ca4aaa49658c262592adcc613130156de866807ca88f13cc952459d8b3a511aadac9d11b062882ad0c5190a265682ad9c0d32b6308cc07755af815e03ba6ddc2331b7556b61199132ab3b565cace8950ab57244c3728902ab530e441ca815502ae569e4e595a59b06286aad1c8cd1b062372ad0c8c12b162382aced59d1459567e4968d831285567628a8a26ab370e4c1ca92f2ab33184489d5597ab2e145c28c8a22ab2f252c2898946ab2b052425a559385520b9a728c4f31ca15646107820703dd563e08d94dcab1b0324226558b837a47c2ac4c72b08e5561e1549542ab0b489c850507388aa22940899072a52306dc09981ee968f0dcc5a34b6d968e2db49485583ab063aa41678e92ab070b3416c8f04a5bb117496e5581aafa0c4aabfc4c1096955f62d5869d254d50460e19410aaf708a428a9104a9471cf4a515579815210ba1e9c43107a519063208f38aaef177c2f0873aaaeb18142ff8572aae71c7c32355718cde163a6efc5591bbd55be7d08f370aee3cd2ab6c039073d55ae75282cd1e0155a62bf8398aacf073c07c8128a24300ec89053a581aa44fc8fcd1ff249d1f7634e93a48d470f8435192968ee31dc4946436b86d60a748fc87dd23d92fd622e938287a72fd422e83ad0022004c62183d2aacb0fe424353e18f120492826c0d5044e14bc1c193070fda4f8482643378d260cda826c7eb10b61fb440e877b0462536c30880d50aee116407785d3016217e482694eaa95b1a0ca5652cf82aa4b3c9c7556386ca4542ab0c31d2911062628b8188968f2db45a3555f8e5e1c9c385534181264d02aaec5830c1146563f6881d0c2203548ca80d50fda1fac3bd885b01de536c05785f30895556e14e8f8aa38314d48e05559a37a0b0a94ac55b0c11127e29e89aa838318b407e929481e7070424f850a81db03b40fd80f2a9a71fa43f5888910b6534c357555782aa1dfaaaac20f06b9152e0d585170a9526b606a91728a07435c4d68502a4530d948a881a92451554e1f58472a77b1b8c9de41fd86d607f2aa8c28903e1436e309890ba1b6493a484c90b121200b2aa7d54f279a2c5aaa7c32506522b820c2c185045a3072aa6c5e3085920663088818aa9717042e28572aa931ca41ae554784920a2aa67c447299e113aa3dc57b28f515b62b6855f0c1155162b085590b95550e349831085570aac186514b848201440bd914aaa8300dc0eb80baaa7f08b41188a44aa7b0ca4a9dc2352a5d4eae30b93aaaa7317542fc51c5873244548e25537848602443a247978f2e049a8ecd1d910e94e86192837f0fd24e843f355358c5a1252a99c58b2539541e21c950683fb0c6c14e86850da207f4443937083fb1f443ec81fcaa6314641149098aa5f493c8528382aa5b06f4a95c23903dd54a606991a48cdb19b432f8572aa4f168c1e7551d838a5472355c6ab0df92bde194831f15ed54968ef84709617047c58555238b121822a90c4190889547e0e386e906b91aae44d87ef0701093e12786aaaa230e4c2c49510aa3b07040165077864241daa8dc52d0a5632528d1d1a306fd5466846837ea3bf085c263517b88d611b439591de8dcb071c8bd46e18dc21b942b955178b024beaa8ad3bf0b96168c23855138bc2178c28455118bc615caa87c6dd2a1b1cfc38548299052220a954c3f32551542e297852b0132176c20b550985ae4712a78c40f29e2490aa83c0450195541641e94fcaa074194432906eaa030fcca7cc03f29f1228e95587ff114553fe1448ce2a9fb490c69e54fb8c5a14ac296848ea48714ac2949242a9f3065c046440f8a5e14ac2e9840ea55714bc29692aaa17f42fca7954f7899a172aa7ac1d90a3953ce295852d01fa1242208c41129e3419441c54efa0ba025c13d81ad0e8953b62c5843d075953ae2e9841489eb166402887f309ea412490749af8a7e26bc25f54b981be52e23aec0f901ee03ec3ae41d1844e184c06990ad10ee45043bd820303a246ba968c0ab25a14e0e03494ec9fdf53ac9c18feea9db16bc1e954eb9c2e382c1ed8e0c8c833a641688ef68c7b190431e873aa9d318e431b873aa78f1b849e350cb81be432aa34c37328d1539e2de946b0e321aba347c6910d1e15caa72c8410efa42b2a71c38304021fa4a70c78f2419537e118831d183a45daa6ecc1d030550d62fe9434a9b7184431252578462495a864c23101aa184486454d98d061aba19bc33722d5495e92b80f0a71b055c9c6520d84564832a6bc73d0e0d) (q (ReplayFast.packedGroup 6 0x25744aa84cf133e14b427089a9132226346cd89290a3208a451390d69b370e3c1ca813d0969289ea57884292bb03744ae88fa93230e4c1ca86d10d9e264437289a0931b0e441ca86830d0a26324aec0dd13560ca44ae89a91b36289a4aec0dd13560ca42b7855d0cf613742648997133e25743c9888f295925761c78395096a132408d895d133d289e896851327322684ac5892893b700ac1c78019072a072c9fb4985871e0e5425a84c9023628744aec15720e9251e2b7855d0ad615941c883950d061a144878d8311fd0626398847281bb03742708188927b4bd48d9418981ba062449e81430672251cad088e9214e440c18f8367119a2594468494782860ce44ae8529249e210c424884f20861fbc8d78841236602bc03690f523e253044a3495d93022314927884f0fb61fbc18f94c312b20d9c4ae896585520b924a1c61328d924f60c48a2f01ba13942678a2102860e3c1ca893d11da493c423888924ca250632484b4927b16f44fd48098c2e4f4a22cc31f0fb506260c4894b145a0dcc06e84e5145206244f985bd1296573c8a04189945a28a406e8143071e0e54ac58a230a561b3c25a84e50c9227cc07595cf0b7a4cea075c391072a1a0c34295a681bb037407581891296052422c95cf145a28a448b838f072a562c25a84cb1446192450d8a170d9e1a0c42888891d791166ae78a2d14520e3c1c8839513e616f4ac584b509de288c3248d830a561b3c99d8685139503ae26e818900420e3c00c839123aa02342648e4101d623bc49a88c11286202471c894108ee24f2075ce410042006404684c9130a47541c783952b1605244ed8a1708b212d4513864901d608b41c78391120e243471c85bd08ee259499d4e41899226140c4838f072a246c4a788e9029208ac25a80ebab1611641c883932a560844075860b08e6184c4b440ebab16276c50b864901d613f4513933b1c8216f44694e4181a616f44b044fd91d2034c4c040ebab16276ca9581a3142e13f40f980af144e246c4fa8a1d11d2055c03c875b0eea03aa513c021003202348ea856f0aba15ac2b283930d06243c46e89ef1ca2289a50bc52d0a56285a4edc6c90da21b3c4ed93c3054a27c44708a25139220c62de907689fb08e43d487e510de07bc0dd838106ce274ca3589e288b3008400c808d23aa14bc71e890713ea27bc46989f102ae1a0c30880d504561b3c42990371062207492684fd08b138f61c78391072a38f472883b11d76390472a80791c8623a272ac38f07220e5448d8e438b7a39542798ff49c830e441ca8e4309e6390275dc8e1122620245124e518ade15742b5838f0aca0e441ca890f143a237450b80790b7a394472a4e3d8ade15742b58565072627b41d8890f143a2374513c0790b7a391a4f6c38f07220e4c71e498583120e3c1ca8a2f12a2052425a864909ba13244fd8a210d0616f4354888d10b642b44c2418981ba0624516891d044628bc48e88ed142a0ca41c184dd0fd253844fd418981ba062448b8a2911ca24c4ae789ec94270ca441a49ed844656a41c88393072a27b451191f10a12068c10787290d92131ca208a1a93db088cad48391072a14ac36781ab04064dbc42989cb0d065692498c0d312f106261c7839309ba13240c489ed088e113423b85f3044e0dccae9893093db00ac01080270032282448489eb0f0a27fa0c4c1cb004e006406580af099213748ea818908ee0dcc49889ed1426289c3c289ad11a5289e4d688bc942726b447449ed935a2372498c90d141e27b43c28a128313008400c808d03960e3c1c88393088a38e42f9941911a60dcc0c489ad13e245ec4f642a587260e54ad540dd854a46a406e48b586da441a3b0c7ef2365122e1c883952b45037606e838f072a122caca88ee891703741c78395091656544a7448b89161e3c423936c891703741c78391072a122c6c183292b2a08bc1c783951286055c99a818289172734117838f072a12d408d8149030605544964457937e01e446642a5923a2854517822f116a037429c8529070a0e3c1c88395096a046c0a4895126da211c422878f105e42ec498845703c20a940c18181064200c44e889851b0628842778899249a0f6406b80d301b6122c3b04a1587220e540ab81552b690a96498839107260e5451391f10a12083c10887290d921cac263847314422854152898488af2544498936d108e20bc42185390a520e441c983952b3a47c4284820f04221ca4364872b098e11cc5108a150d064e3490984570f5124c60d181ab23e2289a06ec64901ba2474517936d108e22241948391072a1ab491f86852b69037606e86490a720e4c1ca89310a12567411a912d108e2114427888910b21fbc75d894f144a0dccae54ebb9d7623bc75a8ebd86521ab275dc3730e02572c194891294030e441ca89591b0625b24a3c94f1242251c75a86cf295d24c632485390d9228048f8959d12623aec1b988ee9d77192436489310a5208bc86b884306e61b244a78921295e3ad61c883950d061a14acf4a018e561b24394852907220e4c1ca81a3041e0844263847314021464477894f1242250c4a0822f054b055c34182a494030e443948395041e131c3648649126244b41b9884711de253c4a18889065248fa152c6170549037606e811b1402046c0158021004e00640f980c9121208bc86b884f0fde) (ReplayFast.packedGroup 6 0x8b405e875b108611e692795c688db093414b42918f260c8c18b839507261b941c88d83142e08b41488955133e266c0ab87d1034608443ad846d10861dd423c47d187220e546c1899f02ae0e4c3728a17017a1f4410b8749049a0e541c986e5134208b41c888450f86212c3bd8203035624a423c846b0e46493c8b289a8908b184c14b47d187220e4c239860b0e561f443e1829504e60d7a3e8c393072211b4425877b08f350dc42089a900f211e44cb4291817a0e441c99587042e211411682908f6b06ac3da4291817a25a415487c9049a561c10787d10a7e210c860829104e60d623c9c323063a0c5c3c68793019a0e441c980d301aa25544b48845a84e11ca3e8c4df14211e4e3c68317017a1a4c06683910726231446480df11b256249f1478d92b2034c46647498d260c4a366c0352b6d13f636686cb0f491166142923285ff1ca438542a58e9201f20f0c22d070503ae39884c681bb0c7c85140bd817a037451488e91302493c05e88e901ba28a407581e111660e1434440dd81ba03ac0f080bd23562822075c0bd01d6246c474822b13020a9451484dd13ea0e0403c87ed0ef62102152c0bd09fa02f4075891b01ba566c5128391072a4d5c4e6901f1b06254450e9449129d078605e80dd13c643e41b18951135503ae05e88e901ba138451484e513ea50dc424885b208608d42678a1d0dda4754adc93a50c4a189c27e85bb01e203bc43f806d07be27b205ec0bd099e0a940f080eb01ba0bfc19987db064a522c4cf42ff81d60a940f080bd099e11644e240bd8f1a0e441ca82ff1b060a940f089cd07220e546c1838f286e211c44487930c9212d408d87d111fe02f448347d1846a0e441ca8d8324be053c0aa84c7110e19f49ad47938d5a1ac434288868f1b132c17fc2a503c203ac2b7855d0ad60e3c2b28391121e0bfc277878d081616cc4b690db11b91e36117936d1092410c42d89ff071e0e4c23a88dd141e035407794db015e465a17fc2a505fe14f620284ee85ff03ac06e89ff071e0e4c3038444854b15ac2b280eb09c215742b784c9121e13744f785bd2b82037427084dd099227bc8ea959b0726237472880791c8d078607580dd1436133c48b8391072a360c4e5832102aa566c51188e5045607843c69177099627ca0f0c8e5126214ac3e8875b0f260bfc0d9829b2446277a075c0eb09c2078415284e513e50a9606e80eb09c207842de884512f226a4856887111120c94a5641e181d60374acd838f0726078447082a50c0e211422688c9015e032446082290356145485e88950a7a0b646fa42a591ae0786152924f108e222407581e107b213841c78391072a47542438e39032e12d447dc64911df16f493242a581ba0e3c1c98607089a02bc06e81e10c0e0a92422c38f072a19dc0a184b48f23192438742a5a49e21248218847111220bc11986830e1e03bc0768649040249941ef84be83c30374acd838f0726078446989f1046627ac303844d015e032449a870f0c9219dc6fa853d132d078627280eb81ba0a943c880eb11f6250448b959b122623bc4888845217608a428a81ab0cee0e3c1ca8909266a0782484c02b0042009c1c78019072602bc48e8908928312dc07589408f27252c47281ab12621d6a075c7910f261e3c3f480eb28dd1e4e06e879302ae19dc1c7839506524cd483a488f8af24b4c436479382ae1e4415280dd2b3600ac00c814d125226843c989a916da22623c9c38f072a12d426e8649132e52a44aa4791854a03744a888fb203e055c06e8951132226a426e89970f2248344644791932e1e443c9885b111e539a4c8c157071e0e541178df524be192499a4951871e0e5433b9594854b037416282a512a2245c80f8991046a37d432494a493230a940158021004e0064484498d8512257625881f292a30a9425b894181ba00ac0108027003213744a08908928f0a240f94941920e566c010838f00320e4404691d51c7a38e423b890c923b181c226453d9222211485d82290a2a06ac85e82d303c10a960ab83270d0608b41528c13064e1e3c444818305b21ab2152c22d064e0e3c1ca837f0e8e1fa408d888912821ab2075c2230456230206ec0eb01ba26e451782a5123a0c9c50a856f0aba19ec1c78395045a563c25a42a581ba03ac51789b9064a133c5108683071e0e4427084e5145a27ec11a9357286e37d4999836f108e0b6416789510fa647b409e89d106663abc75840eb92ba0a9426784e101d6251c29e8a250a2626161b89102928f50dc42787ef06e20c9480c453d87260e54372958b13c614f44a748878b7a26fa075ca29143603ac29695cf128e221c1929370928f0e4c1ca87a924e21b3cae842a5931a257406e856f0aba15ac2b2901f130a246c4a39371110e264448b84c9121e14b430987a924e20a924c8c94726e2223c42593ad11de562c4898513225926164c880dd12ba407c2b7855d0cf60dc491b87e90f1e276c4c2894e93b748dc3f488890c9e48fc500499181ba15bc2ae867b13b50a9636782a4931b26344c04985ab1626145128a290a264d424c6c98d13222572500c371071e0e441c983952796276c116867d1d6a4e842f984b502361d1c0a784c72b1a27fa4c8c8f327961a0c3428a00931b257426784e1131a2604327837112da25e49ec923e931b0c944c0495d8ade157406e867b1356))))) (q (q (q (ReplayFast.packedGroup 6 0x495419b87a110fe25d219bc2d11e51078e11387b50fce21643f6879b0fd21f4c1b08373048e06ac28b86cf0fa2439c84681e312fa23c4168833709b6255c8f6896a8e03260c13c891f06e6089c11f824b0f621c043f687eb0f36216c175811b0f2625d443f895b038e25bc28b95cc90ff0dcc11381a92212077c28b80af12c625bcaa38dc30be6536c4b347b1847e092c123831705d2050c4788329063a221c4be4279847e092c13c831706c20b9c4a94361848e0c8c192831911e225f419b895684f30d843f6884b0fd222244c182790542256c46187b1249e25d23d8c9530496091c26f897d03fa255c3ee896b295a13744af436193060a844ad836706f909e611f824b06c108fe11f898304f20dcc1b3891f0542256a13cc23f04f2260c324887f123e0a844ad87b10da21bf444d87ef06fa092c18b814905c9221e3e4895690ff08fc4c1864910fe25bc3b087d090ff08fc13c89830c92071c4ad86d110fe24f23b0c761113521fe0e3895b0da2089c28c897512c6370c338896712fa14bc308887f12ae1a1418f87a90fca1c0243fc24b048e1f744b586830f521f9441a8a13062e37f447842798ae2157c33d827909be25d23e8c5172b9509e64c1895306e2157c2b8867b0c92092c123823504f2247c150895b0da21ed43f487e70fa6216437f851312de258c06487d112ae20ce19a87c88fa306f48ac88f106464fac266896a8f6b0dc4125824706fe48dc18b831911e237f44ab42a184960924ae14279a352260a11fc8331186247c4b187b529861fb43bd879b04960924880895b0352089c45682470c0e551c05781df0fa2473447881d312ae45cc0768f270066092406780d11dca092c11f85d504f21ef43a982a11de920ce4b1881b8c0e0324aa347b584960924880895b06c61ed23e8c11f0f6b19dc4a947b1849217cc14580c912c50d860a482ea838f071c1b047a186e6146411488b528d236a44ad896f03460d823c9c5190452046c12487010fda1e6c45a946912b61d5c4b7478d8496092488046e986ca45c2372c23903d91ab634281550f1e1f4c4448183271e1ab408d924a8d1713041da46178d6a1aec39d45bb814245d22b7cc8b16ea145c641456baafa45aa2aec03b0ab9159634885b08abb4c341cf44bf86e22e0a246c5d5091700d444b446d9cfe3f440ec8eb886c3092c12486e906c1115e4cc89fd13aa283493689c0872b0e5471783df1f8d0e561ee83db1c6d0e466e88382871f01e492b4385845a5372148c581073d06b6273808c817b08cc8184019817a137c05e81ad0522139c48b95a913e60064472893100f208ac8c7920c83630f7c7cf41ad80321f6a013ce2707b638b2010c3dd07c23ea200cc0bd09ce06b41ec8021003202340d6838f07221d3401381ad07b20c5c47988bd0c260e14242890d03621f0c43b90cb0727189c12685b304e10e1605e845109be009c45e823111e6184c45581ad017a1a841c2838f07220e4c48b9199286e436c89d88490b6e16ec3449043120621048d783670d460f7c43f8fe084eb113424041b181aa02f426981ad004e15bc2ae856b0aca207489f84ed121d06be2398484835b009c148890709ce02f2013c0bd09c6009a039c61308d900ae39e9460804f06bc1c883950362360c013802b13a6234c4b089ef00e608ac069852d02ae1d6c3ba80f08057009c0d882ef004200640b9808d062e02f41c781ad0d7a09943e48e0b1c3615bc0d7802b05820b1405e86a107220e542c082750cae18b4709427590f64124700859d1c1906b61c8838f004200640b9808d1fdd01de420918921d9009e01388c500f22582013c027004200640b9808d00ee0e3c1c8817d84ca3fba082c72b0e1501de013824d02ee05f41c883950362360c0d789d311a627bc29680d30c260a5c3e1820300e706cc0d489f12b1624d2013c0bd004200640b9808d062e009c03c896104e216cc86d84df13e5009e2b781af005602f418b81b10f920b04162829b02ee05f40bd82ef004e15ac1418021003205cc046838f11a2122c45488d3118a01dc03982710b661af408281ad07ba3b4a0d6c3911da90416296838508ae09d41468617020a483c34584bf10661fbc3bf83450701041629680bd0d420e141c783910f661ec43a98857035a1e840828f2b1e8a12342c086568c2f184c2ce87b30c4e1d4c43b81ad0405115e1c7845707ba3b9a22bc3911dd106c60d7831d137a115c46689590f1a210411680bd0eea410c424924f1396134c4e2852d02ae1d6c0d981a91392562c49641af863a06bc46689590362272c14884570533493c82288408523138c05e41af864606bc46481af017a0e4c18b83912b0e085c148942708e62362148c0bd062e1e4c0d784df072a0e4c37288e1017a0aa43e4824d2b0e083c34993e511da231447285130c2e44b442190c105320d620d7c2910f260c8c18b81af017a0aa43e4824d2b0e053c116839507261b940d887b5249e210c86090cb12e2226423c89208f6b02f434993e52b0e053c1ca83930dca0e446c18a17144628b43da894b08f305244b241b189be02f20d7c955017a0e541c986e50722360c50b899f02ae26843e881af0362206c8dd87c3109611e240dc341017a206c42484789037185c45783852086206c44389a92402437442087bd00de01d43a94887817a13a489f89968fa3) (ReplayFast.packedGroup 6 0x9de13b8225051f0a3c1c042fb8e7e42ba147c59b03c509de1b2824b049205748808277051e26ec19682a0851f092c124815d22020a3c480831d03c6089417cc61305f90a3e27080dc84ef0d941b7898e81bb0a3c125824902ba440406e828b0c0e24e41b289d481bb092c124815d22020a3c3d8827703c60be41b2836f131e184c3d0828903ee03748c989e085f30a3c125824902ba44044978363124a078c30987b104ee1e8414481f701ba464c4a64277851e09dc125824902ba44040f182470f6214a411a82f9125e24ac1a386130a7e210c42787a90fde19f49ed90a285f3092c124815d22020a3c1b282f90c0e275217cc24b04920574880828f06ca0dbca4f898e851f0be4147815d03c609244e08607051602bc89c88ca851f09dc14781e30c4a0a34125824902ba44044ea8607051602bc8b988ce851f189413b8337046a092c77a81e3051a0a3c294834905f50cde19b81e32272238a19bc15d049202bc145860714090be619b8949140a092c12387dd143214b4113824902ba44044ee81a903c6181c47180d305f21fb4a6142f982ba092c1238203029e0be219bc24b04920574880833703461bf4303828b015e48943f6877b0ec224bc45f81b317562514603893e8ec3068c125824902ba44040d481ab119e27645d58c0713ad1bf6125824902ba44044ea81a912710cde0f18277066e0a34312c2471da10cde0ae83370c0e17cc49c917103c50cde294824b048e05748e6831503a6053ca29875b0fca489217cd1cd062909de17c82771292078c47190d92186558a13bc2f903c6092411a8277117e034c30990d90f8643043bd886f01de22ac312427786ca09da17cc24b0492057488081e3125e277411488cf01a6184c86c87c303ee212c3bd92252256077407742a18cee0b9a13bc2491dc9071e1d1952082bb078c0ae8317038e23ac309823105f9071e0ae81c7044e08c411688bf11720a841998339067a233c46588c703fa239a0e3c15d062e092c1248383038e1b2438a86d106b607dc46741c782ba0c5c1c187e50ae2157c0e38339067a0cdc33d827705f207dc46388e70d0a193c6ca87a884ef1f940f182770b37184c0fb41c782ba0c5c1c187e503c6071c13b861308af0c5c17e427783c6092c12388cb0c261f74456883311b6233c9e488e6838f057418b838304ee1fa417c82fd1172071c19d86ad11cd071e3f6879b066e231c46188cf038e0a8446f88bf06c3145c90542fd83ee0e0a17cc61303c509de0f1861304ed0a764dd883313c109de3f290c103fe078c14a824b0492068c1ac81f7119e0d9c1a48ef483ef1fac42d87ed0ef6078c1248625115646ba0aec8af053a23140f1824b048e092419b815d118e267411894c30a5a184c3f687e5218207dc0d182fd06b20c3c44a898e83ef078c46380d30496091c44d88990405057646288af066e0a741258247204222f432487c905f207dc1b081e3119622c44e180d30462530c30987ed0fca1f9c10190c110b2057486c90ed04ee1d8415089ba84ef1f6430986d1069e49c413b86fd0bee166a0fbc8c5048e092c45e87c9204219244578337053a09240fb81a307020d643f3885906c226ec36881a90dfa24ac2f9828b0192115a457c29d118a078c1258247049226d44758a1f117a034c118852d0f92273c18c815f07061fa43f687d304064fac0d1835913c90a76462824b048e09243ee82f9053a068c1ac88af136a273c4f28363118122be1258249118a091c3ee82f9053a068c1ac81f703c60cdc1c087e521820bf445e8361119626ec86c83491f160c8c26d88fc86c30c6478342fda182092c12481a306b2078c4638989131e436430986d106921ea487682f51f150be617c83371a310be6294824b136a28ac1b09020853b092c12387dd118a078c124829d136a23ac4e7861304620c641c187ed0fca0bf417c87a906c61b241ad89e4853b092c12387dd118a0cdc14e822723661fb43f290c11192226a17cc1e30496091c12483191f163dbc7be82f9051a080a44dc1e30496231c4c480d30c26080c14b82f905e63e2a14ec8c5066e092c12387dd03c60a7481088c713122494a61861305421f9417e9271131d0cde1b88336853b092c12387dd118a078c14e8925117e24ac44d80d304620c643f682031f160be47b7429d8c92092c12387dd04920a841b088cd0fca1f9c3ec885911a21bf42f9828b019222bc1a78999053a2702468c6c90d9e1b4492089d8919b4894a6188e29193133445e48c584960b9c25882e485fb1f9486087ed01a608c487682fd0405226ea6191b3117d1d864e7889b0ec224aa44dc92b13761f440e389c686a30d3c44d83509187092c14e8ef491830c64aad48bd8ae2092c2af82c524f10cde19b82a106e20dcc49248b386720b92419c24b048e20ca457c92f01922752456c24b048e09241ad83590e524e42455c5f3115302bc145489b84ee166a44cc14f0619225633e927086970e8c22642fb86960be417d9036910f2124036914490ff035492b47b59dfa3c341648e9e8f6325241b289dc8f43233c1b288be8f2708d4899439184620e42380c23107050d862b8855f2b7d0cde4da8367131d09e611895d2847f0d9ca6141e383c608fc387860712c5078e11f898304f2247c11383730e02254c3da87ed0fca1fac3cd87d910b6078c4b781c712b6)) (q (ReplayFast.packedGroup 6 0x18ac316810d1a7123b637c8d1a90c734846a8811b096a149c99187fd1a221e2c66c88628e5b06cc21f8d32842b083410a88ed19ca03640ec811b03da35440d9872d0e4a14cc69984a3087a10c44a287071a961bd45c948ed9aa2348467280d9023621cc25a888ba6463442426ca5f14b2144c52d46d7a8122de2293c57b0076423a27accc9252e35b223ec62f111511661f0926286d7351466984f5252d0d7602782a4845f08b447641d5846a1a0c3e341b383aa08bc39687250e1a14cc29b91610e1606cc298835d127e12c425284e508fa33ec6c58db71242371a1aec22f0e5a1c94386820d042a55420eac1b3045e1cb4392870b0c92252c298820d042a21341ae84b103de246c494893503a90d7629a8533192a250460c422f8366083410a8533125a4c5c0f7811b027a24e4117815724be14cc0d9892d041a08540f7813d1272252c191892a83671cb4298820d042a06cc62f835d126211640f8435d8e5a1c9410a90eb050e1c320d9c53117aa0d040d985311296306c2998c9d0a6e324410d87330906371c2798db72972109c214824d0ad2008c16089491ae106ce298932306ba317c4a58c1b0a6a325c4a683630366328c341836b0fca0df21b5c5310a66327436b85371922149c30887a883674c8c4a6853106ba317c4a58c1b0e5a06cc4268ca4836714c42998c9d036614dc6488535192e0dac623910b162a055c11692370fda4b145ea435d8e5a08541ae494d843614c43998317129a0c446518c47063a139c58a494d843614c43998317063e0c44623494b841a08544a5931b1261252e3968725263d252618a940e928b34b42798d38928319243348935193d24fe9908aba927b2a7c2898a988973014425c49399ab62c4a49ac22f064e37d2498c5310a6624be4968ca5193a145c5bf492d925a2e0c2898b7c925b145428c8ca0925714c429989019202307a494c5310a664cb2492ccef1afa3542490c1db19e9247e47f8c2e923b15e46a8491b9ad6359248cc3790a621cfc36f88bc922f0c9ca26491586e60d9c55b49138cde19842b9490f8bb656ec9a0490d81c2038c40d490985ae05ec0e049078b021bd43a883a092071d5c1614901a7be306a47fcb530a2e309a47ec24b048e0ccc6fe48f787aa38e2479c76b251d23c63a5904f05de237a476c1570e8d0d860d5836091d702bc89c48e9819245620e3c475038d239e2de94d48017034c00548358a2e20d2472d2a520ca4142471c7ed1096493a470c683064e4dc246fc5bf1b9201f246ec47b2329236e309930091b3019c7f148d7864a4c0a46ac7d103d9234e45681ec91a34afc21685eb0e19233e11b90f503d52336029905685a33ca41688ef49197038c01645fba33e17ea464c8b304fe19d42b94835835642740fc88348a0706ac1148502801708cc84840018002002c09348c781fa1252462c5670b4a168c035802c91871cc439186c6918308ac03c88bfa1a251aa45ec5a729991f1e19287c724e5006600c924491730064aba48b3803250d2458c0192a9519b600c866c8dc3006437048af80325472456c01923951a3e00c868e915700648c0489f80324c7244ec019164d226e00c89b0913300649fe48958032500a449c01927cd221e00c8dca90d700647f948338032491a096c0190259206e00c92168bf700642fd47d1803230a2388c0190e211de600c87788f63006486947a1803222723b7c01921691d8600c90628dfb00648204161803205820b4c01902d100b600c802c8ae700642b946d582ae44d2312c8930dea1dbc3b9885710d619642a888848b37092c12383310f9115c601c839a88af00e473843e5842657221e9c3730fa10cde36e870683c715c40f142f9846a54fa155c0a12a0d0a860b382aa853b10dca99428f87ca0f4a13bc229220907de19486d483c71a5c44f41df87be4e8a0aec329230900a6071941c803f00a446a8231003e0a3a014c0291036057206ed0c121d9007e0ae801f0496092488081e303be037400f81e30496091c1b188c70462184c0fb8383062e09dc4c488331bfa26aca3888f684ef0c7418f88f709da26aa06ec01f04ee0d8c4d280dd118d09de00f824b0492057488081e303bf233c4c782310c2607dc1c1832506320a7206ec23303c6184c0698249249e44ec42485f3208656bc145401f849605740f1801f01ba077c48c88e70456184c0fb8383062e0a8200fc3370496091c06e801f117208b419483830fd2222435688cb0fba0cb446d93b705cd007e06e802904920574118801f04ee54bc50280c90c0e0a2a13bc0dd003e08c419482771229007e014815d003e091c00b82f9062e09c49c9808c85f308c417c81e284ef09dc45c82fd86521f6a13bc1e30c26091c06981f721460c5c1388887249d077e0ae824b0cd60cec17340dd8052092c09d88b28053092c124815d220200a449780dd03be0d8c19b892483bf00a40ef88be81bb00a445f80dd03bf078c309823105f90376125824902ba4404014892f01ba0d8c49240dd805222fc06e826b118903760f186130462091c22b8270805309dc125824902ba440446781a90f42089cab187ed0f3600a406e811b03be02bc145860711a90376125949502b900a613b824b0492057488087a101ba231c2cd8e970052005c270814c8b37047c27088b88693047c74b433784da231217ec1f70701) (q (ReplayFast.packedGroup 6 0x2ed418e8ad693df27bc73f49f59a3a332c1f08d9093e708e4abf84ee93e313041e849ef9fa23f3475c89671f9d275634786c6872b0e544ea8fbc93db4e7c73d49e38b621dba015c9e30e5200aa4f5c69f123926e64dc8e8093cb093418087b1061624742b949e38cd6535a4f0c4cd0769277e10889dd841207ba4edc7290e3e1b1a4c1c9831d3d2766157802c93af16647b949d59f960f8471849d387c237b24e8c66705d9273e2c5843d253527367e48e3307ba3f0239dc68f0e75272e15882e69393110424049c79dca3c8c78e8ef51e42511c8299344938b00cc64749c3898a0f424e0cf2507c238224dfc43f20f526f60c7819b043d26ee16b8f2893731a9c74149b59ce61a9c73b49b1915a087a4d4c10b0059269622a82bd02ce25f24d0c76f0e0d267e1bc82af10fa00b24cec31f1355266e054821e933322bc2864997815a00b24c8c27f0be1263e37085089313043c0b8498385ae3d624c0c31d189525f63a483130b42172a4bcc6fb0df2402a4bad25b1b0925c618f8c3c92df53945f2496d8f620afa4b5c507085f17ac21749699eae3d4c37d8f1e92cf03f40ec803712621e0409448ed8c5a3552407c03722211e9e4529153219d15562be85d3071613cc31687a70aaa203c41388ec8f2f00dc3cb92b292c722bc21080ac92c3398c78881d91d29257e210850a92b714642898b7292b3070c4a7c1bf0059064e021818b032621f44a780cb03ce1d824abc0a908592556104918692a7038424242d185a23a5a2f2d0f70bca11224a8c49724b5253e00f887d008604b4065494d8e4a03647f4468b87d61a2a4a5c211218a40bc30c8470929315e49654945806e076483f49418b02449249fd2b9066a421249ac169028e45e244ac0a7043d10ae1968894885310ac21485eb0a19236610f88ad1255036606c88d8917b036445e48d581b2235230bc0d90c2d24ae06c9352923b0364abb491b81b241c246fc0d924fd229e06c95589117036483c488181b2532a43ec0d927dd218606c94e88fa303649ff47bb81b249723d8c0d923791e1e06c923482230364088476581b21f423b0c0d920b516b606c85ac8e230364388473b81b21ec2359c0d90d651cce06c87608e5b036480e472581b21cea10fc0d9043d195e0de91588c7b089c1b29519221114de06c863d269114d606c81e726a514ce2bc887d0cad073607c81cd0251036606c8d3e8a6306acabd44f5880613ba25dc62d0f2912e607d87ba88b30e2ca0f436ba6ce167210dc6f7112d083600891e883670c6451b410d807e022c2a940d9836612c40d9820d0a6e03640b98d450a6214d448e84af094e13bc1ec810d11be348469c8d510c5a4712086c10d1a2a03640b985310366083429a84ef07b212bc29b8d45123a12ec19385bf10c21fec1cc8d20836703640b981b3126a4c8c24485370e66043439286c711be351448d82e9043506ce06c8cef11be05ec25681b30642331458e8d210a6e351429387f51ae6349a0d9c4ad11be14dc6a28cd301b233bc0bd8d210a4e1fcc824859d1a4e2c7466240d9836614dc6a2810d1a2a34842568d510e5a222c67280d903b2542416b93e1110506ce0d985371a8a15ec22c803b198a4d1c1b588811a4e0f6c1cc911509e90dae29b8d450af60f641b5839888b314dc6a2857b0366423c3fc8857097233144408d2707b613d466984b108b113d60868d150a6e351439285310e6614cc3638d510d4e222c6428c890a2640b225cc3d90a6e35142bd908f036633141b5811b1a0611660868d150366331429b8d450af6423c3fa874b0ffa1e2c3f99049097616fc3538b1d1aa2349c252859d063611621b5c10d1a2a0f643fa874b0a6e35142bd84bb19de16fc353892a836714dc0d98cef1a8a043425784b91aee0f8494b803524c61ff41b588a6897314dc0d98cef095e351425d84b90d4e1a8c69044b98a6e06cc67784af096235146d083e1252e00d493187fd1abe0dae3b49288843726ac3538d50841b14dc08687250e6612c436341b38a6e04343928733023624fc1b581b3041a129436341b3821a34540d983a307b2046c49f836b264600cc03685371a8a086c3b287690f0e1ff427a80fb0592049a10dc03300fa32b425c420d8236083410d806d021a0684298853509dd0dae106821b00da04340d08537126a35fc1b584ad1b3124fe08d820d043601b408681a1091224d4086853719a624e61268270926b14dc08681b30e4a14c429a87330d8e49442774931a0ca208466748ff91fe14642898b508a6f14c429b8d3308061212495c4b11aa1237e0868d1488b334e496f8cee87674ca4217410d84c214c429a810d11be116435f83b288b3331468388df021a14c429a84ad0d7e13bc6908173125611646a2492b9a42341c662892b1a4e0f74931492b8a6a14dca93415b82b63212494c57b21c9237e46f810d05c60b14252892891bf09b46838d4503660e8c1ec826b097634842bd839912561ff43fa8cc505de1da43a5803500a2237a495c3990fe6501c662492983660e8c1ec8cef1a4234e466c892581fa1eee01d81290f760e6a490c289088d246e2998535124a433c69c48eda9d60034a9a488b8c5a18bc4458d3890c718bc483410d84da043210ac6590aa24252086cd45042a1cb44318cef123a12ec6a888ed021a34841c38285051234348338d4a821b) (ReplayFast.packedGroup 6 0x34e44d54e2581c65082686cf7d1a1906c67d181b11c4942d655c8b7505fa2dda851c701229a46ba84ec217198942368468b2986462ca284ccca3194a0be43e35091a8ea328a846c9ab06522ba2594c325165141e609a81e701b200b283bc4a7094a0bb40fa50718192453a65bc517196d419e01a8e0693b3520c4ec835aa0c7520c1ad82af06be00b4107905b842201aa82bd2c72789414633186730ae5410606280bf115540b643e80caa03f3bdc1658f38a03b386c1658e049feb3fd4065501984fe15ca805c2e7256a0bb2099c1330e213fd605082810be12eae37b9110922b24545d5836516011bae2f686ea9f974e0c7e54ff3821e0afa7f4c5a308e53f9e39287bb0c393f8e50983129f974dec1e791830b560c4a7e4c725117a1a7a63cca13061d196e08782c28cab196c2a48654824b31e40924137829604da7e0c517154d3ef6309913a9f53043c1604f9f8eae42aa7cac88708d527aea918df90996199c4f54c2f9cea075c7534c05980a0d9c6174c6386c60dc46314f9398ee0dcc5b74f8b98c60d945c14f7d86e20dbc5bc4ebf9d7e0f527b9c7572a993dbe93794bf18293ba648e955c9833240460c4ed5a82200b2613c6130c222ce225fc4bf16960dcc60f483596a6309c41a8c2e859f3ce41678ef69d8b3b9c1538f2c85a3560c16844bf86de12fa25cce651dea3a5c78c84b91e453b0e156943e9d7f1ebc45e4ebd8e0a1c0c5134ebbaa463ae63a1891c9d6b0f0c20d85729d67181ca4f4eb1915e1442757d23305851f2e39887ca9d0b155c88e4d2d85824f3c445410f821e34b2741c6fb1ecd38de0ed8e369cfb1c0c2d687a09cab1cd439386c68973076425c4e518fb63042723d1531149390ea02863b188f044c0878c4705793906924936c9c7b2bac3be94da9c6f1bec2914e3386465222718c73d0d8d28369e788608bcf179c5064e2d9bbe548a713c66d1185388e1678efc9c030ca49e64dff86f61a4c48e4df98aae4b326fbc73d13a9310e22e8c43261137d639e870a944f0dec5134ded9fa23a140eb8ec89bbb0d4c6e5d2db058517962b085590ad21792641c0391905371e6e38d849b934b44a8f8d849b8f547c992449d893a263a3a7c0910e9d36de10581ea9b53199ca8884469b43221c2384d9b8e521cac2d84d998b1610dc94d4d97942622aa6cacca706e62e026c5c569252935fe77b8e99059a3c6257ac19715e9140e28a85029ad708b46b54949807625220e6c0370399240e31d8902913b1a7444e4d218dc634826a9c63b1aa5257e0e2895e9943190c65049cf87f6273a6bec089010635de00f802c8b5b09342d64d73844a4ab26b8c033229535b601a91d89ad7184cab04d65848653ba3a3c22d0e8d1e4e30887929137092c44d4833a78220ca6afcbd9166e0db45dd4d5b8eae433a197c32f22d5260e4c18f0c8f3b088c3ce4d459a8a0dc41b98b529aa30b3c77f4d4b86224f0437e4d45972e0dbc6174d3f861a0c4c1258a1291574f044554d3986462c32699cc8d06522c3a624c31927e926766998c49133a2fe2624c32518924ed45c04d3399460c9460d4af99a662ba418c8af89a670c741918bfa98a749dc18c832315dd2cae595831d18a5126e2d085a309de05a4263849b11893246648821e9a5b044c10f4d27a8165162690c2b106b52da65b48ddd06de30125b4cddd16d107f66058c7518ae31dc0fe8c389a370abc1ac4d15a936322c2b791a286ff46841bf4a199432322a51bca3705d5316e1b28c5c893f32345bb849f18b5344605382829a1b2d241b98c149a0f0dcc5ad4d039c963f9c1f09004943f287c3924cfb86e24e82677cefd1ea23d1c77682a71e3d339627784a71b053366113838299a704cc0a2802c999f055c8ad413f80265532097c13f025e00b22d6c3010b59332e8bc81471989321e45e8a2c92b70f7c708456f8ade256c5bc8515190d3326457850a998b083c05686fc99430d5c08982c2993f0d7c0df896d06b532561bd86fd005a087c0898314992322bc4ab4a2585522892641c03b1cad317e34c85b098b351ecae24c4b8b164a6a623c379043d30f633494d69853112c1d649098066242260cd0a71835304e8818c10938703644e1821e8c030f3c1e885570c01301e25782ec97cb31cc63b8b6f0a32440c6394bb598ea193c63b4bab922a2b0a5c9c4c109412df603588ac96e71e2cab34b5196a22c3418f8aee96db190c1734b51863a0ca461f4b09961e2ae42a58b08964f1f6c6394b11a8ce2c4258eca13228d2c4e509831494b31b8c37388b0826f04dc01647cb8e52296227ccfad1f1a3eac7d98faf09f21f2c9a24af5841a444a54cc9bd262529ce7598fad1cf63eac4b38fae94b317c45094a37a53e12d2517c86124211e7608f879c9433316461e8a19182128b606c83d49457365c15f4a2989c6139419f4a2794261c92198c33112261b1a0b1c16300d528961979146944704640164a218bc21b8c2b94a1fa3821a642b94a1d8a322d2a50dca35063a29ca299c6a70a6528660fe8c88942f1b9c2b94a15942a3b0c6ff83dd1d89285650a83e107b637e250acdf707be3afa509c69b0d2e15ca508c68515e9283e265869e941b17ac3924a098ad21a7a502cf091e2620b61ed8f0a8c83190441683e12739280632186ea93a73a044e98e7c93ff388c7c983dd1f2927f605180e493f7)))) (q (q (ReplayFast.packedGroup 6 0x70e0e184df04da181c1e2848713c709ac18b9234878b138c0e1c60704d6007c0e189e30cee1c1476183c523ae29fc270820b099209b445e8e3918162c0c63a8b6f03ee31ba1e2cec30789463e09e81f296cb0d8c5b24ec393c61c1433b81c304d6007c272833f06f609b445e840a93c7070c303826b050e0a24130826d13c6475c26e8a7f09c21cfc17f8105040a081c10590eb11220cb47619479231e3d8c2de8c60a31f465c4184ec39e3e463c4184891867e0c5445288910969278e4f183c5878a0ce413681c304d60a24a219381216a33be78f8e6d03ba3d4a4f1c26d038609ac20583c5065a0a1c26582c50c0e007c77584a705ba44046778ec313c6443a1e2c26d038609ac18b83c50c0e48d69c08b26878b09b40e1826b050e0a2418b83d914520f143038f1f246a072c0f984a7221e397e7978e6d0072397a91acb690eae32f43ed836f16fd0f161bd840b09ca007c2f983c3078a22cc8f892349cbb51ec1cc87f30ffa41243b991b71ce637ac8278e5ca46b007c78f8b69206640940f9814711b20884909d213241547c615b91009b570b748f84d51a28e33746a84cbda65a3d4a528c47101c255324f1c3c31165070e2fe86070c06007c0e186770cc6278c270833f1d7a221c6d549e38cc619dc2438483197a28a2082c72302091ba63ed912c8387181c135826d03860f644f185430a821324385872b0e5e1b7c36e9235090248ec25a889113c60a24135826d0386150c2a0870b0e5e181c2709235067e1b7c8c385f304ba0c5c374919918c216f4a69870114a11ba66008b4b0dd22e8291dc53708ca3fba91ac9e30a821c2c36e86df0e56461c17f84c909c2070c1ec826d0c0e09ac1438289058a510c8f884a705ba098419685b1090211744188f85232e46664e08f18a32f3184665c1dd0b7a39ca4f1c1c307b2181c24348a7821e229a0e1c6070c060a1c8cb89e30eae440487586df0422070caa68ccb0a821c2a665c01f090e120c27283eb067e11cc15b888684bb007c0f99033204a051c929825d11b104fe09f8c9093c7465c1368607003e0a1c14485f3062e0bfc4f185430a82137427084c90e16461c19f872b0e5e1b7436c82610b624664240846508ba14dc7d483151996271c911c36f16dd278e8cb82890be60c5c4f181f3096a22941688e5109ca485e55f920a93c70bfc8cb826d0c0e09ac00f82890be60c5c08d84a703320cfc177837b04c2121c24183eb0996278c38f87230b6222cc323810b060a00a40a69025028e236411087db24162c5464b822f24270d8c3ed9212a4171f6c9055213a3022ef2905d1811751053618b814d005e2da478c947b211e3b447928e0923ab501c3f94b698fb62da28cbd1970c0e0a1c3ab910121d61b7ca4182dd0422553438591f1096a1c8c2a084cb098248ea8cbd1971d871b6417f91d51d8628da8eac4a705ba191a8cbc607051217cc8ea84dd2886465c8f451f1a62a0baa8f4cb6f23b345c45e151d5803e22cc303848705fe09b41f5826113c61c8c2d842ff8e420bfa8e5c1d71d4947163428ccca3833794a44510fa21e45828dec4771419317e1e38c5ea34716b445951a19a1a3ca28cccb9f233229da8cfd03b2b8535466a88f1e965b2cb41b98ac08fbf1f7c1bb5199846246028cbcb6f231f0d9462b50878a8252048435187803e180c3b7870aa07747d481d91858c8648ca7f5cbfb175235ac57449e3803e180c4f14f859c420a9e1538f6307c23e127f2c21f06ae3ea27e2c6fd0629278e385872b13c53a2e0eb8e8a9f23534c0f04e4f86b60d6438f94229c8b16f45b54e35979e31046b58b0e90632dbc5c08abb14aa20c45ae463da14e18f45444e219c6a3f141f08fd89c3f4f749c642a79c9e388471a8e1f054e39127c2cf911f0a3fac1538fe4a103420490c4c69980a0dc41b18c68a27b44f41c14c4d95ba0d9c5764b25989a2c946b58be8a303184ca44517b837a142a0d7c433035d45de0f990e919b945d650f8f22a27b44f4314515b9d4a0b647b5514fa8f655b265ec8871d7915c67328ee51e3215c401c8cbca0d741ac2ce48bd8cc61c0c45e88b29dd70bac25a8d5b146d397e1cd87f30ffa41943b98eeb1cd639bc73894471cbd3bae94780bb01263baa8a6c1f505a1388e01c8e6c9aa3388c7ac4a1f9aa23d9a39ac7290e621cd450f49578bc6255a623cc47057d32462f184611921452e7918e9703b239928a3cf1f1eb20b6474f4be59f262f9289fc0ab06aa0a0a878c13d21e144d61548a250e520d6a896d48d16fd04b609690f0a23b26ac1948ae2a2130b1c687510786ce518a882c13d17ef2fdc467497192e2322287cc211043a321a87bc325191143965ad831f16ed434e258870ea18b31444d5831f17f531268628c4898a30c641928c50a1a330e418f8c74a197058403550c582762fda861ca1322d5312609d88ce97ef031405f890982c243c244acc491211028e0518894921326ac18f8bf69123042c44541c98d4e15e448441b387aa28b400d81c8836306cc50d4027879e0f442b08890804306c40108026a17b01e40c250bba0662df60f8902516f9422e25f89fe9f77518c57c4fb980f208cc845936c93af165c4eb45bb886a16ea7dbc7db19493e8e7dc8fbb0df23eda375c3550dd5389621a85e7215505b60b68e24998b085ca428cc496db2db48054d39a7f2) (ReplayFast.packedGroup 6 0x22be86f92108fe3138426483d91fde4e04219847721321fc41e8474f86f6138426484df07b2007ca3c83950a8210cc23b948121320f4451787f08913137c24489ab097e1d3a448c82b15651d3e4e085bd1f8d122626f8d8b242237e427084c907b21d3c5a38fef0eae12241ea90cf0fe3083425a474f86f60f64a3c83950a82150c240937308ca12247f283071121190618283071fca0f9410f448987b219043ee848887230e445c44107820e00a40e1828909ba1d3ca2182390fe11d3e3a780290992137408381c3050e1b5c68688af05be393a457c7571b56393a3a7c02909ba041c0e182890a861d3ca2187f1a04a40cc3c38f6e8eb349a43ac941b16f11d661ba836918b91d3e083802909ba070c68684e10be60c5c7c98477065a38d41b9837e8daf1b5c1b98c5a8d7f0de45a346478c22184c613837317c1041e0838f1e8973138426f833e820f09b468b802903860a2426f8541020e12c43239211058a0b7c25c4647a37a362a083c26b0052138426484dd09be0a1c14485f304c2041c177833f1dd6510c25382dd23d210cc4e3412b80623dc47c08f8f1f7e3f0c028874e820f39947928ed11e3238248278759229d00a6135826d020e4e0401484e3066a0cec0e18287051204ac6868f6f2b8640ec0f9412b9e3e041e014833d066a0cec13681c304d60a1c2f9831702560f6424391990d7e133432381f5096a40ec08393548c8f191c08d8eb7096a2d1c3ab835b06b21b8c0df84a08c8f191c3ed8fea8c8f287c32387572b863514a12912704a1191e3ed8c6883230d8c1b88b00825700a419a833b04da1a840e1826b050e138c243812b1a1a3dbc8cf8eb6825717cc18b81910c1e04aa1bfcc27238106467928f190d463822083c20d0ac61fc47f7402984d60a2418b8029020e09b40c8944306724e042f9837f1e3d18f62b790a686ff2afc85a8e6d03ba18e20c8c191005209b41bf833f106a041c0e1826b270218f21bfc1910c0a00a40e1826106660dfc67b87dd09dd0dfe0e1826105de041c135828705124e041bf4645a45e00b231ecd0d1e3d18e685391811795064613681070052278a083c639005212140c88289020e510c2198605038609ac00f82870be6098413683390c7a22e44438c5f09dd18f616283170cce34849e38a3702360b7427784a70d2a191c364863d1f0a09448cc945905fa2daa31ecabf216a15bc68a953b0c7918e619681908c6f13bc25383c9098d10968a684b48323070c3a181070bfe1814014801f090a064419f8a1304c209b4212861b0b620f1c2774425803e22e421284ee891308341ea442586f61f7432284630f610646014848503861d0c083826b050e0a2418b8333106a12241368e850c3610940c88199099e06745b484b506f21d5c91d41918c36007c1ca89f503220664267819d0796119402484b5043e22bc29b4425884a1d5c3ed8a188913041c41a8287003e00a4199848503861d0c135826d11724f1c21284890c9218e431b90df112235145b588e7284922461ca89f5078920d609e8eb689130c5c0cc84b5091207d416887db10691096686856f1e45041e243802985121094014826b132e041c16f94430c0a070c143831704da102c4488f1e8ae307742b84997820e0a2421294430c0a09ac01484cb03860a1c18b826d065a102c78f8eeb05ba22464cb8447003e34843ab87cd1121265e3ed945891233ad4a674425884a041a429cb9707051cce3098852884b139414485f3062e10922b8cb8d1585041e00f826b0052139419f81070c0a17fc509826d0816070c3a1837b0512111c2b88e85145e119c3994571851200a413584e5067e09b413081c305de0f64143837f862e0dfc0e58e6d1dda3cbc0488e5c86ff3c7c0a6c7db1a89041e01481c3050e0a2418b84e507b2041c0f984a70be63c7c0a685e3205e07c41108f731f6d05360e58e5e820f17cc0c4402987b2070c135801f050e0a242f9831704c209b4014843309ca132c1f58107065a510c55f814d00923bac32484a50cce22e43ed8c191b362afc00f850920c651641bf86cf16490536a218605003e17cc253814b0ae222e46cd8abf003e1424831814c8ae32afc00f85631a42263c0a6c7db28b230647918b250a2e15c2083c02908ea070c3a18a2906f6041c5069210820f0a24143801f04d609840148433099628a42ff8605142642641f584e504da49440839033204a465c0a3813500d608144cb41078be60c5c55f81070c165222083c01f14260dec17781c30e8609ac51385b1144205340838890a133129c3d38049213a0c525cbc6ad0fd100a614485f3062e13940148425a88606268e087db0c262f52014c28904d6070c24184cb09ca362c130801f0be60c5c9088a2906f6062402481f3096a08f490b82d1060a1e9c0148c9083130a24143826b038609b42418a2906f6362c2728261003e17cc18b8189060a337408580290eae109409f8221172d3dce1b8920a983352243098bf0972f3edc60c87db19f6328a212c01f084a40940a38ed4884b3dcc38c91c08313120c2538a2906f60bbc6c5921107d6139400f83170312118444c8b972066051c09a8315005a19f42128f7398321f6c84c4b97847a24ac39680131ee605320c4c9c7097e40cc812818906292e365c69261172d232e07088caa32f42ec761c14703e50f1648e94810e49)) (q (ReplayFast.packedGroup 6 0x262626e84e513112d3e5888f0c931317cc5888188820f13741d382ed05ce042c00f85fd0c060a1c1448107282a284c459889f0dd2083c10b83f3080a35f405684a71b42443a083c4dd074e0bb425782e702160b14886931f09ca052c26587230e4e2c4411e8107080a3c32083caf307b21bb400f839104e2120c46581071312096c459862b1e12316478b498993123242579c4031e192a36509889e852f1a7c5b589151abe034c309829721821f94a38490f921e2daa52bd2c31b822b1a50fc26526f5243e194891491230c4464f473984b20c4a374c5c304b209c2357c329158918e61948ab28723102c95c827080af00a402b863900ae0a24014858b15e6427c0f94057874e137c1d384e118d22bcc02b8029087a10dc1d382890992128c1c88e350c0e34348a38f531356287c44843918052162c144828715e6015c21b843d18d2128c1d5826b04da0c5c71a82eb2036181c00f86e90d5e3d4c50f83910df23ff48018e89121e3e22374c6d716d6245434f80790b7a3932357cd21055e388234fd43d151a0d9452f405795e60e9c14480290b1617cc84f929b075a004413684c90946137c2708739053a50e43048df91b1617841ea8057067e0dec2f98317097e38d468886e9123a0b4433e89ab0d5e302a02bcb79065a0bac14d82c5062e12044f78f9314ae1a7c03c8def00ae392252bca57150a11b42de90048e730e9c57980290b16137c26483ad002a427c2f983170e7e1c2c082872f0db21b7c39c888b05a2302c4d58b4f0d061aba39cc029065a1ce264fcae117f235ac5d04c2da7d226aa5d2d22b067d2de6239832d042230b439c4af389ba0e9a552c7d3271d1ce600a804728a91a7e6f2838329121fa430887d315e647b458d4639895e3ada1d3c289074e31a40f9421d843a1ce423743a78c7231a401483a71c820a2418b869f053a128c0a68e348d3f00a41d386071c8231a48a38639062e122231cc33b18d200a45d2829d074e390414484a31c6a09b41758639058a0abc5bc463d841243e231cc029050e0e9c7208c69174a18e41d5829d0512128c71a801f0b1617cc18b863d06722a946908e211ea611b41bf46398e86128c13682eb0b1617cc18b86091bf2362c94d83ad2a261ba400a82c306f2376433e869f099e130c55f863924121abc2b746399c96401431c83df1fe12e96634802904da128c01483a70dda390414482c51b350e9e271802907460e9a507c3c30c3611aa323c1b901590e9e1d38743050e00a42c58317287218246c58c690c8e2e9450782d10911283e37482bc8c8f0e9c3a180290b16182463482eb0dd20a246c58df928720a742f983f707ce11ac3238379141e2472323c3f703e64a7c2728e35157e5164323913a98d312bc0144ba58bc20de48368c9f0dd30dec183891c874f181c01484af07ee0c5c8a3848900520fdc30384af0bfa162c00f826d05fe041413083e70b6215cc14481f3050e0c5c1758d2127620acc1d38c69221e1ba471a4b4f974a300c8b88b4e9c8310f42434e35a28e27ba717c9df01953886465888708dd2de636b8b6b0b7a400476590051d0e259c7fd439187222de26fdd0290059376675c86089b37366c7ac85791ea9366e6cd8dab9cda00dc74f4d9b9e3e39b474f8f5128fa3d62236ca1f08d9300e6ec8c0299eb077467a4d158e824592688c5410e85332ea3d8f390af23cd265dcd3b03b233aa65bc599125131a6465847094af295c518882b14b931761bc82ba98b70fcc2778477157922f638288bc821304245a34b97965e2acc6b58b44954b2dac48a94590b7a3902542ca6f150a2a8c9d58aa4971b119c22343918722297a5c4c4b509921e9a5aacec11d960f846fd4b2584121512580c899192928be0f49078945b4094819806a82570adc09545718df215c2031c06301c9287e0ed81dd1cb52866381870511012776238894b13b927d6865802c824b049403e49e3894e496a4e9ccb71975271e3098ba8932f306c7de8ba091cf08e48fe483185ba547a3f8c23903e243a4688474f806a00ec6f941c38386385231ec3170672510c27786d72936254431e4665858a3dba244ca792a76306a1e2c0bf062b031401642a78e061c1433291a28267093418081328213010c9e2855302120d620efcbff06ca2d220e1cf3f03be3d8a095c7cd1f89041eaa9848280530a24014831504d6070c1368107025646649c0944309c217cc18b84770c8e4702095c28900520c54a2182c509c2137c143826b038609b4083801f1bf2362c130832d02560f1425282df2a220a9a1e2c289050e09ac0e1802904da041c18a8261065a04ac26484df28860b1427083171dd6129c16e82a70bc612245b585e3091216f41e244898eae1f3421643c59f222452153c2a707b220c46658d948257362c26484df1bf21a7c1ec9479072a27d42a08543090228b448e83c508ba548c650812b094e3baa18ac489005208e414481f1037207cc81284e1003e40cc26f833f06f6051c46c84a70f0e0a1c13581c304da041c18b826111321d3c30285ff14260c5484393808e9f40cc11c8b550be6362caa69177062a19f4095874f0d5e26aa3a7c6af06e2329a357c5bd0c524c9c357412b93a638844e0812b1c5d122601484df09c20cfc143826b038609b4083801f0512098424486050bfe284c3a78b47115e1fc2448c891169d) (q (ReplayFast.packedGroup 6 0x198c30385fd027223644f18b79221d04e600f910118f22b6c4cb412b8b120a1c6ef9211115e1d0c0959522821b26346348289050e007c0868139054e0b1433b84dd09ca132c33384a509620b94024837f04e20fc42e18c191b525444a8985e120c6262448789ee86ff1d0c2c482650e2227ac2058eb5088d0a9e00f8c69021a04e44c6828909ba139426584b100920a9c13883f10b860dfc33188b286ff16241438ddf24221d0c457955d025704ac56d8f06854f16241448287049a099467a87110602102c1c8944f1bbe48443a1886114260c44233909c8273162414485c909ae1aec648827108160e443888219078637fc5bc87a1171a2182086c98d18d20a242f9801f13a609342718cc5054e344426e84e509620b944f5847506fe043478881390fb624b24f5c24d06023aec18589ea998b31a427189d3049a0c0400f8cf51bbe48446888cc52a4533d633187030e0a468a457c8af168d26364c68c68998b11d45064c918b92135c35d86b504e2102c1c8871107860c446ff87a10c7622e2634c4e30101166e0968cdd20410cc62cd833093030ca44c04535842614d262fd22d02590a9e12382a698b3442468940a7814e3772621c3ef18850306060923093e7186c62f49e58bde44fa4b5c43325b91056054896a800f00c401a8e6700da406c7398e6d07f212cc73b84a91cde18b4002802f20960eb42188e6b1ce213cc24a88270006001ca768e750aaa153440884149353092c4d4449b8ace126a1a8c71306a1269611b89f28d5b18ec4d2424986421ab200cc24900310cc63498330933f092c4cf48d18496279229ac2050a69232605088d08f1b1e34464408189ca020260cc5831723170c2b9492d925a2e12322c645172a2e642898b90820f284c0834a57825a154c8104a21825a4d5481049e3a13a3f8a31fca212465020626e808086ff1ba415688b881030a2404041398c7e07740ed8e58821b2afc6348a5718b102060868081074600a2086c37f0102043417684a705ce306400f81390b8622e415685719cda3c7c7868f5303ba2ad209cc3a3058a0f6409c8f0c86ff0204219840508ea0e8c2658c19021a17cc00f86070bfe181401482ed05ce274c08d8287049a278c1bf8a571e0e3c4473185711e2d0dfe55f85f318b20dfc6348b6b1e0d278e6628a8c86ff17cc62c8abf0552278c6348f110c8a0dfa634cfbd1b4531665378ad717be2fbc115959882733cbc7aa8f590d4e04e260cc10d01022fde0649442937326e473c4aab915a07c24e9c40528e5175e00985d68c8f191c41bc147026a00b2322c9d30a32145465c446d88da37b231fcead1f32076473c410d81020e8c086413f821620da086c4dd0be6043431f908d28621abc1198fbc821b02043038743027e00a400f902102161914086820d047a154c1d38029003e11d420193ed04e23714696902311721ba47f9464582160a1c3228837a6aa461415d46458bfe181450980291c76042c303874305120a1c41b86451172170c374825901120fcc555464586f6042c15b8d2d028e191241bc37b050e11d42028d2d0dd220dc45c413f89ba04fa063c0c700912aae30285ff06f6365c509812b06260c3c01192811172427469685b10e5636924ddcadb241504ae1bd8d97142604ac01192811a5a0c3a09fc029010217cc75b812d157e04fc90549899f2e39ec7d58faf19ea3eb2496c6112381236615f82bd022643aa448c06d1271020602b80808e23098c1329388827339b47a880391f05041e84e889e810304e40408149020d04e6176808180ae0202043c24d06021c42040c10701021374043954f0be618fa043c0871b1604e48108cdd020e0a1c91981bb0e520a249aa954f0be6137481981f10626088412688910fb64c6460c489197ae37047de8aaa8d5f1abc4d54735983e0d9c600463f85f2482a096c12d0c7e26ec74b463f85aa0b4c754412d9e0e3c5c16c8e94810f015c0964081803e0a2409e823717ee43ec91e8087010200b2244c7210e690a5e14484af03e504b626e8107027204f409641c5837207c2096c12d0512041c2f981c505fe40cc44841c5827204b4083828723a60a242f98cdd23ea18fc71d837b003e051c812903311b20884244813f9356423417e81c48273251c083412d874e120c8108107050e474c00f894719ba18fc9168e3b06f6042c452903f05121014201827106120a5c11b8139025a04fc4658646874f3c347ac82d51e3d0a5e14391d3245a0dec14485f3003e051c81288d90442553c9098f06838b3ef4562410789ba0e9c08381c518b212fc78341c589ba0e9c4c4892d038a408400f8297020e17f43018b79056e265c62cc4e5020e553a5bcca130ae6221c2e18259078616c2496c98909ba0e9c81084e5020e2de46c58cdd050e1d5c25f8f23125a42347834b79852e13741d381071312408408686e909ca007c45982b72a9e265e5b48f069313137408385f309ca2afc4cb442581a64b3a14bc4dd074e0a5c083898913060fdc2124989a042139456d820d245a4d54086902315e609c214bc1070be6139464f41c58906260a083c4dd074e0bb4173810b020e362c9648989055213940a58c59038a10145bc8d271e0d0716138824d04ae0c240e282971e3d071600f802d047a17cc24188cb043e07140c49091121e24b47914c5988062bcc5bcc90f1e3d) (ReplayFast.packedGroup 6 0x39f4a4f8f8a9d1322c44ed4e87815e473a73ec3732819294652891609cf706540c6902c9cf3168c72fc58525b10fa602f83e9011938c63498e309cbb4b540048d6c8a6b083402c80110a6a07a43b041ad8082017c0d6476d8122411c3b68867251a02ec1b695389cb702a454c4e299c8233d478a8e41052e3c247208e5b1cba38a472f86ed1e1a0a142028ee3091a381a72fc0c91c82057c5934e29818a03247208297036e057c1ec848707b238a48da8fa49cbb39040db8f129c83390467a870f0cd2396c064954e8d5f1abc192832315ad396e67a895d0e1d3966820903306253936349904120661d22724d14921b13906a4f8cf582be181c0418487051207cc6af828723a633d413180832626181c14b80290bfa180c2f9801f007e365c8fa902b193d357e144944299eb0a2400f81b70c0617f43038297005209c4720824d02be020c24385f303e633d41d381491abe482ca188dc10d5d390639e8e7d1bed0a5e14b8db7895a1c3a5bec36321412bce14291d287cb291490d8ad4836f0f940db870e9343007c39e85c10b8a26820dbc1b712b9251e90d8bd4836f09b425881b691b30be407741b787ca4734132904111b2251c0db85c905ca2b6c57948d984ca0f948e6863b050a09b4820867711b1251e27281b68cbb0be41c141b78cd225740af80bf018a16142e5826f0cba12c4ac881b703dd1976104823709350f9600f86030bfa251c38287030106197497693f3110216841f2820b2aa1197632e88b0928f251c0628ec2928f251c30189dd8b82288a4a3c0830c0e3254014946502be181c0418c950052121c1d382890c0e020c64a802925da168c2d285fd0c0617cc00f90331fc609bc5be8237193d23264ee90b0918b084c6db41b7842206dc462415f82be07cc8eb8e41003e11dc4a3815f0a861cfc72490af282603140f7870d1192084445686db08e60f2c8284c878986321a724c9470e1d390626e815f23ae3adc2404e3591320cfa3a3c7070e8e1b6c36c88b0928f057c4a34779a5a211dc992425da926423a0afc15f0512434a0afd0d3231e475c04186070bfa150c0f890250e7e057c12e84b105fe04148c3877900be141c2404779803e465c1e5848084bb07c40dc8cc482bf051c30391d7095e150c0f881b70372084c8129033243a052471a801f02361cfc5558b4509ba1324258950d00ba461c36c8fe50ef209740af4c33803e42ea0afc15f18662b844639239070930ce1b18c3318ae0c64010415f872a057a71ac4af0052434a3a3c9db0e0d057e605815f0e8e2c0a715d28f239254e2710c4df090937ee4658dfb115537fe308861317bd37ee398957d08e505160a280488c8319046234ccd83ea496c90344bb871a12ea460c94f0e010cc652c833089ff21241009144869b08b43418329199906d606986131181040619480978d06184c069822b02ae14b4a38921b0fd21fb43f2878f105e080c3d48187249a025c27f8101069a01bc03a81b49bdf0ca47c84ded845601e419494e324ad377630990ad01be42da2f3c5e71fcd37662ea827a88a700e422991b69b8b489c8d94bf9a8ba42b24c4d37b1621231e18e832317f11cee93e89888bb3103461044fb8b061cec97644178bb213ec4639053082d1316898892e82e313140b84125806604925b8ca5304f22dc26d4c04729d936965b880df1669366e8bf916d237535f639095729abf08d41168ae89a4f12bc2264cc5803e20da205c4af081532a61b98ab8984f309c98047198e324cca64ac58707593246309947e9457155c2ad8a2a98d320340144c3b8b4e42ca0b8c06702e118062648600960f3d8c1ef8f3e8dd71ec4375872486b34c941ac4aef848615520afcc3b160e057c5774b658b3209520efc1df06de2d92283c4730152141c1f24c5d8dbe535a620d223181530662de86b098131c0c3828fc8971b323418f8c40968b091c034802c957f4ecc9af88868a0f141c2164a15942a0b4c1ca4a23803e1dbc6fa4a1da8c62dd2263c489098d284e31d88d893a7043c4e94a11a7ae325249ed06d127927be2be8c0893d7307c50e8c1a93b326ac18f8b4493a73fcc9e787a0932f0b5c83e4751aad63c921d9c5810ea1045608a83b28a0b084c108810f1aa50ece0548505076526362678abc834312bc0d04989876a09c24b6cfb51c560f7c7d3495f92be3da42be8f6a92bf15e42bb8f6c929f16f4a69493d9a4215ca312c57d0c49087e10f810f014d1bbe30f86ee8a23144482d8eb0925b1a0c508478390021e0a1ccc57b07310b3e1678f18921f09243f447a198ba25b2214c4290a151c468538a7c8c8f0e1c1c48fe08c7314a4296852f19510a9e15390c28b8740943234571915a288a26bd29f04b24ec2233c3590f9a253a1e1c93d15350dfe31c89aa854f234458e41898866142a0aecf111e460b547b3413998be288481083790f6104ae0528da08107020c086c029011712b402b4089856a37ea041cc69095a31a4095867709c604ac08684050112022c20483f30106098c036898d18d2162414485f3003e137433384a5096204e42ff88b90ae2137455f801f2aaa3f8c6cb8a13029e257c2d8860b1ea61914128815d2276516209cc2c50b120a2414385f3003e548c94e85e113de06244ec890e82570434202808901160fcc131898d18d216241448287003e138c26e84a50256)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x100c9788d17060208641bc820b04260dec0f88d3b03ba2ad4a5892c11a1e0bc45ad8b59149e2cc45b0834321b21efca62462b9a2e3aec10582130c561af40f8955f0d7d18ae1368d1d013e00e435e82c50d42353496485810c56446c8474d5186f2557c5a38d8c9a37032422748c5918a00aa494c09109ed05e60bc8175206d173e22e90b0812b00ec1d9404d809a02543a245938b26173c84944258ba6024c84a91c92a8101ee94b87fd0ed21fcc82483e10b320144129904f1252498c212807a98db3f6480a86f72025310662081db03b23a02620ce8b1fb130e674686f71d1d27be227844d08ea4c9210ac6f70afa085232cc6590aa227ba614c0fb22410ece1d9829098131be47664aab8af22aaa5c8c57b0c5e2aae37c8aaa8cb315f432c911521c12aae32c9115252d28be74f80331c21283e2b9876f123a1c324fec19307f6255e90192b1029214d2012c02512ad188e00f86228a6b3b0429a460187ce180224ec5630939064e76081928a0b1cfc19b446f8c0e11ba1f4c04107d106fe0df8d1a840b0814282411380c227f2053c113014d191e1c5864693db007c8cb49d9803e418a4d2c1e913491ab62c286ac92c7010c517495b858a35424abc01b12c512762ad849c9243461c387473598c61cd2474d06b267123561968964884f007c11b8aaa825710b4095842691a7100c97647938b8e2e4231ec4c9219d18767aa895b1e75177e8aa856e898b408c2b98259057d1286244868f09dd11be041846f09422dbc2f991d88943057ca318c7288df17cc237815f18e608d47de8bc288df31041449443151e17cc250846f29861fac42d9275178511be5e18287021a007c30185f316de00ac0ee8d2121d61d5ca4388b30422255c262888708dd131661c848118da3c343c98d6b21a231cc2768b0288df11bc2398919090d128654782310be640c45e1446b8bbe187210ec04107fe02320e6c23711a503e607c92f9039906b6119918b11b104c630d846b141e04c40d68131043a00a425089211bf1128630d846b0b56168ca5143c79eaa15ec797421d8262186c23583cb141e0874273933c843b04c42738a0f0c3611ac1e5846f01c209ac47485a302620f1c2d5821d24064b9426f94a30aae4a6c2b08567041208442d1856311aa12844ed84a50a1613147a944a1842218f428784a10d7612d2474c55718521122098cf810c3611bc070821704120844066846b078e0f2c2d185af141e087413588e90ac2155c2d785671fc60a244f680411efe00b40468131095a128c096846d13b229ca4f6c5af0b460a242b085570ace3f8c2b184ef032e07c4604933f025a26ac74f899b13da075c4ec8f0c98133024223952293b34cfc09689d891d315842ab85671fc63af4474933d0ace206c22281ef213523a699e80af00da159c2ab907b103623a4256870f267e04b44d5899b1a8a4de4a124ebd9d7a30a60208c289d7b1124786806d21a23af45eb8a9d0532328a75ec5bd1ea9302675e8c089f03186c23583cb141e3e047c18f8908893e167c282ec9f133e0c507861b08d60f2c7c089209f0b04bc9014f83941e186c23583cb29f2186c2378f83141e11ac2d785a30aae15842b182170ace09ac7f18f850f6a0afc27092e49f0b26ac6058a790cea2e827c1c61b08de15841358557042e159c54684e1169d3e0602084e101193dfe4068567008222b48ac83e88d4701442bf929707c216643f992d50d9a1a8c824822b1ba6413a72ec3e10af63972472c4f311c9313682e8dd883230644626493f953a28f44158a9691a3084410481ec89874214468937a80d3162403485af07aa130c95d82470d7624742b9863b127d3dce0b484c69ee314647e04ecb8c5a3b2a27ccf7f09f20d0c7c64eeba77e3fa42e5430d82d60c32478c7f30ffa1fd4824876911e13b5620184809d9700d44834ec38e4e082c2a24ec1895e3aee057809e8f573e8c7ce8f990dea3e6a369c7ab209d0a8e36982a323b53ae6a8f81f3168d3ac62b98ead84b2430a27bc03909ed39f607d8ce983b604a601d8ce9025128662c48a1898c315fc82c4bbb827a08dc00f911921f603140b04b6798ee0dc46054a8787ee12d24cdcf971fa61a9c7eb46418f621902184c4550259043e123810f06123b547d4485385ca12cc1734309848e043c184899b0059188e4ac90ea895739f47c5867716cd00ae4ee836500562bfc25584e718c112ae2558c570056139457f44ab80562bfc5b38e7d1f16214c31184aa90a700ac57f85bd13ba1a1418f935909c244b2311c33907b21a845438623177619d62de80d329ca2244a5d462382ca007caa28a8d0b0619d413281d2805700ac18b89dd04462d9c19d8c61065a214c255402b9cfa3e2c311802b18c22d9c19486771d5a0bb408d83849d5b39f47c585fd0c062d9c00f814f02aa2a3425546239d5a2d9a015ce7d1f162d9c335802b13ba0d943118bba93bb277452a4c01863e1a14935870093bb39f47c58b6713ba31846008eb116fd3ad626e8b6e93bb19ac19d89a1805619ac19d801f0c0617f44ee8df6805726840154623845a39f47c58b670cd6007c2f986030bfa37dc30985b30c460c74255941511613ac626e8b6f1bda138455d4c0198c229546008b6f0b7a436c59b4c019802139455d4c01865254ec52a4b6798022d9c1b18b4a98030d941b78c009d5b) (ReplayFast.packedGroup 6 0x20c1448d4f19ce24a42c583ad005e53fc6858d191a7a34aca8586b92681339e04182891a9e34ec494cd3d050e24a468c81dd29fd24a66a08d8719ce359c2c089289a8314ac29486f90a3e20f43fc8ce32a2e347a69dcd310b160eb4009954d090e543c14e4d359a620a1c21e8ce31a3e342c68c8d3d0b0234be048896b83ba13da4a6c3db255502a6219896b08ba0294054894d08fd310e21a8c429a5b00e41ce43b98a5e14b402983dd077134a6155843526560fec4fe85592156348ea968486983b020c13f828a843f1e1c4de406580ca095c10f4a17a26e3ce227dc5830866178c94e8ed5090e118422f873f183a13ecaa686dd0f75282685585612156282450b4d1d8e024f546d74d17846252d2689cbad24362a02687c01f010a01fc3834d09803e119402f870699d703641e8418780f208ac42388490f1e410c0c382010f7d33862f68616903f450c029881e849f093c66c494d8a862532660c3d1079e007422a9252800f47342d88006997709ac80d4c9f895a52923d0ca270f412c9623b8b251b41321e7ad81d91d4131660d4834e941f39cc8e58f24800f001c507465b800e196a54cc0071531043e003810e9433001c50c4c37800e39ea60ec0071cb5028e00380a296b3001c64344fb800e13ea320c0070c81274e00389d28dd7001c375421f800e087a527c0072059258e0038962917b001c45e48a7800e229a50bc0071c4906ce00381b2941b001c75f49c3800e3ba24dec0071f5126c60038d2c9303001c506494d800e270a495c00713792476003894c8a6f001c29b40d9800e036230bc0070c2d246e003892a91ef001c48e48df800e246a462c00711bd222e003888a9103001c440487d800e21f2430c00710c11f4600387d08f77001c3dd47b1800e1ec2088c00702211d9600387648ec3001c3b046b3800e1aca396c0070e591c9600387249153020c14547e380a61b323dfc22b2339179e00386c10bcd1e5e0bd8e968e3351b42de87188e5f2b8418c8af0862b08e487d91d1062a07ca393c9eb1fb51c1e0038237136104be46a9417025d0ad600a82b51a9518ae19d862a804f1174013465985b21bdc32c46d387b223da337c67128c918ae00f86932aaa564c9f182590cde198450b42c7858e0b4c749450195da0dcc55941e58a2e1b3c0d582270fda1f9c3cd87e310b257340f2915d0a02439c07e8796897309fc13e8d9686f708ac60e920c86f316643694301800e011421f902c843311dc2a2421380fe02144ac420b9f3e0a2a0f7c4bf1fa1027e3538ea8800f086404f84ad095e0bb4180837b135612e4270809f257a12bc25680070c561cbc1bc87270416084c0f7870b1aa22d1ca0085bd1b210dee04f84ad04320dec1bc8c5e89730c0410c809f095a12bc689821906f60bb456d43018432001c942809e84330864256809e843335340038d410af20c042cc8219062e027c120872f0e4e12e46a38d2f0e0e34ec37a87bf086234a41c585d30aaa34d49508d0f0c5e424a3dfc62b18ee16f465387db09be329225cc62b013e53b46974219821a086404f8047008a0054009837906f60bac6e5828a843308641bd84b88433027c1d5862b090e34ba0d0c4df090d001e3df862b013e0864105821306f6001c6708d2f1a8e10f46d4848719d61b94a58826d1a2e075c68984df1569001e454826f0f7e027c2c385b30c560c04120837906f63b0c1368d1319c23304003805103420eb484f8481002a33ac22892d7118a34a46c2828f1a12348c04883891ae20b1416482bb1a1d23161c58093266d06861378ec304da082c10c809f0f7e06846708d1306f610c469d84df1a5212bc251903919d6259c69a48a984de1efc2d9862b013e33846978cc1000e121c242843108a234ec6948093222e174c40a90650ee6219405d8885197612cc6a647bf813e204c69746bf930251dc58f462b9a5e0fdc04f44ab80fe0214016421b8af613da0f5c57b2361027e10d8287013e00a4689409f8c56350418b821b0f7e1afc454809f032e0c5c1bd808303d60b9444a85bd149e26aa0f5c31706f20dec04181eb2526225462f85bd135507ae041820b042602bc0f5837905da345c4628607095523161bc8b6b0b7a1b5a454c4e70d7f0c5c315821b0be60de4105821306f61afc454809f015e231417281eb149e327c3038b471a2d293e62c8d16918b12c472a48a98d7e0c5c3df821b1a3a0c041bc837b15b60b940418b5124060f6c02f85bd1b1235bc6b482f1068630da35fc3170f7e086c3158d1d06f20dec4548adb01062d4497282c30c7634bc35f82ec91530de41bd8e550c760b0c04192e48f7f18ac49c8300843718ac6a087bf0c560c0412682711a3a086c3df809f015e0de41458d852516330494b87fd1a2e33ac6948773012655023dfcd171a3a18ac04f8379015e0a2c6c287bf089a23123dfcd471a2e350401c8d290ba634bc35f88970df634ea35fc3db25d2348a10dc09f0c560de44548d850d7e351c68e80391a8234a468b8d4d19820f842e9821a8d7f22a46a3826b0c5635041bd837918be18ac72a80af0e4e1cbc38486bf05da1efc4d58d750d4e364a35fc03f032e1afc68b47bf86f2082c10981eb05da2d1a35fc6bf0dee353235fcd1d06f2361401c86bf112e174c69446bf9a3a0f641ed808d00be348a315cd2f0c5609b4689809f1d76)) (q (ReplayFast.packedGroup 6 0x57c35987db07061fb43f2877b0fb21ae48d78a8916fa2a9a35ccbe916fa2ef20d6c0d303591ace3ed8a7d21462ea202ec63b05be0174714468b88c60f3a2e1c01f0b8504ee144918f19e9017609d8237239a56444ef91ef21e621f432d803d106601741894635a1e656444ef8d0e800b00143994179800a05e203dc00500f515b60028c008a9300143774547800a54a2297c005206d14b600291e48a5700148344529800a555a290c0052675147e002875c83a300140e8451d800a49c2282c005234913ee00291e0898300144284203800a080a248c0050eb51046002877e881f001438e4407800a21521f7c0050f510fb6057834a878326a46a543b7846e07b48bc82111a1e43d21c7c73d0e8d0c0e028859911e1097602d92028207059438340a99ede570c686402f8d8e276c3498eae800b02a400283f11cf200ba002c0051a4902a60028d251a62040c29080a9005e350c69b8303096233b2081c103015201b43458270820714846a1802f096202a41c78d370606040a054ccc31a6200142908d2501521014134805f07820974889844119da00ec69583b71a910c0e85f929684bb007c12e83ef007a0c0a1e0c0a118850c0e0b0909b09c2342423f425d87de017c99e4103805e14ac29692970fe641244108491020603d46798d5305de0c0c12e43b9803e206a1cec3b9073a0efe00f886a877315b46fc804a873b286438186b2809721ac2c292ed009615ca002c0051a6e0e3e252802e84d3026c04e8a98800b101c0028d1e84bb413c6784005800a1fcc3ff882129e609a2002c52b0a5a0974248848f000a1524847425d9046200412e8269929a1304017838f073a09a42588cf0873b33fc6e692e31ac10e3e1dc8505197d0976411880109820ee4017825d071e335466f8cc70b0a100c35e8884871f0974411880109820e3c6ab82691b990e3e01d825d104620046a18405098209a41c783a11ac50e3e01786bd0152234c2208a191bf1045618e838e81530f046988ce30a4200e4017852b0a520fb41df839d03b2147441c883d10421fe4a7990e10a4e0e6c1ec8115086602a46d886bd081d04561e08d311b6604546eb439d873a34c41e085050a4200bc3248cf908ba0fac5fa80a90d7233c46808cbf0d4633fc2649526877f338c29083c10a0a34c40178411077e33fc20186bd09f63404870851f0fe513ee219840e877f338c290852f0a5614b429481d90a3a20e441f883d0ffe1dcc3fc92fb0a8e0efc00491b687db0f042828d310a42338c67e83ed080a1ae46d6825d1bc218d400f87ff09f61fcc8708de28d7334c4202839d0782117431cc4c915790fb62828cfd078234c42908ce3005e336c2528dcf29e6208c41388010ff20ee494b90e11b5a37846f183ed015118d61dc84c119b609a46ae451f8ffe0ee42608cbf04d233c2208c5210af6338c01c83db0d720e7a1e0cce30a0a1044676439d8a0a33b4295852910060e745c78ce303ae07646c7439d900614146988ce30a4200e438d852d0a5218e4243848307b2020c64b8b7f07821bfc1ce87f9107a1c5c67e8cf90a3e18d238bcce30e3607640eb8dad0c6b18d48a046ff8a0a20ec6714639900614146988ce30a5e14a441284190c7210cc5c2848515420f6437f8717107734040ec8de28e2f14bc2948803170a338c29080390e2e225c2ea922912a2319237fc52f0a52200c5c285051a62338c01786490e361c5c8d983730fce531c8a088590c6a1bfc0ec83eb19f120964018521072e14a422691530be6181ca2c88250e3645ba412c71b0a52531c52d48038a0a07ca31cc52b0a5a14a431c8c97083232d231acce30a4200e41ed8bfc882334f42088d2a8a9b06f43724521880e347a28fc52b0a52077437d85208a0b12c401741038c6a040c977440f8bc62864aae4407895a00ba12ec3db0d7235ea025c5e10d6500be0258ce304ba128c0178d4f0a5614a469b8d491a7a53ec37a94f1104a34ac41d82ab0396147a12ec4071a3e00d40178d4f04ba34f2203cd1f1a7a00bc6a784070076097612e8d48880f34c40178d4f1a9233b4661924322264b8c41c805f1a0a1ffc2608d2484bb160412e9242876f4cc4207404b9a62012c6a78407007215f484795050ff1012e68f84a30a9a101c6a7804b1b7253ec412883b248636f2025cd1f080e0edc6a7852d0a5210c4147880310be141464b804b29f6209441d94fc8097133c2668da7098235640258dd50b0e22162d285ca809714bc2968597250e0efc66b804b04391416264802f0a0a101c6a784310a5a326c37a8d3c90bf10c4a8d84310992217a401c803104e20f4a7d92431b9d217e2958529193915366a784070a5e445ca828810898314bc296937c8823024c297852b0822217a203c02f1a910456260845d07a218e408a854301b10ede01783b707ee367c20188a31bcd0ede1fb8d1f19ce0fb46a783d900720e743fc883d12520f6401c839d0fee219c3f987ff1a9e339c203852f0a5a0edc1dc854d110a336a673cd4f07b214bc2968ce71b3a00e41f5839d1b621fcc3fb87ff10ce0edc2a688851bc1339e4518d1e97fb1ae41ce48a387d60f646a78039005e2ff44518db297fb00e41ce87f30ff21ffc41e92ab1253490c6d6485f8a5614a4a7a454f8b020a445fe87f50a9e217a451c3db11451ae684b92aa805f0a246a78d35050e) (q (ReplayFast.packedGroup 6 0x3d4c1e189791926035468b409d81360114256801f013a0fdc257804d04d2098c17683fb1a5218d497284870902137c6fd8ada813b027460384af074e026c94c804500020ffc625907b0e1e128c0e79591050a15642ad8f5303fa240427081c883fb48648bd872b11910726855890109be08e42a289ab043e1c844cd826715b613e204ecc07095e0e9c04d9299009a025c87984dd094602744808cf50e1d032e15d9185057d02767648faf1ffe392c80281c92011026e022809b095e032c04e84ad03f902761ff826881370114065809b013a4abc14482ab003e12b425184af293e0bb466488c5043a01341fb84dd125e3d4a0fec04d07ee451c02684dd012e0fdc65e41cf813638ba07fd1471eb23a7c7ab8f1f17563d4204bc4af003e011404b80ff255e128c66440ff812e128c8bd4097803e01341fb800101420aac4a589df07ee000425183a527723684214404d895e013404b907b000212b414b92991ea656444ef855f03fa121c27084df062a01ac130889905da2b6c4b64097a0f6000425684af009a0a5c07f880d2532073cac889df0396157c24384c909c2137c18a806b04c2226409682ed15b626ac3d58bad13662bb454089b7012e30920fed59113be121c26f8315047201ac3c3826111320bb40fe41cf8c3a073c63b86fb1fad073e37a8c76809b2034256870f055641ec2af84a3008a01349578cc8809b03fc83d8575094612bc25692990002073c0268e15009a3a8c026828500663d6c7b38f631e963bc482f8f3f071a03f431685970132090c46641cf81fe41ec2ba84a3101a12bc25692990002073c7098f5d07be3cf20e7c285039e385470b8e1b1c1e380c706859715dd073e2698285039e2c1c0ed8f1b07be3c920e7cea910be2c1c74d83df1d56239476340ffa0f615d4251880d095e12b494c8001039e3fdc8078e5307be1c3c79381cf201a404437c8c76809b31c45b7851718ed00061f384ad000212bc026880d20f615d407f8557039f3db47938ea71eca271470c40ff87ce013440684a300023d7a026c4af009a07cc07f8179a296134a07fc0ff1cae077426940ff83b6134a026c1f31ce23c8c75181d709a500062ab84ad094612bc209848f00023d647548f67051e18047a7845109e64cbc408883d1c6e3ca2000c4a30826123c1c683e720f615d443584af0c5a03fc7a98f631d463854442860101fa00cc2e984511e460a1416c86f70f6e3bc4888887b1106090c04c81cf0c3e01343a287a30f12105c000859502f103fe2518413091e0f9c83d8575095e03fc147849281ff128c209848f07ce41ec2ba84af075e124c300845101fe383c74e89c51e39124e5178e9f191e3c7a247c3e720f615d42568f611eb63d4437a828f0c023d2422882851dde540c6224413895e12b4209848f1cda3d6474f90831e3d123e20983e7095e406c43584ad051e18042288493091e125475480fd03b21c6c7a74495875e03fc74e90831e39123e1d78e6b1cee03fe37a862d09e64cbc4088857104e20f43298495091e146c291868301fe08a44d74493a03639c41c685f312be3d8c7518e151ece3d2c07e862d0ba6024c88b8811104e124c25b83b51db209048f1441389463d6c25184131ea20a3c7a4441389463d441f384ad094612bc73780930ba63d8464386f50c0211442098811107a149429c84868c030f9c300847e910b3d4c1478f4a8aaf0f9c1f484cf2536155c953486b87ce161c2d18c950b960044266927c90bf3a5c37b8c0890ab3f5437a8fd090a32c84659882b19551c9652c88de897724b457d868d16450fee3928e630946273c78a843f050a3b8c1378f1307f6098c767859924ce3c5c74a8f0f097621ec3db8f068e4b128c2568724909b03f438d47258e4a3c5c74a8f0f21063c1a392c9cf1e290e761ce86631b151c163828724907f007c2ab85611d5920ee01c80351bd520e670391dd1be520961f88e5e9047010c3968b449037258426944c3a6f609642614803a00e1bdc80447c982764732275c2570619136656389fa89a7200c3e4880309a6206c55d8a5504620e0c3f4888909b22deca5684eb16dd206e26984d916f620ac75a4803862e134c18f8329064a2d7455d8b4b10062dfc2758b6f14aa134c59b85bd0462034ca5d8bf9049a5554015480394aa518c927802b108644d4860827321b22cda26cc4d309b20ca440d8aba89b313643e4c7db16fd136626984d5157613644118b6e89b3134c52a84d116fe1364a9e8aba89d31a2492744d389a6295449b893b249e518c401802a89a72dfc5c08a5509a613a45b744ed86460dea269c4ed157601e411684d329be2dec5ae8157066a0dec1918b4b166e184c4208077208609343f587c907020aa401548239bda295240dc4db1702135418f832516fe2d745a5869d144a2774a3148038d122cda3d4c2332b311dfea31891e8ebb10c4239475b8fde101a2e7c4350b9d1d1e02c84728327064c4ab4733818a012238ec8291aa91c6e498876b25451c5e42686ff9ee22aa428a8aac80cb3d0c79b83dd1c31018603080648ddf4c1499e46b9931213ba311c0130036008c051862308a91ace20292e4857b150c11e424b95820c9455941039a1e50aa00ac01512b90226125808880bb4114927401595e64d0c4ef80af0c760a6c125805d05820af44de9073002a007408182211c82) (ReplayFast.packedGroup 6 0x518c58886492b2600aa24ec3a508ff11bca4f44538fd6216ca628acc874b00a47148a3d09a62b841b791510fd6216c3f290c10fda1dec566861321da42b41d2884080530c5c229815f09a633643f6877b147a00a405791af159900a651e8029062e0a2c139921b159900a600b802888bf13745814453862e1f6c58a43ad82761c3a045c24d2aaa2bfa00bc58b08a60fdc24384e109be0eb400b8011095a12bc022808b05da553c18a881a88af1b3c3ad4453808a12bc216c1f3043d104e0b7869d142110060698073a1b6493c2d9807310850fa6069823129862fe43f285b300e7430403982708727184c3ba877b218221dc1c98844875337f434b8cdc871f0a2c45492ec86b750bca1689aa86a7142c284820f240906860a581412a9e138c0a0814b2a9e06840a0814b2a9e137c0a0814b2a9e0d4c3498147062e00fc0238011071e09c42e085c509621b041ad8a2313850e3e13282590962133471886d317c90d6e26f80470086113c0a3803f002e0044132937b24fa12c41c7874d17c90d4e463872e85ab0c8c560427f84fe0d6a12ece231e5d087612e82b1095e0872158c83b1c1600c4733425d84de0ea41a9821d05622bd40cb86b3080a53e4a50826b25c609743a484cd096212bc1f4805f094e137c00f806d0b1e230c4ed85550aca4864200857313aa35f48fa80cb04e6104c229842d0072399416a8e7688a71eac5028c8119161b54587442d9e720b5478c441388261eac689441388262be2200c5690836288448042b1803e0ea41358353043a1014a7c92e300be09bc55f85550aca12bcab883e908020ac42f5841b0c2e535c26f8149125d0ac61d4826f06a6087420294f9003e2afc257957100be4b8c2b2826b032e4c4c489857313aa471c15884a71af9100600f84230832244c243874113a90fa622b8f32875309ac1a9821d0752137c1f4418b831609721f4c083090d0ea6219847507521554a7c43a9803e1cc439186190c3619b413786c686a7138c10e84b129f2017c02c8471060309ac13788c2843b0ea46418301203612b465d84e709be0d4c46183e90802139c25688c3089608749a6440199060c0480d83ff1b5611fc10ec55504390fa626f8c830602406c1ff83e9090e36aa1f4cc83060210c46d543a999060c0480d89cf1b550d4e137901a866f007c2428525090d0c0673380371d31088e2cb81ea843f11b4269411d80a200d42bd83870482024c2298d6d252e1b3411180e70fe641243a2904f02b204740d2852c830f0cdc3d140eb830e493a016c169005a232c1e480eb08e502363278c1880b706a48fb404da5e244a2020c26b095a12bc131804109ce137c10e805b05da3c1c3a48fba808312bc25683ff04de155c020804d09c20874972931300b60164176812d13563c1c56d81e309d60b044cd85430ec2087c1a983010515013625184af095a0ffc02683e909de360c1768adb07f63e5a026c04d011a0ffc242404d811a0ffc4c682630aae12b413784a3095e0ea402284391fa201347ba43a9890a3a5c7eb8e7f08da3f547cb8fcf1fa21bd42be82d7101d02361ff84af075202342ab845f2536163438784011e3e3a5c0f984e109ce067c99f83fb025a265c39343a988be0112046c45f253615641d48f1f011a27f499e92b126261554691842c811b155c22f929b0ab20ea4020808d2626155421684a324b6471a200c45f08024a6c2c68fdf0aae3f743878fd90dea12bc0228e9703e631045c1445f88be09bc792445f80823c7c21f83a908621554046842708ee155c7918041003e12b425184e70e1e33242af43a98aae007c1d4888727f63c7c22f932b093a11dc4df84af0e461cc40f9826f04d64a0c2bacf251e46157e2b785bd0c890ea678f83a90b0e1634305806d095e01140f9826b090e0fec461812d05da1384a188d391356379435780d3117d156e09892a68aaf020c6cc880d139e12bc2518e971fa239fc7e6846d1f9e00dc426404d84820132164ce971e0e0b2477a455580be1d1a2a6c485090e1074239452591961d72291c61301a640f48c4829481e703ccade451b8b46209216cc5a305b113e6353854e89d3475494b44bd835e11c2235c5a908d512563818704892707cc6f884d2891f1d6492d856e88533a9479282d31e25105e00f91fb0e0d104e2098a1b063a261c5cd898b09d1104e50d88f511f213a456243f98e421ca439892331115072621e81c8874b16cc44843378cfe1b2c32583ef25cd0b661f89372807700ec9ae42bba6ee2c0c63a8c6f19b2055c341834d0fd2192441784bd09690ae606486568567304453e8ba915d2034c313877d0f7d0aae15594251ff2436c6a242aba8c60aac5a9822514f90aaea318bf917510a5e3d787ba8393072426f9564851f1cf419b41c9839209b41fc8587213e099e25682ec839f184c29541c984da0fe42c38813213e0eb400984870902072427084d32a9e25820e4c5cb0ac21534372842d04223baa04ec5e111bd026e01e899e812f1bd464d40818e3e1512022c09b013a09ac02284af2b2101367e78fd71fa63f347ea92eb0aa9011604e8261009a0fdc04b801f062e026c02284ad015e000425184af09ca137427183a5039e01ac456808104ce0464144828f067e0acc0e4428f803e0c5c15c81c99b420722133c09b03fb007c1e2408189c6020438741c99e3e)))) (q (q (ReplayFast.packedGroup 6 0x1af4258801f01021614095841d057610d4230839d00330c5c72f85a1094a146c35e84b10b4a12b4025801f0b6609bc02488ab093605844fa90f500d604643be828b003216a21cec5850d7a007c28d84a51cbe1684258839d057709b415d439d810210d41368e6285774efc9788da12a4a09bc229412b9cbe146c25885a5095a012c242826d04de04ac786420b8c2242e48b1403b80763a62095cf2f0e9a1d82040c08101170ff472f86bd011604ac0db8e848257161472f85671cf21af4aa285630962564425284c70b4a224c277823904da25f48f7865b05c9022e25889de81030ff40458e79095a09bc0408ed51e3e1d347c940818d7a0ff4136826f1cbe12c42c284a50b3e159caa285630b4239e410595251f2a3684095821104122554286808109dd082e1fe86bd1cbe022c2588e8504da0b941ce85852a8a12b4243854109c2132444086eb13ca1df410580af09a60aec01586d3227224fa3bec9e505151bae35e83fd04da121c2a08e5f0116167c2b3954509c2379473c85a10a0e12c474282e5073a161425286490b6611cc28580cd042e1bac546828b015e2c4468b877c81170ff472f85670d7a55142b185a50b4239e425685850c9216cc50c84b1094a19dc137826d0f1a1e7c24384e1234e13246f286ad061e2b6c703808b09a60aec03c877c8f3f3e546d0919102551e3613786ed1daa3d5c5178f2f085a15fc84782850fee219ca9c8eec8efb512c54e47619eae384474f857f1ef205ec36643fd880610241f883d90ec21df41fe857f096228bc1cf87fd0ed2384479d8cad1d3d0ff620183fd1e5d1df620180831ead1d86201826d1e1913fe119936d09fe36d23aec7150c4d1d6e2518f508d871b0c3a147598fb62f2a3a8cdc515f919062cc81ea86eb19043a8434986ea0d2202bd4a10cd2015c334801f1bea1b6c36c8e888e8f07dc0804661a802304a207d2f10dce3e52092c887035e3682025c083095a09bc3ac801f009617043a3839d081e12c41449443024a16942d1856104da17cc2c285b300921d6c6cb86608eb7111c210841d0cc255543a686d71e463a5c5b88f071c1207640bd8b088cc31d346f2875a824b12b4144826f0eb2007c0258143081e05cc2d285a3058a11b474f8e110e9a3ec4092440f8eb2007c02585a50b46167c2b0839d04da161421e8441086609bc1438661081e13840a18955035d198663c89e305c20122207c39d0e8e1d6400f804b08821704a218de504de16142d185a10b3e158c13685f30b661d6c25884a51a2219843dd8b2509921b243ae89611be2136496186130c5201e442d84bb081d1d7655a8c268eb72d447838f111cc6077446d8b348cc313bc8ef81ae80974bb4330804a8eb3020c3a386bd00991d1e303839c83eb07d4452937b1ab511c6238843508e51d161168e1f07051d061c991ae844b034c11291b306e61cf63f683e90ef647aa397d0c11d0e0a52393c37316ed1c961318e388e471384045471b8c224802382d4f9032e0832141c569056e0a0a006d1250ffa1dcc0eb9541001a448221fc43f0089166e162859a8e0707cc40d46e78b464bb2372c01f11791b562d092ec8da72f44014882b17ad0cc6aaa82a92786096481386e706611b161368a1e8d3b43a40c991ee8d374dac786466b829254b20fcd1b303f2457a329d0ed23860a521dbc13d076d13ae15488d5282e13ac02189592a9220ca325c97525a1151642a8fd6878b0fac23284808327064c0f491d1003e079c05f876512c60f140648149027a1514243848309c6192a2a2c1e923a2007c0f380bf0eca258c2a2826d081515160648545027a19ac277419383d2474400f81e7017e1d9406484df09ba194c24082850325151625380bf003e04f4266814912c6360c19f419398d209b40f485450e3e079c1af84b10e1e02fc0228193003e05244b18e390d173dbc78f466b83d21b0c2a286c5008a064c258801f062e02fc634870f12c63d4c71c8f1f12f2322c32bd53b1529194e09e8149106e258c325c0e31c6918fea9284528c0318ec32d45eb871215e43cf43a987520c4a2f0d4631915172e22e844c8b53488486290db06b50d66abc83588b2b1a9c7ac405b86d2016a2c6c6e713210d861ba836082070ce4081458791fa161a2acc7290ab10096009802484ff1b9c13f428f8cd20a3a2c5c5a70d15005609d8014856b008c15a44c5866620fa123c9810ae5043e12384c481f3043c623408f811e03e2283c2110a0d07160e285d68b0f0ccc75845598e422d622abc01f127914b600f863e88cf007c2334525808630da24ec72516da237a23fc0cb07f238ea22fc2311c79114e4aa84ee86f71034057844a817b01e492b820106f500a60458b15005202f458c83a5a352134a05ec08b017a2c54a31802916320dc4a218ae0817b02bc51e80bd22722b3205ec0af017a00a458c8a3d01162c5437d8dbf159902f6057808b162a2b3405e8a3c849f19fc1f7408b88be28f4118802916320e9412784df162e553c58885bd159a2fe406994bb06ce022a1d2c317049f137c51e88c1162d00a601483a5049e19ac4d0424f874a11fc58b80291c52134c1278aff08a6558a127cb170b7a12741d280291c52134c36f852515e22c44342824f0c925432292d41527ca521c34d878c893b2c5c1d28a3d005238a42698227162a12742de871929aa) (ReplayFast.packedGroup 6 0x101c29787c505e643b2346c13d119d18fe6398b6728c5189e2cb85991eed16a62b1825926a90a9e08684c5054d16862648c808b3f04349c186e704e1161e26483b48b0b12bc164c2c90967181c00b42e9a10a2c7427742c9859210f400b42c98106203408684ad05d20b240f98153096611b45268b5304662d5c08685f3165e0fa43098b472266547c47f44b382a6020c40681f3021a12b417482c908da29341438e4f165e2d1c1f4415380da054a166ca8114fa144c53d42c98592043416342c989660722163c2c9058e3a541668ef28393043481040bb850e0a247708ef51cc202442c28f051dfa02ec78081c91dee3bfc2c0896a8b0b02ec00c8f008883137c37340bb9dfa02ec21e8ef7088239842198efb012615ec77f896b1de902ee08680171dee3bf4143801f1dc2020c240828908a2398401c80910b0a362c6fc8ef50b0e0b9c2c495232a22155c2e68efb25c202ea2c3c7352b8612fa2c2cefd01060a24730848702be134c77f81dd1de915c66a2942505323fe20a9c4ad05ad05460a881530ea5159e5488c89182250ec63e452ba1fa3a7a290c39727363d647aa8f0d1e761a9c111451b9fda3fe2286c9810cbe1d0a281c5a329ee549a27fc3350e7113d65858b7489770e546298f06893f4dec71884ee893700847284457a8ba18a2229c10d05d902b64a980ac888717744149534883b00a408f84d287fb01e427f43e392f2200a1dbc4af1e5d0a0e1419019058102ee05d81cb00550ec63d9920e873b30848ff912a87270c9458f437f893e3222193c0c9076d0b5e193837f002e12bc251843d04de0e4c7ac843d095e3a7c21e8f53087a0434786843d09460b5c4b38f508727110c0868e731cc6395c4da8e711cee39bc2bc82d70bba18b438e437f802e10dc21e8f46864f005c257810d10720c9c21b8e0f1be638544b384a31c250c9e00b84431bd50ace4e382b285ab106c23942c383264f12125c37f04960c9c16a42bb81a61d0214bc751161d07ee51a83e91589056e00f90508233080c3e188448117007c2b8408199ee377c15d404d81a61c0468b872f0fc9012e36b8f1e80330ff400c8e5f0b4a007c35e9545094a012c040858502b6046402684b1011607ec1968a8d18f2083cac88b6b1e3e150444082970a1610d43be408b80321af408c84c90962161497884e1009a056c72f85a5003e12b428d804b0102022c23b8dc3164a5454227871f01c64cf41c9826d050a0b9468d80c7139a276422982c2872732345868bcd18fe2d4461f8c850c261a3422b81e08117006435e84c909c2056c2d9808b1bca0e4c63d8a9316a24c1a1c9ca8523e60e4c58f8b2310322bea1c9d1f300f21efc3bb878f10160f8c4b7916707621afa08cc15b0032007c35e92f12a8a146c04085850b66057c39f8b2507262e1c5bb8a5d219247cc03c8ac10b0e135408c43938cee056c35e80190096469c72f85a5096226ac1c9826d0d5a3a5416481db1e210e4e00c8e5f0d7a13842d29545003e161418b8adb0d5a31e215dcc7915b5056e00c84c90032397c2d0801f0d7a4bc4aa284ad0a36012c04085850116056c23b8b25089e545439f80af04da09bc0668217009a1384786889f1bca1364961820b872603ba0b0c4b11d6d056e00c86490b66056c2708de528960ca45828acf29522c6a0adc01902b607ec2708019095a012c04086bd0b0a19242d98de502c21034222854111021b24a258b5109b24b0c30881b5097614aa0fdce5f0b4a1af49789545003e16140fd8c7924a60cb410790ef225107ee00c86bd25e2012c15491a72251056e72f85a50d7a551400f85850c9216cc0fd84c51bca056c438887911121fbc358831718f21ab433b83811bde24520fdc6490b6607ec38986a9111a216c3ae41fb8c22056c29088790d0a1a0c3f78c352ac62d7a0b0d44b1bba13620adc6110c4d04665b0881917150066256801908a209bc242851b0b66012c0408445081a1d3408c8a910257035410541198c22082c0fd94968033397c252851b0d7a12c400f8585277e5514256804b010216cc095826d04de0e7415d844f089a0124242854d081a126c4848161083252c4110801916ee056c6448c85261e1c5428140198d7a161472f85a1094a146c258801f2a8a09b4137839d277e012c04084ad0576113c2a68049093605842d289f521ea046448488ab0256107422989ab00322e54628896088a719dc1578b6a80331af42c28e5f0b42129428d84b1003e5514136826f073a4efc0258081095a0aec227854d0092126c0b085a513ea43d408c829b296208844848f73115604ac29f88470fa600644b0945a80331af4137851b0b0a007c2529545096209b41ce93bf0096020425682bb089e153400c844c883b1af42c284a50a3612c400f954504da09bc1ce93bf0096020425682bb089e1534226801913fd0aee2c286bd003e146c25295451cbe1684258826d04de0e7409593bf010216cc238848505750e7610b8955098e13ba15dc2bb195e2a8c1198dff292d0aee31f8470825704ac057826f0096007c04084ad089a113c242851b08c2161435e93bf0a9a397c25886490b66012424d816129620884a2580810b0a1af49df851b08e2107400c412b8256129428d86bd0962007c2c293bf2a8a12b40258081088a12142398209042e131ca5884f48257397c2d084a50a36)) (q (ReplayFast.packedGroup 6 0x1f2c1638feb22763ef438a8ff90d562eb2229c1f1071e1ad41448417013e4c4c9728153021a016402f8e3b280a197c2c481ef024a12c424294cf1d723c7a20bc38f0ce2027c989810d101a0c061c783010d42098c137815303de016402f81af1e5e4e6c76b8cb71ea90e3e04f931303de0434277838f082e0bb440684a7260a1a5434c875c882f0e3c0a9826f013e098c08684ef26f64c4c97284b10cce0a1c172890303de0a243ae89f3090a533a1c7c26f03e207bc20b838f1d6e097220bc153013e13bc98981ef29f2129c382805900be14d498287290e6249040d784bd299d0e3e04f8263021a13bc9bd812d0985027e2738085031e065c03f809f13be1c1a04fc15304de07c404f825d058a12940cb8173071e12144c68f2f078e4e6c7a88e9f01fa14aa1c7c10d04de07c404f825d0b1212941438649010a063c03f826300da07bc2ff8d3f071e105c7918f111ec614bc72281bf101e1ebc49544178ade157c38b864529aa2304a72831f17650e3e20c87ba84bb0a1c0f79211115e14349e38574813f01fc08681f1032e04b40f78085031e105c17682ab04c60a24143826f02a6139c4d5809f096a07d42338b471372209c0ec8f2283e3181c0f7c10d03de07c41378083090e09742fe86030bba1f4c1c7933f10510e3e0f8826f03de17f40868083090e097430187d304c6127c5a7425d82a609bc37241f181060a240f88487085907c62438e6d03de04340f8871309a609747d781dd1f2d09760f780190342097497886d91be909760f7846f021a1c4c2fe828704ca005c243875b0ea6168c35c89cd098a00ac4ce86df13b107c60868271002e121c0f7810d050e1c4c237939b28f216bc95c802b23e21d6a0f7c08305120a1c2438017013a07bc1df845303e205247368f1f09a62f940ee8d0283e307bc1448083090e0efc2298287013a005c12e8f2f021a1feca7c41ef821a020c2438df91b160e3c3a883a703de020c2438289050e027400b8f2f03e218fc1e38e6d1c3a51e4048896b1ea507c6144838f0bc640bc0f88237040e08840868083090e37e46c58751074e0a1c04e80170be6098c38e920b15b6314c26692a727350e3e1c782890106121c08683bf074e07ba1c7c083090e0a1c144810d077e0e9c1c743bf896210b21c7c09d0106005c6fc810d0a5a1a2a04ecd8b1bf255741c783bf01391a2e345939b0b2a26ac26688c3294d14b608692330a5a1ca438f85830d8e20a62ca89aa83df27ac0f747fb80be1482372c6e5273611ba261c5f305f226ea153c10d054e130c2774789895e1d32358c3fd24f5006e00d8023021d06c650d83230361177608683a68a4f003c78c44f3803209c2079ce4701e5110e9de8c310ae50e362ca89831d3e3d4c7ac8f511eaa15e42ee838d0c5a03f443d888308861e243fd84f109e625147a38e6d04c63b5c12085990f46173429386b1215516562ca8f54813f027c74a45958b2a3c32413ca4d0d522cba16ac5730e820b52208c0d3082120967518f1105a63c8a1b4d0d3234e057c2698c0b06d23a5c08f872286d3134c605836918ad1d3e1188a5a800f504c003404d8c26013201dc74f007500b682f8896803f007c016461b803e186a389c01f0e250a9e00f82a685d3007c1744283803e0a0a040c01f0101041e00f81068957007c255440f803e103a092c01f02490cc600f8330848f007c123449d803e1272410c01f13e913ae00f84ea9033007c55f45fb803e17ea003c01f000d1e8600f87a0902b007c8824315803e0c5225cc01f09711c1e00f87069027007c6694213803e084a3c9c01f0f25204600f8b128943007c250480f803e25620e6c01f0399203600f8f849017007c7b94803803e3f123e9c01f1bed131e00f84c68a23007c28847d1803e2de23e5c01f18f11f1600f8a8c8f77007c66447b7803e26623dac01f16011ebe00f88ca8913007c2444137803e04da3cfc01f18911e3600f8a268f03007c3e5477d803e263a3b7c01f12691d9600f89128ec3007c486475d803e22e23adc01f11651d4e00f88b08cdb007c33646e1803e1b823a8c01f2a211a3e00f868e8857007c2154741803e221a39ec01f0ec91ce600f876e8dfb007c37e4169803e05a22b9c01f0ae50eae1d580c68e6b0c8c88e472d8e5a0b0a397c9750ef100b6016841b098d186e30c861b1c4d1c769bd874909dd0156178805516c91c4e8828e288dd715dc79345d38cd231720d1c11b02ea068a218d39b07eb0e2c00b40738be601cc11394c922762f2ca4d917080e704345298b351b4a01cc5ba438b8c3a10f47f74297821a09c20c3c4e313c105e62fa818682470a5c55c40b587ea3b9c2ea8f36808312c43da400f801e399421f8f1e801f3c7c2578179087a3c9c2188f1d0ba6024c1c58f2307ee01047048031015e3a5c0f9914b09461bac790876b0f0203f466880b50246205403c806f1266003a0bcc4af015e07cc0bc46eb8ba6419466884a31e411b4e1188456882b10543e8430986120b1a364c4cf076915161f185448d7b02bc6dd46b188723cba356d11f094a3d42101c865104223b43ad41ed8b020f748668cac834702bc07381ed0346080a2b3c56719151aa611880d30e7a0e02097d55504ae007c09746a7a1a214bc75988948a5f2e345a886a70a5e46a487246a789c225c2297cb51027a3adc868440781a6) (q (ReplayFast.packedGroup 6 0x89c040409d83de04341438289010617fc30286070036027c3ab809d015a09c41da80c1018e083c3e280e50a12135c338806881cb08440f7872b194206bc1648446818f142c26b84a705c9030600d875703de10dc219939b2886012a056c1ef0bfe181404e868f0c0e00642e0806927621b843be84190bcd02760f786070106006c14387570c0a17fc0868743013a006497893bf054e402a04ec08309de0a240f786070106006ca21809f021a09c41da860528ae050c99f90a912aa1294256812503124e6c0394081846a1d3a034c10d05ce0096041801b80d20104086808103de027c14482870bfe181400d80c1102a13bc25081f3198a1dbc31b401b810201a404e825d0102027c086809d04e2093400d80690be617744d5899b1ff23704a12401b810207bc30285ff050e0a240348743013e01040868433087a009404e825d04e2006c00880c7015a4d8c39b814119c902b604f810d04e2093415381392572039424d409d810207bc30285ff00d21d0c08685b300324fcc15582a70271006e00d810d008201a4040809f05120a1c0f785ff0c0a10cc012843d04ba332c05440258d1a07cc81984a10c6e170a00dc08103de10f421986050bfe0a1c14480690e86043404e856325e2105c12680e503c60ba41538953015a009400d93630372020404f806904ba2d1c1ca85e10cc23ca4327837e81cb17cc1ad8dc12441027604081ef0c0a17fc0348743008204342f9867b0e820a9c1ad86a70272431430989ab046a4e2a040c09d00d2010404084771bf24bb46c58e2d0a8604342708d3908a60724144812d034245dc52b409d89c2132404e40a9821a0a241438f091e223b8c7318d2f1e0d02760348041010211dc0868289071e1c0c49f8029023642f2040c069021a02742c48019095a13842648f0d010234e41da8724813b02a42ee84e100d226ac020810d286234e422986af036a0274137850103f502a6034810d1f6617744d580a9182a230454040a9821a3e5c37c8fae80d3137c054809f01ca01a40748f1f08623432074c4df013e02a40c3829680d301a426f80e5021a07bc0548041013e0a5c144821d1d6e0edc0c3852081cb01a408684df03de02a4020809f052e230c14480e5204a061c25e40e5821a01a426f809f03de02a40208297086610f407289db11860a1c0c384730422143c1af8b47098503964ed902102ba13343d381870a123fbc2b740a989ce137c0f785ff0c0a09943a986c10b661a3c1438069021a17cc17c80a9074e04b4810843303ea1ec4321815d0a12182c0728e3304a1039672c813e815317cc15994371092216c31440698082043400c861b0d761ad447b95230032043443084e7095a137c258809f1d6e13cc0348301030a0e2c629409d8b06545420795450c1210ec81240418512020c020809d015212142408433087a181c5c4934d289d02a604e808300820434054809f01ca0e9c216860709be513a072c0830152027c137815300da039431c939a81cb17cc53b845f181902a604e8083015203948a381f308da2d22072c083021a17cc0f9846d14a613cc1268dc1166902a608680a9074e006425693808153027423681f31cda020c08680a9003213cc9c18430815329345a685f3015212d416b807901d22accacc84e116a502a60418041021a128c83b8fcb021e479c27080a8813b12bc08680e509620e9c08784df135602742c18594813b039408684b1074e12bc08784df1356165402084af01ca020c08684b1074e043c26f84e1094e042c97692f10daa55142d482bf058234fc72c925b040e175c53f8287299e0272087c08303de027c22a86050e9a140c9c040e581060104085810d050e039457a847f29f1039602084af010612142408605269a13842a181c50bfe181c2a0810b021a167c4d888e7041a039408789d304e234fc2d9814f030a50c435781d104950616041810d1e0e4d8468640a989be092a020c04109c21614054818501060434786810d15b634e47e5939b25da1b542d2830e830b137c02040a98106010424080a91c4216242a086070bfe3a1412340a98106120416480411392127c264934d09c202a455e826f030a0c462298d38830b01b40868f110176398c78b8a051e1221cc0c28ade8153010404184c5021a150424085ff0c0e1814270934d05922724138859f050e11ac05483010d2e0c443c686e320662d1c1ca84bb9a723c1a054c10d15b612ec01080a8898b04340208543010613849a684c9139217cc2d995270daa09944f6830f1bca2b6c89e449f8392043425882c68083020c08681ef090a127c1648f2f00820064242809f021a115471f938309e5127e24f8083098a027c08682710b06140a262c083090a07bc164809f021a1a6c3a68454893f020c24281ef021a4e0c34d82c908aa09949cd44558be629dc60887a918190b261cb82c9087a0eda054c46f0151114e4d5810d0d5e19d4a184417821a027c9768270871f2d9c783430184b21d7204fc09f071e0c04a7c438f821a07bc04f8289082e07c475b812d071e2d1c8a58826871f027c086812d03de3adc143841703e201b43ab84c4813f105c1c7809f25ca07c4131806d03de043432485890d6a1aec47b845324063adc252849f280a115438e925b029e131408688250ade09442768716898b15c4261c77f1e45127e17c810d0be6) (ReplayFast.packedGroup 6 0x13dc0488eec82630a2408680690be604ec09885630b5e169c2d5891904e212540c2895b027e081c0cd82ed08da0c4c5cb41318bfa056c034873f1241049e138804582220fcc79d80450032080c1e38f2f07b204c413582631e1a015676b80191eaa165c0f5839f0fe6412402a859d1dfa0bbc18d8321206a1ab474f4111808a12c402280191eaa3a7c09382230221049e02f933d02e60704a478e9f072e011400c83c704d63c3401e82691aee03d484787fd0f16049c1698f1e84473a7c1318ed703820e5c0228019078e3d541358f3b033e3c3478f82d306d60bbc17883211dfa447c83b8f508383080c797419f80324e6a098c0351c220114258948e8223080c797811b291e16cc9cd82231e7501160228f59073209bc7aa85791d3e00f41cb948f082e0f6486a85bd04d2017c6bb933d02e6067c0cd898303823d4495489f1022211a40984417882e09bc1358594882f0e6474f8f5912821fe442b826f1eaa105c7ab91470caa1bdc78f4417a91e04344c1854e87330e642538f5087330a247ac862d027e3d5c1cc826f1ea90e6679d83b7072e0e1c86a859707321fcc3ca9054808b01147974203895a0116022843f1eb10116257843f008a10e48308e9f1ea63d1c2be86f5040641ba1fdcc6d1e4a1be437d901683db3cbc74f8e111e7607b47ac439d865200a21cac00103110e4e40c85e8871f495445a829b28510e361c68c8b071e1384587438f871e05cc1c68c8b09be34ca1c7c38f152a08ac1c68c8b199e16821c7cbcf152a01bc4fc89f70e021fa44178889071e0b141c98c8d072a32041a681c502ae040492694d90c5a41344474395871a13246454393871a137c645438f871a322c26f8c15179e2a541c68c8b13f227dc64687470b410e3654a8657062e0e340368401179d0e3654a921501a62f3a1c5c4e7048d096e227844d08321212123c25b0d4e2f3c6468a95046627e44fb861301a60e0c92b930105fa345ca44921b0fca16d42dc90c10fb2091c422425b85de2a54646924f1092216c8218843218208cc5e780d3108a56cc85680f100a2413c01887b30ece54f403e404f9222212442d904310861f64860884f03561454119861301a6104442290d92b66002c93a92ff009e166404880b30aee096c10e437f8652055c1a6924d26160e12090c12125f90dde5d28e2886bf44bc226435986ee0d0494f43579dee3cc4762852686631ce42f88572861f08e48f743018afe21a217bc23d12350bd623093a685d338447ac8eed1ea61bd424642e19cc239dc23e8e7085af149c79c86f71e6d0b262938f21223e3a5a160c96500550afe1628e8481a3034407841f18326154c0f842b3a52207f2153c4990a790a9639a839322390296270806880c70294031429d9e12381c14e84a3095e12b4137838c85470b14a02429d9c0e12bc1fd42678c26034c119853f242a3ef486d805d1086213c03780752182436487685d50122096c12ecd65034a23ca12dc5290922413c0a887b2834b034c0d2424780a208720d2c1a9034a194a10ec5d5012200c403e82a50ebe1d8c82e87a30eda0a8c6ec4211881a1c6a0fdc39d081a1af41a541f581920d2a0f8c5d7100507be00c8f2483cb01d43b841e38646429a0e8c36306de0c8c55b41cd9382149a0e4c0c50289071619487448373547c1ac41b3866a0cc20d7c10d051506b619684ea831304f431a418594fe01a20b1c08320e1053e34884fe829704f429240bb81763c0a09fc05f2a0104e629c81ac824b0dcc0f24119a7063302087c5770b2501ee01a807a820f0a143f840e9886a2822047c2c514ad00de01b808e81c7407470340e187be207a063c57f19d1030623a85fa815b36dca3c4001833e02b4136883507b2138424380010c3902b61368261033e0f642708069027a1ccc9c08487090a0324468844d039a11740b1409f99c21d9204ec9530a9901ce17a82f7023101a604e80e3018201a426686e680d30274266810d01c607c4060809d0b0609949bd8019015a4bc480580690e8622041ab82ed03de17fc144809f050e038406390771016455c242807281c7027426580e3095e02b4072c10d04cd038e072809f051202b414b824d03de18142ff81f1013a04342f9889d01c614bc7848e631e26381c72e8dc10eb10396266809c81c70a5c30285ff113a4ae41c540e19abe02b2060c4cb013902b60f78607004902760f8809d0049017602e95b0813b0434056801905da07c4034810b03de17fc0418289050e0274a21933f047a030437385a3036634843a940c1821a02b400c82ed03e201a408581ef0106027c0638289288603043d7933f0b661814143809d0be6049425e8d210c16038479186d30e2d03862f994590c422452060c083013e07c4242952700e70edc1cb874d00e502b6041809f03de18142ff8289050e0b140f8809d021a09c41da9443018e030424280ad072e0a7416483b7020e433c1768a730ce20e2c29740ad810612141448e6d058a4e6c79783c71e3e012c00680ad1d3d031e0a583aa81830434041809f04e207bc30285ff050e07c404e80c1042e038407187af0f8a04dc0df825f05da0b9450086710e8616b2060c083021a027c13883b503de181409284bd0cce4ecc99f84ee815b0434041809f04e20a1c0f78d210eba096c1438083013e0a24158810d08ce0b842908f2e8103))))) (q (q (q (ReplayFast.packedGroup 6 0x71c61191bf081a454c1a58b4711d500be020800523522eb44d989b704ce2bb2002c005006600ba002c04104662cbc5ab88e329861c0425f8b47000a1bec47f927522a621dc40e8076806701041198033062e13941938ba109ce184c4d5946d181500be01780338fb60102017c02f02be2aca017c02f28c60102017c31700661abc5d68ac506ce0c745d08b9d173603240f981bb18621a4c7269033028e04d471d82592a86408c44d866d011209940174033808208cc00280d3008200cc0c88e011f72138c7b74033820a553c2718032820b010403480c903e6046c082927b0232138c7004105819207cc0a3831727724554082951f0eae10342109355135209cca4e82571c9a0a920afc041124e248c1338b2e80ef103420c807680e7034c11a8613286e48544858fbd00ba210c0188577218238ac86c4005a1ae210c860884b109e184c899930f1b7e002c86c90ed00621dc41a283470822001403981770d4a0cac3eb904e82b3010411490d70396440c8d48057284a26dc4d98689168d002630990ad1f7a16e435280050ba217e4432905d2092036c13d800901ae2d9442240db852a0a4c06d825482ab16d4307931082a70bf402041518072098c277826b26f504ee06a81fa826310341f6411980821ac4a004105837a07cc28584a9089901de5268c211699010603b8317020a2ba402084e3211903763098231070232445fc87e50aee0de406e410589ce26ac03b90c509ca29f45d480d30c2605941188077062e01a460885bd297622fc126806d03a643c48e682aa80ef2ea40828a7d0e021fac42d87e50fb243043f6877b046201dc1ec89a3134e184c0698841243642b487691af006202442ea85770b32014410e8115092205540a883b0822b43b4028809100620972082ca7d0e021fac42d9275175101de0828a7d00ee495a082cc11022a29f403c8ae9067a26ac2de82310209045653e81151752184c118870126021f942d990c1127243b208ac039022a139c0208ae8822b00e460889ab0b7a09bc7894105938e4c02020ca7d182201045fd811500ef034c5d44041975229f46088ded1356015c03c822b0c2621040208077208609343f587490702081c6a291fd180903c626f89aa8143152c1bd81f88083139c019c0d30052137c6058fb91835005e26e8016805713a476e401789c2057c0158de50066005c334867709a600a4aa783830fd2132425880f11d2a107460b402b84d6005c33b8033021a469c0af802b04da07341b44033802e19cc33186690cee1384019873f08ee181c8d5801901420cfc1308041000d028600b91ab0cd219dc270815f0142077c25d40ad8fee219c77195391e29028600b801909c2181c01986730cc619a439f80a104c6132462d80068143005c00c803308ee327c264827107ae3fba020c4c92306046200bd4a509c21cfc0af870f002e010426f80a101060434490870b1996158c36f80a90b360c42050c0171bca180c041810d0be616cc97888810dbe166c4d580a1286204ec36940a1821a02a47848581289501060af803309c25294387873f0e161b7c041848105fe041426485fd0082141c15e805701060434014846f005624fc03c8e0905da1acc989873c80831cfc01994a50e1e020c24080172a1e0414264815f09c20af402b83b50dce119429b84b5027e0a5a019c1310c0e04c426484dd14fe082492c8c9f00821cfc0af8445089e0bec38694130e1e469c050842f08e21b6c00c84b1076a056c1e5933d02a605640568f251c1200cc797839b1f421cec1818ed082b304c492c8c9f089e137417d844501421cfc386842f14fe0824a0984710e1e1b6c0ad83cb267a469c0af804100324e040ef41539d2e2d540ef413b849638040e8836515b904c60af84d3008229fc110823b0052137c26e84c92a9e0e0c3f480f1193231bc6f68a9681e3055c3c7888920ea047c60594ad13550106020949e811701a4a4f40738c26034c039840680e301c44738b1080e31a9c26c86132586034c18b8de5156a2c448d580f1052a09cc3ab8071015e022c0d58af719720dcc8b940f19bca184c06987c321821dec43787bf01e251ac0368b2d07d101c69618ab5026202c40598b111bca1a9c56d834109b2184c0698d21051617cc020875d08ee164435f927510ee21bc3bd881d21822bac8bf91bf052a211403883890bb6437412181a50f72194c24887ad02b20952098cb1123562ad46f286a70682136430992c301a603bc736877508ee430440b86bf052a46fc13990dd0eae1ef4045875503564a92045c61301a6141407787750ef6430443b884528d60bcc627854b18a9015620f8423090500e6135808301160fcc20283ff08120f647978e6d007255bc78682630a42015479d40e5858a553a045c4050089012e252808a8083020c072813102a611bc020813b01ca0a24143813102a6043403494431e1a012c35382a91c9d054e9cd815307e904ee26f806882630434020801905da0394137878908de00641c68f1f1eb21be47a9404181ca01a400d804100ae12cc303860302624e6c00c840f27e6543c528413188de006a072c0e5088201a2072c131072e12cc1db80e5003504c6086806905120a1c098801b02764dcc0c282ed027e161c14b4185851204341df875d13a24ebc09f92b7052d04ee1e385af052e04fc7368f2f08da) (ReplayFast.packedGroup 6 0x139c06f810b25e24d54270819922d61cc40cb81410e9a121404e87611041037e06f921f0032066427392f126aa45ac39087290daa1c2406f921f09ce4bc49aa86c509c204f4686838d0ace45f450e4125875247d206fc197033209c400c819901bd038e071812507ba285c9b082cb1df107161f5811483831134397828a829b138400784af00d212b41ca870f00e60c5c19c814c837b1c3c1f1846d0b7a2e620a7c26d029d06ee0a1800482ef05dc039400180023c4a0d2cbf7090d01060209306832301a408a844e830b01a412d416b88ea058a0b3c16702d607f48bc4177a95601d20afc481157a4e6a0accbf7000903de073849102ea03dc1ae41559c92493a0a9c1ed1e19053e00c807282770ce4002412d92ba0eb2092d01f1e1104663388004820b12b40824115890e172c2424105895e01ca078c2e701bf408400240db8292001205cc559123902866e18bde813304dc00240898962163a03ac2e5058e0012031c46900c501ce096805385da0012017c02900e600bc51880751d6629241b9805322062912029c4df00a501d6029807509be291203ac02f146200141b780732205014e039802f1462014c5218a4700ea0014a18836f27a20494524801726a2291203ac0751d66292203aca47005e014c5218a31024a46ca039c053148600bc51885150a2e291400b8a4880a7014c5248a330c2613c40178a31116e22ec0398a451bca0dcc8d9917117f21fb43f285f70bea207486087d90052370c51f80df237646fc13980990eae46e451c86cb0a3a18c462c407380a6292401791a91461014e0148017148a01a436e8c3d1d6650c43ed402f80e600bc03a80571492013c002837100a629140348a33244a1fb4014881d038e07d49d48a3e80eb00bc03a8057149101d65218053148a144c0298a45009e2614002402f809e0014523802f1492014c522807303aa132c520402f809e00bc014407380a60be403a8073149101d651d8053148a390402b8719148d01ce0298a45009e01be002805d86e2518a029c0171492013c002837109be291ca18864f06fa1fa444484dd183228ea027cbf7005100ce192953a802b08c41c187e9111220bc3c7815722ce53640e2924d070a014c03a85b507761e0c83f4005802a001401980f08083035430882310fda1f943f5877b103a216c575845b29b601bc2cb85f70bea35e42df86cb10ba0fbc3ff8687077900ce00284e10066013c0208c0d01aa18444c9899500ba1a841188d3915be1c0443f93011a3a522468b87e90fda1f9403a806f0b7216d42fa882f103a458c049837f250e200427e824f0f4901060278033000a37b40208ae3270a1324572405d809e00cc0028017071a308c6f6938515da1354612404f8066001400b804f071a37b42708aec809f00cc02794c30fd6216c02e8ded298a0104562405d800a13840028017003601746058dc308ee0284607405d95be264c4ca8033009e530c3f5885b0fca1f6486087ed0ef601745ff86d1173e184c8569275108244e43e090ed0a3a16e42fa806f022a0d4202ecadf0066013c1a08b9f29861fac42d87e521821fb43bd9275108244e40f290d8809f001400b8373009e2d247b788e71815013e01980051bda13841b98005002e2acc0c888e70e4501062708004806700cc26f8004806700142709431146a26ac0f0894f14ee005626e8005806601cc002804100ae2a04530801528c61bec7de401580ba001400a8a610c26015c540804100e602e43b5904920ba435c899930f108617d427384e321821c4451a8a77063a16dc02790e301b501ce11a8040802b0104114800500e626ac17e8015146901de13e8d7680e70014039405d800a010402e8a4d00ee26ac17e8a35045200565308613002901de002805d149a01ce02b8a812352010202ec03309ce0014019805715020104034805d037630c453c80c9206639b403982cd22aa4d32039d103214e30e40d8814f0cd90176002803314ea013e00280571502441c0204033935600140198153146900ce0028a610c2626ac0208235002b51b42728a7680130eb400a87c9231e40cc1bb4005800a26ac02082fd001208cc5d0861328da00a42728c0a800b015c0024009800a0104034803309c600bc02e8008805f0324a5287c9206620d400a8376801300cc017804100122e8c5d38b2f08ea14547a940098082001401984e313561bb402780730a2a0022027c0410066138c4d582fd005e13945734033800a00cc02b89aa806700bc002804100d20bf40198b9f15be26544c98c0f009e20d45a440338b7a1e44a6a402f800a0104034828f135600bc01980772336455420c92f3092e50dca31884703be300c44488fb0e1d01de0208233181a250c5d14033805e0014034828f1356010411984510c2200cc242946d015e112c5cf840d23f246fa017c069008200bc02ec033015e08441a5403381aa0172017c00501820104034828f13560bf43768ba315c60ae45a6800928c62e8c069804103ba0172004c2332256055429d90a7108621244258365063e430442d8008800b01041198069000a46a45d689b71366184c60f802f135651b4123804f006630ac0e3813b184500be0178041000a46a45d68c1f039608cc0ac85151856136c612803307162024611946322aa2d1a019c041000a46a428a8c2b175a307c8fc81cb00d2)) (q (ReplayFast.packedGroup 6 0x3ae92790a5246d0376883803281b30cec337405d81b203aa019c03301ba2b22019c03300ba2efc06c84e117790376531803300ba2efc06c8bbd1bda13745dc403380ba2efc5318017177a021c06f803280bb137c5de80571782017400280f31592298c06e810281e7137c5de80f3020746a459940f389be01740028bbd14c6040c07941078402039c0c04103a31a02bca2140f389c62ee202ec05d177903ae0278bf281c7015c060c08701822f3407183951681038e043946306de001419c948a81831394043c087002e022a043c0e301e62d0456b806f002e01a400286af023e0dbc0758bd70a622f340438beb01822f7a079ce410fb5038e03780e3006700cc00240e385fa3acc01440df81be0ce499f40df8cee0366037804f05fa2b64a9d803328c60c5c18f8005176e037c5a1813d017a036206fc365025e2f02055c0111d2901be537806f000a0c940559387149502ae537806f000a0c9411a804f14e21c641c18a650fd20eb444484cb0c9248fc534406f809e29c429c808a809f013c5378a6700de00bc194939914962fdc0028371269d01be0278a67235220d4525404f8156013c03780dd827a0ce405e80dc819707f4a60404f809e2b5c055953b28c60c5c70084d906ce11e45df404f819602ac17e804f01961abca9d40cb815608cc09e80cb017a493c42787ef01b20e0c11f831f06b62ebc5dd810281bb040c0c7879e81b304f411b81651a1e52ca065c3172a7502f6066895500da4852055d1a916820bf455880ab166a1f6c2de8325063e53540028b310c92050c9cb40ab85fa13945584097802201ca047cbcd00ae0e32043d225135a1fb4057881d0bb20d2a033c4af029d018e2e4826504de1b143a480670e75009601286f50df63ca2012cf230dee3d9a008c011095e00940348063038a0fac24380c9090a119402182f7004a01a4258806300220fac24384af038a1c3c06180c9090a119422e8005033206340ca84e701e20574411812501e6177c3228717064a2302031c005010e018c106819909620e9a031c087004a01a42578011000a046c2588097008602ac06184450772023c11e80630e5902ae0a59056812f01a422780690e1e151454f8ca5012e329c27384e300520ff41c6409780662a7a043c02500d212bc00880051a36021c04b813d005201a408d84b1025a15141c68a9f07fa329204bc04303ce07a40c980bf01b226a4815408789c6132c257802500d2346c09e811b00520be4aa783830fd21e3c0c18157192e54ec54b402780520c8c32e83850fda055c4259437192d009626e8017004a12bc00880970a82150c04384c9004e0324693835f082a33aa013c4c9094e025c043813d0a86150400b801109be001408d83c5004e45ec05580670f0e00a4631954f045a0e0c11780bc815704d466281fd28222832043c543002e004426f800502361384264820d07a211dc232891b0052134c1138087176a31d46c08c6e812f005c01284df095e001408d80970156113c2708029097e553c6f28383045e132405ec7e918de2a5c3c794448157010c00884df0962001427084c9041a023c1da83d5067e16ac0f84097895e005c0128d1b027a137c08d80292a9e08b41c183850fd2055c3c784c918de511454b402b9c323cdc0158f68810f0f640d08029090e132426f80bd127d004e200908c8023037c002811b012e12c4810810b002201b401c826f0316098c38280ab0036129c0ae8e290a6a4204145827301ba1c740098c5315f206c41fe815515a6144c56c4013853a1eac789882d0719004604b80050962408408580df002600940088265010e032c14280e3020e317c13e8cc4820f042c012826501960a1481980dd01be393472c871d0e861cc42e381470972222a065c28b01960fe482040dd84720a14083856922ed021e06f80970962004c0128005204212bc085808f278a129c0ae828b04e605f404384dd09be03740e88d270342422a0e8d2d10ef2113a0bed25b199a36141a9408784a21c5c191921b2a761eac5f84013802e01a43874011812e0014258902104e216a4257810b01be00942c78013011e4f14008828a8027025c00284b1204212bc01282711fde042c06f80870516004c13984a702ba420406e84dd02820f0caa787db128d03761c68d390f55004e04b84b10d4200142578fef01be138c1c687ab06e20c8c18c8e09005e037456540118022004c141825e815700e4a7c4097896205f41d684af000a09ac136810d0b1e05f40c9828b04c2037c08d84a7026a051c07190331aee09f405582811a4e131c63180291e523c8c793822f012d05f6136826b021a12c42578fef0e1e05f4686838d1e463c9c37a91a082fb043406f84b10e1e12bc136858f094e175c130826b09ba28a420581d103be496c0be827f102105f6086810b02fa0adc1618561051627bc3e8848283bf0bbc2eb8005168e382479281df19ba158c0be41df859e07562748ed083a3037c26e823d14520434258870f094e12bc002820f042e0c14396917505160504325850b125d015602a850882fb042c14182c3115105061a5897513dd006e03480170035038e516820c81bf139425780df033204f400284a70962138427384cf00d20574387848f071a159c28c8a1c81bf037c0cb817c81bf065c0cc800501be05047f7801901c505060cb819904e2) (q (ReplayFast.packedGroup 6 0x1b4c56786490be611dc2a240158012016c2708ad68013002400a801714e2016c5f98ded09ba2f3a00ac05b0002002404580ea8013016c0b98087045a002402e8a6d12ee25cc19494711bda1fa43f687e517961e3c3cd881d17aa005459f837300662fa428b81ab03f2152cae680930166132c07b916717c500ce5368069025d005602d8173010e0344004c009009e00541b985170356152c6b980af02360dcc8a540158012000402d80151bda00ca00ac00100b60054019cb4117ee2f5a00ac00900020b14194804109a6510c0a480af061e13240198367135a00545e84041801251c4194804f045a00041628041002a01bc04084d1166902065fb800080df13745e340418fca1b3c308919507de15b423d8683176201045e3404f801208b400082c50102013c19494711bda1fa43f287eb1112216c046808f00de1a0c1a6801529b21524a6d408f81020234000866b09a502360008b3d17ee2f4a040c009045a016c8d9808d17d62f4c6f68080811b00248d9822d00b602341ec8ded1ba2028406c408d811a13745e1408d845a00248d9808d06521fa444487e506e6370c0378683069a53642a482790259023602d8bd7179a370c23d919517bd013e000805b168219ac5f5404180020cb47c3908500660a6c1b39585047d002602d8a6f0012292c0a1878509ba2992004c00117ee299a000c05b0002380400281e10fd222240208009002e013c5258b41168637b44708b3509a22cea027c00909ba030400480170002016c046804f12f625fc5f98bcd11ce033c019404f811a00240608239009e005c020805b000238040f087ed0ef61fa43e7822d000a37b45e780f30c9e26b40478aea811b002400b805b000238040f087e9111200145388a6f011a2992060c0c114ce036400040dd9bda0e3206cc05b17ae37b45e140c189ba0022047c1a305b5013e0048017000a146c1b183710066239c5ec40098082016c0008e0103c21fb43bd8173010e08b402e8a6d167e37b45e5804f011e00243f4408f94da2bac047400980b60324004805b000205cc043805d14da37b45e5897312ee2224700822d000a23843e3891719f619fc34085b90bea1e6440292871a3a023e0b58bdc809f016c0008173010e2f52004c00901d50106020805b000205cc043800500ba07dc5f181cb009e132c5e54041800a0dbc02d80011c0207843f6879b002e023c537897b12fe2fcc1b08bd717d6370c5ef94bd0081023e00b8001000a047c02d8e0103c21fa43c781f7011e29c45f3944509a22f3a047c001000a07dc08f879d0286023c2648bd0811f016c0008e0103c21fa43c7822d288a01bc040cbc908f64654092406f9b8613245e388dd17b50006002805b000201bc6f28ab10d5e00bc56b808707062b543f3801710b22b64014864f011e0f4c5658ad308f6370c8ca8ace80df138402d806f00bb2fbc060805c80df001402d8325010254ec0374081800a000406e804f864a02042de804f06de4f443f6884b286e29b44bb897311ae115ca25860d0c1e1944326808f2125013e3ed8b3e8003001402d80d909c2013c07581b701c60c9407685bd0001038e0718bee81db04f475b84e5178503ae02e8bf0809f1384002805b009e2fbc536808f01bb13945e540d9800a016c0178ad7010e2b5400b8ad9011e2b2c02d808709ba2b52047c2310205021e043805c80b7016c11a84e70242023c86b884f0fde03640028371246e14ec01740d981b203b2047c05b0242144c27180ed00ae037429c80d9000a023c5358a67020e496a047c12106e2016c289805701ba139c04780eb297a00a45699155159d048602d805701ba139c0478a7115b21f6c1fe8323063a046c00288d5176d03b602d853900d203b42e981210262144c28a8b428263016c29c806901da174c0908135011e051c5a18b3d074a45544a88131274a2cea0a3c05b0a7201a407685d3024204d404791a917da2f648aa895102624e945f3413594e21464525412180b614e403480ed0ba6048453891a91495048602d823521ae213c3f7853900d203b42e9853b0e02146c315812116620c742738ab0824303b4315805b0a7201a42e991a9176e0c742738ad881db016c02b80dc811f016c27186a101da2cd48d4808e81db138c02d853900ae0e3406e80ed0a262f2492d8bc3020f03240f984a9030903b6271805b00ae03742738acb214e078c18e800503662ec202dc05b09be03465ea80c917ee00440f940cf80f2072c11886d106ce08fc3f487ed0fca1e3c3bd87d90f7e03b406881ff0402033c1a78bf7000a0c8c14f812102fd016e26f805b0066138c02b81071fda051c5e594bd17ba2cfc5ea823107021fb43cd813522aa2fa41b0814a80b72cfc0a3823100ae041c7f683810fca1f6409a86d100b606a46e28bb305361a4c19a84fb221608049dd8ad4820f001426f8b3f020e052e2738ad4820f051c09a91b30fca1f643f6877b0f361fa43c784e317960cec11880790f7e537c0768bb3020e19c431581d9071e00ca0a3c4df14d9050e2648a68826b015c26f8bf082632ce48d48be0825f071c5ee89ad02623082092c4e1024a2b3c6f6812d89ba2f12092c4e11b862b4c6f684dd1791040e2de864f064a512a079cbc5166a11dc68a8bcd17ee1324a28800481bb017401980dd01e62d0ca31836301b20012079c36528c5) (ReplayFast.packedGroup 6 0x4dd476e8f37023a3d34793828b000209cc6c2810301be30bc418877880f30014053803702760cb418b807905ba1c3c05a81cd1fde071405cc28b0002035c23b80f2816b1c3c05a40798e1e02d403c81cc816b00941c640a7806e04ec007870f014e39d47b68f6503ba1be45cc8a5f01ba2b0a053c005001e04ec01b832d062e12bc03cc70f01260e340008081051609cc68882bd000a0bac05380f706aa02e404a80791bd22e646f68a5e80f30f7c03c8b071cd23d143128e9a812b385c507807914bd024e37b8e82806f098400283d9006e080cab78093016a0b7c171809501aa03b479340d59e3e3a7c0978efc816b3d5c1018f2f050a0ba2049c005006e080cab780af07b204ec6f2826107d6024c7b48f271c323b747a18f7b1e6e02d47b682df05c602ec7538f6501f6076c89040b5800a3c9c05a8ea705ba043c05d40b592921fcc96a90492062094a049c3eb000a00dc101956f015e13741ec813b1bca098418b80930c920b7c171803b016a02dc06a8e091be6381473e8e1481ab3ec443a86cd27e21fcc3fa87ff0e96031c06a8f3f1df239f474d40d5a2864a1c6ed80d5247e52dc46c40c7a0920e1c74b8ef51da205d412280fb04a6151c0d38128816f3a947928f011cfa3d8a05ac00505be02561018285094a02d2049c3eb000a080cab783d904c2024c16e85bb050a04d482f9569004a4222049c3eb040655bc1ec82610076024c05b80c71c12386c6f98e0d0dee252404a87f70aa2219c6308e14818f02bc6f28fb1018d039e2cc886d01c223a440387ff01a61da442e88d90c6616fc5528776818f001436693f1073e1fcc3fc87f72092215c43380c70c82413c129824901a61ddc46c40c79da2085476f40b79c2e3a9476d8f6b1e820fec7d8894125aa1fcc3fb87ff10ce4ce497b812a81270014175829b040600ec1f5956f1bca098418b8e0b1da63cac79a82d71f620e2414280011dce0a342ea953910ca1ffc8248d65250e1f54827403781fe00dc2278cef09a500de07f83d9000a04ec1308317006e0b7c17180931ed239d470c8edd1e6e04747a681250515024e1f582b12ade0f646f28093016e04f47308e5701f6031c73840b7870e382474b8ef51cca3ec407d839f0fe654dc05b40938562382c7698ef71e56399c2938e991f62090407d838903ae0a2c97e84d3012611d46e38f2c806f001407f82b102760cb41308317006e0b740738f691e4e38647b680bb1e6e043e5c88f6481cf0facab783d901ce043c1cf87f910ae048417083d9027b0e7c3fb8de50eda02da090cef51e5211f4791410f8e1e3b4c77b8f2b1cce3ce429382d71e66090431783890bd6077408785d117322d8c2b68a5e81cf3dac79a8f0110c63d8a01bc3eb000a03fc158956f09ba0f6409d832d1bca098418b80371ed239d47938e191d4e3b746178f6d1e863dec79b912106d6153c96a80e70a3d00deab78de5027a0ac4145800104e6050c01b80b71bd6395c73b8fb102420a440ba92d50ffa2dcc2a340b7800234b43fe86130ee602dc03dd169052900de1c3800505d60a6c7048e971da239947d88241006e01ea0a1c00505d6382c7958e671e72149c16b8e9903ae420c2128f31293a4a7c8a183410fbd04f67398ea51ed63c9432c8f3481ff12b4002813d05ba406c4af83f7001e128c07f413d87ee0f9c002840b05d504d67698ef71e6a3ce43138f331e5a090431786f508b102d6ab78ed31dee3b9c78c8f351e6216641a180b482633c7c77e8e9f1e5e3d5c097c0fb018e3d4a07fce6d1d3e075c07f412d9e4a1bac16441259b9236142f784750371048600083e502aa00ba083c3730719040e0268a52805b1bec01640f7a43600ba079c4d3009a0dcc54f40ed9e6e02ec7538e7d1ec903ae2938e9718523bd206bcdc704e902de06980d7016d027e90d8a8e80ef0abc03b402385160e4c0114047808e0e5c19b83b680470a2c1768617013e0d542f68259238e008c0bb40e38cee1b5a06fd21b0cba2a4c017890f1505036696184011b4500760bb801d0629034600c8096819f029c2218dca81830b6461d858b088a293a059c69f08025162058c30b08550286069820a811f00a430a84d280bb0e7454e8d950d510166242806900be0164131826b04de00fc40c83370aaa1594238957108360b5402e89cb238d007e242931325ca05a400f87af054e0b52037c001002e1a9c038808100dd0236309949081172abc1b38a8a810f1b5c040cb6b0d3e06d448a407d8f0238ea037c6a9258501760348191089a159420d876480b701d431d92e5090a01a429e815100b627cc9bf8177086a15cc3a0858c80b71214034853d13e60714226937f0cce118416a404f90a60012020c375000900ce86088448043285401040318cee0012005c51900160db4018400b81a614648d68031001636ec42181a9016602c407b82768063184c06995ad001636fc89585f50062210c8608845052a0144871936500f9005634983351c760ad40fe4009867a19c499f400180b6000400a8009067200cca4580ea80670054000805b00ba002406f8033167e0dcc19c84e5179616f40f7933e806700044498009802a002402d808715a90056004800109c200545588bf70e45005600484e109ba2b2c00a84c915a1005600484e1005e005c56c91b30fd2222400a802906e608c42de8dd111de)))) (q (q (ReplayFast.packedGroup 6 0x3c4c70388a9015e080c7848f0d20ce0fac785802d01921374241845121460382016c8a904063c248338f151e0e0f6402085bb005a3c42020c8a904063c248338f151dc617541ec80410dda225a020c8a904063c248338f071a22137405988d50eae080c7848f0707b2132c78880e9005900a625680968027004ca18400f802211ec23a800f297210341a5401180ba206a007d463170a32c41128aa0800f381c78587e31e11000e13580070006003c0148041058a00440f98eb704060142020c017039a0b14008830f1d6e318a014c02900060b14008800f000e0c5c75b8b268053001c0018261005100ae2438968804f015c0134029858a00ac79286eb005100ae00b802786e20e32007c02700ae000c1628317001e0734000804d2849003e0138057000e000c162800e804f009c0038003058a0cfc130802b0096010400b823d09de05bc3ee870f095a3fbc3119381090e12141d584650792104a028c487270101060018007004e098402580410001012e1628010808300ac0e682c5185a0c5c02084ad1fde3a149c082bd00960714057806a80974e040e684c9079e150410c80f2808316f48ad402b858a0cfc177831700a23c9470481d50a4d009e00182c50022009a014c5271c1200d4025400f9a1a003c2938e092ade00d401540278052001c001956f0076139c26784e1033a01547f79381039a4dd41998487090a11942c5845d118a0104376870f089a081414280271afd010616286c3185a16f40204055862e001c00182c504c2012c028c00106de040a015c261009500a60038003001e12b40a6870f1ef9009e82f8300800f09ac00380290192009a014c003058a00440f98006804f13942718317000e137426581cb00521f6c5038a031536328c64b81010001001e00182c507b2098401382032ade004401d84e500f2012c26e80af062e0a14000807b01020a6c1018a2905de00ac008803b2ade0f640038ed71c223d5479783030741001ea098663239a19cc37684a5040600ac26e84e52ade02bc1ec83eb000e16c438f815b0662173402a8435218e1144049830100a1024e76d88e91e810206162910116d101ee162806a80f3000c01382c500220f6413082032ade00ec27284dd009602bc000870f00d7351409c942480973c940258526804f000c16283d904c20044035807b09ca009c03c407baade406c6f98e911d4e3a9472b8e99060634b2013c02707d6000c162801100d6012413084e514520af41778305060e00ac0d780a30f6a01ec32484a5028210742498e911d4a1a8c74c407b8006163c3878001058a137400883170d862a1c066827309ca37944528117183a0d543d0860b00f5009e00182c500220b4427284cb09ba12940d7806b0006050420e802680f3113c20e406b80060b1400883f70746087a025ce091da20c0c1cf400384d6001403582e305be0cec00181cb03e6080cab7804b27020202025c0050676000c03582e300960ce41308317034a01e411c81f31d6e0acc000848102da013449f407983e6072c75b8001090e120411c82b302da27a44f38a8f18ea1c8c0808c6e80d7001419d800300961c3c0358079270225a41c64079800a0cec001804b0e1e01ac1968d11012a3fbc0a482eb03e6277c75b89a509021a7423188a68097001403c82e305be012c1ec833b0006072c0f982032ade0206075800505c60b7c77e8e9f1ea639f4797407980963d5c02583d900f23cbc7088f59006e3d4a03cc0050676000c035c2032885012e002833b000601e41fb83eb04c20014171959113be01ac0f982df039202fc0254079800a0fdc1ec833b0006072c196807901023da470c8f6d1e6e3d9455586f9252e18bc31687fd01763d7c3f08358810309841ec80050676000c040807880a3382c7698f2b00a2039a040c32d06720fac1fb83ad012602040c989df2b2201ac14281fd037e28da040c3eb07ee0c5c0f98145145a0b74619881304720a2c3e6800104e6361407b834b0c8e329454f8a0b04cd01e62938f271c123ca47918037806a241c37a85510915000e002803700f2000c04082df05c6080c098408184064e047ab8f1f0e1e027a001c00500f2080cab780370276098418b800305be0b8c05a9375039a3fbc0538677040600ec1428001010209fc25285cf06ae417c1f083010df6385205ac203007655bc0578de5000a000408180b7016a3c9205bc28501c6440408340b58a4e3824768839f00a24d2c3f980c70d99000e03c803702760af400282032ade0cb42c7870f012a4dd40e68fef01260ebc142800101020d040df8d210eae05c45c9887d096a0b742dd81370aae0d5c82f83cb079a17e4180885110ca000c6268d9a812b1c3c1c68025804a3db479386f91ec901e6002809505c601e401b8317016a4e047368f1f1d3e00040eb8102816b12b404ac079006e001409d832d1bca098418b895f012a0ac49c08f571e5e0e1c7aa839f0c3e1fcc3fb8e111dae412443382410b3219041298179071a54e400b80de812b01e404a8f56813f0e3437b8f58812b003c03c803702760c5c3878093071a0a2c000827301ee12bc38781bd012901e601b800502760cb418b807905be12b46f2809f039a3fbc0e280170171029e05b8f34813f0a2c000827301ae037c23b809e80f300dc002813b065a37941308317014e01e47b48e751c32) (q (ReplayFast.packedGroup 6 0x407380e1016500260108007000a4b9400181510012000c0038021000a054403480f7003a0e34353801f9e2a3c1c37d8f10803b001c0108005000604141378069016e13bc00e803f031604fc25384c72736158400f8486803b001c0108005000604141378069016e13bc0a8826325ca01d4039817720ee007401e8285267a1bbc02f87290e6212249cd923300b63fd200ec003000e0084002810502a209bc036806900020a2c0448273005a00745024021800e098c0018021006200ce0028057071a01a408c80248043001498992e500da01a4025809700ea03e435a84ad054622ac189803d02ce12941458355011e03ec0104031800a001c989826f25ca000c082811900e6035c09f939b00b2121a010c8a10c2d001e27380068013012c004400789c2001a004c0ff012d001e003804b00420014004826f00da006c0b9800300fe00041318085005200cc04b80752ade00c4151829d015603d4017855c804313840108009010a098c000807f000a09bc03680070006066c03a8073005200cc01880c7054628149d384651e1900ce039801b03a61ca48e684a50f6e10a40c4855f104900c66288299010100860cb8009800e012c0a78003000e0014004827100521b24010400989c2000c00280070036000440a8009020600be74a882503b63c1a004d0f7064a100454940078376002400180530062001c03f8263010a00bc001805300ea006400280a5031e066c2708049006601ac01c8093016a15ac2558731013a067a01cc00300ea0014300804d23f600e4213406b80ee026c145404d8c02516405e869e8067001400180530032001c13184e1009201fc019809f0126032c36b40338006062401940498336063c03a863b1e4a149c78f848500920f6c78d958108ca24ac109865a809302940b984a5025901061ed8f1a8073121c088403380d200040018005071a1a9ca4d81030a323c42003c00300a600c400180b9005e014c00c80a52ade09c40b98005099e12941da8fef025a1b5c04f8006805f000c2568052805b064408a821e800f1a9c0034003821a09b40014005807200bc0248005003213940168083000201ac06f8033015e036c6f2840301ee0102019c02d000a17242728019009a020c033803301e201ac030879301be000402485b3051636142f6828108060fc425385e503420e7403c86fd0cfa43fc28881cf18ce329a035c02d000a172427280190106019c019800109ba0362026c265000900ce1ec8f0920ce00ca024c005003200b402940458146033a019cf071e2a3c5c37b88970aa20eca017c04b000a0064016800500ce100c1f88152805b09b4002c4e30009003e0358f06800b00cc002802d09ca003c0b180e4801f00cc041800f008a00ba00ec2f9003900ce01680010106000c2728405001e1374009402f81120012016c08300063c3404180031e2a3c4c2bb8f07007200b400283d907ee012c04b8f0900762574788839f050a1bec0564005807200bc041800509ca000c1388001049a3c34a1980d3108a1f0c3bd8033015e56cc26e8b2880670394014844e805f1014041800509ca000c000802f01ca11ec009402f8106000c272800504e200046f28f070066095c02480af050a00bc03d8e95023e13743ed804d14b501ee02180c3017e47341e0402f805e034ca5a404981061394002800304e200cc12b828b07ee0af4025809701560124163863b083a035423a81128067020c001800504e200cc142804b012e0b1c07680cd00f503fe15182c68067020c00184e5000a3c1c73183f7057a012c04b80ab058e0a8c06381d709a60bd4226400580660012007c00f000900b6016800480530b140144013858a004a03bc0770009008e011800481c7038c00240d1858a0342067c0cf000902c605880048197032c002401b858a006a07dc2c502f902ae16280aa812f0b1404b40098012001202cc0590009016e02d800481f30b1418440f7a93e0012079c1c9000903be7c3800481db0b1450940eb893a0012074c8190009026e04d800481cf18ac00240e18cde001206fd593000903768c9800481af203400240d5858a03e2066c2c51455031e1628e42818b0b1457c40c3858a175a05fc2c5021102ee1628d3881731e7c00240b7a6fe001205ac32f0009029e16281b081430924002409f92ca001204ad5550009024e15080048113510c0024081858a488203dc2c519ed01e6215800480c30ab4002405d85520012028c679000900ce01c800e803b148c961400f89ca000c016801d001e052413880750066080c06280bf01620e4200ec00309ca00b4007871304e200041fb8d11039200744548033206601443748257275e204c14080890ae5014606c9395162100ce4ae82ec803b000409980bf00ea02c406c830f0039003e0078033050a0414a4f800100ba129c0a0400f80660a14138810500020b141ec82ed00ea5264007839112ca36142528449058201aa007c049049a0af4007806100ed003e008800f08f602ca019c271115200cca4f80af0002014402e8257018604da019c8a9293209c41268033000101ae7048e9702f604b2020c0411e3d00ce0578de500a206b4020803300ab1e5c704405185764b0a020c0a10d3d00ce6f2802f01a603bc0198774805b00040018e071e2600b413982851cc60104784921b1cb901061fb8f0c805b) (ReplayFast.packedGroup 5 0x1440099376801b00140f980150d4e0a747898f071cc63a542bd800c802b01cc03a805d01c612942938e971e42452c492400b80160046001810480170014005800900060044068801c8023002c0258009002e001c001800525ca09bc007809701f210a415f830f09924a9c00a85bd27d1002e0048001000e000c002800f0022005c264800b0032053c25380f101b60084043805d00e24d847848f171e223c3c37390670c5a241c78a40219c12149c7918f291e420f7401a862d1e36241c3738f26803b13240054011801e00240008007000600141378011027e281400a801701b612c403780df010d005629380411e490046002800704de01b4001807300220a745028f131e0e3a5402f84a50af64cf47878e6301fa075c0944011800601d4002800704de4b940078009002e000400a805d00220a1c1448089010e149c7328ee51e4a452c048821a802b01c40bb4011800601cc3248263000a001c13792e5001e002400b8001016e0044057933d00be4e6c9b4801325620c3c0bb82ef1cb219f400a8613011a022c8d7877521820fbc86c83470de631aa00ac5271e4a3b4474b836b1e35004e1428009000e000c0028eb7086a01f40374011800601cc252800909920014137800f05160224008844f2736192c2ad815e8023000c00480170002001c0e08010801f137c004400b84e20ed47f740098026001c002800b001202ec00180690002012c01780971e1a040c0b084868013000c08280050026002c00480690002001c00184ef01ee12dc1c6802b02b2009400c84f30962129401d800f29361b5c200809f12a2294c37f92b90385004e00580090002001c001801d005203440098014803b000c082800b001200040038003000a00740a7801900d213bc25386c501b23c547038f091e2e3c3c7658f10803b01a40028271039a3fbc9c083b52572121c07780f702b2021a00ace071e260f84784400b801200040038003000a0074068809704e212b4005802125723c1c7f780268017012c068827100ae0014011800b005a032400a84870cca3c7a016c95d012d002e002838d05f23df450e85271d2e0d241c384f5147624140054023812e12b406881871fdd00860628401014d0076019806901ba002400382f90006001400e85b300ce006403980f1004203ac305802326c2019450b802d0dee525c595402d9c12149c1ee8f1a804703ac078807301c20b6408585c50b82019c0348005047a01141458043099a0302010c6b700ce018c71d80610e9a02643a984850c32027200ec00900d2000c0028271003a4ae47f7861d0406013c242802301d2042c023401d80120734001806901ba))) (q (ReplayFast.packedGroup 3 0x517a00ac6a701be1b5c7048527006a3ca427c8f248027003c0058009000601d40a780730c92004c7848f131e0e3a542bd8015039654b431e91231e1d005600180050012005c005838d000e379436b8727013e0dcc8e28b5a80270034001800f000a053c13880750536002c0048017000e1a9c04f8013047203cc87d80b080271b5c02a8122801b0014004801700160e34001806d04de098c007800d29f204fc009829d1e26007c2bd80a880271a9c04a830d2686129c06d86d71e4a3c8479489d70c5a14ca006c00f04c60014003826f00da002400b800b071a000c0068289267a007c0938289000601cc0058007000a) (q (ReplayFast.packedGroup 2 0x5c005838d000e000c00780bb003d00060088001000a002c3098009002e001c001800f0026003478380db02360e346f286d70e4e32a400a8d071ba6028434286f10981005625880de801b004c007800d01b6001400586a70006001c25880df0002184c00480171bca1b5c70485271e5200542d98f23006e) (ReplayFast.packedGroup 0 0x14000801b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34741 : (runProg 6 (evenMask 217) (s34741,get4 s34741 0) p34741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h32 h38 h40 h56 h82 h84 h86 h88 h94 h106 h108 h110
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s34741 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R Z7820 u40 40),(R u1 Z3 1)⟩,⟨(R u15 Z735 15),(R Z4604 u38 38),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1860,(R Z5523 u38 38),Z1860,Z1860⟩,⟨Z2796,(R (R Z6748 u18 18) u82 82),Z2796,Z2796⟩⟩,⟨⟨Z176,Z3847,Z176,Z176⟩,⟨(R u86 Z1059 86),(R Z4825 u72 72),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R Z2079 u72 72) u120 120),Z5778,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u63 Z3023 63),(R Z6989 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4074,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1366 u31 31),Z5001,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2318,Z6163,Z2318,Z2318⟩,⟨(R Z3201 u64 64),(R (R Z7224 u18 18) u82 82),(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4364 u87 87),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64),(R Z5163 u38 38),(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64)⟩,⟨(R u49 Z2549 49),(R Z6480 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3412,(R Z7434 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3697,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z758,Z4692,Z758,Z758⟩,⟨Z1906,Z5564,Z1906,Z1906⟩,⟨(R (R u56 (R Z2880 u40 40) 56) u64 64),(R Z6814 u110 110),(R (R u56 (R Z2880 u40 40) 56) u64 64),(R (R u56 (R Z2880 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3883,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1247,(R Z4879 u72 72),Z1247,Z1247⟩,⟨Z2135,(R Z5810 u38 38),Z2135,Z2135⟩,⟨Z3071,(R (R Z7047 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨Z473,(R Z4132 u87 87),Z473,Z473⟩,⟨Z1404,Z5035,Z1404,Z1404⟩,⟨(R Z2372 u38 38),(R (R Z6196 u18 18) u82 82),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3249 127),(R (R (R Z7242 u18 18) u82 82) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z612,Z4404,Z612,Z612⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5422 u38 38) u87 87),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2622 113),Z6568,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3462,(R Z7645 u40 40),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4745 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1966,Z5616,Z1966,Z1966⟩,⟨(R u113 Z2955 113),Z6850,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z282,(R Z3980 u72 72),Z282,Z282⟩,⟨Z1286,Z4919,Z1286,Z1286⟩,⟨(R u108 Z2217 108),(R (R Z5962 u18 18) u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3114 108),(R Z7130 u40 40),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u106 Z500 106),Z4160,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1447,(R Z5100 u87 87),Z1447,Z1447⟩,⟨(R u108 Z2497 108),(R (R Z6222 u18 18) u82 82),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3296 127),(R (R Z7262 u18 18) u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4434 u38 38),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1796,(R Z5453 u87 87),Z1796,Z1796⟩,⟨(R u84 Z2682 84),Z6622,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3538,(R (R Z7690 u40 40) u94 94),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4799 u72 72) u87 87),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2007,(R Z5678 u38 38),Z2007,Z2007⟩,⟨Z2995,(R (R Z6904 u18 18) u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z341 79),(R Z4032 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1324,(R Z4970 u38 38),Z1324,Z1324⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z6034 u18 18) u82 82),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3162 127),(R (R Z7189 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4332 u87 87),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1499,Z5125,Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z6283,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,(R (R Z7282 u18 18) u82 82),Z3352,Z3352⟩⟩,⟨⟨Z693,Z4506,Z693,Z693⟩,⟨Z1834,(R Z5487 u87 87),Z1834,Z1834⟩,⟨(R u113 Z2731 113),(R Z6691 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3604,Z7733,Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3652,(R (R Z7829 u40 40) u110 110),(R u1 Z8 1)⟩,⟨(R u79 Z744 79),(R Z4616 u38 38),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 Z1864 108),Z5531,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2800 u120 120),(R (R (R Z6753 u18 18) u82 82) u94 94),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u84 Z183 84),Z3860,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4845 u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2083,Z5784,Z2083,Z2083⟩,⟨(R u63 Z3031 63),(R Z7021 u40 40),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4086 u38 38),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1381,Z5016,Z1381,Z1381⟩,⟨(R Z2342 u110 110),(R (R Z6174 u18 18) u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3225 u94 94),(R (R Z7228 u18 18) u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z591 u44 44),Z4370,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5171,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2572 113),(R Z6498 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3418,(R Z7473 u40 40),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3704,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z762 15),Z4716,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1919,Z5579,Z1919,Z1919⟩,⟨(R (R u56 (R (R Z2885 u24 24) u40 40) 56) u64 64),(R Z6822 u40 40),(R (R u56 (R (R Z2885 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2885 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3894 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1262,(R Z4897 u72 72),Z1262,Z1262⟩,⟨(R u106 Z2171 106),Z5824,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z7052 u18 18) u82 82),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R Z484 u42 42),Z4136,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u32 Z1413 32),Z5052,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6202 u18 18) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R (R (R Z7247 u18 18) u82 82) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4408,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u106 Z1755 106),(R Z5427 u87 87),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2633 113),Z6580,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,Z7657,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3761,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4750 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1973,(R Z5623 u38 38),Z1973,Z1973⟩,⟨Z2965,(R Z6863 u40 40),Z2965,Z2965⟩⟩,⟨⟨(R u86 Z293 86),(R Z3996 u72 72),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1291,(R Z4954 u87 87),Z1291,Z1291⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5980,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3124,(R (R Z7154 u40 40) u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u106 Z504 106),Z4174,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1464,Z5105,Z1464,Z1464⟩,⟨(R u49 Z2511 49),(R (R Z6227 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3319,(R (R Z7266 u18 18) u82 82),Z3319,Z3319⟩⟩,⟨⟨Z669,Z4452,Z669,Z669⟩,⟨Z1809,(R Z5468 u87 87),Z1809,Z1809⟩,⟨(R u84 Z2693 84),(R (R Z6638 u40 40) u110 110),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3557,(R (R Z7698 u40 40) u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1006 84),(R (R Z4807 u72 72) u87 87),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2016,Z5704,Z2016,Z2016⟩,⟨(R u106 Z3003 106),(R (R Z6908 u18 18) u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z364,(R Z4044 u72 72),Z364,Z364⟩,⟨(R Z1338 u82 82),Z4975,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u108 Z2285 108),Z6066,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u127 Z3166 127),(R (R Z7193 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4340 u87 87),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1506,Z5134,Z1506,Z1506⟩,⟨(R u113 Z2534 113),Z6314,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3359,(R (R Z7290 u18 18) u82 82),Z3359,Z3359⟩⟩,⟨⟨Z708,(R Z4555 u38 38),Z708,Z708⟩,⟨Z1848,(R Z5499 u87 87),Z1848,Z1848⟩,⟨(R u113 Z2739 113),Z6713,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3616,(R Z7751 u40 40),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,Z7842,(R u65 Z19 65)⟩,⟨(R u79 Z748 79),Z4636,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1893 u38 38),Z5547,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 (R u56 Z2814 56) 63),(R (R (R Z6757 u18 18) u40 40) u82 82),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3864,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z4864 u72 72),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R Z2105 u42 42),(R Z5792 u38 38),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3049 127),(R (R Z7037 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4100,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,(R Z5023 u38 38),Z1390,Z1390⟩,⟨Z2347,(R (R Z6184 u18 18) u82 82),Z2347,Z2347⟩,⟨(R (R Z3229 u94 94) u110 110),(R (R (R Z7234 u18 18) u82 82) u110 110),(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨(R u108 Z601 108),Z4376,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5185,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,(R Z6522 u94 94),Z2594,Z2594⟩,⟨Z3436,(R Z7593 u110 110),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z4733 u72 72),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1951,Z5586,Z1951,Z1951⟩,⟨(R u49 Z2927 49),(R Z6830 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z249,Z3923,Z249,Z249⟩,⟨Z1268,(R Z4906 u87 87),Z1268,Z1268⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5834,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R (R Z3097 u44 44) u64 64),Z7109,(R (R Z3097 u44 44) u64 64),(R (R Z3097 u44 44) u64 64)⟩⟩,⟨⟨(R u106 Z489 106),Z4144,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1424,(R Z5089 u87 87),Z1424,Z1424⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6207 u18 18) u40 40) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3257 127),(R (R Z7251 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4416,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1770,(R Z5433 u87 87),Z1770,Z1770⟩,⟨Z2645,Z6591,Z2645,Z2645⟩,⟨Z3503,(R Z7670 u40 40),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,(R Z4756 u72 72),Z936,Z936⟩,⟨Z1977,Z5648,Z1977,Z1977⟩,⟨Z2980,Z6871,Z2980,Z2980⟩⟩,⟨⟨(R u15 Z305 15),(R Z4004 u72 72),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1298,(R Z4960 u87 87),Z1298,Z1298⟩,⟨(R u108 Z2273 108),Z5998,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3128 63),(R (R (R Z7177 u18 18) u82 82) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4188,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1471 u31 31),Z5110,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2518 49),(R (R Z6232 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,(R (R (R Z7272 u18 18) u40 40) u82 82),Z3324,Z3324⟩⟩,⟨⟨Z679,Z4468,Z679,Z679⟩,⟨Z1813,(R (R Z5475 u38 38) u87 87),Z1813,Z1813⟩,⟨(R u49 Z2705 49),(R Z6660 u110 110),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3572,(R (R (R Z7714 u40 40) u94 94) u110 110),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z148,Z3828,Z148,Z148⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z4812 u72 72) u87 87),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2028,(R Z5756 u38 38),Z2028,Z2028⟩,⟨(R u106 Z3007 106),(R (R (R Z6913 u18 18) u82 82) u110 110),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4062 u87 87),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1343,(R Z4982 u38 38),Z1343,Z1343⟩,⟨Z2295,Z6107,Z2295,Z2295⟩,⟨Z3184,(R (R (R Z7198 u18 18) u82 82) u110 110),Z3184,Z3184⟩⟩,⟨⟨Z562,(R Z4352 u87 87),Z562,Z562⟩,⟨(R u32 Z1513 32),Z5149,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u113 Z2538 113),(R Z6424 u40 40),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,(R Z7343 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),Z4572,(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨(R u108 Z1852 108),(R Z5505 u87 87),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2750,(R Z6727 u110 110),Z2750,Z2750⟩,⟨Z3620,(R (R Z7778 u40 40) u110 110),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3683,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z752 79),Z4678,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1899,(R Z5554 u38 38),Z1899,Z1899⟩,⟨(R u127 Z2846 127),(R (R Z6762 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3875,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1155 u31 31),(R (R Z4871 u38 38) u72 72),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u106 Z2112 106),(R Z5805 u38 38),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3061 127),(R (R Z7043 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z455,Z4114,Z455,Z455⟩,⟨(R u32 Z1395 32),(R Z5028 u38 38),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2364,(R (R (R Z6191 u18 18) u82 82) u94 94),Z2364,Z2364⟩,⟨(R u63 Z3241 63),(R (R (R Z7238 u18 18) u82 82) u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4386 u38 38),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5192,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2598 49),Z6548,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,(R (R Z7639 u94 94) u110 110),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3742,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z788 79),(R Z4739 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1957,(R Z5608 u38 38),Z1957,Z1957⟩,⟨(R u113 Z2943 113),Z6839,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z3974 u72 72),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1277,Z4911,Z1277,Z1277⟩,⟨Z2203,Z5868,Z2203,Z2203⟩,⟨Z3108,(R (R Z7121 u40 40) u94 94),Z3108,Z3108⟩⟩,⟨⟨Z496,(R Z4154 u38 38),Z496,Z496⟩,⟨(R u84 Z1434 84),(R Z5094 u87 87),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2454,(R (R Z6212 u18 18) u82 82),Z2454,Z2454⟩,⟨(R u127 Z3261 127),(R (R Z7256 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4420,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1787,(R Z5444 u87 87),Z1787,Z1787⟩,⟨(R u56 Z2658 56),Z6607,(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3519,(R Z7684 u110 110),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z952 84),(R Z4763 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2001 u40 40),Z5668,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2990 u42 42),Z6889,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4020 u72 72),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1307,(R Z4965 u87 87),Z1307,Z1307⟩,⟨(R u108 Z2277 108),Z6008,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3151 127),(R (R (R Z7184 u18 18) u82 82) u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4320 u87 87),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1494 u94 94),Z5115,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2526 113),Z6271,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3328,(R (R (R Z7277 u18 18) u40 40) u82 82),Z3328,Z3328⟩⟩,⟨⟨Z689,Z4494,Z689,Z689⟩,⟨Z1818,(R (R Z5480 u38 38) u87 87),Z1818,Z1818⟩,⟨(R u49 Z2717 49),Z6668,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3589,(R (R Z7727 u94 94) u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z159,Z3832,Z159,Z159⟩,⟨(R Z1046 u22 22),(R (R Z4817 u38 38) u72 72),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2061,Z5763,Z2061,Z2061⟩,⟨(R u106 Z3011 106),(R Z6971 u94 94),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z411 1),Z4067,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1355,Z4987,Z1355,Z1355⟩,⟨Z2304,Z6135,Z2304,Z2304⟩,⟨Z3196,(R (R Z7218 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨Z576,(R Z4356 u87 87),Z576,Z576⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5156,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),Z6458,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3395,(R Z7363 u40 40),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z727 15),Z4587,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1856,(R Z5512 u38 38),Z1856,Z1856⟩,⟨(R (R Z2778 u22 22) u38 38),Z6739,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3637,(R Z7791 u110 110),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R Z7822 u40 40),(R u1 Z4 1)⟩,⟨(R (R u15 Z741 15) u31 31),(R Z4605 u38 38),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u108 Z1861 108),Z5526,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u86 Z2797 86),(R (R Z6749 u18 18) u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u84 Z177 84),Z3848,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1075 u87 87),(R Z4828 u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R Z2080 u72 72) u120 120),Z5779,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u63 Z3024 63),(R Z6991 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4076,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1369,(R Z5012 u38 38),Z1369,Z1369⟩,⟨Z2319,(R (R Z6170 u18 18) u82 82),Z2319,Z2319⟩,⟨Z3208,(R (R Z7225 u18 18) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R Z588 u44 44),(R Z4366 u87 87),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),(R Z5164 u38 38),(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64)⟩,⟨(R u113 Z2568 113),Z6482,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3413,(R Z7446 u40 40),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3699,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z759 15),Z4696,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1911,Z5565,Z1911,Z1911⟩,⟨(R (R u56 (R Z2881 u24 24) 56) u64 64),(R Z6818 u94 94),(R (R u56 (R Z2881 u24 24) 56) u64 64),(R (R u56 (R Z2881 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3884,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,(R Z4881 u72 72),Z1254,Z1254⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5812 u38 38),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3073,(R (R (R Z7049 u18 18) u82 82) u110 110),Z3073,Z3073⟩⟩,⟨⟨(R Z481 u42 42),Z4133,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u32 Z1406 32),Z5045,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6198 u18 18) u82 82),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3250 127),(R (R (R (R Z7244 u18 18) u82 82) u94 94) u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z618,Z4405,Z618,Z618⟩,⟨(R u106 Z1749 106),(R Z5423 u87 87),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2623 113),Z6572,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3463,Z7649,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4746 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1969,(R Z5619 u38 38),Z1969,Z1969⟩,⟨(R u113 Z2956 113),(R Z6852 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z3990 u72 72) u87 87),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1287,Z4920,Z1287,Z1287⟩,⟨(R u108 Z2223 108),(R (R Z5963 u18 18) u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3116 108),Z7134,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u106 Z501 106),Z4168,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1452,(R Z5101 u87 87),Z1452,Z1452⟩,⟨(R u108 Z2498 108),(R (R Z6223 u18 18) u82 82),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z7263 u18 18) u82 82),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z658 79),Z4446,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1797,(R (R Z5464 u38 38) u87 87),Z1797,Z1797⟩,⟨(R u84 Z2683 84),Z6628,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3542,(R Z7691 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3808,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4801 u72 72) u87 87),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2009,(R Z5679 u38 38),Z2009,Z2009⟩,⟨(R u106 Z2997 106),(R (R Z6905 u18 18) u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4034 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1330,Z4971,Z1330,Z1330⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z6035 u18 18) u82 82),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3163 127),(R (R Z7190 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4334 u38 38) u87 87),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u32 Z1501 32),Z5126,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u113 Z2531 113),Z6287,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3353,(R (R (R Z7287 u18 18) u82 82) u110 110),Z3353,Z3353⟩⟩,⟨⟨Z694,Z4508,Z694,Z694⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5495 u87 87),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2732 113),(R Z6695 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3613,(R Z7734 u40 40),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3654,(R Z7832 u40 40),(R u1 Z9 1)⟩,⟨(R u79 Z745 79),(R Z4617 u38 38),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1867,(R Z5542 u38 38),Z1867,Z1867⟩,⟨Z2806,(R (R Z6754 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u84 Z187 84),Z3861,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z4847 u72 72),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2096,Z5785,Z2096,Z2096⟩,⟨(R u63 Z3035 63),(R Z7031 u110 110),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4088 u38 38),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,Z5017,Z1382,Z1382⟩,⟨(R Z2343 u110 110),(R (R Z6175 u18 18) u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R (R Z3226 u94 94) u110 110),(R (R Z7229 u18 18) u82 82),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨Z593,Z4371,Z593,Z593⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5181,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2573 113),(R (R Z6508 u40 40) u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3420,(R Z7567 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3706,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z763 15),Z4718,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1920,Z5580,Z1920,Z1920⟩,⟨Z2912,(R Z6825 u110 110),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z239 65),Z3898,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1264,(R Z4899 u72 72),Z1264,Z1264⟩,⟨(R u106 Z2172 106),Z5827,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3093 u64 64),Z7079,(R Z3093 u64 64),(R Z3093 u64 64)⟩⟩,⟨⟨(R Z485 u42 42),Z4138,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1418 u20 20),Z5053,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6203 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z7248 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4413,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u106 Z1756 106),(R Z5429 u87 87),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2634 113),(R Z6586 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,(R Z7660 u40 40),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4753 u72 72) u87 87),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1974 u110 110),Z5630,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2966,(R (R Z6865 u40 40) u110 110),Z2966,Z2966⟩⟩,⟨⟨(R Z295 u72 72),(R Z3998 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1292,(R Z4956 u87 87),Z1292,Z1292⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5986 u94 94),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u63 Z3125 63),(R Z7155 u40 40),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u106 Z505 106),Z4176,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1465,(R Z5106 u38 38),Z1465,Z1465⟩,⟨(R u49 Z2512 49),(R (R Z6228 u18 18) u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3320,(R (R (R Z7268 u18 18) u82 82) u110 110),Z3320,Z3320⟩⟩,⟨⟨Z671,Z4456,Z671,Z671⟩,⟨Z1810,(R Z5469 u87 87),Z1810,Z1810⟩,⟨(R Z2694 u120 120),(R (R Z6640 u40 40) u110 110),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3560,(R Z7702 u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z139,Z3817,Z139,Z139⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z4808 u72 72) u87 87),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2024,Z5707,Z2024,Z2024⟩,⟨Z3004,(R (R Z6909 u18 18) u82 82),Z3004,Z3004⟩⟩,⟨⟨(R Z375 u40 40),(R Z4046 u72 72),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1339 u82 82) u94 94),Z4977,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u108 Z2286 108),(R (R Z6102 u18 18) u82 82),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3175,(R (R Z7194 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z555 79),(R Z4346 u87 87),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1507,Z5136,Z1507,Z1507⟩,⟨(R u113 Z2535 113),Z6328,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3372,(R (R Z7291 u18 18) u82 82),Z3372,Z3372⟩⟩,⟨⟨(R Z718 u94 94),(R Z4556 u38 38),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u108 Z1849 108),(R Z5501 u87 87),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2743 113),(R (R Z6714 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3617,(R Z7755 u110 110),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,(R Z7849 u110 110),(R u65 Z20 65)⟩,⟨(R u79 Z749 79),Z4644,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1894 u38 38),Z5549,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 (R u56 Z2815 56) 63),(R (R Z6758 u18 18) u82 82),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3866,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1151 u24 24) u31 31),(R Z4866 u72 72),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R Z2107 u42 42),(R Z5795 u38 38),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3051 127),(R (R Z7040 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4104,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1392,(R Z5024 u38 38),Z1392,Z1392⟩,⟨Z2351,(R (R Z6186 u18 18) u82 82),Z2351,Z2351⟩,⟨(R u63 Z3237 63),(R (R Z7235 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z602,Z4381,Z602,Z602⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5186,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2595 49),(R Z6530 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3437,(R Z7633 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3724,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z767 15),(R (R Z4736 u72 72) u87 87),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1953,(R Z5589 u38 38),Z1953,Z1953⟩,⟨(R u49 Z2930 49),(R (R Z6832 u40 40) u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z258,Z3966,Z258,Z258⟩,⟨Z1271,Z4907,Z1271,Z1271⟩,⟨(R u106 Z2182 106),Z5837,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3099,(R Z7111 u40 40),Z3099,Z3099⟩⟩,⟨⟨Z491,Z4149,Z491,Z491⟩,⟨(R u84 Z1428 84),(R Z5090 u87 87),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6208 u18 18) u40 40) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),(R (R (R Z7253 u18 18) u82 82) u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4417,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1783,(R Z5439 u87 87),Z1783,Z1783⟩,⟨Z2647,Z6595,Z2647,Z2647⟩,⟨Z3505,(R Z7672 u40 40),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z940 u20 20),(R Z4758 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1989,Z5649,Z1989,Z1989⟩,⟨(R Z2986 u42 42),Z6872,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4012 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1300,(R Z4961 u87 87),Z1300,Z1300⟩,⟨(R u108 Z2274 108),Z6000,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3137 63),(R (R Z7178 u18 18) u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4314 u87 87),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1490,Z5111,Z1490,Z1490⟩,⟨(R u49 Z2520 49),Z6248,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3325,(R (R (R (R Z7274 u18 18) u40 40) u82 82) u110 110),Z3325,Z3325⟩⟩,⟨⟨Z682,Z4476,Z682,Z682⟩,⟨Z1814,(R (R Z5476 u38 38) u87 87),Z1814,Z1814⟩,⟨(R u49 Z2706 49),Z6662,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3575,(R (R Z7715 u40 40) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z150,Z3829,Z150,Z150⟩,⟨Z1023,(R Z4813 u72 72),Z1023,Z1023⟩,⟨Z2029,(R Z5757 u38 38),Z2029,Z2029⟩,⟨(R u106 Z3008 106),(R (R Z6914 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4064 u87 87),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1349,Z4983,Z1349,Z1349⟩,⟨Z2300,Z6119,Z2300,Z2300⟩,⟨Z3186,(R (R Z7215 u18 18) u82 82),Z3186,Z3186⟩⟩,⟨⟨Z565,(R Z4353 u87 87),Z565,Z565⟩,⟨(R u32 Z1516 32),Z5152,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2540 113),Z6426,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3380,(R Z7344 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),Z4576,(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨(R u108 Z1853 108),(R Z5508 u87 87),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2753,(R (R Z6731 u18 18) u82 82),Z2753,Z2753⟩,⟨Z3632,(R Z7779 u40 40),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z753 79),Z4680,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1900,(R Z5555 u38 38),Z1900,Z1900⟩,⟨(R u127 Z2849 127),(R (R Z6763 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3879,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,(R (R Z4872 u38 38) u72 72),Z1235,Z1235⟩,⟨(R u106 Z2113 106),(R Z5806 u38 38),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3062 127),(R (R Z7044 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z459,Z4116,Z459,Z459⟩,⟨Z1398,Z5030,Z1398,Z1398⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R (R Z6192 u18 18) u82 82) u94 94),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3244 63),(R (R (R Z7239 u18 18) u82 82) u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4392,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5418 u87 87),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2609 49),(R Z6556 u110 110),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3456,(R Z7641 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3745,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z791 79),(R Z4741 u72 72),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1960,Z5611,Z1960,Z1960⟩,⟨(R u113 Z2947 113),(R Z6841 u40 40),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z3975 u72 72),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1282,(R Z4912 u38 38),Z1282,Z1282⟩,⟨Z2204,Z5871,Z2204,Z2204⟩,⟨(R u108 Z3109 108),(R Z7122 u94 94),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z497,(R Z4155 u38 38),Z497,Z497⟩,⟨(R u84 Z1435 84),(R Z5096 u87 87),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R (R Z6218 u18 18) u82 82) u110 110),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨(R u127 Z3263 127),(R (R (R Z7258 u18 18) u40 40) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4422,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1788,(R (R Z5445 u38 38) u87 87),Z1788,Z1788⟩,⟨(R u56 Z2659 56),Z6608,(R u56 Z2659 56),(R u56 Z2659 56)⟩,⟨Z3521,Z7687,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z953 84),(R Z4764 u72 72),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z2002 u40 40),Z5670,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2991 u42 42),(R Z6894 u40 40),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4026 u72 72),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1314 u18 18),Z4966,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u108 Z2278 108),(R Z6015 u110 110),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3152 127),(R (R Z7185 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4322 u87 87),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1495 u94 94),Z5117,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2527 113),Z6272,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3342,(R (R (R Z7279 u18 18) u82 82) u110 110),Z3342,Z3342⟩⟩,⟨⟨Z690,Z4496,Z690,Z690⟩,⟨Z1821,(R Z5482 u87 87),Z1821,Z1821⟩,⟨(R u49 Z2719 49),Z6670,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3591,(R (R Z7729 u94 94) u110 110),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3842,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1048 u22 22),(R Z4821 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2067,Z5766,Z2067,Z2067⟩,⟨Z3013,(R Z6975 u40 40),Z3013,Z3013⟩⟩,⟨⟨(R u1 Z414 1),Z4068,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1356,Z4989,Z1356,Z1356⟩,⟨Z2312,(R Z6144 u40 40),Z2312,Z2312⟩,⟨Z3197,(R (R Z7219 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨Z579,(R Z4361 u87 87),Z579,Z579⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5159 u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),Z6460,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3397,Z7368,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z728 15),Z4588,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1857,Z5517,Z1857,Z1857⟩,⟨Z2787,(R Z6741 u40 40),Z2787,Z2787⟩,⟨Z3639,(R Z7800 u40 40),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R (R Z7827 u40 40) u110 110),(R u1 Z5 1)⟩,⟨(R u79 Z742 79),(R Z4606 u38 38),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 Z1862 108),Z5528,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u86 Z2798 86),(R (R Z6751 u18 18) u82 82),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u84 Z181 84),Z3854,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4836 u72 72),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R Z2081 u72 72) u120 120),Z5781,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u63 Z3025 63),(R (R Z7018 u40 40) u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z429,Z4081,Z429,Z429⟩,⟨Z1370,Z5013,Z1370,Z1370⟩,⟨Z2339,(R (R Z6171 u18 18) u82 82),Z2339,Z2339⟩,⟨Z3214,(R (R Z7226 u18 18) u82 82),Z3214,Z3214⟩⟩,⟨⟨(R Z589 u44 44),(R Z4368 u87 87),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1659,Z5168,Z1659,Z1659⟩,⟨(R u113 Z2569 113),Z6490,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3415,(R Z7449 u110 110),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3701,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z760 15),Z4704,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1912,Z5576,Z1912,Z1912⟩,⟨(R (R u56 (R (R Z2883 u24 24) u40 40) 56) u64 64),Z6819,(R (R u56 (R (R Z2883 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2883 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1259,(R Z4892 u72 72),Z1259,Z1259⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5813 u38 38),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3080,(R (R Z7050 u18 18) u82 82),Z3080,Z3080⟩⟩,⟨⟨(R Z482 u42 42),Z4134,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u32 Z1407 32),Z5047,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6199 u18 18) u82 82),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3251 127),(R (R (R Z7245 u18 18) u82 82) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4406,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u106 Z1752 106),(R Z5425 u87 87),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2624 113),Z6578,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3464,(R Z7653 u40 40),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4747 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1971 u110 110),(R Z5620 u38 38),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u113 Z2958 113),(R Z6859 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z3992 u72 72) u87 87),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1288,(R Z4952 u87 87),Z1288,Z1288⟩,⟨(R u108 Z2224 108),(R (R Z5964 u18 18) u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3117 108),Z7142,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z502,Z4170,Z502,Z502⟩,⟨Z1455,Z5102,Z1455,Z1455⟩,⟨(R Z2504 u110 110),(R (R Z6224 u18 18) u82 82),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3317,(R (R Z7264 u18 18) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),Z4448,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1798,(R Z5465 u87 87),Z1798,Z1798⟩,⟨(R u84 Z2688 84),(R Z6630 u40 40),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3543,(R (R Z7693 u94 94) u110 110),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4803 u72 72) u87 87),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2010,Z5683,Z2010,Z2010⟩,⟨Z2998,(R (R (R Z6906 u18 18) u82 82) u94 94),Z2998,Z2998⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4036 u72 72),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1335 u82 82) u94 94),Z4973,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z6036 u18 18) u82 82),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u127 Z3164 127),(R (R (R Z7191 u18 18) u82 82) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4336 u38 38) u87 87),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u32 Z1503 32),Z5128,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2532 113),Z6292,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3355,(R (R (R Z7288 u18 18) u82 82) u110 110),Z3355,Z3355⟩⟩,⟨⟨Z695,Z4510,Z695,Z695⟩,⟨Z1845,(R Z5497 u87 87),Z1845,Z1845⟩,⟨(R u113 Z2733 113),(R Z6700 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3614,(R Z7744 u110 110),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,(R Z7838 u110 110),(R u1 Z12 1)⟩,⟨(R u79 Z746 79),(R Z4618 u38 38),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,Z5543,Z1871,Z1871⟩,⟨(R u63 (R u56 Z2808 56) 63),(R (R Z6755 u18 18) u82 82),(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩⟩,⟨⟨(R Z189 u72 72),Z3862,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1141,(R Z4848 u72 72),Z1141,Z1141⟩,⟨Z2099,Z5788,Z2099,Z2099⟩,⟨(R u63 Z3037 63),(R Z7032 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4092,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1388,Z5019,Z1388,Z1388⟩,⟨(R Z2344 u110 110),(R (R Z6176 u18 18) u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R (R Z3227 u94 94) u110 110),(R (R (R Z7231 u18 18) u40 40) u82 82),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨(R u108 Z595 108),Z4372,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5182,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),(R (R Z6518 u94 94) u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3432,(R Z7571 u40 40),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4720,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1922,Z5582,Z1922,Z1922⟩,⟨(R u49 Z2920 49),Z6826,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z244,(R Z3915 u87 87),Z244,Z244⟩,⟨Z1265,(R Z4900 u72 72),Z1265,Z1265⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5828,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R (R Z3094 u44 44) u64 64),(R Z7107 u94 94),(R (R Z3094 u44 44) u64 64),(R (R Z3094 u44 44) u64 64)⟩⟩,⟨⟨Z486,Z4140,Z486,Z486⟩,⟨(R u84 Z1422 84),Z5056,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6204 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),(R (R Z7249 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4414,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1761,(R Z5430 u87 87),Z1761,Z1761⟩,⟨(R u113 Z2635 113),(R Z6587 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3500,(R Z7667 u40 40),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z917,(R Z4754 u72 72),Z917,Z917⟩,⟨(R Z1975 u110 110),Z5643,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2969,(R Z6866 u40 40),Z2969,Z2969⟩⟩,⟨⟨Z300,(R Z4000 u72 72),Z300,Z300⟩,⟨Z1294,(R (R Z4957 u38 38) u87 87),Z1294,Z1294⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5990,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3126 63),(R Z7168 u110 110),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z506,Z4182,Z506,Z506⟩,⟨Z1467,Z5107,Z1467,Z1467⟩,⟨(R u49 Z2514 49),(R (R Z6230 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3321,(R (R Z7270 u18 18) u82 82),Z3321,Z3321⟩⟩,⟨⟨Z676,Z4464,Z676,Z676⟩,⟨Z1811,(R Z5471 u87 87),Z1811,Z1811⟩,⟨Z2700,(R Z6643 u40 40),Z2700,Z2700⟩,⟨Z3561,(R (R Z7705 u40 40) u94 94),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4809 u72 72) u87 87),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2025,(R Z5753 u38 38),Z2025,Z2025⟩,⟨(R u106 Z3005 106),(R (R (R Z6910 u18 18) u40 40) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4048 u72 72),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1340 u82 82) u94 94),Z4978,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u108 Z2287 108),(R (R Z6103 u18 18) u82 82),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3177,(R (R (R Z7195 u18 18) u40 40) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z556 79),(R Z4348 u87 87),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,Z5137,Z1510,Z1510⟩,⟨(R u113 Z2536 113),Z6412,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3375,(R (R Z7292 u18 18) u82 82),Z3375,Z3375⟩⟩,⟨⟨(R Z719 u110 110),Z4560,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1850,(R Z5502 u87 87),Z1850,Z1850⟩,⟨(R u113 Z2744 113),(R Z6720 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3618,(R Z7763 u110 110),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R Z7850 u110 110),(R u65 Z21 65)⟩,⟨(R u79 Z750 79),Z4648,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1896 u38 38),Z5550,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2820 63),(R (R (R Z6760 u18 18) u82 82) u110 110),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3868,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z4867 u72 72),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R Z2108 u42 42),(R Z5802 u38 38),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3056 127),(R (R Z7041 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4106,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1393,(R Z5025 u38 38),Z1393,Z1393⟩,⟨Z2352,(R (R Z6188 u18 18) u82 82),Z2352,Z2352⟩,⟨(R u63 Z3238 63),(R (R Z7236 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4383,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5188,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),(R Z6531 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3439,(R Z7634 u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4737 u72 72),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1954,Z5592,Z1954,Z1954⟩,⟨(R u49 Z2932 49),(R (R Z6835 u94 94) u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3970,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1273,Z4908,Z1273,Z1273⟩,⟨(R (R u106 Z2187 106) u110 110),Z5853,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u108 Z3100 108),(R Z7119 u94 94),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u106 Z492 106),Z4152,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u84 Z1429 84),(R Z5092 u87 87),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6210 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),(R (R Z7254 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z643,Z4418,Z643,Z643⟩,⟨Z1785,(R Z5441 u87 87),Z1785,Z1785⟩,⟨(R u56 Z2652 56),Z6600,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3506,(R Z7682 u110 110),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3769,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z941 u20 20),(R (R Z4759 u38 38) u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1990,Z5652,Z1990,Z1990⟩,⟨(R Z2988 u42 42),(R Z6878 u110 110),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4014 u38 38) u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1301,(R Z4962 u87 87),Z1301,Z1301⟩,⟨(R u108 Z2275 108),(R Z6003 u40 40),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3138 63),(R (R Z7179 u18 18) u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4316 u87 87),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1491,Z5113,Z1491,Z1491⟩,⟨(R u49 Z2524 49),Z6264,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,(R (R (R Z7275 u18 18) u40 40) u82 82),Z3326,Z3326⟩⟩,⟨⟨Z686,(R Z4478 u38 38),Z686,Z686⟩,⟨Z1815,(R (R Z5477 u38 38) u87 87),Z1815,Z1815⟩,⟨(R u49 Z2707 49),Z6663,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3578,(R (R Z7716 u40 40) u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z152,Z3830,Z152,Z152⟩,⟨Z1037,(R Z4814 u72 72),Z1037,Z1037⟩,⟨Z2057,(R Z5759 u38 38),Z2057,Z2057⟩,⟨Z3009,(R (R Z6915 u18 18) u82 82),Z3009,Z3009⟩⟩,⟨⟨Z406,Z4065,Z406,Z406⟩,⟨Z1350,Z4985,Z1350,Z1350⟩,⟨Z2302,Z6122,Z2302,Z2302⟩,⟨Z3194,(R (R (R Z7216 u18 18) u82 82) u94 94),Z3194,Z3194⟩⟩,⟨⟨Z567,(R Z4354 u87 87),Z567,Z567⟩,⟨Z1519,Z5153,Z1519,Z1519⟩,⟨Z2541,(R Z6450 u94 94),Z2541,Z2541⟩,⟨Z3392,(R (R Z7346 u40 40) u94 94),Z3392,Z3392⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),Z4584,(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨Z1854,Z5509,Z1854,Z1854⟩,⟨(R u56 Z2755 56),(R Z6737 u94 94),(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3633,Z7784,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z754 79),Z4688,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1901,(R Z5557 u38 38),Z1901,Z1901⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6786 u40 40),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z225 65),Z3880,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1236,(R (R Z4874 u38 38) u72 72),Z1236,Z1236⟩,⟨(R u106 Z2115 106),(R Z5807 u38 38),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3063 127),(R (R Z7045 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z460,Z4120,Z460,Z460⟩,⟨(R u32 Z1400 32),Z5031,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6194 u18 18) u82 82),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R (R u63 (R Z3247 u31 31) 63) u64 64),(R (R (R Z7240 u18 18) u82 82) u94 94),(R (R u63 (R Z3247 u31 31) 63) u64 64),(R (R u63 (R Z3247 u31 31) 63) u64 64)⟩⟩,⟨⟨(R u108 Z610 108),Z4398,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1735 u38 38),(R Z5419 u87 87),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2610 49),Z6559,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,(R Z7642 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3746,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4742 u38 38) u72 72),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1962,Z5613,Z1962,Z1962⟩,⟨(R u113 Z2952 113),Z6848,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z3976 u72 72),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1283,Z4916,Z1283,Z1283⟩,⟨(R Z2212 u44 44),(R (R Z5887 u18 18) u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3111 108),(R (R Z7124 u94 94) u110 110),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4156 u38 38),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u84 Z1440 84),(R Z5097 u87 87),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2478 u40 40) u64 64),(R (R (R Z6219 u18 18) u82 82) u110 110),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨(R u127 Z3291 127),(R (R Z7259 u18 18) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4424,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1789,(R Z5450 u87 87),Z1789,Z1789⟩,⟨(R u56 Z2664 56),(R Z6615 u110 110),(R u56 Z2664 56),(R u56 Z2664 56)⟩,⟨Z3524,(R Z7688 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z963,(R Z4766 u72 72),Z963,Z963⟩,⟨Z2004,Z5671,Z2004,Z2004⟩,⟨Z2992,(R (R Z6901 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z318 15),(R Z4028 u72 72),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1317,Z4967,Z1317,Z1317⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z6016 u110 110),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3153 127),(R (R Z7186 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4324 u87 87),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1496 u94 94),(R Z5118 u38 38),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2528 113),(R Z6279 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3345,(R (R Z7280 u18 18) u82 82),Z3345,Z3345⟩⟩,⟨⟨Z691,Z4498,Z691,Z691⟩,⟨Z1822,(R Z5484 u87 87),Z1822,Z1822⟩,⟨Z2724,Z6672,Z2724,Z2724⟩,⟨Z3593,(R Z7730 u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3843,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u86 Z1057 86),(R Z4822 u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2077 u120 120),Z5775,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3018,(R Z6982 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z415 1),Z4070,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1361,Z4992,Z1361,Z1361⟩,⟨Z2313,(R Z6155 u110 110),Z2313,Z2313⟩,⟨(R Z3199 u64 64),(R (R (R Z7220 u18 18) u40 40) u82 82),(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨Z582,(R Z4362 u87 87),Z582,Z582⟩,⟨(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),(R Z5160 u38 38),(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64)⟩,⟨(R u49 Z2546 49),Z6470,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3399,(R Z7423 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z731 15),(R Z4598 u38 38),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 Z1858 108),Z5519,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u86 Z2788 86),(R Z6744 u110 110),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3641,(R Z7802 u40 40),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R (R Z7828 u40 40) u110 110),(R u1 Z6 1)⟩,⟨(R u79 Z743 79),(R Z4607 u38 38),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1863,Z5530,Z1863,Z1863⟩,⟨(R u86 Z2799 86),(R (R Z6752 u18 18) u82 82),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨Z182,Z3858,Z182,Z182⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4840 u38 38) u72 72),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R Z2082 u72 72) u120 120),Z5782,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u63 Z3030 63),(R Z7019 u40 40),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4084,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,Z5015,Z1371,Z1371⟩,⟨Z2341,(R (R Z6172 u18 18) u82 82),Z2341,Z2341⟩,⟨(R Z3224 u110 110),(R (R (R Z7227 u18 18) u82 82) u94 94),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R Z590 u44 44),Z4369,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5170,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),(R Z6495 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3417,(R Z7471 u40 40),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3703,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4708,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1918,Z5577,Z1918,Z1918⟩,⟨(R (R u56 (R (R Z2884 u24 24) u40 40) 56) u64 64),Z6820,(R (R u56 (R (R Z2884 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2884 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u65 Z237 65),Z3886,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1260,(R Z4894 u72 72),Z1260,Z1260⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5816 u38 38),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3086,(R (R Z7051 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R Z483 u42 42),Z4135,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1410,Z5050,Z1410,Z1410⟩,⟨Z2401,(R (R Z6200 u18 18) u82 82),Z2401,Z2401⟩,⟨(R u127 Z3252 127),(R (R (R Z7246 u18 18) u82 82) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4407,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u106 Z1753 106),(R Z5426 u87 87),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2632 113),Z6579,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,(R Z7656 u110 110),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4749 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1972 u110 110),(R Z5621 u38 38),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2961,Z6860,Z2961,Z2961⟩⟩,⟨⟨(R u86 Z292 86),(R Z3994 u72 72),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1289,(R Z4953 u87 87),Z1289,Z1289⟩,⟨Z2241,Z5967,Z2241,Z2241⟩,⟨Z3119,Z7149,Z3119,Z3119⟩⟩,⟨⟨(R u106 Z503 106),Z4172,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1456,Z5103,Z1456,Z1456⟩,⟨(R u49 Z2509 49),(R (R Z6226 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,(R (R (R Z7265 u18 18) u40 40) u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),Z4450,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1808,(R Z5467 u87 87),Z1808,Z1808⟩,⟨(R u84 Z2689 84),(R Z6632 u40 40),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3553,(R Z7694 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1004 84),(R (R (R Z4804 u38 38) u72 72) u87 87),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2015,Z5700,Z2015,Z2015⟩,⟨(R u106 Z3001 106),(R (R Z6907 u18 18) u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z354,(R Z4042 u72 72),Z354,Z354⟩,⟨(R (R Z1336 u82 82) u94 94),Z4974,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6059 u94 94),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3165 127),(R (R Z7192 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4338 u87 87),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1504 32),(R Z5129 u38 38),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2533 113),(R Z6307 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3357,(R (R (R Z7289 u18 18) u82 82) u110 110),Z3357,Z3357⟩⟩,⟨⟨Z702,(R Z4553 u38 38),Z702,Z702⟩,⟨(R u108 Z1846 108),(R Z5498 u87 87),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2738 113),Z6703,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3615,(R (R Z7750 u40 40) u110 110),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,Z7840,(R u1 Z18 1)⟩,⟨(R u79 Z747 79),Z4628,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1892 u38 38),Z5546,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 (R u56 Z2811 56) 63),(R (R Z6756 u18 18) u82 82),(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3863,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1142,(R (R Z4859 u38 38) u72 72),Z1142,Z1142⟩,⟨(R Z2104 u42 42),(R Z5791 u38 38),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3045 127),(R Z7033 u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4098,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,Z5020,Z1389,Z1389⟩,⟨(R Z2345 u110 110),(R (R Z6182 u18 18) u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R Z3228 u94 94) u110 110),(R (R Z7232 u18 18) u82 82),(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨(R u108 Z600 108),Z4374,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5183,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2593 u82 82),(R (R Z6519 u94 94) u110 110),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3434,(R Z7578 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3719,Z35,Z35⟩,⟨(R u15 Z765 15),Z4732,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,Z5583,Z1923,Z1923⟩,⟨(R u49 Z2921 49),(R Z6829 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z247,Z3918,Z247,Z247⟩,⟨Z1267,(R Z4903 u72 72),Z1267,Z1267⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5833,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R (R Z3096 u44 44) u64 64),Z7108,(R (R Z3096 u44 44) u64 64),(R (R Z3096 u44 44) u64 64)⟩⟩,⟨⟨Z488,Z4142,Z488,Z488⟩,⟨Z1423,(R Z5088 u87 87),Z1423,Z1423⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6206 u18 18) u40 40) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),(R (R (R Z7250 u18 18) u40 40) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4415,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1765,(R Z5431 u87 87),Z1765,Z1765⟩,⟨(R u113 Z2636 113),(R Z6588 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3501,(R (R Z7669 u40 40) u110 110),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z935,(R Z4755 u72 72),Z935,Z935⟩,⟨(R Z1976 u110 110),Z5645,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2978,(R Z6870 u110 110),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z302 15),(R Z4002 u72 72),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1295,(R Z4958 u87 87),Z1295,Z1295⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5994,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3127 63),(R (R Z7176 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z512,Z4184,Z512,Z512⟩,⟨(R Z1470 u31 31),Z5109,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2515 49),(R (R Z6231 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3323,(R (R Z7271 u18 18) u82 82),Z3323,Z3323⟩⟩,⟨⟨Z677,Z4466,Z677,Z677⟩,⟨Z1812,(R Z5472 u87 87),Z1812,Z1812⟩,⟨(R u49 Z2701 49),(R Z6659 u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3566,(R (R Z7712 u40 40) u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z146,Z3826,Z146,Z146⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4811 u72 72) u87 87),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2027,(R Z5755 u38 38),Z2027,Z2027⟩,⟨Z3006,(R (R Z6911 u18 18) u82 82),Z3006,Z3006⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4052,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1341,Z4981,Z1341,Z1341⟩,⟨(R u108 Z2293 108),(R (R Z6104 u18 18) u82 82),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3182,(R (R Z7196 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z557 79),(R Z4350 u87 87),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 Z1512 32),(R Z5148 u38 38),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u113 Z2537 113),Z6414,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3376,(R Z7332 u94 94),Z3376,Z3376⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4568,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨Z1851,(R Z5504 u87 87),Z1851,Z1851⟩,⟨(R u113 Z2745 113),(R Z6724 u40 40),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3619,Z7773,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,Z7852,(R u65 Z22 65)⟩,⟨(R u79 Z751 79),Z4676,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1897,(R Z5553 u38 38),Z1897,Z1897⟩,⟨(R u63 Z2826 63),(R (R Z6761 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3874,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z4870 u38 38) u72 72),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u106 Z2110 106),(R Z5803 u38 38),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3057 127),(R (R (R Z7042 u18 18) u82 82) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4108,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,(R Z5027 u38 38),Z1394,Z1394⟩,⟨Z2358,(R (R (R Z6190 u18 18) u82 82) u94 94),Z2358,Z2358⟩,⟨(R u63 Z3239 63),(R (R Z7237 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u108 Z606 108),Z4384,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1712,Z5189,Z1712,Z1712⟩,⟨(R u49 Z2597 49),Z6534,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3445,(R (R Z7636 u40 40) u94 94),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z785 79),(R Z4738 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1956,Z5596,Z1956,Z1956⟩,⟨(R u113 Z2940 113),(R Z6836 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z3973 u72 72),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1274,Z4909,Z1274,Z1274⟩,⟨Z2189,Z5864,Z2189,Z2189⟩,⟨(R u108 Z3105 108),(R Z7120 u94 94),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4153 u38 38),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1430,(R (R Z5093 u38 38) u87 87),Z1430,Z1430⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6211 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),(R (R Z7255 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4419,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1786,(R Z5442 u87 87),Z1786,Z1786⟩,⟨(R u56 Z2653 56),(R Z6604 u40 40),(R u56 Z2653 56),(R u56 Z2653 56)⟩,⟨Z3517,(R Z7683 u110 110),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z113,Z3771,Z113,Z113⟩,⟨(R u84 Z951 84),(R Z4762 u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1996,(R Z5663 u38 38),Z1996,Z1996⟩,⟨(R Z2989 u42 42),(R (R Z6884 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4016 u38 38) u72 72),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1304,(R Z4964 u87 87),Z1304,Z1304⟩,⟨(R u108 Z2276 108),Z6007,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u63 Z3140 63),(R (R (R Z7181 u18 18) u40 40) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4318 u87 87),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1492,Z5114,Z1492,Z1492⟩,⟨(R u113 Z2525 113),(R Z6267 u40 40),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,(R (R (R Z7276 u18 18) u40 40) u82 82),Z3327,Z3327⟩⟩,⟨⟨Z688,Z4482,Z688,Z688⟩,⟨Z1817,(R (R Z5479 u38 38) u87 87),Z1817,Z1817⟩,⟨(R u49 Z2712 49),Z6667,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3581,(R (R Z7717 u40 40) u94 94),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z156,Z3831,Z156,Z156⟩,⟨Z1038,(R Z4816 u72 72),Z1038,Z1038⟩,⟨Z2058,(R Z5760 u38 38),Z2058,Z2058⟩,⟨(R u106 Z3010 106),(R (R Z6916 u18 18) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z408 1),Z4066,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1351,Z4986,Z1351,Z1351⟩,⟨Z2303,Z6134,Z2303,Z2303⟩,⟨Z3195,(R (R Z7217 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨Z573,(R Z4355 u87 87),Z573,Z573⟩,⟨(R Z1525 u22 22),Z5155,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2542 49),Z6456,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3394,Z7353,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z726 15),Z4585,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u108 Z1855 108),Z5511,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u56 Z2764 56),Z6738,(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3635,Z7785,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3688,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z757 79),Z4690,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1905,(R Z5558 u38 38),Z1905,Z1905⟩,⟨(R u56 Z2860 56),(R Z6789 u110 110),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u65 Z226 65),Z3881,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1241,(R (R Z4875 u38 38) u72 72),Z1241,Z1241⟩,⟨(R u106 Z2116 106),(R Z5809 u38 38),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3068,(R (R (R Z7046 u18 18) u40 40) u82 82),Z3068,Z3068⟩⟩,⟨⟨Z471,(R Z4130 u87 87),Z471,Z471⟩,⟨(R u32 Z1401 32),Z5034,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2371 u42 42),(R (R Z6195 u18 18) u82 82),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3248 127),(R (R (R (R Z7241 u18 18) u40 40) u82 82) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4400,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1736 u42 42),(R Z5421 u87 87),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2621 113),Z6563,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3460,Z7643,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3749,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z811,(R Z4743 u72 72),Z811,Z811⟩,⟨Z1963,Z5615,Z1963,Z1963⟩,⟨(R u113 Z2953 113),(R Z6849 u40 40),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z281 86),(R Z3978 u72 72),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1285,Z4917,Z1285,Z1285⟩,⟨(R Z2214 u44 44),Z5959,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3113 108),Z7128,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z499,Z4158,Z499,Z499⟩,⟨(R Z1443 u96 96),(R Z5098 u87 87),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z6220 u18 18) u82 82) u110 110),(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨(R u127 Z3293 127),(R (R (R Z7261 u18 18) u82 82) u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4432,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1791,(R Z5452 u87 87),Z1791,Z1791⟩,⟨(R Z2671 u20 20),(R Z6616 u110 110),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3536,(R Z7689 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z969 u87 87),(R Z4767 u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2006,(R Z5676 u38 38),Z2006,Z2006⟩,⟨(R u106 Z2994 106),(R (R Z6902 u18 18) u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4030 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1318,Z4969,Z1318,Z1318⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6019,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3154 127),(R (R Z7187 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4330 u87 87),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1497 u94 94),Z5121,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2529 113),(R Z6280 u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3351,(R (R Z7281 u18 18) u82 82),Z3351,Z3351⟩⟩,⟨⟨Z692,Z4500,Z692,Z692⟩,⟨Z1828,(R Z5486 u87 87),Z1828,Z1828⟩,⟨(R u113 Z2727 113),(R Z6690 u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3603,(R Z7731 u94 94),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3845,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u86 Z1058 86),(R Z4824 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2078 u72 72),Z5777,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u63 Z3019 63),(R (R Z6985 u40 40) u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4072,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1364 u31 31),(R Z4993 u38 38),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2314,Z6159,Z2314,Z2314⟩,⟨(R Z3200 u64 64),(R (R (R Z7223 u18 18) u82 82) u110 110),(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨Z586,(R Z4363 u87 87),Z586,Z586⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z5161 u38 38),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R u49 Z2547 49),Z6472,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3403,(R Z7427 u40 40),Z3403,Z3403⟩⟩,⟨⟨(R u15 Z732 15),(R Z4600 u38 38),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 Z1859 108),Z5522,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u86 Z2789 86),Z6745,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3642,(R (R Z7819 u40 40) u110 110),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34741 ok34741)
