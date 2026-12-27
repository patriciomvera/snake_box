import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s32401 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490145) (lf 8117414167024857743410) (lf 90117)) (node (lf 319523) (lf 113254932512792) (lf 319523) (lf 319523)) (node (lf 15369674949) (lf 1062972116733624328) (lf 15369674949) (lf 15369674949)) (node (lf 1135039063399416036) (lf 747672307484622856) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 756683911430455428) (lf 113262784528408) (lf 8117513257211776352326) (lf 756683911430455428)) (node (lf 7315234829) (lf 7896071240443822080028) (lf 7315234829) (lf 7315234829)) (node (lf 63228026183699) (lf 105014500835364) (lf 63228026183699) (lf 63228026183699)) (node (lf 2023609) (lf 990868890009763852) (lf 2023609) (lf 2023609))) (node (node (lf 12013707411) (lf 981880387217866798) (lf 12013707411) (lf 12013707411)) (node (lf 4094107669) (lf 864791188308672556) (lf 4094107669) (lf 4094107669)) (node (lf 14564384981) (lf 882810542271004722) (lf 14564384981) (lf 14564384981)) (node (lf 2105567) (lf 972875385979420692) (lf 2105567) (lf 2105567))) (node (node (lf 85835946946058649289785356) (lf 6420223621556246741008) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227824150619963546) (lf 8043735281518988918842) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892547) (lf 1004418178912763974) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 891813885987192868) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3178869) (lf 9002857885863061717048) (lf 1204363)) (node (lf 100617059360903) (lf 864793387331960856) (lf 100617059360903) (lf 100617059360903)) (node (lf 22012264456) (lf 846753702135431180) (lf 22012264456) (lf 22012264456)) (node (lf 7584211053) (lf 972870987127537672) (lf 7584211053) (lf 7584211053))) (node (node (lf 7453250302387237781643) (lf 981891931620196380) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 9298239962830412316700) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206034056095482002) (lf 122608834625572) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599027) (lf 7231952416195958210572) (lf 16980599027) (lf 16980599027))) (node (node (lf 85771907383428) (lf 1080971125167358006) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107957927) (lf 1080969471201902636) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 1004410481391730744) (lf 1810525) (lf 1810525)) (node (lf 8657969249) (lf 8117414150532183326740) (lf 8657969249) (lf 8657969249))) (node (node (lf 121508719730837) (lf 6862972500923845558288) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738221912093) (lf 9298122889031309770816) (lf 35738221912093) (lf 35738221912093)) (node (lf 1941733) (lf 990902975072010314) (lf 1941733) (lf 1941733)) (node (lf 3506491) (lf 1062957271447273508) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 107212047581200) (lf 9002956965054864048184) (lf 4630814725)) (node (lf 31338833158153) (lf 119853210615832) (lf 31338833158153) (lf 31338833158153)) (node (lf 1941707) (lf 1098955282677751820) (lf 1941707) (lf 1941707)) (node (lf 16577880275) (lf 8117414143935113560072) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 92369916264488) (lf 1171471) (lf 1171471)) (node (lf 7583670289) (lf 7084369471799921393704) (lf 7583670289) (lf 7583670289)) (node (lf 119311307530389) (lf 134153237332004) (lf 119311307530389) (lf 119311307530389)) (node (lf 68726792364093) (lf 990910674673303564) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 31337759301653) (lf 1135012670153392192) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558553) (lf 1135039055815114796) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353243) (lf 909830485197799484) (lf 16980353243) (lf 16980353243)) (node (lf 3211529) (lf 9002956945263654748180) (lf 3211529) (lf 3211529))) (node (node (lf 778263) (lf 9298023783451228373008) (lf 778263) (lf 778263)) (node (lf 138551351550108) (lf 8855419056655101018196) (lf 138551351550108) (lf 138551351550108)) (node (lf 1974503) (lf 120960776134748) (lf 1974503) (lf 1974503)) (node (lf 3293511) (lf 9002812839971183280166) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 963877532305375248) (lf 1098997068951617596) (lf 13355835527)) (node (lf 1053944579064422562) (lf 981870486713892892) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1062970471896088716) (lf 1004410478975811604) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2023543) (lf 6272559594774731063308) (lf 2023543) (lf 2023543))) (node (node (lf 1140957193) (lf 113262784528428) (lf 1140957193) (lf 1140957193)) (node (lf 837769598262853778) (lf 9298113868637915480104) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8117540287063797563540) (lf 860290894329774122) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445872513900345131228) (lf 1098959680723779604) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537361555) (lf 702640708586242064) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 981880382721572910) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585320401457348640) (lf 1004413780731969604) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3391773) (lf 846770192460890148) (lf 3391773) (lf 3391773))) (node (node (lf 8191210140627507527822) (lf 85768349646872) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 869299194305118368) (lf 1004393985495842824) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040943819) (lf 5460866824533992112136) (lf 16040943819) (lf 16040943819)) (node (lf 3227987) (lf 8707691958588081111082) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 155659) (lf 3228003) (lf 972886383109128242) (lf 155659)) (node (lf 1466531) (lf 6442811416) (lf 1466531) (lf 1466531)) (node (lf 5839118407) (lf 860268902083624972) (lf 5839118407) (lf 5839118407)) (node (lf 7449731119) (lf 846751500763168776) (lf 7449731119) (lf 7449731119))) (node (node (lf 1138699) (lf 131952334995480) (lf 9003002008747719229510) (lf 1138699)) (node (lf 59927477723149) (lf 927827291588378652) (lf 59927477723149) (lf 59927477723149)) (node (lf 120410953392339) (lf 122606955348004) (lf 120410953392339) (lf 120410953392339)) (node (lf 17248985273) (lf 6936723446222775697420) (lf 17248985273) (lf 17248985273))) (node (node (lf 12013756563) (lf 1080959579020197934) (lf 12013756563) (lf 12013756563)) (node (lf 7852204053) (lf 100062001020972) (lf 7852204053) (lf 7852204053)) (node (lf 51133398212635) (lf 1004413779524010034) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056415) (lf 7305739396888977145876) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663780156267462668) (lf 8855193839290336739344) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738222026797) (lf 8043708263219759530048) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925283) (lf 990900776048754758) (lf 1925283) (lf 1925283)) (node (lf 3359023) (lf 990893079265738788) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597587) (lf 3449251) (lf 8117450199120411656248) (lf 1597587)) (node (lf 8486285992611741450374) (lf 963875879145439256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175328513094792527882) (lf 909804096918732812) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974511) (lf 972875385174114312) (lf 1974511) (lf 1974511))) (node (node (lf 9887652990688889487364) (lf 92369915838504) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583686701) (lf 864783491727196200) (lf 7583686701) (lf 7583686701)) (node (lf 51132995624981) (lf 115461539381284) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315739) (lf 8117396131735627300876) (lf 16846315739) (lf 16846315739))) (node (node (lf 954848892909928580) (lf 1080966176089964602) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669479) (lf 963886874261880876) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605909) (lf 1004413779926663224) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050865) (lf 972885281584218132) (lf 17249050865) (lf 17249050865))) (node (node (lf 8117414157133615939732) (lf 8855220860888101011472) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8389107757) (lf 1080969471202164800) (lf 8389107757) (lf 8389107757)) (node (lf 16443547845) (lf 1098989367538212938) (lf 16443547845) (lf 16443547845)) (node (lf 3440961) (lf 118760812396580) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 878294295977984016) (lf 8707854095871248138296) (lf 10000375941)) (node (lf 11342766217) (lf 756690502258327580) (lf 11342766217) (lf 11342766217)) (node (lf 15906611403) (lf 122605478903828) (lf 15906611403) (lf 15906611403)) (node (lf 16309182643) (lf 972885280778911752) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956875) (lf 1135014319756378152) (lf 9731956875) (lf 9731956875)) (node (lf 7583834129) (lf 8855274917277769089064) (lf 7583834129) (lf 7583834129)) (node (lf 117112149942421) (lf 1004400584578973734) (lf 117112149942421) (lf 117112149942421)) (node (lf 139105067245805) (lf 747678904554389524) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84626873552489231146975240) (lf 1080977173353726030) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3825541145) (lf 7084387489496965791790) (lf 3825541145) (lf 3825541145)) (node (lf 14832803997) (lf 122610043551804) (lf 14832803997) (lf 14832803997)) (node (lf 3195149) (lf 8707854076080038838292) (lf 3195149) (lf 3195149))) (node (node (lf 1319055) (lf 8855391997673941401616) (lf 1319055) (lf 1319055)) (node (lf 516143) (lf 981902372954128470) (lf 516143) (lf 516143)) (node (lf 16175112361) (lf 129756868477023) (lf 16175112361) (lf 16175112361)) (node (lf 3457353) (lf 8707691956389057855526) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122313) (lf 1080953530431176720) (lf 972892981386952772) (lf 1122313)) (node (lf 3020251173) (lf 6715398554930970476572) (lf 3020251173) (lf 3020251173)) (node (lf 13893198023) (lf 945860935041040404) (lf 13893198023) (lf 13893198023)) (node (lf 2023655) (lf 972858892767887372) (lf 2023655) (lf 2023655))) (node (node (lf 9731956877) (lf 10939531308) (lf 9731956877) (lf 9731956877)) (node (lf 8929061901273685835922) (lf 1134999473396383784) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002018649834291348) (lf 118760074985514) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9335178535360133824700) (lf 972868788909555732) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12550627475) (lf 864770297587499024) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648923) (lf 7822284278442500816950) (lf 103916399648923) (lf 103916399648923)) (node (lf 843877) (lf 118760409915460) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 990885382684229668) (lf 3359007) (lf 3359007))) (node (node (lf 4362346525) (lf 783718697226534936) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231119008) (lf 882780300131205128) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15772246187) (lf 8707493781512778776584) (lf 15772246187) (lf 15772246187)) (node (lf 3424599) (lf 972880885014036522) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 1062968271261499442) (lf 1138821)) (node (lf 30239724216359) (lf 927837185984806936) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575865442498) (lf 122604942032908) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194287) (lf 1098953083654012936) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033517067) (lf 107212853051420) (lf 990910679370924114) (lf 5033517067)) (node (lf 91277957943849737030778894) (lf 954848889352650780) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133604958691475) (lf 122607894986788) (lf 133604958691475) (lf 133604958691475)) (node (lf 2105561) (lf 7231889365801174908940) (lf 2105561) (lf 2105561))) (node (node (lf 1946329107) (lf 878304194132918326) (lf 1946329107) (lf 1946329107)) (node (lf 7852040213) (lf 954865381221548076) (lf 7852040213) (lf 7852040213)) (node (lf 121510733439131) (lf 990896933328093234) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023615) (lf 8117396136133673811988) (lf 2023615) (lf 2023615))) (node (node (lf 121506572230805) (lf 837748699420786704) (lf 121506572230805) (lf 121506572230805)) (node (lf 4094124061) (lf 7896161332227578953792) (lf 4094124061) (lf 4094124061)) (node (lf 8929278100447367282850) (lf 1098987173548294214) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424565) (lf 891816085010481188) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 8117459206319666413624) (lf 1409359877)) (node (lf 2751782949) (lf 113256140750872) (lf 2751782949) (lf 2751782949)) (node (lf 15772278987) (lf 118760074739724) (lf 15772278987) (lf 15772278987)) (node (lf 1990771) (lf 7231952413996934955016) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720907) (lf 878297596123529256) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362461201) (lf 981877083783659560) (lf 4362461201) (lf 4362461201)) (node (lf 64327672045637) (lf 14496292900) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846119099) (lf 7305757406889440149516) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838675991) (lf 954870336271843392) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361651925142) (lf 1135023662652096556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555767837) (lf 122610043519032) (lf 53332555767837) (lf 53332555767837)) (node (lf 17248952513) (lf 972886381095862292) (lf 17248952513) (lf 17248952513))) (node (node (lf 270363) (lf 7822257235954015617040) (lf 270363) (lf 270363)) (node (lf 139101174472891) (lf 954876377143345230) (lf 139101174472891) (lf 139101174472891)) (node (lf 2023655) (lf 990907379560972370) (lf 2023655) (lf 2023655)) (node (lf 3178821) (lf 120960775323684) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617319431) (lf 878297594512916496) (lf 8117450201319434911804) (lf 2617319431)) (node (lf 32438747504683) (lf 756690505747988508) (lf 32438747504683) (lf 32438747504683)) (node (lf 1941701) (lf 1004396185324437524) (lf 1941701) (lf 1941701)) (node (lf 13724936101522781798484) (lf 972892977360420872) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11745222795) (lf 107214597963820) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 8043645199630836695080) (lf 1466419) (lf 1466419)) (node (lf 134704738771141) (lf 1004423674323501094) (lf 134704738771141) (lf 134704738771141)) (node (lf 139105067049149) (lf 846758097832935444) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10330428900450345598984) (lf 1135024766928781398) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953526455) (lf 7896071250339426730030) (lf 12953526455) (lf 12953526455)) (node (lf 794719) (lf 1062972120223285308) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 828753594659684388) (lf 3457297) (lf 3457297))) (node (node (lf 1269903) (lf 1134986279256850448) (lf 1269903) (lf 1269903)) (node (lf 1564847) (lf 1080983764853325914) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 134155385634932) (lf 1925227) (lf 1925227)) (node (lf 3244363) (lf 8707745999584586399782) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1677860873) (lf 107213658325016) (lf 990910678431400004) (lf 1677860873)) (node (lf 24741897609229) (lf 8855220867485170778140) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092016033906830) (lf 118757188689940) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880247) (lf 765688905285795852) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805715085) (lf 138549404860460) (lf 10805715085) (lf 10805715085)) (node (lf 7852204083) (lf 864786790262095916) (lf 7852204083) (lf 7852204083)) (node (lf 119311441748119) (lf 1004423674591936554) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007735) (lf 6789167512429386874900) (lf 1007735) (lf 1007735))) (node (node (lf 14698373275) (lf 6198808649475800924176) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393243) (lf 7896161326730020814902) (lf 138001394393243) (lf 138001394393243)) (node (lf 106994141370981130044981282) (lf 1004423676336767044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 846774590507466788) (lf 3178789) (lf 3178789))) (node (node (lf 6509830169) (lf 954855485616750616) (lf 6509830169) (lf 6509830169)) (node (lf 614467) (lf 945830694914506760) (lf 614467) (lf 614467)) (node (lf 13429788193594314407980) (lf 6567707497755597504520) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3178845) (lf 972886382572257322) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 7231970454783723536440) (lf 1138823)) (node (lf 100617059377319) (lf 864791188308672536) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 860285394758287372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911023) (lf 8117315064743311228936) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 837759151358033948) (lf 1062970472834891868) (lf 13624254603)) (node (lf 131403384938639) (lf 981870487116922908) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206034056162730178) (lf 107758515421220) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2056315) (lf 6936777489418304241676) (lf 2056315) (lf 2056315))) (node (node (lf 5704458261) (lf 963877534855512118) (lf 5704458261) (lf 5704458261)) (node (lf 65424633258023) (lf 954868679756480556) (lf 65424633258023) (lf 65424633258023)) (node (lf 8191345281055680184474) (lf 1098983324385181746) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445859000902036996286) (lf 7305757411287486660628) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506840682645) (lf 79171280011280) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860061) (lf 9298113881832055013440) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 1004418179181199434) (lf 7315693605) (lf 7315693605)) (node (lf 3522871) (lf 990895278289027108) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 9002920936257845018680) (lf 2483134469)) (node (lf 2751782921) (lf 116554675683352) (lf 2751782921) (lf 2751782921)) (node (lf 129207314800843) (lf 1004423672578670604) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577896691) (lf 8117396129536604045320) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940485) (lf 927848736896958504) (lf 9731940485) (lf 9731940485)) (node (lf 3020234769) (lf 7084333443002902364200) (lf 3020234769) (lf 3020234769)) (node (lf 12544308438262509879316) (lf 122610311200804) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 70926889558109) (lf 972885281047347212) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12282159239) (lf 105564055797824) (lf 12282159239) (lf 12282159239)) (node (lf 4362543159) (lf 1080983764853276716) (lf 4362543159) (lf 4362543159)) (node (lf 12839366271999406669852) (lf 1099000916973879352) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3252619) (lf 972888580119150612) (lf 3252619) (lf 3252619))) (node (node (lf 221207) (lf 7896071233846752313360) (lf 221207) (lf 221207)) (node (lf 138551351550138) (lf 1080977167783559246) (lf 138551351550138) (lf 138551351550138)) (node (lf 16040911015) (lf 1062972121699680338) (lf 16040911015) (lf 16040911015)) (node (lf 3342661) (lf 1099008059235991588) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134560903) (lf 864780748316999696) (lf 8707755018878469062716) (lf 10134560903)) (node (lf 102816082649227) (lf 837755296490553372) (lf 102816082649227) (lf 102816082649227)) (node (lf 1941645) (lf 1004403881905946644) (lf 1941645) (lf 1941645)) (node (lf 16980549845) (lf 1062968268442927112) (lf 16980549845) (lf 16980549845))) (node (node (lf 13892968591) (lf 105564055535660) (lf 13892968591) (lf 13892968591)) (node (lf 102816619585683) (lf 8855364989270316662824) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510330671253) (lf 1099000915765919782) (lf 121510330671253) (lf 121510330671253)) (node (lf 141304224522429) (lf 945837291111481364) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1946378251) (lf 131952334995552) (lf 1946378251) (lf 1946378251)) (node (lf 1531963) (lf 927837187193028654) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 891820484734795844) (lf 1827035) (lf 1827035)) (node (lf 3473689) (lf 1062940778772611108) (lf 3473689) (lf 3473689))) (node (node (lf 1564823) (lf 783712100156669976) (lf 1564823) (lf 1564823)) (node (lf 8657575993) (lf 1004379691844468744) (lf 8657575993) (lf 8657575993)) (node (lf 16040960235) (lf 1098999263142862940) (lf 16040960235) (lf 16040960235)) (node (lf 3359055) (lf 9002812842170206535722) (lf 3359055) (lf 3359055)))) (node (node (node (lf 92918464454791) (lf 107214061027352) (lf 9003002007648207601732) (lf 92918464454791)) (node (lf 3020201997) (lf 837755299040804892) (lf 3020201997) (lf 3020201997)) (node (lf 1974417) (lf 1062930883168428052) (lf 1974417) (lf 1974417)) (node (lf 2023669) (lf 891789696731217932) (lf 2023669) (lf 2023669))) (node (node (lf 5570207763) (lf 837765199141748782) (lf 5570207763) (lf 5570207763)) (node (lf 3422855189) (lf 95663954444332) (lf 3422855189) (lf 3422855189)) (node (lf 9076798002144061571270) (lf 1099000916034355242) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138689183988937637950) (lf 9002776801278559600660) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537050976269) (lf 7822122127965194256400) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001260044443) (lf 7822284280641524072506) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876163) (lf 1098986069003329604) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 990889780730806308) (lf 3326245) (lf 3326245))) (node (node (lf 10805813393) (lf 95660598984728) (lf 10805813393) (lf 10805813393)) (node (lf 1663171) (lf 122610043125768) (lf 1663171) (lf 1663171)) (node (lf 16980484331) (lf 7748299118475156291592) (lf 16980484331) (lf 16980484331)) (node (lf 3375457) (lf 972878686527619122) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 9002857882564526833714) (lf 155653)) (node (lf 352291) (lf 116553870049304) (lf 352291) (lf 352291)) (node (lf 14295801989) (lf 1098983321566609416) (lf 14295801989) (lf 14295801989)) (node (lf 1957999) (lf 765686706262540296) (lf 1957999) (lf 1957999))) (node (node (lf 92368171745412) (lf 117658683621400) (lf 990910678565617734) (lf 92368171745412)) (node (lf 33538124849165) (lf 864776896805077020) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438020456222141603906) (lf 91265840758820) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577667257) (lf 1062926485121433612) (lf 16577667257) (lf 16577667257))) (node (node (lf 14161191059) (lf 981891932828155950) (lf 14161191059) (lf 14161191059)) (node (lf 7852236857) (lf 954863182198259756) (lf 7852236857) (lf 7852236857)) (node (lf 14564376788) (lf 882803389875388466) (lf 14564376788) (lf 14564376788)) (node (lf 2105535) (lf 9002812830075578630164) (lf 2105535) (lf 2105535))) (node (node (lf 85837127537679366701088780) (lf 7084306408210998558736) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9224227823600260169882) (lf 954865382027067450) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 118760544919622) (lf 1892515) (lf 1892515)) (node (lf 3162411) (lf 909828284765110308) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335435) (lf 3277173) (lf 7305793459875714990136) (lf 1335435)) (node (lf 127005875364007) (lf 954865381221548056) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 882810539720867852) (lf 1663051) (lf 1663051)) (node (lf 8657969261) (lf 8707628889501600137224) (lf 8657969261) (lf 8657969261))) (node (node (lf 1155085) (lf 107212853477404) (lf 1155085) (lf 1155085)) (node (lf 3154485289) (lf 783718697226567720) (lf 3154485289) (lf 3154485289)) (node (lf 1744981) (lf 111063492804644) (lf 1744981) (lf 1744981)) (node (lf 16980599019) (lf 7305739392490930634764) (lf 16980599019) (lf 16980599019))) (node (node (lf 954848892909928580) (lf 1135014320695902262) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957911) (lf 1135012667535654956) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555817045) (lf 1004411580903374904) (lf 53332555817045) (lf 53332555817045)) (node (lf 8657969217) (lf 8707709960891962720276) (lf 8657969217) (lf 8657969217))) (node (node (lf 121508719730829) (lf 7084333429808762830864) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311917) (lf 981890278326222912) (lf 68723839311917) (lf 68723839311917)) (node (lf 2007269) (lf 1004423676739420234) (lf 2007269) (lf 2007269)) (node (lf 3522875) (lf 1098986069003108388) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 734172510832263184) (lf 990910677626093624) (lf 9463472261)) (node (lf 3825541129) (lf 1135026961187029016) (lf 3825541129) (lf 3825541129)) (node (lf 1663117) (lf 1099000914021089292) (lf 1663117) (lf 1663117)) (node (lf 16577880243) (lf 8707709954294892953608) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154255887) (lf 107213658783784) (lf 3154255887) (lf 3154255887)) (node (lf 4362412049) (lf 819747497601056808) (lf 4362412049) (lf 4362412049)) (node (lf 134705007206611) (lf 134148203995172) (lf 134705007206611) (lf 134705007206611)) (node (lf 114852675792889672658419772) (lf 1062968268711362572) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 31337759301641) (lf 1135014321366990912) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772715033) (lf 7084369475098456277038) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832853149) (lf 1004413780195098684) (lf 14832853149) (lf 14832853149)) (node (lf 3260681) (lf 990910675210174484) (lf 3260681) (lf 3260681))) (node (node (lf 86441664369572614215221262) (lf 927820694518611984) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 532543) (lf 9298140914424935563348) (lf 532543) (lf 532543)) (node (lf 16175128745) (lf 120960775348316) (lf 16175128745) (lf 16175128745)) (node (lf 3342663) (lf 7231952430489609371686) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 981891930814890000) (lf 8707854098070271393852) (lf 11208417415)) (node (lf 1053937981793255562) (lf 85768349777948) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1695823) (lf 1004411578487455764) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 6789068428839538032652) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731789) (lf 116561319460908) (lf 2214731789) (lf 2214731789)) (node (lf 1089973376620322978) (lf 8855401018067335692328) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9003002018649834406036) (lf 882810541734133802) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445872513900345131196) (lf 6567788569145960087572) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10537361547) (lf 756683904919994384) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550600218) (lf 1080959575597514798) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450695200) (lf 945863686705791044) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3440925) (lf 882798990016725028) (lf 3440925) (lf 3440925))) (node (node (lf 1318945) (lf 1080949679992307736) (lf 1318945) (lf 1318945)) (node (lf 1153027620231151800) (lf 1004396184519131144) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943787) (lf 630578717038575624) (lf 16040943787) (lf 16040943787)) (node (lf 3277139) (lf 9002839863767970807850) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 286739) (lf 3260771) (lf 9002902918560800620594) (lf 286739)) (node (lf 3020234789) (lf 131948911886360) (lf 3020234789) (lf 3020234789)) (node (lf 47834057990151) (lf 666609717040283660) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194347) (lf 891787497707962376) (lf 16175194347) (lf 16175194347))) (node (node (lf 1006739467) (lf 131954482479128) (lf 990910678834053194) (lf 1006739467)) (node (lf 1433647) (lf 9298086840443081441308) (lf 1433647) (lf 1433647)) (node (lf 133605092925651) (lf 105015306240036) (lf 133605092925651) (lf 133605092925651)) (node (lf 2007257) (lf 8707610877302113878028) (lf 2007257) (lf 2007257))) (node (node (lf 14161240211) (lf 1080971124630487086) (lf 14161240211) (lf 14161240211)) (node (lf 4093943829) (lf 1080963973643681836) (lf 4093943829) (lf 4093943829)) (node (lf 104576584825608357357961242) (lf 945860937054306354) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056383) (lf 7453313349478921994260) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736230924) (lf 9297915697060171284496) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738222026781) (lf 927847082797678656) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990851) (lf 1004423676470984774) (lf 1990851) (lf 1990851)) (node (lf 3211569) (lf 1062950674377408548) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 8707746009480191049784) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 981890277923356696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175328519691862294538) (lf 1004413776973873164) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 17248952557) (lf 8117369107938839773192) (lf 17248952557) (lf 17248952557))) (node (node (lf 9887652997286160605194) (lf 92363473387560) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 4362461225) (lf 927833887449907240) (lf 4362461225) (lf 4362461225)) (node (lf 64327135158341) (lf 115455096930340) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315707) (lf 8707691942095406694412) (lf 16846315707) (lf 16846315707))) (node (node (lf 116558702747780) (lf 1080971125435793466) (lf 116558702747780) (lf 116558702747780)) (node (lf 100617327796375) (lf 981901273039798316) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294557) (lf 945860937456959544) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050817) (lf 8117450179329202356244) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117414157133615939724) (lf 7084369458605781860368) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8389107741) (lf 1135012667535917120) (lf 8389107741) (lf 8389107741)) (node (lf 1892455) (lf 1099000918181838922) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 1098989367538040868) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221666949) (lf 89619861700624) (lf 9003002001051137835064) (lf 13221666949)) (node (lf 12416524425) (lf 6862945485923151052828) (lf 12416524425) (lf 12416524425)) (node (lf 14832722061) (lf 860278798225293332) (lf 14832722061) (lf 14832722061)) (node (lf 9224480056519836713138) (lf 8117450172732132589576) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956871) (lf 95668450738220) (lf 9731956871) (lf 9731956871)) (node (lf 11215908652483279650832) (lf 7600923341861002149928) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 134704470319253) (lf 860288695038050342) (lf 134704470319253) (lf 134704470319253)) (node (lf 139105067245789) (lf 765693303332306964) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10330320810210796666888) (lf 1080980471888609364) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35737953443865) (lf 8855274920576303972398) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103053717661) (lf 990895278490615868) (lf 139103053717661) (lf 139103053717661)) (node (lf 3244301) (lf 9003001981259928535060) (lf 3244301) (lf 3244301))) (node (node (lf 1564833) (lf 9298113855443775946768) (lf 1564833) (lf 1564833)) (node (lf 1581247) (lf 9298140915524447191126) (lf 1581247) (lf 1581247)) (node (lf 1876137) (lf 129757339123820) (lf 1876137) (lf 1876137)) (node (lf 3490121) (lf 8117414160427787976742) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1677795335) (lf 1080971122617221136) (lf 8117513256112264724548) (lf 1677795335)) (node (lf 4094009387) (lf 7084333436405832597532) (lf 4094009387) (lf 4094009387)) (node (lf 16040714443) (lf 945837291984273428) (lf 16040714443) (lf 16040714443)) (node (lf 2023639) (lf 8707529812508821061644) (lf 2023639) (lf 2023639))) (node (node (lf 9731956873) (lf 13087014956) (lf 9731956873) (lf 9731956873)) (node (lf 4094107699) (lf 9298239969427482083368) (lf 4094107699) (lf 4094107699)) (node (lf 12618104422856248672278) (lf 122610043404330) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445872510601273245884) (lf 8117315071340380995604) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14698111123) (lf 954842291477086224) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393267) (lf 7896071254737473241142) (lf 138001394393267) (lf 138001394393267)) (node (lf 876645) (lf 122610043617348) (lf 876645) (lf 876645)) (node (lf 3440927) (lf 1062942977795899428) (lf 3440927) (lf 3440927))) (node (node (lf 6509830173) (lf 819747494782369816) (lf 6509830173) (lf 6509830173)) (node (lf 1597507) (lf 1004411577682149384) (lf 1597507) (lf 1597507)) (node (lf 1941613) (lf 666607514057605128) (lf 1941613) (lf 1941613)) (node (lf 3473751) (lf 8117414162626811232298) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1204357) (lf 3260781) (lf 1098997068280528946) (lf 1204357)) (node (lf 56628003266567) (lf 963865983540641816) (lf 56628003266567) (lf 56628003266567)) (node (lf 963883583311200390) (lf 860280996711710732) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943823) (lf 6789149491433807593480) (lf 16040943823) (lf 16040943823))) (node (node (lf 9597722763) (lf 783715955829489692) (lf 1098997070428012626) (lf 9597722763)) (node (lf 96218744414351) (lf 8855392004271011168284) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361377491) (lf 105015977410596) (lf 133605361377491) (lf 133605361377491)) (node (lf 2105529) (lf 972870987395973132) (lf 2105529) (lf 2105529))) (node (node (lf 1946361877) (lf 864791194952532022) (lf 1946361877) (lf 1946361877)) (node (lf 11363716799950966112276) (lf 1080966172666970156) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 138003407855819) (lf 990889780932476978) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958111) (lf 8707691946493453205524) (lf 1958111) (lf 1958111))) (node (node (lf 103914386186381) (lf 864770297587662864) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107771) (lf 8043735284817523802176) (lf 8389107771) (lf 8389107771)) (node (lf 1876069) (lf 1098987168514957382) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 909830483788398628) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 8707755016679445807160) (lf 2483101701)) (node (lf 31338833174565) (lf 1080977167783411736) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893197963) (lf 118756651819020) (lf 13893197963) (lf 13893197963)) (node (lf 7852679251) (lf 7305739390291907379208) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731940491) (lf 878301994170105896) (lf 9731940491) (lf 9731940491)) (node (lf 7583834159) (lf 92365419544616) (lf 7583834159) (lf 7583834159)) (node (lf 51132995510293) (lf 14967046180) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298289549712696230074) (lf 972880883000770572) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838921751) (lf 963877535526600768) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 117654187327532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057693) (lf 1062972119954849848) (lf 68725987057693) (lf 68725987057693)) (node (lf 3162371) (lf 8117459186528457113620) (lf 3162371) (lf 3162371))) (node (node (lf 270359) (lf 8855274904083629555728) (lf 270359) (lf 270359)) (node (lf 139100906021021) (lf 963883576398102606) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892551) (lf 990907373118521426) (lf 1892551) (lf 1892551)) (node (lf 3227973) (lf 129756868476964) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764803079) (lf 878301992559493136) (lf 8707746011679214305340) (lf 4764803079)) (node (lf 90068884532267570048622626) (lf 8855193845887406506012) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1613965) (lf 860285395295158292) (lf 1613965) (lf 1613965)) (node (lf 16980549875) (lf 8117513223126915891208) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892706443) (lf 102265520603180) (lf 13892706443) (lf 13892706443)) (node (lf 3959873587) (lf 864783493874843688) (lf 3959873587) (lf 3959873587)) (node (lf 119311307415701) (lf 1062940778773078054) (lf 119311307415701) (lf 119311307415701)) (node (lf 141304224719085) (lf 882786895388770324) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330428900450345582600) (lf 119859854442586) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12416639145) (lf 8043645202929371578414) (lf 12416639145) (lf 12416639145)) (node (lf 778331) (lf 1098983325056270396) (lf 778331) (lf 778331)) (node (lf 3375385) (lf 846767993437601828) (lf 3375385) (lf 3375385))) (node (node (lf 1564827) (lf 9298239956233342550032) (lf 1564827) (lf 1564827)) (node (lf 1581121) (lf 1135026961187078234) (lf 1581121) (lf 1581121)) (node (lf 7315742795) (lf 1062970465587028060) (lf 7315742795) (lf 7315742795)) (node (lf 3260747) (lf 972886382303821862) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2751602697) (lf 10939105304) (lf 1062968272469459012) (lf 2751602697)) (node (lf 59926403964965) (lf 7822239228152575868956) (lf 59926403964965) (lf 59926403964965)) (node (lf 1974479) (lf 122610043224084) (lf 1974479) (lf 1974479)) (node (lf 16577781975) (lf 828739301008506892) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715081) (lf 138551552344108) (lf 10805715081) (lf 10805715081)) (node (lf 4094058533) (lf 927837185984806956) (lf 4094058533) (lf 4094058533)) (node (lf 135804250415303) (lf 1062942977796333610) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007711) (lf 6936741465019331723284) (lf 1007711) (lf 1007711))) (node (node (lf 8043618171440365453450) (lf 702640709660016656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 8043735279319965663286) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 1062957277017636932) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 882803388063301668) (lf 3195173) (lf 3195173))) (node (node (lf 4362346513) (lf 92365419511832) (lf 4362346513) (lf 4362346513)) (node (lf 680003) (lf 1004418174752014344) (lf 680003) (lf 680003)) (node (lf 13429788191944845590572) (lf 6789068426640514777096) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3244381) (lf 8707755008982864412714) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 7305757431078695960632) (lf 1204359)) (node (lf 96218610196615) (lf 954863182198259736) (lf 96218610196615) (lf 96218610196615)) (node (lf 4765294601) (lf 801717705861644300) (lf 4765294601) (lf 4765294601)) (node (lf 16040714415) (lf 8707610875103090622472) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476787339) (lf 864780749122306076) (lf 1098999269853921372) (lf 11476787339)) (node (lf 855780147877691534) (lf 9298140883638609985564) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8043744303020015894674) (lf 122608700391460) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389615707) (lf 8707664920497642422284) (lf 8389615707) (lf 8389615707))) (node (node (lf 5704491029) (lf 981891933365026870) (lf 5704491029) (lf 5704491029)) (node (lf 93694038668630720082395158) (lf 963875879145439276) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029675162) (lf 1099000916571226162) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067569) (lf 7453331363877431509012) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914654638221) (lf 1080943082922672144) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362575917) (lf 8043744292016778559552) (lf 4362575917) (lf 4362575917)) (node (lf 7852564549) (lf 118760813355082) (lf 7852564549) (lf 7852564549)) (node (lf 3277113) (lf 1062952873400696868) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 972892980581646392) (lf 4630618117)) (node (lf 31338833174537) (lf 1080980466318344216) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634058124478159274122) (lf 1062926485121916940) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846332147) (lf 8707691939896383438856) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537279629) (lf 954870334661230632) (lf 10537279629) (lf 10537279629)) (node (lf 7583670313) (lf 7822203205952626606120) (lf 7583670313) (lf 7583670313)) (node (lf 12544308438262509764628) (lf 129755190755364) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727329366109) (lf 8707745985290935238668) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642887) (lf 107215269396544) (lf 14429642887) (lf 14429642887)) (node (lf 3825655849) (lf 1135026961187029036) (lf 3825655849) (lf 3825655849)) (node (lf 12839492374438441861148) (lf 882810542942093372) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3285391) (lf 9002920916466635718676) (lf 3285391) (lf 3285391))) (node (node (lf 221199) (lf 8043645186436697161744) (lf 221199) (lf 221199)) (node (lf 1135012671898730652) (lf 1135020364117311566) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577781959) (lf 1098993770618060882) (lf 16577781959) (lf 16577781959)) (node (lf 3162439) (lf 6936741474914936373286) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208302727) (lf 878307490117713936) (lf 972888582803505212) (lf 11208302727)) (node (lf 129205167055019) (lf 864776894657429532) (lf 129205167055019) (lf 129205167055019)) (node (lf 15906611397) (lf 846758100181942292) (lf 15906611397) (lf 15906611397)) (node (lf 16443547861) (lf 1098997065461956616) (lf 16443547861) (lf 16443547861))) (node (node (lf 1187857) (lf 105557613084716) (lf 1187857) (lf 1187857)) (node (lf 133603213631667) (lf 8043735271623384268840) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206549) (lf 1004400584847409194) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664527037) (lf 118757188206612) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3959660571) (lf 131954482479200) (lf 3959660571) (lf 3959660571)) (node (lf 33539064487979) (lf 8043735274921919152174) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 1004411581708681284) (lf 1827031) (lf 1827031)) (node (lf 3490073) (lf 1098969576328445988) (lf 3490073) (lf 3490073))) (node (node (lf 1826967) (lf 864776894657298456) (lf 1826967) (lf 1826967)) (node (lf 96718788228421268288241696) (lf 105012487553032) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846266603) (lf 1099000919389798492) (lf 16846266603) (lf 16846266603)) (node (lf 3440975) (lf 6936804527508742930474) (lf 3440975) (lf 3440975)))) (node (node (node (lf 92918464454789) (lf 107214597963800) (lf 9003074065242245660740) (lf 92918464454789)) (node (lf 7315234853) (lf 8855274910680699322396) (lf 7315234853) (lf 7315234853)) (node (lf 16107815056) (lf 1062972117538930708) (lf 16107815056) (lf 16107815056)) (node (lf 16577896665) (lf 909804095509135372) (lf 16577896665) (lf 16577896665))) (node (node (lf 5570453523) (lf 864786796906020910) (lf 5570453523) (lf 5570453523)) (node (lf 7852154917) (lf 1080959575597105196) (lf 7852154917) (lf 7852154917)) (node (lf 9076798002144061571222) (lf 860288695843356722) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105595) (lf 6789203541226405904404) (lf 2105595) (lf 2105595))) (node (node (lf 51129237020685) (lf 702640713149677584) (lf 51129237020685) (lf 51129237020685)) (node (lf 7010609527555859234970) (lf 864793389479493690) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876131) (lf 1099000917779185732) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 1098976173398310948) (lf 3162407) (lf 3162407))) (node (node (lf 12953329821) (lf 100059182366744) (lf 12953329821) (lf 12953329821)) (node (lf 1728707) (lf 990866691188293640) (lf 1728707) (lf 1728707)) (node (lf 16175177957) (lf 972858892499451912) (lf 16175177957) (lf 16175177957)) (node (lf 3408225) (lf 8117396152626348228658) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 972885283597484082) (lf 286725)) (node (lf 1368227) (lf 117653515894808) (lf 1368227) (lf 1368227)) (node (lf 1026937276495052932) (lf 1098953083654496264) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584211023) (lf 801715503818375176) (lf 7584211023) (lf 7584211023))) (node (node (lf 92368641532038) (lf 117660831105048) (lf 1062968272603676742) (lf 92368641532038)) (node (lf 59927477723173) (lf 8855301932278463594524) (lf 59927477723173) (lf 59927477723173)) (node (lf 102157552558725185994768402) (lf 122606686879780) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2105589) (lf 1098955282677268492) (lf 2105589) (lf 2105589))) (node (node (lf 12013723795) (lf 95668451147822) (lf 12013723795) (lf 12013723795)) (node (lf 3825508373) (lf 963870381587218476) (lf 3825508373) (lf 3825508373)) (node (lf 1794139) (lf 1004410480989077554) (lf 1794139) (lf 1794139)) (node (lf 2056439) (lf 6936804515414115024916) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280084) (lf 7822176171160722800656) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 1135009369001033786) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 118760544133190) (lf 1990891) (lf 1990891)) (node (lf 3195179) (lf 945857082320945188) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597579) (lf 3309941) (lf 7748515317645549535288) (lf 1597579)) (node (lf 6715398561535624495238) (lf 927847081589604376) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328519692063694914) (lf 882782499154460684) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1657395039200723052) (lf 6789203534629336137736) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 24740957921293) (lf 1080953531236483100) (lf 24740957921293) (lf 24740957921293)) (node (lf 4362461229) (lf 819747494782402600) (lf 4362461229) (lf 4362461229)) (node (lf 51132995625029) (lf 111057050353700) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599003) (lf 7748461250260765179916) (lf 16980599003) (lf 16980599003))) (node (node (lf 116558702747794) (lf 864793393975787578) (lf 116558702747794) (lf 116558702747794)) (node (lf 135802102669491) (lf 113256140750892) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 909832140437930040) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657838145) (lf 9002857866071852417044) (lf 8657838145) (lf 8657838145))) (node (node (lf 6936696433977169445004) (lf 7822203192758487072784) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723839311901) (lf 8855419045659984740416) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876165) (lf 1062960569982378058) (lf 1876165) (lf 1876165)) (node (lf 3350935) (lf 118760543928356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 878287698908119056) (lf 1062968271664152632) (lf 10000343173)) (node (lf 101716168335497) (lf 131948912312344) (lf 101716168335497) (lf 101716168335497)) (node (lf 15906463941) (lf 105013292859412) (lf 15906463941) (lf 15906463941)) (node (lf 16846315731) (lf 9002857859474782650376) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301739535) (lf 1080956280485314600) (lf 5301739535) (lf 5301739535)) (node (lf 7583834153) (lf 8855256902879259574312) (lf 7583834153) (lf 7583834153)) (node (lf 121510330785941) (lf 134155384815652) (lf 121510330785941) (lf 121510330785941)) (node (lf 114852675792889672658288700) (lf 1098997065730392076) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 31337759285257) (lf 113260637192270) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543145) (lf 819750796135940142) (lf 4362543145) (lf 4362543145)) (node (lf 139103053766813) (lf 1004418178241675324) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293449) (lf 1062968269248233492) (lf 3293449) (lf 3293449))) (node (node (lf 1319067) (lf 8043735258429244735504) (lf 1319067) (lf 1319067)) (node (lf 516155) (lf 1080980466318442580) (lf 516155) (lf 516155)) (node (lf 1892521) (lf 122610312216668) (lf 1892521) (lf 1892521)) (node (lf 3375433) (lf 972878685722312742) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13355901063) (lf 89619862126608) (lf 972886384317087812) (lf 13355901063)) (node (lf 1053944578863022218) (lf 1080949679992438812) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12322920488879339945998) (lf 909808494965243924) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986667575) (lf 6936642381429482881036) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035172900632860393480) (lf 117660831105068) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1089971177395601554) (lf 8855419032465845207080) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9002984002601856041108) (lf 882798991828877354) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445872513900345000124) (lf 6789149498030877360148) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12550643867) (lf 79167790186512) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124557991190806554) (lf 9298239972726016966702) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12987084341976450695200) (lf 945863680263340100) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490077) (lf 891806189405683748) (lf 3490077) (lf 3490077))) (node (node (lf 2214830105) (lf 1134992876326060056) (lf 2214830105) (lf 2214830105)) (node (lf 9445602264933595545760) (lf 860288693024784392) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16846250187) (lf 6936606350433440595976) (lf 16846250187) (lf 16846250187)) (node (lf 3424597) (lf 7231970447087142141994) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 9002920932959310135346) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 138546786959384) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768159698950) (lf 105012755988492) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194343) (lf 118756382900232) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885787659) (lf 878294296783290396) (lf 1062968272872112202) (lf 2885787659)) (node (lf 3154468903) (lf 7896161312436369653788) (lf 3154468903) (lf 3154468903)) (node (lf 118211795902611) (lf 122607492284452) (lf 118211795902611) (lf 118211795902611)) (node (lf 2007225) (lf 6789167508031340363788) (lf 2007225) (lf 2007225))) (node (node (lf 14161436819) (lf 1135002774548742190) (lf 14161436819) (lf 14161436819)) (node (lf 7852236837) (lf 1135007169977434156) (lf 7852236837) (lf 7852236837)) (node (lf 121510733439179) (lf 118760075051058) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023663) (lf 7748461254658811691028) (lf 2023663) (lf 2023663))) (node (node (lf 86322065875085) (lf 783705503087034384) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311931) (lf 8855365002464456196160) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990819) (lf 1062958370959122502) (lf 1990819) (lf 1990819)) (node (lf 3244337) (lf 1098979471933243428) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3219847) (lf 9002893914660080746552) (lf 1089541)) (node (lf 8486322024707295297670) (lf 105559559241752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 945832893937762316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974509) (lf 9002812823478508863496) (lf 1974509) (lf 1974509))) (node (node (lf 9887652997285959254020) (lf 107213658357800) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3154452497) (lf 954855485616783400) (lf 3154452497) (lf 3154452497)) (node (lf 46734814781461) (lf 122609640030244) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846250203) (lf 9002839847275296391180) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 1135009371618508858) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 116554675683372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 1004418177973239864) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105585) (lf 8707745989688981749780) (lf 2105585) (lf 2105585))) (node (node (lf 8117414155484147122316) (lf 8855256889685120040976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570745373) (lf 9298239982621621616704) (lf 68723570745373) (lf 68723570745373)) (node (lf 6912794663) (lf 118761350226002) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 118761349333028) (lf 3522881) (lf 3522881)))) (node (node (node (lf 882786900221427845) (lf 107212047745040) (lf 9003074058645175894072) (lf 882786900221427845)) (node (lf 101166412513416) (lf 7084306414808068325404) (lf 101166412513416) (lf 101166412513416)) (node (lf 15906463885) (lf 1004393986301149204) (lf 15906463885) (lf 15906463885)) (node (lf 2007157) (lf 9002893888271801679880) (lf 2007157) (lf 2007157))) (node (node (lf 11745239183) (lf 107214061027372) (lf 11745239183) (lf 11745239183)) (node (lf 11216124825265393434640) (lf 7822284270745919422504) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 121510599237829) (lf 118758396649510) (lf 121510599237829) (lf 121510599237829)) (node (lf 139105067245757) (lf 801722100888141844) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10330428900450345598996) (lf 981902379597906006) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11511056563710617518104) (lf 7600923345159537033262) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 16980353181) (lf 1062954528037240892) (lf 16980353181) (lf 16980353181)) (node (lf 3293453) (lf 9003074038853966594068) (lf 3293453) (lf 3293453))) (node (node (lf 1826977) (lf 981863890047156240) (lf 1826977) (lf 1826977)) (node (lf 1564859) (lf 1080981565830070358) (lf 1564859) (lf 1564859)) (node (lf 1974441) (lf 134154915668084) (lf 1974441) (lf 1974441)) (node (lf 3162443) (lf 8707709970787567370278) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1677795333) (lf 1135014318145765392) (lf 8707809066472044118084) (lf 1677795333)) (node (lf 3020251149) (lf 7895990175650529263644) (lf 3020251149) (lf 3020251149)) (node (lf 16040714439) (lf 1004418175557320724) (lf 16040714439) (lf 16040714439)) (node (lf 2023607) (lf 9002677717688710758412) (lf 2023607) (lf 2023607))) (node (node (lf 88520417976457) (lf 131952334995500) (lf 88520417976457) (lf 88520417976457)) (node (lf 3825623077) (lf 819750793317302316) (lf 3825623077) (lf 3825623077)) (node (lf 12618104422856248573974) (lf 990896932791222314) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1056887) (lf 9002758786880050085908) (lf 1056887) (lf 1056887))) (node (node (lf 12550627467) (lf 79171279847440) (lf 12550627467) (lf 12550627467)) (node (lf 103916399583387) (lf 864791190456238134) (lf 103916399583387) (lf 103916399583387)) (node (lf 876647) (lf 990899682979577924) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 1098971775351734308) (lf 3490079) (lf 3490079))) (node (node (lf 2214797329) (lf 837761893560287256) (lf 2214797329) (lf 2214797329)) (node (lf 565315) (lf 909801897895477256) (lf 565315) (lf 565315)) (node (lf 68727060930605) (lf 6124985639985762959368) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539287) (lf 8707709972986590625834) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 9003001997752602951730) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 95663954444312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035941177349128326) (lf 765688908842614796) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943791) (lf 6936723444023752441864) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403029131) (lf 878297595318222876) (lf 8707854110164899299410) (lf 10403029131)) (node (lf 131403384971431) (lf 9298113862040845713436) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410953375891) (lf 122608163455012) (lf 120410953375891) (lf 120410953375891)) (node (lf 1777849) (lf 8707628891700623392780) (lf 1777849) (lf 1777849))) (node (node (lf 46731190542357) (lf 878307492667850806) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 1135009369000722476) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1004423675128807474) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958079) (lf 9002839851673342902292) (lf 1958079) (lf 1958079))) (node (node (lf 88521223348365) (lf 954842291477250064) (lf 88521223348365) (lf 88521223348365)) (node (lf 33539064438813) (lf 954868680561950784) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852630117) (lf 1099000917913403462) (lf 7852630117) (lf 7852630117)) (node (lf 3424567) (lf 945859281344233508) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3473789) (lf 9002902921859335503928) (lf 4630585349)) (node (lf 22542605918217) (lf 1135020364117164056) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772377291) (lf 122610043158540) (lf 15772377291) (lf 15772377291)) (node (lf 7852679219) (lf 7453313342881852227592) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537246859) (lf 864783498371137576) (lf 10537246859) (lf 10537246859)) (node (lf 7583686673) (lf 1080956277062205480) (lf 7583686673) (lf 7583686673)) (node (lf 64327672045589) (lf 120959097602084) (lf 64327672045589) (lf 64327672045589)) (node (lf 2072701) (lf 8707709956493916209164) (lf 2072701) (lf 2072701))) (node (node (lf 12282159251) (lf 981890282822516800) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 1080981565829988396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556701) (lf 1098983324787834936) (lf 68725718556701) (lf 68725718556701)) (node (lf 3187075) (lf 8707754996888236507156) (lf 3187075) (lf 3187075))) (node (node (lf 270351) (lf 7600923328666862616592) (lf 270351) (lf 270351)) (node (lf 139101174472861) (lf 981897974907617358) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892519) (lf 1004423677276291154) (lf 1892519) (lf 1892519)) (node (lf 3260741) (lf 134154915053604) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4765048839) (lf 837759150552727568) (lf 972886383780216892) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 783712100156801052) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1941725) (lf 1004400583371014164) (lf 1941725) (lf 1941725)) (node (lf 16443662549) (lf 9002956938666584981512) (lf 16443662549) (lf 16443662549))) (node (node (lf 11745222791) (lf 107214866432044) (lf 11745222791) (lf 11745222791)) (node (lf 3959840787) (lf 8855301938875533361192) (lf 3959840787) (lf 3959840787)) (node (lf 134704738771093) (lf 1098983323579875366) (lf 134704738771093) (lf 134704738771093)) (node (lf 141304224719037) (lf 891794094777729044) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269787) (lf 1080983770423492698) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 864786792409727022) (lf 12953526441) (lf 12953526441)) (node (lf 778327) (lf 1098981670956818492) (lf 778327) (lf 778327)) (node (lf 3408153) (lf 945847186716147748) (lf 3408153) (lf 3408153))) (node (node (lf 1826971) (lf 756690501989793816) (lf 1826971) (lf 1826971)) (node (lf 4362575929) (lf 9298239996915272777818) (lf 4362575929) (lf 4362575929)) (node (lf 7315742763) (lf 1062972122370768988) (lf 7315742763) (lf 7315742763)) (node (lf 3293515) (lf 8707755006783841157158) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2751668233) (lf 13086588952) (lf 1098997069488488516) (lf 2751668233)) (node (lf 59926403964941) (lf 7084387479601361141788) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695889) (lf 990873288258060308) (lf 1695889) (lf 1695889)) (node (lf 16577781943) (lf 846753699786424332) (lf 16577781943) (lf 16577781943))) (node (node (lf 720655664502898824) (lf 819750800632234030) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4094058517) (lf 954858784151683116) (lf 4094058517) (lf 4094058517)) (node (lf 119311441649815) (lf 1062972119015325738) (lf 119311441649815) (lf 119311441649815)) (node (lf 974959) (lf 972870987932844052) (lf 974959) (lf 974959))) (node (node (lf 1286173) (lf 6420169578360718196752) (lf 1286173) (lf 1286173)) (node (lf 138001260109995) (lf 954863183003811894) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 1062957271447494724) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 945853783786012708) (lf 3227941) (lf 3227941))) (node (node (lf 6509830161) (lf 1080956277062172696) (lf 6509830161) (lf 6509830161)) (node (lf 1614019) (lf 118760074706952) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314358828) (lf 6936642379230459625480) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3277149) (lf 1062968270724628522) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 972880885953560632) (lf 1335431)) (node (lf 127005338443943) (lf 100062001020952) (lf 127005338443943) (lf 127005338443943)) (node (lf 22012280900) (lf 1004403881369075724) (lf 22012280900) (lf 22012280900)) (node (lf 8855513644349823500462) (lf 6789167505832317108232) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476885643) (lf 878307490923020316) (lf 1099008065946943596) (lf 11476885643)) (node (lf 1071961176664260774) (lf 1080949679992864796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929188018558074372242) (lf 108864469516324) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389615675) (lf 9002812825677532119052) (lf 8389615675) (lf 8389615675))) (node (node (lf 117108525670547) (lf 107214598307894) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407855638) (lf 981890277923356716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 1004406083345154104) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067553) (lf 7748479269057321205780) (lf 8658067553) (lf 8658067553))) (node (node (lf 103914386137229) (lf 1134986279256424464) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575901) (lf 963875879816708160) (lf 4362575901) (lf 4362575901)) (node (lf 7852564517) (lf 118760812568650) (lf 7852564517) (lf 7852564517)) (node (lf 3359035) (lf 1098981670956531748) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 8117513249515194957880) (lf 2483200005)) (node (lf 3825541157) (lf 1080981565829988376) (lf 3825541157) (lf 3825541157)) (node (lf 1663173) (lf 1062972117002059788) (lf 1663173) (lf 1663173)) (node (lf 16443662547) (lf 9002839845076273135624) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537246853) (lf 963877533915988008) (lf 10537246853) (lf 10537246853)) (node (lf 4362444817) (lf 783718700582027304) (lf 4362444817) (lf 4362444817)) (node (lf 121510599237843) (lf 129749620613156) (lf 121510599237843) (lf 121510599237843)) (node (lf 68727329366077) (lf 972886380558991372) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429905047) (lf 1080969474624847936) (lf 14429905047) (lf 14429905047)) (node (lf 3825655833) (lf 131948912312364) (lf 3825655833) (lf 3825655833)) (node (lf 14832853205) (lf 882808887433527356) (lf 14832853205) (lf 14832853205)) (node (lf 3293443) (lf 972892978165727252) (lf 3293443) (lf 3293443))) (node (node (lf 778267) (lf 864770299735310352) (lf 778267) (lf 778267)) (node (lf 1135012671898730652) (lf 963886874932985940) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577781927) (lf 1098993765584724050) (lf 16577781927) (lf 16577781927)) (node (lf 3211591) (lf 6936777503711955402790) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355786375) (lf 927848735286345744) (lf 990910677894529084) (lf 13355786375)) (node (lf 129204361715851) (lf 954848888547016732) (lf 129204361715851) (lf 129204361715851)) (node (lf 15906414733) (lf 882810540257738772) (lf 15906414733) (lf 15906414733)) (node (lf 139104664461525) (lf 9003001974662858768392) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1140973581) (lf 107215269134380) (lf 1140973581) (lf 1140973581)) (node (lf 133602945163411) (lf 954855486422417448) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470204565) (lf 860288695306485802) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664395965) (lf 990873288056274964) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6107144219) (lf 138551552344160) (lf 6107144219) (lf 6107144219)) (node (lf 94902964506261946789871642) (lf 954858784957300782) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827023) (lf 909834889686761540) (lf 1827023) (lf 1827023)) (node (lf 3522841) (lf 801734195516096548) (lf 3522841) (lf 3522841))) (node (node (lf 1564815) (lf 954848888546885656) (lf 1564815) (lf 1564815)) (node (lf 106115557171361) (lf 74773166325768) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906726091) (lf 1099008059235991647) (lf 15906726091) (lf 15906726091)) (node (lf 3457359) (lf 7231952432688632627242) (lf 3457359) (lf 3457359)))) (node (node (node (lf 756683911430455428) (lf 105564055535640) (lf 972888583474593862) (lf 756683911430455428)) (node (lf 4094009357) (lf 9297996768450533867548) (lf 4094009357) (lf 4094009357)) (node (lf 1728595) (lf 1098983322371915796) (lf 1728595) (lf 1728595)) (node (lf 16577896633) (lf 945832893064970252) (lf 16577896633) (lf 16577896633))) (node (node (lf 10134659219) (lf 878307492130979886) (lf 10134659219) (lf 10134659219)) (node (lf 7852154901) (lf 1135002771930857516) (lf 7852154901) (lf 7852154901)) (node (lf 9076798002144061472918) (lf 1004403883919212594) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105591) (lf 6936777493816350752788) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569877) (lf 8855139796094808195088) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227824150620029098) (lf 8855301948771138011194) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 909835982755938374) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 846777889042399268) (lf 3211559) (lf 3211559))) (node (node (lf 12953329809) (lf 102258474057752) (lf 12953329809) (lf 12953329809)) (node (lf 1613893) (lf 1004423672310235144) (lf 1613893) (lf 1613893)) (node (lf 16980517101) (lf 8117233999950018412552) (lf 16980517101) (lf 16980517101)) (node (lf 3440993) (lf 9002839868166017318962) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90119) (lf 3162467) (lf 9002893911361545863218) (lf 90119)) (node (lf 1400995) (lf 119852807585816) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 1099000913752653832) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 828737101985251336) (lf 7584210991) (lf 7584210991))) (node (node (lf 92368641532036) (lf 13087014936) (lf 1098997069622706246) (lf 92368641532036)) (node (lf 59926403915789) (lf 9298023790048298139676) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438020455122562727954) (lf 105014769303588) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248985305) (lf 6789149493632830849036) (lf 17248985305) (lf 17248985305))) (node (node (lf 14161207443) (lf 107214061436974) (lf 14161207443) (lf 14161207443)) (node (lf 7852204069) (lf 981884780365135916) (lf 7852204069) (lf 7852204069)) (node (lf 51133398278219) (lf 1004411580500721714) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056431) (lf 7231952420594004721684) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280076) (lf 756683908678221840) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362575931) (lf 7822347334334842257472) (lf 4362575931) (lf 4362575931)) (node (lf 1925315) (lf 122610043633734) (lf 1925315) (lf 1925315)) (node (lf 3309867) (lf 118759604289572) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3252619) (lf 972885284000137272) (lf 1335443)) (node (lf 8486322024707362447522) (lf 954868679756480536) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175256455500754599946) (lf 891789698409218060) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194349) (lf 6936777487219280986120) (lf 16175194349) (lf 16175194349))) (node (node (lf 9887580933094851559428) (lf 1080971123422527516) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3154485265) (lf 837761893560320040) (lf 3154485265) (lf 3154485265)) (node (lf 64327672045651) (lf 122609103093796) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980598971) (lf 972878683977482252) (lf 16980598971) (lf 16980598971))) (node (node (lf 116558232961156) (lf 878307492936286266) (lf 116558232961156) (lf 116558232961156)) (node (lf 101717107859607) (lf 1080977167783411756) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 909828286174543928) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105597) (lf 7748515297854340235284) (lf 2105597) (lf 2105597))) (node (node (lf 8117288054694580748428) (lf 783705506442493968) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4094009373) (lf 9298140903429819285568) (lf 4094009373) (lf 4094009373)) (node (lf 16443613413) (lf 1062972121162809418) (lf 16443613413) (lf 16443613413)) (node (lf 3375425) (lf 1062958370958917668) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221568645) (lf 756694357259911184) (lf 1098997068683182136) (lf 13221568645)) (node (lf 12416524455) (lf 138546787385368) (lf 12416524455) (lf 12416524455)) (node (lf 13624713357) (lf 81370236092436) (lf 13624713357) (lf 13624713357)) (node (lf 16846315699) (lf 7748515291257270468616) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301985295) (lf 1080971124227833896) (lf 5301985295) (lf 5301985295)) (node (lf 7583637521) (lf 7822257249148155150376) (lf 7583637521) (lf 7583637521)) (node (lf 134704470319301) (lf 860285396503117862) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792889672121417788) (lf 8707854071681992327180) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 31338296188937) (lf 113262784675918) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362543129) (lf 8855256906177794457646) (lf 4362543129) (lf 4362543129)) (node (lf 16980353237) (lf 118760075132988) (lf 16980353237) (lf 16980353237)) (node (lf 3178765) (lf 1098997066267262996) (lf 3178765) (lf 3178765))) (node (node (lf 1319063) (lf 954842292282884112) (lf 1319063) (lf 1319063)) (node (lf 516151) (lf 1135023662652194900) (lf 516151) (lf 516151)) (node (lf 1974501) (lf 129756869156972) (lf 1974501) (lf 1974501)) (node (lf 3424585) (lf 8117396146029278461990) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13356032135) (lf 107212048171024) (lf 972888583340376132) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 1134992876326191132) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12322920488879339913230) (lf 1004413777510744084) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2023667) (lf 7231790286609372577804) (lf 2023667) (lf 2023667))) (node (node (lf 79724190736521) (lf 119859854393388) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089973376418857106) (lf 1080956277062631464) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002017000365523092) (lf 1004413778987139114) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445872513899808129212) (lf 6936723450620822208532) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14698127515) (lf 783705503086870544) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648939) (lf 7822257256844736544822) (lf 103916399648939) (lf 103916399648939)) (node (lf 1585337444088922144) (lf 1004418178778546244) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3522845) (lf 118758664650788) (lf 3522845) (lf 3522845))) (node (node (lf 2214830097) (lf 92361929850904) (lf 2214830097) (lf 2214830097)) (node (lf 1153027620231151776) (lf 1004403881100640264) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846250155) (lf 972854494452875272) (lf 16846250155) (lf 16846250155)) (node (lf 3359063) (lf 7305757423382114566186) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 9002956961756329164850) (lf 1106053)) (node (lf 1368103) (lf 864786790262095896) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 76972189581324) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194319) (lf 1062924286098178056) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033271307) (lf 89620667007004) (lf 1098997069891141706) (lf 5033271307)) (node (lf 61026049810471) (lf 8043735265026314502172) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605361361107) (lf 105015708942372) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443449529) (lf 6936741460621285212172) (lf 16443449529) (lf 16443449529))) (node (node (lf 1220629) (lf 1135014320159031342) (lf 1220629) (lf 1220629)) (node (lf 7852236821) (lf 864793387331960876) (lf 7852236821) (lf 7852236821)) (node (lf 138003542139091) (lf 122610043469874) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023647) (lf 972878684514353172) (lf 2023647) (lf 2023647))) (node (node (lf 103914386186389) (lf 819734300642869264) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094124077) (lf 9298086860234290741312) (lf 4094124077) (lf 4094124077)) (node (lf 1597603) (lf 1062972120894373958) (lf 1597603) (lf 1597603)) (node (lf 3309873) (lf 882808885621522468) (lf 3309873) (lf 3309873)))) (node (node (node (lf 872488965) (lf 3375485) (lf 972886383511781432) (lf 872488965)) (node (lf 1384489) (lf 1080969471201902616) (lf 1384489) (lf 1384489)) (node (lf 14698537163) (lf 1004418175020449804) (lf 14698537163) (lf 14698537163)) (node (lf 2105585) (lf 6936804508817045258248) (lf 2105585) (lf 2105585))) (node (node (lf 9887652997286160605188) (lf 783718705078321192) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7583686697) (lf 963862685005742120) (lf 7583686697) (lf 7583686697)) (node (lf 64327135158293) (lf 14497079332) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846250171) (lf 7231970430594467725324) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691192343) (lf 927848738507571264) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 1080980466318344236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057749) (lf 118760075100216) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105537) (lf 9002893894868871446548) (lf 2105537) (lf 2105537))) (node (node (lf 8117414157133615890572) (lf 7084387473004291375120) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557187741) (lf 8043735292514105196622) (lf 106115557187741) (lf 106115557187741)) (node (lf 1958119) (lf 122610043732050) (lf 1958119) (lf 1958119)) (node (lf 3547567) (lf 1062964968028782628) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 783715955024183312) (lf 972885284268572732) (lf 1105927)) (node (lf 1400875) (lf 7822176177757792567324) (lf 1400875) (lf 1400875)) (node (lf 1810629) (lf 860280997248581652) (lf 1810629) (lf 1810629)) (node (lf 8389566549) (lf 972888579313844232) (lf 8389566549) (lf 8389566549))) (node (node (lf 13892722831) (lf 100066497314860) (lf 13892722831) (lf 13892722831)) (node (lf 11216124835161132335120) (lf 7896071247040891846696) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 121510599237781) (lf 122610043371558) (lf 121510599237781) (lf 121510599237781)) (node (lf 139105067180221) (lf 828743699055018004) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10330428896601853558792) (lf 117660831187030) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288719529) (lf 7822284274044454305838) (lf 106115288719529) (lf 106115288719529)) (node (lf 1135028616763703452) (lf 1062952873400983612) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3326221) (lf 801731996492808228) (lf 3326221) (lf 3326221))) (node (node (lf 1269911) (lf 9298140877041540218896) (lf 1269911) (lf 1269911)) (node (lf 1564855) (lf 1135024762163822678) (lf 1564855) (lf 1564855)) (node (lf 131956832239784) (lf 134154915053663) (lf 131956832239784) (lf 131956832239784)) (node (lf 3195211) (lf 8117450189224807006246) (lf 3195211) (lf 3195211)))) (node (node (node (lf 22541666230281) (lf 107212852920344) (lf 9002956971651933814852) (lf 22541666230281)) (node (lf 7315234859) (lf 783712103512260636) (lf 7315234859) (lf 7315234859)) (node (lf 13893165199) (lf 118760074805268) (lf 13893165199) (lf 13893165199)) (node (lf 16577880279) (lf 747674506507878412) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731940489) (lf 131954482479148) (lf 9731940489) (lf 9731940489)) (node (lf 3825623061) (lf 837765192095219756) (lf 3825623061) (lf 3825623061)) (node (lf 119311441748167) (lf 990885382885965866) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056863) (lf 6567806583544469602324) (lf 1056863) (lf 1056863))) (node (node (lf 14698111115) (lf 1080943082922508304) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393259) (lf 8855301946572114755638) (lf 138001394393259) (lf 138001394393259)) (node (lf 942187) (lf 990899676537126980) (lf 942187) (lf 942187)) (node (lf 3522847) (lf 828760191729549348) (lf 3522847) (lf 3522847))) (node (node (lf 4362346521) (lf 864783491727163416) (lf 4362346521) (lf 4362346521)) (node (lf 581699) (lf 1004413776705437704) (lf 581699) (lf 581699)) (node (lf 13429734148749317144620) (lf 6272559592575707807752) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3359067) (lf 8707746001783609655338) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 9003074055346641010738) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 1080959575597105176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 1004396184787566604) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911055) (lf 972868788104249352) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 878301993364799516) (lf 9003002015344788996178) (lf 11476770955)) (node (lf 131403384971407) (lf 9298122869240100470812) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605092909203) (lf 107764957872164) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153056760913395896) (lf 9002776796880513089548) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1677893637) (lf 954870335600754742) (lf 1677893637) (lf 1677893637)) (node (lf 31339772796967) (lf 927847081589604396) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 1062972119552196658) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1827007) (lf 7231970434992514236436) (lf 1827007) (lf 1827007))) (node (node (lf 103914654638229) (lf 963849490866208784) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860077) (lf 8855392024062220468288) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693637) (lf 945866978798223434) (lf 7315693637) (lf 7315693637)) (node (lf 3506487) (lf 118759872757796) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 972888582535069752) (lf 1409392645)) (node (lf 3825541159) (lf 981901273039798296) (lf 3825541159) (lf 3825541159)) (node (lf 14698504331) (lf 990868890211549196) (lf 14698504331) (lf 14698504331)) (node (lf 7718199347) (lf 972878683709046792) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321394720901) (lf 878307491728326696) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362444841) (lf 1134999473395957800) (lf 4362444841) (lf 4362444841)) (node (lf 64327135043605) (lf 120952655151140) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926889558125) (lf 9002857861673805905932) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429642899) (lf 981891934036115520) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 119853210615852) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861204) (lf 1098979471933562936) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3219847) (lf 9002902902068126203924) (lf 3219847) (lf 3219847))) (node (node (lf 778273) (lf 7822284257551779889168) (lf 778273) (lf 778273)) (node (lf 105565801365660) (lf 9298140911126400680014) (lf 105565801365660) (lf 105565801365660)) (node (lf 16040911047) (lf 1062964968028889170) (lf 16040911047) (lf 16040911047)) (node (lf 3293509) (lf 1098999263142838308) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597689991) (lf 878304191582781456) (lf 8117459208518689669180) (lf 9597689991)) (node (lf 90068884532266470469812234) (lf 819740897712635932) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1810573) (lf 860288693830090772) (lf 1810573) (lf 1810573)) (node (lf 16980549861) (lf 990910674404868104) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892706439) (lf 105557411594275) (lf 13892706439) (lf 13892706439)) (node (lf 7718002739) (lf 9298023796645367906344) (lf 7718002739) (lf 7718002739)) (node (lf 134705007206597) (lf 1098969576328912934) (lf 134705007206597) (lf 134705007206597)) (node (lf 141304224653501) (lf 909808493555646484) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1946378259) (lf 1135026965952036954) (lf 1946378259) (lf 1946378259)) (node (lf 105565532897448) (lf 8855301942174068244526) (lf 105565532897448) (lf 105565532897448)) (node (lf 778319) (lf 1099000917242314812) (lf 778319) (lf 778319)) (node (lf 3424537) (lf 118758396182564) (lf 3424537) (lf 3424537))) (node (node (lf 1237135) (lf 85764859985944) (lf 1237135) (lf 1237135)) (node (lf 4362543137) (lf 1135039055815114848) (lf 4362543137) (lf 4362543137)) (node (lf 7181262891) (lf 1098999268176199772) (lf 7181262891) (lf 7181262891)) (node (lf 3342667) (lf 6936777505910978658346) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79790579942186610048679940) (lf 95668450738200) (lf 8707854102468317904964) (lf 79790579942186610048679940)) (node (lf 4094009381) (lf 7822257242551085383708) (lf 4094009381) (lf 4094009381)) (node (lf 16174932113) (lf 1004423673115541524) (lf 16174932113) (lf 16174932113)) (node (lf 16577650871) (lf 882782497342259212) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422724115) (lf 878301994572759086) (lf 3422724115) (lf 3422724115)) (node (lf 7852236851) (lf 963865983540641836) (lf 7852236851) (lf 7852236851)) (node (lf 135804116164807) (lf 1098971775352168490) (lf 135804116164807) (lf 135804116164807)) (node (lf 909407) (lf 8707628896098669903892) (lf 909407) (lf 909407))) (node (node (lf 15944730714125) (lf 7084252365015470014480) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001260109979) (lf 9298113876334496874550) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 1098986074036666436) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 118759201587236) (lf 3309861) (lf 3309861))) (node (node (lf 6510092321) (lf 1134999473395925016) (lf 6510092321) (lf 6510092321)) (node (lf 1630403) (lf 118756383383560) (lf 1630403) (lf 1630403)) (node (lf 16175177963) (lf 7231790284410349322248) (lf 16175177963) (lf 16175177963)) (node (lf 3318163) (lf 6936804531906789441586) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3506545) (lf 8707709980683172020280) (lf 1597575)) (node (lf 100616656707719) (lf 1080963973643681816) (lf 100616656707719) (lf 100616656707719)) (node (lf 22012280840) (lf 860290892316508172) (lf 22012280840) (lf 22012280840)) (node (lf 1974385) (lf 6936741458422261956616) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 954870333855924252) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260750) (lf 1134992876326617116) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206032956583854226) (lf 108858027065380) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255135803) (lf 6936804511016068513804) (lf 8255135803) (lf 8255135803))) (node (node (lf 117108525670533) (lf 1080963977066709046) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407757334) (lf 105559559241772) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 882810542673657912) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067521) (lf 972880883537641492) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506572181645) (lf 6715398548333900709904) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389140541) (lf 8855401031261475225664) (lf 8389140541) (lf 8389140541)) (node (lf 6778560549) (lf 122610043666506) (lf 6778560549) (lf 6778560549)) (node (lf 3440955) (lf 118760409694244) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 8707809059874974351416) (lf 4630683653)) (node (lf 2751766537) (lf 1135024762163740696) (lf 2751766537) (lf 2751766537)) (node (lf 1810635) (lf 1098983321835044876) (lf 1810635) (lf 1810635)) (node (lf 16443662515) (lf 972880882732335112) (lf 16443662515) (lf 16443662515))) (node (node (lf 702640716170477700) (lf 981891932425502760) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583834157) (lf 8855220874082240544808) (lf 7583834157) (lf 7583834157)) (node (lf 119311307530437) (lf 129757338239012) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727329235005) (lf 8707754992490189996044) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 963870385950048390) (lf 1080971125838446656) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558569) (lf 138546787385388) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053766869) (lf 1004410481660166204) (lf 139103053766869) (lf 139103053766869)) (node (lf 3318163) (lf 8117513229723985657876) (lf 3318163) (lf 3318163))) (node (node (lf 188431) (lf 8855301925681393827856) (lf 188431) (lf 188431)) (node (lf 138551150198940) (lf 981901273442500692) (lf 138551150198940) (lf 138551150198940)) (node (lf 15503777959) (lf 1099000918718709842) (lf 15503777959) (lf 15503777959)) (node (lf 3227975) (lf 972875387187380262) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208351879) (lf 954870333050617872) (lf 1062968271932588092) (lf 11208351879)) (node (lf 837765199679471754) (lf 963856087935975452) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15906611341) (lf 882786897200971796) (lf 15906611341) (lf 15906611341)) (node (lf 1135041812513980628) (lf 666609713080860684) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1140973577) (lf 113260637044780) (lf 1140973577) (lf 1140973577)) (node (lf 133603213598867) (lf 8855392010868080934952) (lf 133603213598867) (lf 133603213598867)) (node (lf 9003002018649834406084) (lf 1004403883382341674) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104127525053) (lf 1062930883167944724) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6107389979) (lf 1135039060579942512) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665770) (lf 8855392014166615818286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1585337444088922204) (lf 909834883244310596) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3375389) (lf 828755793682972708) (lf 3375389) (lf 3375389))) (node (node (lf 1826959) (lf 981870486713761816) (lf 1826959) (lf 1826959)) (node (lf 141300197728441) (lf 122604673597448) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906726059) (lf 1099008066416705644) (lf 15906726059) (lf 15906726059)) (node (lf 3162451) (lf 972878685990748202) (lf 3162451) (lf 3162451)))) (node (node (node (lf 79174032212100) (lf 107215269134360) (lf 972892981521170502) (lf 79174032212100)) (node (lf 7315365933) (lf 7822284264148849655836) (lf 7315365933) (lf 7315365933)) (node (lf 50033618231379) (lf 1099000914557960212) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023641) (lf 118756651335692) (lf 2023641) (lf 2023641))) (node (node (lf 10403094675) (lf 963877534318641198) (lf 10403094675) (lf 10403094675)) (node (lf 4094107685) (lf 837769590141796396) (lf 4094107685) (lf 4094107685)) (node (lf 9076798001593970114710) (lf 1004406082942500914) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105583) (lf 7231925398996240449556) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569869) (lf 756683905188560912) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 9298023806540972556346) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 945864779774967878) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 882806686598234148) (lf 3227943) (lf 3227943))) (node (node (lf 303139) (lf 105557411594264) (lf 303139) (lf 303139)) (node (lf 11953940565910645915652) (lf 1062924286098661384) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16980484325) (lf 9002677715489687502856) (lf 16980484325) (lf 16980484325)) (node (lf 3473761) (lf 972880885550907442) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p32401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46b60fd83e685331c6414c81e0a357019c2df8418a3530354068802aa34f160400f8228a34b15443928562a3470ae415d89be9e7b3cf425784ab1e513cf679e84b720d112761fd849ca3430f4406690e2a33f056c0c2519d895e41aa8cdc1eb233320140c287678f5e1d9a8cbd19712fe0afc4c45197857a0b2455a519582be1a7c23f850a8c1b1a9c1be45678aa2159a202c0470809182e306860b0b21464e2a881eb0a62158a8c8cb97173e11fc5d2518f808a01f284bcf4b20f212b484b518d8dfa1c14370449d8c92043424e518b87f217a42c851898b02007c115437f879a0dfa8c3c05b00f94616081849ea307005c00f807ca30345e48be517f803601f28bec05b045545ee2ac855b093145e62de85b90e3145de1fd8103093945d6353837ea2e71cac1f2517187f612723a2c7f70e8945be2c885d90dc545b60228082a2d70ccc09c8082a2d30fdc2d98414a2cf08142da8226a2c707e41d9854d22c50e061e68380a2cb0f343538380a2c705940d551618bd2027c13242a187a20a828afc3cb03f60f828aec27f04d63a528adc29d22b3186430a8590a2af080c0468256a1f709d487d5155a1a61d1a8a9c71b0d89454601d914ca29f080c0488256a29b165c1ff50fb8b2e17541f68203011a00ec12b90fb07fd1ede3fb87b6a297394c72e84ab1c9545262be857f0d65451e2ba85770d6542ee2df90baa28b046c0c251438b4216d488b5141876a44fe39583e6a27b1c7c1ed513b8aa21c842b2513983fa0f9a3f1c5950fc544de8698770a26b16847d05133a22e1c9c38c51318d021a4c38c512f8122095283dd12f0b3a166483d512f9f4216547d1512d821a128218ec3c7063944ae1fb806101b2106216ec02b217e0b7419851298ab64304015816103c11e2641e8788a24f15442b28183224b1fec88dc8330ec1445e35186a10b2144562f0861c8453081411450bb840a42ea1f4c3cb0e5e0d441f4510787960fa2247c6a9091e146a882c7ab1003200c4005103809203f401550f78d3e057c1b0503b879a1abc3058718902315641e686b10e311e0e32c86e48e83192408682e4835f03340fe80f4835b06b40e281ae8e7f15c488d85f28e7320b43a0473581de0202129c5770af6164c2d085a31f0e411482381ff0e7e43dc186901d2076445c17d91051ff21ec43d982e70e6a1ce41ac83670f0620447ef85d504a60abc2f7503b9f0e1684883473f8eee1cfc3db903b2206407281dc7770e7e1edc3ba87391022169481383ed1f0e01042d190470b4241142c986bd050a0ffc2f9903b0ba640da881c5a5204e168c2d0904522063a9c1f68f870082411c2c990ef07fe3c3c2518049033a445409451058b4a409c2d185a1208a440c75383ed1f0e0104823859306220c3417d8f0f203a3fe40808049033a04a425183fea1ef16948138f870082168c82385a1208a164c2bd8575041a09cc87b9104a24706740905121a2161dd287ec175024140ee25b84b109563c3c821903b020643f288fc6bb0be543f62bc8577094612ac87e511d8af215cc20a511b901e20ac40351198ba617ba88bc31105f63c3c0808ff8a22b0fb487783ff1e1e12ac081903aa227175413a85eea22302fc0c6819503c1443e1b681e0a21b1ecc885c827102144260cd80ed017d441614282fb220a3f7a87dd0fb0f05441e13d9044a20b099480e83671ff1440e7c382870072411c0ff85930af615dc1f6910306223fe4787830d02020b9c80e835906ce3f7c04685d504ae1e0c39a87b1101e0ffc32785f2a207168c7c3910185f6411a87fc677027a0cc287ed03b0a1a127a3e6c7cd21f720ac3d850f981c238da87bc273050e3f7c04b8ea6a1eb0064008807ea1e71f344158770a1e3006400880ef00fd43be2cd803f096e0ffa876c677027a13ea875c1eb0386158c3b4883d0ff143a63e6882b0e8d439e33c86850e3143960e481c705421c3419950e38c220a82095c6a50a350496095801302494386870827b04f237a2870cde30502383a043c097017d0216043800f0109437e33f86910e3117d62da8247064e018c11545f18bea15ac2f850dd81fa048286dc5d30be503f607f80fd03c143661e8829e8dd7157430d84708dd31ba437d86eaa14f082485350d7a18207823e0c7f70f8143368668782a1ab20ac3e647bb8e6a1eea869c82b0f051f8e35e85f28f7b02fc01081208e771cec3f147378e6e1ef2868c5f3219f1f34866c82b101d1f562d185a51f450a6e1e8829a8f0b1cfc3ea477d8efa20b43c250cb89a6431a864c5a51ced1dee415877aa18f0fd420250c58206130409450c38ffe1d4640e8750a18304dc09d802aa17f04e409a802a87cf0f2c1f350bd8d4a059c28d50bb80ce08aa85cc3af03f60f9a85bc10105c942d603c807b005542ce13d827904d23a52858c2050526097a857cfb3050239fa856cfb905023a12855cb19071e2de2854d027094a40ea853c1010c7e0b92852c1c7039e06aa851c1c903a206aa106c1ff04193fde102857f05b608b27b8d0a31fee3dc47ce82ed2005428e851830305d60bfc7bd4f7185e20c1c7b84ff79fee428e85182f7061a3dba851cf8d05e63ff24d0c2b3059226827fbcf7d1fee0bec81050a180be018c0f04de1809204a2018c0311bc200bc0198e5e9bc300c46f580391bc100c60188037007a378a84fc1f707b5) (ReplayFast.packedGroup 6 0x498e08082e0a4c304f427e525f8ac6497689e86c4a4b715541e2866505a60c743cc86f88deb1f643f386f508cd450e38e9142a4b346a41505251a4a21224382851aa4af0fec1fc8518a4ab036415052538cca0c72928c4890a3213ec21b90c0a45f04bc917524f886e05bc28e524d80360482925c64f02363d2a8fad1f50fb549260b581e0a48f0d3c88386fd0dfe48da922c839030d490e3b287a0a4831d5c3b0523f8092021a91ec049017d15962998564a4770f143ce873d06c204b41688330a4730574285523784320a840eb8332a46b16fc0338416a2b703648ad52338e9e1ee28efc00d0f0d044608891dea463186c23d522f867a47c2916c0452453168c9145209879a4822915c045222200aa909c1eb022a484c8c9522989ba431a913c045244b040409351d784c6097c2f491d6a447088416c802aa4431cc489c521f82c2058c85a5129816e44a28fdc15b23f548760b08163005547ee1cc91faa43704bc0a8513f83fa44fa37ac6f509d948661078332a42f05948b252158ace484e8d98152a4231d3c40b520f8fb21192906c66f0e31482e3048464a4131aac1bf86438c861c62903c1fb240b1cc41f3520380ba01fa900c15b0716061a8ffc71d0ac547f63838380a3f71a741b151f98bbe09828fbc7c90ffd47d63f484eca3e704b4087814aa3e307d403891ef8ace46cc0a851ed817a047c0d351eb85360a8430a8264a3d30f6c3ad8150a3cf1eac8f2c8010acd478e0638466a3c31ac428f51df82ae06128eec4090cca04cc27651b98c0a46e28edc01305c90b7e355816905be0e0a8ecc7570299475e0b8851c90731d9c41c51d582be1a7c1b151d38f4220042b151d18b6a08a28e7c1670a39473689085f2886710cc05051cb82e21ac428e51c98e1a13f28e3c1eb0ac5471606690d8a38717fc8e0c65d0dc146fe8928186a37b03348ae51bba20a158a8dcc0c508c9468e302840908cd207e40f85668eb71d6c3d551958812107a8c0c043222202028b5c47f0a15207e400881ea2bb184486c515b8c3643628a6c73b0f69450e2b186c7227b202c3fd512f8176069a893c4cf0249447e0fd9106a223015c02c81e080fb006403e51098e3a14cc2b150eb8c220a723d1c7a310094396086864905cd427e007801b02510a661e88298907f012488842dd879e0b7241ec55121d50a7e102829e90770f3c8b5483387a2456a418c205230120b60f59126905709f48ae48298b2a447a413c2b72345208e2a99194903b08148a1481b878644f240cc3ed2299200e2eb912e8fef072c87247cb808644223c1c7270f05095e101825684ab080c12a442d87e210b218fc3c7063d085e1008216842b080410a442987e210a218dc3c706350d7e1e2835e85230f2414847af8786427a1edc3c307b50ffe1f683fe881b0fbc206448387e6120a242c3f3090911962ab84648ed31ebc3b447ad8f5e1eb23d1c7af0f451e663d787988ebb1ebc3ae41c39006070a3b2c8030ec91e9640187ca8eb7200c3ad47798f4a1de23a7c7a50e9d00363fb800c8e9b1fdc3a6480d903a206a3eec81d0fb91f2640e87c88fcb20a43f2479190521e423f4c8290fd11f1e41487c6901720cc4184807907a201a39ec83d0e791fbe41e87ee8fcf20f43f347d9907a1f623cec83d0f391e4e41e87929013206441147f590321fd23cdc8190f351fce41387f28fa3209c3e8478d904e1e323a5c8270e951e2e416878a8edb20ac3b6473390561cca3efc82b0fbd1be641f86f8900f20ec37c4571901615c23b7c8090ae11db640385708ed720342b841c38eda070a3b4c76f03851d863b581c28e7b1da40e1400d8e7a0032399c733001915960f585510aca1fec419876102b60614418869d0d8a1fe441e879d05fa0d821b2c3c506c90d761e2835c86c30f141b04363878a0d8a285c5530a1513ae2aa84ea89db155427644678aae119a213c3f1084d10ae1f8842a884b0fc4212448787e6121a2b1c5510ac5157e2a8855e8ac315442b051a583ee4692306c3cd0c1910161fa8404825715640955173879645ca8bec20522f9462e103918aa2eb0f348ba51638176458a8c2c3fb230944d62d29134a36f07d489d514f8bae453a896c649225943be1f690eea23b017488e50f7878a43da247c559091d438e1e890e2a357169486550bd8a8a42f214ec3d1053911c62ae847084bf081c12f4263840e098a130c20704c1145e2ac851688770fe421d50b7841242da197c3cf065d0cce1e78332866b0f3c19a449987f612621c1c3cd07050df61e6837c86f70f341bd422b840a08aa113c205044d08b6102822c84cb081c13250b1813642c2170c20905c10b9610482e489430fec250449b87f6126a112c2050449105e1fb841689ff156c27f44fd8ab613f227dc55b09f50cb61e7832c86630f3c19850b9879a42e2174c20905d10b8e10482e285cf08241734267840e099a20cc3f7083110561fb841488230fdc208441387ee104a24fc3fb093d13e62ad84f887c70f2c1f143e587960f921f0c3cb07c1147e2ac851e8a37156428d45198ab2146228ec5590a3946261fb91aaa2f70fec8bd5161840e45822c7c58f231145060fd9140a1db156c876474184121d0287fc3cf21fd17d610285f4a36b05348d9c7fd0eaf20a43ab429f844a08ac2dc829ea363040c09451af83be1c623cac8290f29)) (q (ReplayFast.packedGroup 6 0x322c64982f718d12026404881298131c5c6458c9716b6323c60683cd079630249798c44981330346048ca9217a0bf466050bd902a0f341e592e70772321c35a86db1976165c2ea826f0be532a601f83cd07961edc17e8cc107721b6c40c8cba99474c0c4124c09994632a425183cd0796302465a81a307761b7466084b7188a040c6f04ca3895631a6657868f198130262598c45195e01240ce90c496b7322c6068b5b188a0f341e582eb25e6324a5c0c5b326152d6e1778c8a8e2f302460692fb079a0f3c1e883cb05c2498c17180210b0a18fc1338c8718d20ee46548c97188a12b438583cd0e2e1c0c1e883cb076e068c85e8cb509ce1b842268ca30a0e2e045ad8251165531a66608c45061e324a61fc77b042930261688c090b3e167498e4c09a65e4cac6348c3f26564cbc6348311181131a6634831126364cc434a8dcca66717542f7531b879a0f3c1829332a21b0ffc88685ee98d30f341e782e325f631a49988c7d0956161498d8c4f00822fd41188269265930fe9988c3ea65b4cb4106533399aa34d2998c3cd079e3352997c3cd079e498a98dc3cd07a24c6a695c4ab1a554cb69818776a6570b441e683cf24c64c7498fc31118b94c4e143820ca61f175441452f5811e141c21551ab80420ba26c8d1210bdd360e97a820c9adb0a9c15e8b569abb016c93a4c4b856a0b245074bf598960f3c1e89167048e2fd46ae8c8f265e31126aecbf518960f3c1e89167048e4c7c6ae8c5705f233ea6aec305266532762d184d1218d2fd61e78c4b07a2459c123824917ea32746ae830717c935765fa8c9d0b3a0f3c62583d122ce08bc12380331aba0834183932a9abb32740198d8317ea167462583cf07a216d4116801b001e1ddc3db8d5d266e0ffa6aec77522161ddc3a680330b3a312c9878d5d1846038499680a89abb116422184571ae635746b686bb21b5360e64e83cf18960f448b3824717ea16d4116800f23560c1c6974c9d98960f3c1e885b5045a003c8b38249262632749988c97235632ba5fac3cf18960f442da822d001e2fd48d58dcd0036003c26e812698070f3c1e889f906822bb25facbf518960f3c1e89167048e325c68f8d77214e0bb46804bf598960f3c1e885b5045a006c00791670492360c601812709aa2fd26c1d3131b06106c6c853378946049a6c1c3cf07a216d4116801b001e4c4c20d8d8309aa049a99ac58504cd4c3e134930f19c54cce176931f18a54cc620d8bdaa65f0bbc98f8c8aa65b02340478ce3262e3572995c269261e337212bd0d304ad4c3e1e683cf07a20984987825ea6532a8c1588aa8a64f03bc93a532585920ad45a75323801e006c093532185f6340298fc3cd079e0f4417182e10afe006c116531d879a0f3c6bb8cd51a014c6e04b8266a63302340545317879a0f4498ac5e9013e099a989c3cf07a24c462df806704594c3e2be801904594c3604792fea61713bc984c05d082d4c1e04885d708554c1604780aca6071edc1ff530180a6003297fc7770e9a02b297ec45d034d4bee1e683cf25f3043432482e8a5ef012c8d552f5a5e202a2973c3cd07a24b9a640c3cd07a247e2625cc4b19014bce0ce83b699ab18fc1714ccb905248440564cc7811a02b2625cc4b198e0bb417d8ccb0d1a3352978c74b0ee948a60259228a5df169486352ed808a4b7a975c19f1bc14ba636f83baa5cf025c12f52e589de45da971c4ef25c316cc20b52df8206049a202c5a909a21012625c3cd079e0b8c931863f18960c4466a52dd89ba4b6e02590c6a5b316a420252d78db60ee296ac5a508094b4e31e9184a5a30f3c1e8805b04494b3e2bf8415092d4b3610382050539125e24b84fe8c87191c32152cb8d3a1b1a905c0c7241549be9378566a59302ec0fc81aaa58f05c4358851aa58b1c9c32c8696a4bf1c7492f52c383e201c490a52c18192032c01552bf82b64af634e8360a57719d419a52b98e3a14942b152b783ce1fe43ff873d0ea205dc07252b583ea159a959c66502660c7a958c1fd255f0d5495352ad854247ac37f90b8a5570eb41cc8b12a55314cc0c3479f8f2a1e7a953c72f220d4a963cc8804a207025c1039102a37f07ac0ae8527237e158a921c1eb24854a8e140827b1ce53aae75582791f1548e634d9238a54305f40bf8e68a53f4a7459d852714cd4a76292853314c142be857827b04f23b0a94dc13d09fd279629289e4960b07c40a8410b825e04c458241078216041c0f05299808e020a94bc0110032020a528ca5114c60aec54e51ef83e247ba94ac52d0855454e34d852922a54a4e0f7839f0e3e0d1c1ed5291879a05940f0528f82ca0e0290dc071243549ae2a491ed24d600aa946c7210bda1a6c29286c6a4a704cc929528ba4c63dc2944c097250f177c13152178766485a942c54d0dcd493e0b29174a3af493c0b891d70701490e0ad869f0a4e0d8c9218186838704cc33281c30f2e0c72941c0d504420a823b1c043017d1d8624484fa81bf056c1e281e701be060406e80e10ec21d5c0a440df8ec61d7c3ab873d01be052292ac61b24a94a0614d81d7066949fe0388150a4fb179c132527b822607940c252798d361b1a93bd243030949d6022807ea4e70a6c12c90bea4e30b648d4526f88ca49b63ee87fea4d7058408e81a6a4d30b4c87b526785a60d82932c52f03e2497a92dc13324b5) (ReplayFast.packedGroup 6 0x172c37f86b7168246ee55b9423058a44e459146b7866e1bfc35b86bb27ea2ad48dd8b2107ce07f4505899b00de021470451bb967a1ebc0fb91baa85f115c7cc53f58d763e6435b85a51f1e1bfc91983e7235a07f422b8e75010a3824070897312fe26642b2823913224fd47a95233a8561aec7cc864f08ae10fc73a8f93007648caa16d42b13260b144bf542b858e0b24554542983f2509e05d80f4a84b1d2423a878b0c3a0a2c1655423956e0b1c4ce541d9f36168ca0e8f8b06063ee28edc7070dfe0f9c8d6834f038a07f405f91db06fd5086066829aa83f1ffc4068624a83b1a547d9541b873e2d02a0cc3471415505e4cd941585622beaa09c2950c392c56a09839f070e2c52a09cb0f07262c8aa08ca550566296aa07c1c503a203d2a04c391070e5022a06c13123dd502e55b940b154e07140b283e727fd502e1c6839928132aa48d68a48a80f017420a53f58aee15d438393f927ea0e04190810905c9501630d93cea807500c13f827d1d05500e73a82811f354476236911ca7f315d42b993f8a80307e407a53ff956e29241d28aa88e6b010c02d8734a7fb0b0c59052ab96822c4c955838d235a2c829fdc6bd16814fe614a822927ef006413153f58e0e0df41bf8295013a098a99bc29504c14aae53292ab1681465e05d9197235a2b544c182c11551070e2aa81c2a42b07c490a52238412488a16ec58b05b94b462ca9336a55307ac95452658e3a499290dc1ed2435475e35891d6a49714d4925456587261592418d2d110614fc69fa93f0a7ab16bc9ea53b18a4e4ec2989c03926254fa601d83fea1b7165c86d51ed8a9247b28e1c54723854b9613a93e8843f1cc488341398272087a24bc66f092d4afe1cc92bea2a31304972510983d64422401c3ed22a1080e10188028f5f1c943d752d389964b4a9fac2ad054e22a29f9d3f3054a0aac45453f3916a0a8c46c53f1908e0a8c42553ef8412081c9f6c3b927d70f040b28382a7d302342ea8254a7cf47ac12f53e5808a049a9f1c67724c14f862d785b10e31024e04b809321b14f7e2b1926d08cd4f760b3851aa7b70c141848e10a7b301d41a18b04a7af073c0e381a6a59f006c09b92ce8bc3178421d53d58bb216842c853d3849602129e8c5490a86127a9e7c5b708294f3638a870d0ab604ec27e93cb80c2078210fc21f06654f269e48f0105e63b6a9e4c30b05ea3dda9e3c1f9019607829e2c23117e94f0e32182e6a783157406781e0a77f07bc0a64885840a0fdc2df91169107220c4428590a77b1fcc3f053bba776046c0898a26a777276c08c8a7ea773184c2c853b7818a181423353b5812e09929d9c6ff0e0e1b82924c55924910f960fd83e4a76305749d653af83d606129d6c1eb030d48060f49200a7570afc1648998a75336ac9ae8cf8a74f0c4417e8c8ca47f067491f53a58c7a12829d1c4d126ad4bd6608817b197115be283856f25e94e861b390d88f831f043bb539f896a37429cec4a91b5d49062ad855d248144de89b914ea73704040945399833a48f25f5c4a30a052f862ad855d17d646245f05397812e098a9cac3d5116d4e4e9c982ed05fe33fa9c9cd1d05e633f29c8c05b253102662ac855d013210ea9c7c1a10249305e60b935d18554e361a38bd7829a1d6e3ad83da95432f5c55047679b4e141c6dc46f98ece1be29c5c02102512f5e2938bd699eb0a1c1388cf4a68715649a15389820204829c3c0892706023c0468ce6a70b06842ac84db26b54e0e2ef8264a6c713149a45241990a462465044818e6612043b647858ab6156425f93628ed749040a5400b8a0e0fc497a87d30f0a1cec3b5800b090d4e062ad855d199e46246c3537f8ab6157466c91891b294df62ad855926954dee17d8d0ea6f333448c48d8aa6ef12949ab8d6aa6eb177c30053738c7e4dc608082e6a6df13049a4536d826207c438e936ba36a158a9b4c7cd10314d9e2e987e10e761f443da842b000220629b2c5d30a0e10929b1c49b22f6004c2bb90c6a6c3131c9a353418ab615749a0535f89924d22987c275261d2a562ac8a951786149c5e3535d8ab2157404f85e908754d6e36e854ea6b318fc17353578ab6140a4eec55913b94d562ad855922594d4e2ad85590aba1044209857d003210ea996c041265928de02584d3024d277e4ef8a37148214cc5214a378a4e14b452349dd946e28e429389dca4672064919931aa6a3036c23d534f80b6020a9a6c28d04294d2e08184a0a693156c2ac9344a68f18f48bd53458206126a896c3fb22594d0e36f81a10a9d4d0602e8412a67f1494547510d8d6205c41c049e58ba6165c88649df93be27944f0533d80aa085297dc5b525f54cee1388e22a6734ce417d82fd1bd54ce66f883111c0915be2b78486a66f1aec328532b8d4a145a98ec46308514c6e04780a8a60719ac2814429811e174c21451578baa09d48ab52fb864208aa94dc32105c9477e33b929aa1a3023c2e990d1085142f61e783cb045e0d5a67dd14d07fd3306118820c99170f341e581a1191532a6020859f07fd315e1e683cb25ad314e5ad87171952315c62983111a3132a662b82fb05f231f262bcca918ae314a31bc0fb0c6d315e176868d18ad32a617c83050d1a33ea645c6dd077518de31b848698d3169c32f4c45a5ce338a606d1df229d30262ea85f296b71c5c5ad8c09191e))) (q (q (ReplayFast.packedGroup 6 0x380aa40c28104de39c2708d3391c21510e8b4800f288551fea158bc4a8a30744a28829aa4e705c40b383be931349cc4c482a3135149ce15382b9157d49c64b782a7142d48e603284f5082d44ae89581d724e544ae38a87130e1a078493883349adb35b44df82a513511e3e91c878f2255515615b82a316ad508e57391e715a94f36a118827131144ae30d87150e2610648958019290148e630d93cc8f1f186c38a871309ea4f3c00c80d528fd0b3e0579239059e172c3c786ff28aa523e7d58084a8ab2ad4590838514160d2ca458b3c8f1f172c37f8ab50f1e2c847d5899b055a48c457d478f956a282c1a580751c0d0b3e91c80af28aa0b3c1aa878ea91b496c59a478f870a2c84034833706a62c2c505812f03de05443ab87a90f5e2cf2167d455247202bca4683dd07a62ad438387130dfe0d444188a0b0b4a1a540428fb301b6523c14580cd059e51ec3c78043008a1edc73f8edb1f3e0464401548f94162c2c2bb85750ae61c54389861d15f6033c10894471e9e0b4c58983af14ca044c764804521b952361c28b21066e50ac59e548b83de479aa2ad23928aa0d5455a8695141601d4706547583e2159aa2ac5cb24722c840578ab505860aac4cd8afb0c36169434a946328ea45a411090baa7f702e40155239815e1bfc91c93fb28aa3eac2e58084a8ab0e142e5944b2866186c03485a50b461bfc386948b0d2e3e2c7c68f7f2862188c7c0945528ae0b142808b1f163212dc90a53fba4724fec2e586ff1f5648c4a3653fb8b9602bc91c83852896522c9fd8e06a9170d24a44c347155151667bf94591c0d521e1b393b4a8fb0b1c4ca5473832602faa36d473055e0b1c4c647bd80921ef291cd46d066e02bca3e806904960d4434a8fb30c4648e4a38948393f20abc4f35471a8e20abc57693d315f151c65528ab327a704bc8f752398c46092c9e987070dfe1c4c1a888310d2a01a41ee83370e2a1c3430d80cd286251dca3d8011002601148f592ad28e20ec40f0812d027e13e476d847d2906283450489d7221214cc08d87f914061fbc2449239140d520e8f7811314a151f6057946d06aa51f289ad1351c1e106ca418fa6a90b0ad403889f8a9071c54389861b22d2006406a948180ca51fe8f5910f053551f61ee83510d2a16942ba857328c642ec236861d279b4f3c208801901aa4f348f5836d05351df63be8214a8f7020ca3bc7150e2600648889471a8e25082193c327045551ce4bf82b5154551b605785cb28da50cc30d869528e650c4a3b94571f4951e69d983c0a8ef4f8c1ab5473a86616942b9947328c651d6a1080cd0c361c348b4801900ca47ac1b3833506ad51cea269462a3834704556544d88da019c20a53fba89a07bc03a93faa8e30db48f5546f8f2a4acaa36c5cb285951ae4b29469856a27e2a33caed056a263aa32c9ff056627e2a31ce0d1f3e106c7d2545fa8be3e82a30c409232a13b43f387c4a8bf0934707841b1f4e5176236945b80ce45a2a2cc41b1f01515ea2782c5162e102458d544fa89e2aaa8fbd1f70acd515655481ef27f5514e1a08343155151461b6809d23d5513e2048aaea89b01d4554544b93ce0b144ff544996020b1455254478e2a1c4c17282e306d204140f05445812e0a6aa21c1c90336021c14d544183f2298aa1fc113287b46d42b3543b881213b2a1cc9ff05922592a1bc119029950d62b38119236950cea1982b3058a2a8aa19caa9055e2bc2a15c1f723cd50960ce8124a83b1c54389819d21b94fee8f38ab28e971d2c9fac1d701e948ce8d29105a20a1eba8f3c72523ce1eba8edc4570dc13eae0fe91069f332bf415a899c8f7b06743de4f5b9eb60ad415989929eb72bc4164898c97ab02ec1e049c1859226723eac64f163102be2ba87070dfe507405787d504fe09bca018f7d1ec2168c04b86e304c60a544e085cb04fe09bc7b085752806025c13182951ea608dc2d18f9d0e0e1bfc371943693830f8c15f82c10bda4fd44e080ef04991f5637f941d015e0f8c38387d516422f541ea85a30dc64fec7c64bd597aa172c55a4bd59efa1bfc1f1834516411f5637f80af07c61c1c5ea85a30dc63e642d185750ae61b0435e8fb71f1a1f541ea8457087e3a147d5803b1eb608bc8ed8993284a4c6a8edc0db056a48c45784f5b8aea15cca15942d15524c6c23a8237055e1d1c30e8f5b21a60a549728f6c97ab1bfc05787070b461b8c5ea8f998b9646ea5eac5a51f1e168c2e58f9d0dfe0f8c91940af8b4602ba5d5c11914b92a863a6931a8eff0b1c4b9474b8aea15cc38a940f01ea4f04066861c8d6f1d2c3bf40af8e0e1bfc3718aa10d6d02ae057800101552a862e5827f0dfe2a845a08ab50d7a0e7c59083e703fa282c4cd806f010a3842550c6ff04fe46ec35e86951f691ade38386ff0dc615dc2ba85730e2a1c4c7ce85a51f1e1adc13794031ec24ed404b82630c360a5ca1a824b23b638245d59433175a0af420d89d31f2203c48b4806503c24a440b88bd508ae2a847cc4bab857e0b042f689c108ae110c20d80bb1f322eac7cb8f91150e149c2088ba709de05c428f543584de3d842ba809704c60a547a986ff27ea50d41f391ad03fa1d8c7048239286f50cc57554358dfe4fd4a198aeb056e2eb2a19c6bb285d50c602e9168a8470af415c8ad4a7eb0afc16085ed0576262c89c8ad68d6f) (ReplayFast.packedGroup 6 0x1bfc0fe83e7070a08fc11880a30e0e1974205845708860c9c4558b3f16761c848df440b81721bfc0fe83e729463eaa193c6ff03fa0f9c1df80cd01723eac2b9870708ae110c20588ab166e14b470c85a3064e39741b4831105f650746f848aba4e6147232ec07d27fa08840ab80bb0dfe07f41f383bf01723eac11f823114a2299ca51840b8dfe07f41f38fab0ae61c1c22b844308160c9c28e929d1c31102e1b48171253a38ac2d182fb1cb90e960fe86ff1f56033419392ac844301f40ab823d27fa22ac5908b3d05562bec1d2840b070a08843d78a650f56197440091a4874b2c8411f8231047a2d041d283850f5e1eac40080bb1c2922ae11f823d058a50cc58f910517aa465c110c0cd0af215cc38a871303f202c405b81930766078411088aaa20b0b14a19861b162e102c59180bb220a296a8e0c0bb27f9197638386ff0a4214c4370865d165d465e52d87210e0e1bfc8e18b192426512a70ad10914c90e961558afb0e4a07dc5a080a30af21c1c05d8a65074a14cc1ed87a90f561e543b2920125522c4c0dc815506fe0e0405c82d127f20c6c70a8b0b01da44aa879d0f3085544161d591049cbb03bc72e5105a2121fec88d87f90fb2028c383860325524ec40dd8155163a119421184570a39055e9fe807d0dfe2ad48828fab15521c8c0518ab303ee055c8cb8a492382523c3fd880522361eb49fd838503120c143d753fb95521c1c37f86e30cba0e74556811b0311465ea1980cd0af215cc38a871303f202c405b82210816064c1d981e1115744d48f5440b8e0e1bfc32b86e282af50cc30d8aab15662aa40fb87231156028c0ff85790b261c1c3018ab7017629249ff8533221250143fc87fb007a1f6488d820d27624aa43b88ab1037605540ab815927be11943998423009e102c28f8aaf092a02cc9fd5105a20a2aca0c4c1890362062a882d3fd0146441455a80bb149207f4a489196a3831c1c37f85210a624702a48c6ff07ce0ec4553815b0e42195c4f393b3022614844165197814629240fe8ab703d61bfc1f3838513ce044ca0246f98aa21be49545105866e2ad49fe8aa928661c8c8828385232e0f0452481e907b61eac4008ab3291f158ca4785310cba2ab28cbc0cd0af207e405880b704420d5a882cab515521c8c19b9197149207a41ce83db0f5620045598aa9149207a439187070dfe44142b185210dcd523e2b191090a424ecc55b51978dfe465a110c7150e2642fc94881e123d60584110802aa20b292455491bb27fe44148844e8b84f642cc13c93f91d1551b6233840709f9054e0899214829f054c0d9814ea8bf06e40c25443a3862ab2a16c27704f609e475a43278e0e1c4c37f870d064e0a62a02c533221244940c553fda4624cda3bfd3fd05761dfa9fec9710582292299bc98928da2ad44cd82ad15f5476e413942d156a4ff44cd45658e3a1592864c41501aa0a6a737d49700ce501251ec54908c101f62e5807c859f09bc7af40af82d242d203eca3d21920b3c05786ff00fa523c3868827157e0334a40944327f239bc11b80f328ee020c00891eb06ce0cbc56282bf23b53d963fb8ac480fb28f486482cf015e1bfc03e80ef104d38067b782fd1d9d01f602191071f5601f43e54a3da1920b3c05785750ae61bfc3868e01147a441c0e38f65049a520414a933704c60d9c00c833104593d96a488a3d8ae63d9412685a521c25134a53841b147a517a7b2c385104e2afc3a581e303f24384a4093f90fee39bc11c9443158a0afc7b28a4ca8874a8c7c54f65857e2b4c39085a30e0e1bfc30185670ffe20343128281288646fc370854115a1380686482cf0aea15cc37f8e011f56524412685a508f6513430d8f64a92b25d40898966a9231bfc7d59231131151ce16082bb1309380686482cf0aea15cc700824d0b4a5134a398f65a72e3d92a39c573289a169414a8f649adb35b415f82c10552268a8edcac1067a27ba89ac0630455380616790c9015e380438685a5157e209c2ba94732842521c1974e018b4a168c55f88270ae603c4a39878f226a516470087070dfe476ca2154738ae64fe4a268f65a92251cc20d8f649c033804562cad506722b12700c243046e3802a21c2bf057617b456b50c9859e510c8645481a9025252a21d443049603bc04250c98d2a42ba51ec281219128ce51e8409146547a60f791e8a9370bf47655473a9363e827b2cf6504de3e9a04ac09528e552ae9da83af010d52a67d082811ced529e73c93cd85023e9a737cf59050239ba4c4c98905820aa415d8980904f4f3441382bf0582260aa52c043294703341ee934f28f5526e1378f62a88702bc167949b288552862a086e0957f2afc15f82a905762ae2a4dc5a50aea15cc34a949b0d2a16942b99463289a1e3c07890aea8ab05c41c14abfa8aa2b541528abea92f019c114432780c60c9aa21c2cf015e15d42b986950b4a525c1239463215e510c9cb9498a887186ca21878ea92f02bca4b82cea93f1c1c38986ff0e1a17d414c549d9c1a08e47ab549ba9361872a4bc5a5292e1a542b993cd13120f74a31835121761e3aa4ccfb304de3d9aa4bc2a905820afc34a85750ae6525c2d2824729320f74a4d861d0f1e518aa4dc46d28c5526691889a2a92f0aec15482c124622602a4acf6b04da3a0aa22c0d12889524e56f82b9139152467078e0384de)) (q (ReplayFast.packedGroup 6 0x4eb25eacbd51c213fce7f98e7304d23a327f9c27904da3d7a7f7c97d054e29c27eac26d1ced3f46a338fbf85520b044cf49a7934e0b0415a8af8934f269c15489989e6b3cd45174f65a3ea119a79ac2bd12dd3ba623f84ea9dc709dc13e8e7e9d3707e49e047eb83e208823eecd6d1eb513b609784090cca13b43f587ed0fba1d748d181b502a120b60dc882c9d17073c19a4e5d873650aa715c7210acd2bfe1c38afe9c330e7452b4e15873a50aa6f8cd6d1eb6266c61fd41516410c9e1938abf28662c841558afa80fb168403e4b6b93fe2b964fc82b314152b8e57182a9057e283a571ca2f054a285a56cd45103c12b5602083fe95a31c54389870d066a0dce1b981e0959f48548f7812d025e04c45b5811909fa14045b44acb8e3e47a2564c72523dd1d6e0f78113073a1d6c0a74ac582120782526c72123dd01f62bd807c90632c7c3c5c2b315f11dce2d6840c82d305c40b4849e8e9704f4199465d88ce1f643e245e1899e4e3a2c9c5210ac1145661f877082af006c03f4153a1860392045c5ad267901f62e5807d27fa055c045815304f209ec85981fd0e9603ac9fc86ff03fa0f9c7d585770aea0d44a238e9b0a2a020ca3d93f68a2b011417c8e6a85970cdc1a88b0b141604bc9ec91ef0ea61bb43c9831e82a711d40a9823103fa1d2c07586ff07ce3eac2ba85730c3a528c02282ca8a233b8c17d8eec85971bfc1f385770e0e1c4c37f83510d2a20c4a238ee905f23efa0a9c1fd0e962ad403486ff1f56164c0a98ab30e420cdc1a8947113cd054e37f81fd07ce3eac1e980db0516528c165802d0f161dcc106408b82ae01f404582311d1601f4045823f047a055c9fe815316422cf4505872529160c2c90a4153847e08f416294330c362c5c0668b1f0e4215dca2587150e26180c38681f123de159c0df812d02621ff43fc8b1b0f8e1f640a9841f0842119452d840707fa108c0fc84ff08c2041c9e8408b80fa0c9c045827b0a222acc1c285148a234ff40ab8327019a01f4045827b156a14440348ab30e422aa42f083d50cba2934554839d1491293655483d500d22acc390944b0e2a1c4c37f91ef242a04b408781e1035a1534a05465d8e0e1bfc0fc89e714924ffc90994428bc30c9c03e808b04f62acc28acaa913ce5224a45451195662aa40fb872101ea07e44f38567100a1eb45248aa903ee1c84a44840b873a0f6a193cabf28662ad2045c15727fa01f430d80cd011609dc8598279285a4fe4a2883270a222b6456a87150e262b9c88e80f31d7e07842048ae3027a102c4fa451195aa033407a89f515ce522c19b8f64864f50b485993f904f2033415f832700d2186c5659451019a1c54389911d01e62b4c75f81e10e4210240968acf027a27bc560833d23dd0c9e30180f503c62b4c110c7210441022e28893fd02ae01f455a8aa90a2a178452481e9070a0c9c30d8aa9019a164c38a871301e64474559808b27f25144a3b81e10cba513c8f3916d060a3cd232ec13d13ce2a941a0948a8117186c5558aa90e46036c3018e95007208343bb874d0ace02a43fc808b011e483a2f0c385064e01a45548723019a036c2c987150e2605d40fc88ab1d2a4fe4559945128ee07842f0812d154a279c1a091ee864f2aa406680f513ce2acca458327066e514c3fb94488a2b186c5558aa9156a036c2c986030a2a292456281e9007208343bb874d0152022c0478aa90e4649bc559451595522ad406d85930dfe05d44558eb5073e50248dd9163154d14469fe80cd02ae036c03e85930e0e1c4c37f824f04d2508455a865d1062016c2f08a4914a22b141c2805b0e0e1bfc389883115521c8c30d80cd0ae61c547378ebf28ae03cc8ef813d156607848df8ab10a2214545264ac594922aa41ce8eb494a300e43c793188bc3033430d80db0aee164c38a871302ea07e488e88ab1d7e515c8ef813d020e07849e8816302ce1784526d29908c122ae01c80ab0f1f4bc4106465d95521c8c30180f503c62acc110d41f0acd055e11093fd00fa055c134827b0dfe3eac2ba865d272e1a547fa465d8dfe07f41f38fab294a1bfc0fe83e71f5615cc22983270f1e1a541d2444b82ba491493c43a59cb241cc20d9084864f1694193422182ae01f4105807d27fa055c55f91c104420e94134827b04ee294c0788ad515ce07dc0668579016602e4225945123d644ac5629422889702e405980a30af21c5438387130dfe112c418805b217e00ac0f0924902d22b949218ac88897114c193440b958a522a1d2c26904f609dc15f82bb15a6293439080f103d6033405185790e2a1c1c38980b301720e94107945123d644ac0f08ac1025a43045678665237e159c56887fd0fd213ac23e851f08964b1a1d2c0ef0ae6114c1938e1b0f1e3f4420d8fd4864f15cc9fc944d1c463fbc20d8ff2844309a413d82771fda4fe47e6823104422b9c52984570e0e1bfc37390630a662baa110c2bf15a6293422b87070dfe1b9c831853315ad055e52893fd02ae15d42b988aa82af197459e93fd00fa055c11e822116821c741d28a65047e08c42058326874b1bfc0fe83e70af215d42b987150c0642e405880b703262c4c1d2869d0c3a4f0485f90c1291a2c2a5ead3391bfe0be4716465d8cba294638386ff08ae168c370465d8ae64ff42ba865d115711d430e465d80fa4ff411081570176) (q (ReplayFast.packedGroup 6 0x1c4c3839179040a04cc03e8997056623748b78b22932f1bfc38a87130e0e45e410288cd22de2bf2475c2b314a9237e57a82b316311f760f88113236a14c48c981b92331130e57a82af1559062e30f81330e0e1bfc301870d0fba4cdca3592af06aa078c0e381fb07c6269c5eb83850e42159c3fe87fb0ffe1d5c88d880d031623ac09884c31fa20cc446f863f05b60efc0898625029617aca4286e1132214848cf44c38266187c99b87dd28d64abc4d3872103f62bfc5eb418b82661bfc30f93370fba51ac4d3818b06aa4abc0fd8bd7038e1c34280869709f64b1426584c31f3214cc0898f4291d72bdc15a89968fef185c9dc418b82661bfc30f93370fba51ac38687f7255e0d540f181c703f60f8c4d383850e422f5c298811523261ff43fd875722364ebc0c5815b11d606e48da814b01c2264419e8fd105b60cc25ebca55056a25ca475c1330c3e4cdc3ee946b0fee269c95781fb03c601f446f8fd1025e23ac23d86170c264cf2475c2b500e21fb452a48df8c3e04cc3ee9337255e1bfc1aa81c700fa1c5438387130e1a0cc4199820922f2237c309847a91bf4cf42c882b511991fde57a82b5132904ce03e861b0c3218449fd813311da23bc8ac945711d6237c59a8a0b167a18449588b2103de186c59387250ace1ff43f487f723ba2c2a475d3fb0266515c03e8611141618449588b21167a1c945978bd7166a033447688ef22b21bfc386813123662c2c1a088eaa36708641a9832f0c7e140c34b4bd78c224ac45908b2f019a1c34a258a0b161604bc1a092b11642282c59e872511d746d453291ef11d301a4a1448df8e1a50ca3f6c531022a15843ccd1b302951d767948f31083637ea0b1c34702c50d961d58a5a82c707bca244133a7f601f4a0e8133163e4eac50487230c321854a04861b164a1c340b18b33082204c4204836500d21d74584834109d91d7610c8353065e18fc1a38f8123d20c3481a4365826207bc30d8b2511be2c241a0866528761fb43cc87ad0eba494c1ed82f5277d058e39188eb11d2186430d870d289650cc9678b09025e0d041b2806900f642d48f48385024e1d6c531944102c50d9659681ef019a50a4531811517ad04cea2b93f9283a4fec30a86190c3601f4386813313fe07dc71587fd0fd20d94a1f807b10ea280443991dd140a50cc96790b5024e0ce4526942b13ae0e140fc81638162058c0d2543f93fe0d94a11c0cd2852275c526c3391c290d960fb8e2b0ffa1f1c30d870d06ca29340348a01232a2812526c9fb11bf08641a9824c86cb512c4fd4133a8ae4fe40668721283a4fec30a86190c3601f438681f11c561ff43ab87e906ca04bc46f8a4d068247bc9df8069285250fc5d594230caa04caa1fc61b019a50a430c870d175650ce2809432949b01f4a0e9457019a4fec1b2812f287e296ca148069067a2932a1fc72115ff04bc0f8833d287d237e09788df0b2247741fd83f711ba239427c83410a0247bc9df88e300d20454a14889086cb07c471588050f5a4fe406687210c361c34a38915906ca1fdca3b8aff285151de1a38e1928552bfe034834728562bfc90a47f7819a1854386821906a6508419987f7065e04b416d93b501ea01a41a391ee86cb1fe43ec879d0ffa1fa458b8b0104320d4ca25942106660cbc58d824f025a0b4416d91a328762c3c0dd86f106c951c61fd83f711ba23448ef821906a623940988347049a01a4526546f87f60fdc47291df11a1519e32a8696a8af186c308847aa8a71d1c056544b84320d4c3a5544982262f5e1ce8bd6a88f147c58e5443867a2c0257fc385021e386457f8119252607e40b281a91606152c5865433891604ee27d84f902761052a16c3fb07ee13e2a11cb1b1c2a297aa0fc20907f619242c8541da7f6184430d92b108f5505619e898ea8170b843255247869e491c10c87f690e721cc43a859091bf237c4708590a81323a4475859089d7010c04141338cca04cc383870d0fd21e5427553ff861e3ed29fec2fd1eed46d60f88115236a464a9d8c12f03e24ec29fdc61100fa18642e753f9840e0814a1053f79756280c08d89d6a7b3430427e44eb89d6494c23e82d10c954ec69d88566a7a3450409253b1a3de1ff411c946ea67b21344258590a38347044cc53398a821472708ce110ac1466e0f5853123354ca604d8262a55304645274ff59fea526294ec12f27b149be0f8812f1571496e88d93ae9ecb031c0998f64a4931a6c0ae88398d8a20e40c2435f8d3a0d7a7b2c4090cca3d927fac26904f63fd2922c39f2465490e23e91de959f1c740f88567100a1eb49498acea4774e5c907c263013603d2900c12f23eb1c748f751e784d2388a859d0b32901473e08a81888a8b15148e751c393f20ac44ff51c1963e0ac457c51bb86ce09828d2c69d24754476089911ca32f1e4c8cb519ba33215828cbc79d06360a341af4ab9a36a15824c0cab91302465c15b82a31345465e4c982ab1319260655c897f13020a944c14ab995720ae416182ad15e12ae699482bd054e2ae203ec5c700f944ae08983ab221214cc3fe87fb0eae446c0a581b9275d44761d59404a0e72adc5538aa515662abc34e871d24b52baea4182bb055227a2529d07314a5274e57582b913a54416089811915252eae0898baaa187466c2b150859eda09b4742507394ca0ae44be4e11a24a) (ReplayFast.packedGroup 6 0x16bc7e88b270c2616443298b41068e2bda7e8c4091fa2159a86bc3530e2a1c1c38986ff0e1a1d2c87f917921ae184ca0f944d23bd435e37f87150e261c1c38683530e9645e487f8139279e18749f191df0b0a178c2ec810d093e1a2c4d387070dfe0e14371910d2555053609980c115f61bfc7d592b1066e0d4455a8b0b0422053459e4af38b5e173a0a6c12f023207c40a687530eae1e4c3fe831f06361bb4169919315e541ce0608b2f141604cc37f9337133630fc957835503f62cf41f18a65070a1fb6298811503da01c42b087ed0ff606e492d4fd1a4da478a205c1e908153e66102824c981b08fc70b4af78a5e4912579ca6521722c4a567c57f0b0a18724d3c347291523a640287ad2525130e39283470985236e1fd83f723be239246bc39d112120e61ce838714b120c638e936a8fbb1c740898533257d1e1e8e1896489870e743ee42db95de0e1c57841bf891613ea0c9c1c507cd062e070912a82b314d441c40c182660304a328133031603049588aea82234fec58b40c18266030441881110e0e1bfc30181590326152c32c86e10bd61faa0c9c1330c3e0304193815903260cdc7e8883103e21c842b388050f5a1fe43ec818b0e1a4a4c19e943f027211d409980c115e21c3458b93cf018e468c8b7850124c1064e09980c11fa220c40f887210ace20143d6818b252611d409980c115e2056441881f102221c842b387f90fb2062c301870d162e031c8f191a3080e45bc28084fd27c6075c4748ace82b304cc06088df106207c430f81110e42159c3fc87fd0eae062c0fc85510c0604640ac8193068e0cf4578943f037e052c03485af0fd617ac16d83b31f32130c067942689872bc41e48707162e445406385450e7a057c58e42db8e0e1bfc94241bf866e04cc30f80c1064e1c3409c883103e2044439085670ff21e240c58603037e04b40988331066645bc1078291049e485c87291df08ea4f3a0c9c1590266030446f8119106207c430f832702221c842b387fd0eae062c38a87070e261bfc386814d025a04bc098943f22de0d4c09c8331066645e48b1847521ca10548ef41598266030446f8119106207c408887210ace20143d687fb10161ff43f287570ff2062c0fc87071fa214bc32792930972236446e847d02b20cdc19e943f0326052c03482db070a2c5494785e324750b6e8a99198832704cc0608fd103e2154438681bf03722bcc7cc8b152349056609980c111be04644188fd10a5e07c430f83270e42159c3fe87e50c9e12e423e870d26d64db4097916f287e477c1a9813908da4f3a088c133018220c40888133018250440f887210c3e0c9c301870d0226056432c93ab070a2bfc2b3943f0ffa1fec1a9875722364b14280916f0fd604c42f5814d27660d1c290853f28824eba0acc1330182504408981f10e42062c301870d1fa20f0429983ab0ac64afc3fe87f90ff60cdc1a3833d0eae1e2488d8af1287e4ebc0dd815d02b62c747cc910d134e093c0e392190521044609980c1282220c40f887210316180c38688df022a14c48c987fd0ff21fec3ab87890fb2446c0c98337098604941a3833d132e1e1c57888d711b650fc16d93af031204440dd81b902b2028c0a58069005e03d40eb80cf06662c5c10791e324160a440298c0c85b704cc06081f10a621c848c987fb223604540c98337132e3e6419e943f068e237446c8af10ff21f643fe87e500fa1c1c1758303097211f45798af7162e185c30985910ca60b6c7814af787921c84063920b107a108c0aa815d288d2bce099861f01820c9c386813900fa1c5438387130dfe04b40988331066645bc16d917923be4cf42c849a783e21c1c9d7818903720554051814b070201a42f1920e8f0f071c0e28193066e1c848c987fb22361fe43ec87890ffa1d5c298811503e20304099807d0e2a1c1c38986ff0c061c341a3833d15e2236446e88d711b650fc1988333041e45e44cb8f9905b6164430985e3162e459406391e324160e1414893af03120444048914f03721e1c0a5802f2601265e0ad83912289130e09980c12822237c08a8fd10756193c1e081251e3e1a2c79241938e42464c3fd911b0ffa1f94298811503e204cc30f80c1064e062c03e87150e0e1c4c37f870d242646d495f8069037204bc0988385030650fc8b780a306a643fc3a5940f22f251348ef847d0c92507c25c85e30c9a0e044cb83991f310306099818b2562030423a8af2818304cc0c592b1134e1bfc7d5833706a250ec097872124ee45048d9936b098642e40f8944903fa0f9c301856723de1fe403487d9032614040604193934e1c84a1d8af7276241ca060c6030e1a50b40c980c103ae51b20c9c7150e2603d405b81930162435a9b5c1f1023214bc9b552778266062c9589277134d512646582af115149de099818b25621c8437f8fab066e0d44a1d812f24ee044ca1ec1f128792bce55582af15e551060ae8b1ca87f2bb41598b00a8772bb41578aa4a8670124090541d8bb218029fdc2b315e54f761028209065d4ee62f19396a7571c1c37f85470dc94cf630993ce95ef2bdc1578aaea57f07942b187fd0ff61d5c88d945f029949de52482af14a946ce55b82af15f9466658e854327b945be57b82b316353f4659182b315f93e6658782b315dd2f5e95f839902b649da4d3cab3055e2be24cbc6ff0e2a))))) (q (q (q (ReplayFast.packedGroup 6 0x19143208718a0db19bc38c864509fd3cb67969077095241b2a5bc0d104c901868b485b300c2019c87154b58b6a08aa31cc63b0c721c6292ec1e7075a02940c34d318d4e0e0a2afc71d0a5e193c34e925d0abd34be6988d2f03c119a633486670b2152ce98d90e9085152c63978faaa4ff07b493f54af8e424ad2a56c7270dc1526e1da92209ebb526c7ae53258cd613f23adc3470eb5269699289a4a7eb16ec38c536ba0ea4dac72d5035a7ea40d2922d2350542186c92251a9a59a00ac8d4805b0541529e1fc83f508c14e9627493a509c14bc69788cc6a94b18f424c50aba1560e6c1c38b10a94715fc03054998ae615f4300444b83ce0eb4052844aa92f176c30054338f521e9c3ca879d28660c72a49c5470dd152462e385c1222d51ae2d985cea897176c8984bad847e1d2a573c7210e3a2eb255ecae715793a562f18e94a84f067ca3551e78bd6479a989c1ed284d06fe33781bea59f19b4a2551e38c12478a928c66f259d1d2e2cc93128a8b1a942a246778cee1d2a2dfc5bf292d125e09b8496a49f0ecc927448187e61202737d25724a116e62dc8e6ea8af189ca2b479983e21e62a47c0130036020a53dd47714f516be2d785a50b9d51de13f94771cea09cc7475477850e51daa46c015003a020aa42cb9514fe149c5c9451b839e146aa41c53729031fcc3d94b5f85560b145af5413819a03d27e4c5b9044d2b9e57382ab058a2d8a55ecabd15a53d664fa89ef056627a274ac5b928250a0e1418e949c37386c7c58f591c1d386e7e48f590466386a7e4ce3b046a3f227acc24104763d62a3dc12f157307ac08a8ab8a8ef09d41448f60a8e71154372415180ea0542a38caa928562aca820c4b107fd40965288b2095772aec56682b315bd3c367838f1509563c3272ace55096e12b48204e55a05a12bc8124e4d9c9a37dc6fc84ab1bfd393672684b7095a3952726ce4d095e391aa36d3670c6d51ae02484c5236151963d890d50855517e25589e4a8af16bc5d4c5a10b9d283e1578a0e95cf2ea41578b54957b2b9c1598abca89b5134a2b893f055e23f2a2bc2c50556242aa26c8c711620acc45b533b9c6e3e1c11a8fc49bd337a499d8e0ea8930a548d954479db605147c3528f84124a3aa20c287239939e673b841b1cf14fee32493faa87f11d456751e78b2e41ea4edd0b3018107a60f489db23cd29ee75a8fed04e23e6a528ca5114ca0e2453d52198e1a16dc09d92449e7f3cfc2558f2aa337466c5179219150950ee0ae8527275d466e5428b97174a2ea40ae919aa3f701b40a84a5187420e2c58949e184e229420f4c9db03de07a44f047a585f63c523d0c7a50f411e8e88487a323f550d620d8eb8a86706e41b0453f8a7e1b820c5c1f103154db687291dea23b015410b418b831644724cfd36d133d507e1c88393150d2e161d58b8496bb0ad45ae5325a64a507c5cb542783de07944bb541f85622d7a4d2c9b713920acc4d253ab83ee159a148c24f05214db69d582c926d94a3e947802a82a7054c2b15411820250caa02c2b312e94fee086849ea7eb38f420d902ca7574eac5b753d980c213fa535c2b514d51dce02a8772a763010c03f499f9356267c4d653ab856a2d0a9b6c2b1168d267e159899ea6d7106c8434c4ba6d6312c4b482b312cd4dae517896f0562285a99ec53d09421392980c10309bd4aae872937309c14a8e88381c706654a3e38a8713020a2b12057c16d015d4a1639183daa3ef47dc20f431b825e0c6a940c63f05c9123624684fa93b707dc0f581f113b549de8388e570836420a005c5ad0015498617d9004a4b71c8495f52458b6e104291dc1c727e9486608a8b96a42f04e416e520fa85a4f6253ec387073a0e7c53e51e7945a079454151c383d650126f0c1011bc11246383870d0b16192c248802a95b31c543898295052e2b62887c7150e2641cc994910e86d304241b482e080c3018420a51b5a3ce383a8d9c5e304c546961699252a34702740f0519984f63fb2509c4091425464e08d89e0a2df137c0818120a29f07441c1512b8a7a145a55cc531157120f6293815d1079443629e92c6a1af3b2c1378edea0e7178c1304ef784f609e47354eab82260464539435d83d6056c71587a306b930fe8a0886e964f09bc7b04af7a5463aaa529c7070dfe1b8c22f86e493a709ec1348ef68eff1dfc49f82b7118d1dfe15d82bf116d1dae42482c1118d185e103820504124a02309c77f14a50b2e4e982bb0582262a0a6d4732925030631480c082671b6c32f40c18266030457d8a0b029a184c165847525622c8459e8b27018e155c0f783c90c061c343928fd10ace2cd43fc85010fb2478c20384fd27c613e409681d71616122439e834116722b240ae806928522992165c6130182282c0998afb0dfe0c9c55a8fab06a22c2c108807505962cf2309c0c1029a282c47788ed02662bec03e86ff0e1a4cdc4cd81ed187e030c03892af06aa071c0fd8b3d07c629942a8847b0c2e184c2c886550d2e140459a81310ed62c2c1c2855103da0cf4089912b01be2d041d88b128ed72bec1e4813906660cc47fb8b130226056c3b5414d8182282c5979073029a2c8457b8b3d16160d040978b2f03de1c94a1a4af78182282c5979073029a2c84099832700fa2cf41a98b2f141607bc47788ed15f61bfc301870d0e4a435c59a85030d2e) (ReplayFast.packedGroup 6 0x362e2c2849e9aef32bc6b9c3cd079e0c4417d8c6f24c634326b8c55b2419358e244910c9a77190c1744d1f81fa049a68ac59f27d1340602294c88ed30f1c097876899e32fd411c8bda99c73ec425a8fb4992f325c4b58ce313e20ae45014ce399c6173451d4ce39406325c160896a99a31cc41f14cb998924e9c6624c97940611e451d82bb256227c263bc5730afe197a62ec72f2a05315e12f809b2345311672a8f0c98734fec8ef4c238b8a172c2c84c039da6401c17c8f2e97fb41fc8324ac5879e04d45628aa18cda0cc240bc469286115a62cc8d910e95152e550877685b70b6c6b9854b050209bc6228c228a97152c68f85690e6a205c601847917f9300e2a58d1f180615a25fec54b1a3e15a41e782b316160d04505481787a20f2c7ad85cd282d15a65fa83cd079e0f441e58af1160215a418b826104be34042c291aa8e6b0f441e587348a970f441e5854b0e6b0c9c23c89808a970f3416d8d730a964b9c6118735102e0ac41e882610b0a0f3c12f802105d2340414081dd0396092c07a899105a6263a40bc3cb05b635cc2a592e718460a041e78b01079a2c3c1e882610b0a097c01082e9102d1cd61e882db1ae6152c9738c2305020f3c57683cd04c2161412f802105d234041698aee8a970b6c6b983cd079e0f44671856904de2bbc576854b24c6205a2a5c7351a760f3c1e88aed079a2bbc62e854b102f0b4c680454b8e160f3438183cf07a20f2c97c93311ac635dc1dc83b7095e1b842a58af48e6b0f441e68aef07962bc43858703070a0e341ad8afd1a024cc437142db879a0f441e587351902338c2b4826b05b51ece010801102411cd669d8c9718ae35dc98f83cd079e498c990456997ea0a3467141f383de07cc4b644058c123d9207bc33d133d00360068cb880a3156c2ae9508801b01446b8845300190146028951717f901462cf8041001a54542ae844301de11ec3168da30c3e37542e985ef102e1de41068cc1045e1cd4668400d987201445fe84051ae215a42cf80392a2a003411787b301b633c407b85cf0b42168c6ea8ddb10061ee418882fb0e9e31dc68a80ab008a040487e40f781ee0032678c0db1872187c678862d1ba933c640189e50f72368c3a7935d263233c23d9c55d08f6187c6b88c390c5a3754230880326ba1ecc678910b266510160288bfd001a08bc023840508f20204118805b19a1101600685a5045e173c07bc5b504623342006cdb51ae2003421e8da2801b01445fe8db51ae200342ce8ddb080a3712006cc39011e01445fe8db51ae200e4a8a81ff041a03dc00683111bb503de63b92f71b8900363bb93411b160fbc85080f7001a015466890c784924e42850d22d18ed36d661c80392a2a167c10687770f6e0ffc2b4c5691bb61a2c6e24569896e12ac6e28c7726de36d2028c0511b4610f4863405180a2376c2ce8c39047e023c01c9515041a1ddc3a6844581c202a2028cc39007254540ff823f01c215a46c583ef0b4611146d1808f2a2e35c405480510e8e1ccc07b92dd18ed11169ae8cf113c2167c2cc8d71088a37522b4c23f00a200e4a8a855b0aba462466890a11b464d74678828d0ad1428685090c7aa2e35c2850c08f07e215742ad918919a20fdc070823f00a200e4a8a81ff26c236d405487470e9a434c3998777214203dc07d8bad19e231dc68a8dd50bbe13742d9863f218d01462ad855d00a2014c9bc55178ab6157420d95091b155456a8a827908b230e2a8ac27b1ba903de07c80f71a2a4d546da507fa10e12ac83f55138c66121a2b4c08d2a2615ac2b4877d8efa0952a89c20d0a2a1dc42b690d304a9145628a820caa2316fc06c945a904714a4411550f838e441aa86c66b09f1542e32d86550b2154262d9841082df15045da416b82de05aaa83c00f22d154166a58d3d0966316a337d4f70cde14721f0c1fd07c1540e1a883e4887353dc2c884390a3954060b886b106fd53fe2d99308a18f16a486380150b2153760c881228cdf0fe42d394dc82d705ac015413ba9ee04ec2c884350a2d04ee249866f027544ae21a912aa9fb074428f54fb8d4a147a8f0c17123c153e62a08516a9ef1aa43568590a9eb154c2aa8551179153ce2ab85550aa210bc5d954f18ef21d2aa77c015004e048a9c5c011271553b62d8866f0b2153ae0239202a9d3012c26490c6a61745442bf930aa9cf12c46e154e582f6538e3e994e18fea14e2a6fc311197953762ee8590885b155c2a980910bae10b2a65d4d52996535a3f1c2850fc5536e32790d0a9b317548e65411833a5042a68c5570aa653428c2c4c52309535e2a9855129ad120e2a985550c66120a9dec5530aaa18cc25394d9277a120aa6cc5530aa21aec2538536a29b154c2aa84ab0c66453440c54d78d7614da8a6d14d090553562ab855329a7174c21254d1811e109aa67c17b0a7112162a9855501f21212a66c427299743543f854c9820600aaa63c72b07c553162e9842a9983167c66050a1811a2784146856b04a919861e7866d0e310c7e330870d063e083c15050858b8e17042c84e97a10a09e41348e969dff42841164ed39da60c4417d8efea98719cc27e4f7386de49f2769ced305fa3dcaa5bc61121c652dc14e54c18c860b8aa5fc36f077d52f614e90d901aa08aaa5dc01901a208ac87154b980de2f5283bc409176d2a2e2048a8a8c83)) (q (ReplayFast.packedGroup 6 0x942c390b9235a21343008265034642ca499c1fb07d11ace225893322823da47db905707a2162c00f80250b0e16047e786110e6242e413286b3296e43641158329235d414628084ae9f6f07ec9534f7983f60ed48b94f6983f64aba796c247296d24ce0128017017e24ca729c351045522fe45f85271185391e2bc85810b9d39062e689209267529c3168fce916f3edc7bc82f11f11216e01285870e0e1a9c13290d8853300a400f80250b0e1604a5b826502e608ac8ae81c903be075c88383290531164e1fc83fb2655064e39583b1032645d2257c66b2859112e46e8e5312760fe41fa859310b637dc497844b08c2028c012801707f602fc0ba9057126e22dc4a18e41126212bc291819d12663cb47a484ad212939061fa83fb0cb21ba40ce84e6926707d406280250b0e15843ff875101ca09fc13d826f00d239041d982651ed122de82b8937014637dc49781f5018a1c7429288b702a5112e0fa85eb0bfa23744a1871d1c8e1fec405844b113a415c49b85251265112e299844a9c8f442495c8e4692670ea493c444b83ea1c742b187fb22360fe41fd83ad24ba112c8c48155126e1a6428f45939ca6216c2c988b780e6173445b45939ca624ec42d81f50b261ff43e387570b9a24ec45b8df7125e0fdc1fd91951266477c48a929d10fd056608d864f02b1394e729885a9f9f37dc23d4e53927e0b0446e4e4b87f20fec35294f89bef186c6fb4e47926e415c44e4df787ee0fe406c847092af007c00b807e913f227c16182ab10a1227e42482b1116112be44f8df7240e255c257801f07ea005c1fb850324ee173404144af92ae0fdc1fd91df0cd650b427f81cf038e42940d4868b095d37e61fb83f90c1e11c2257c01f07ea0fdc1fd84af1bf2422420d85cd22da452a257c3f507f64144257914b0b9a1a542c790291f9e08ec9ca4df9803e0fdc1fd84ab2102106c9938e5292bb424483884ab213512be1fd83f520d600a483c84af27ca3caa4abd0570b1615e42c383f50b020fe44ab89530a5225742fe84610176219ca049141057a24ea4abd05707ea0fe4297852312ae17f423080bb10c6239c15e9141126d37de44f8029002e048c23c886f003e0fd400b884500fe01c46fc8df71c9612b46fe4df7895212946fb4df987ea0fec6fc8e530966391a82bc16724ad39061fa83f720a2415c20d8e409297216c46e82a711f9227e44f92f3129624c498482bd11c5252e90380bb10be252c16088e2a61302ec42f46eb81b21baa97cc30d1eed4bce0148017024e06b278ecf1b1e42141c78e52f186a20f8a974c3510cda0cc40e383e8a5bb3b8c7cb4caf94b60b0c4b942f585ea0c3465742f585ea3b8417b8ecc85eb0bd41878f7aa5af49549e782a0a4e71c64289920ca4a711d4a2d522d83fa0fa28d1d1a301094836320849ea29349cc1b89148a35707ac29390c2a34711d4a1851898a6607ac8a145bb8b7619ac9844ed38bce0dbc1334c039da6300a45ac8c5115e0acc45a4ac1868e0cf45604e6f8a7a39ba886c5d90bb61c626e6cdcd07cd43f62d3863d0cbd3c067a38edb05f63c02866c30705fe418285ec2c5136d0dce8ac85910bbe4362195c32b06e54286882811b13c5338e6718edaa0ff17642ef91c49f473e5c13c8eb294e33dcc1ef871892fb25f41588a7095bf4ccc8668202943f287c19e8ade9e1b04dc27d448d8cd612325cbc6530cae164256fc339145d27264e48adf05862e5a625c2c705922b325b7c3ab16fd287e50f834716dd10662dd866b083103de07b8c4a96bf151c27444fb8cd613ea5a7cb5f169e0abc5cb4e558542438c6edc07d2839375626d938e9b8b177c6e24dcd83920a826e3d33d09d1289e64b8a269b8b4e0c130809b0541370606682a09b6b177c9da4dad870a09dca014da39b4625fc03a89649b4701cc03889e69807300c7d1479f87260b4c934879f24a5366e07990f49aef11a4a2d4d738456459c02f90d89a8f01149a74d0d80b609240414ce985f60c341888efc995f32bc17c830b200532be79282f31e0531be10c82a098634db487f42d58aea161432f421385aa30c4109845305b50b5616a8dc7195e0a1c01c8c6f17ea0f341e882310e961dc43bb90d30e9a0fb46749315260a366a16accaf05aa351c1e683cb25ae35cc6e64c6f85aa351c1e683cb02ea0eda1f6c28d25c90b561f682d518de0bd49988d0c99ab29f4a0f8a7487db0b54637830f1b990b5665783cd079e498c1798d0c84270ff416a821318620fb462942138426371c16a8c8119d2335436d8caf00822fd41e683cb04e20eec0ba92f119810b5665782d51a1a0bcc6a34cd59aee3732645c4b127d10fb61e683cb25e50b5e0d092e885ab0f341e793311b9a0c449318c6e84270f341e78d771b9a084c66a8d0c842732bc10980a307fa314c6458ce904e601042cb81d9079a07740e581d307960bcc1768d471a5e06741dd90bd0d6a53641064213991633a42ea859707da2fd4618803b04ea023416a8175198e084c3a342d5991633a46188caf05e6351c0468275007617542cb83ed17ea368c109d0d322ae4b9410082d705aa1db410987329b470f341e5880f18121ad41dd4c8b9916351c1798cae991735dc6e683d1079a4c546458c6f03b207740e581d30d1a0bbc6974c8b9b3635dc6e6870b03a6322c28e8dc125a636b428384a528d9) (ReplayFast.packedGroup 6 0x8f4182830705da0bfc6fd8e5b1c5238fc9b9836706b2388446ec269226e083246dc3f707ea007c2c0831528c6237446d822b045a091c09383391c6d236e1fb83f50b160c5401482e528c6237471488db05f61a3472d48dd87ee106c2c5831500520b9480488dd11b60bec346908691bb0fdc20d8315003e1604115822d048e049c19c902e91b70fdc46d841b201240bc18b8fd291b738a471b83171c2d22b626d8460913b00d40208e0c90ff52741188c0c90df167c106485b8e0a1bec34b48578b5a4472048c0910bae51923d1c3f507f61dfe79e90751e8e12b4849476b9246477c4a846b3878e0f2447b469b824e23f434d8479127e0aa446e469b824e252a14cc3f907f653ea0a9c15b07321a740ac4127824e054c14c869b113a0fec1fc86b323c224dc0ae894312761c741d581eb0a5a430c089887e8d67049c0a982990d36249c4a1889d0aca24ea34dc1fd255e007c066869b05421604916822a8d3707f437f83e70d362b640fe86ff1f561c34014801f07d21a54a16813e8d3703341e8801f05361a6c916829e8d371bfc1238faa8533054c09382991c9644fc1d880250b0e09948e280cd23d61cac7d581fd005205cca4f429982a6227449d82991bee24bc0f585eb0bfa24fc2c7c60504410a6646e8153113a24ec0f582991262151ca538593014624dc293815d0d350a6614c8153113a049c066885b0b1d1a6e1d38e108b1f028c49d83f907f611e422b893f0a2e1c8449b91bf070a1c9c37342999276054c44e853111ba07ac09394a708f2150449f8937227605743fd911b0531112e281930309fd0a661d3914482a7049c23c812702a6163c4a1844b11ba03342bc80250b0e24fc30085ed0d360864a108dc123d61c3414c836706a60cba34dc12702a61dfc46e458f824e054c22588dd019a00942c7916323d608643bf458f88f2049a225c12708f2049c0a9893f122a07e406680bb01ea24ec034872110fe0cf49e9429991ba0a647cd827901763ad214cc0bb1b59054e0fc80cd004a4ab491692af0b1d049e22586b302a60a643b587a3024e07ec34d92af11591a6e0fd869b05824abc4634127862a162c01482e50d3615342a4858b0af2197c00b822f0052460c42b812729711e8e34d876b114e228c39088a3245e21ba3b5c3150ed61e8c2e6888c8f471cc42c381fb2172087ca5b82470b1d1dae398801f0b0e1604117822b1f9e007c2c0822f0456438c0e4821f002e162c01482e50d3621bc8c1812100de1a345ea429982a6112c35982990ed621bc46d87a291c30ca411548db86a221ea42fc72f07cd1e8e0fd85790b0e087c30087a290af162c2bc85870b0221cc160888a8f4700942c3915f03460ebc13290b310e91dae61f82998d360a643b5918310ae0d443d14857802e00a47bc8121111a01bc1a48df31c0e0c2c1888e2f0dba38f23d1d141112d0a6634d876b23060a6447989231192082c037834906a2381a3b5d2471ed2225a14cc69b23060a64037888d115a22cc1a881fb043e1daa14cc579004a161c3d1888d115a22cc0fd835118ba087c0d183af0c020a6446347a386920ae42c58029112223441a88c5d1c0e06841d78df305ce0be4712429984ca17b46f4415388961acc14c869b03ce37dc2c585790b0e16043d188e111e6155c0628153248e2344a049109100a215c3b4887490af0fe41fd815d02b6239c8f088d482a71a6c3d188f30a42054c34d88ad1bee2384062855703ce162c2bc85870b020384a04871d22121ff44028757230621cc42b823d2426238c29e88e702ba1da4468940d11b5215e1fb8e0b08124a74a374153915a37dc47080c511e6079c2c585790b0e1604a04871d02a601bc43a47a38d3637dc3d188570572230a42bc0a503ce148442b80c510be01cc038887090bf054c15c871d1191215e15c88b88f47173434d85211bee215c92382c1014a0fe41fd894912be24841d6885f12aa4784495895b0d3a462413787a290bf0f1c062855703ce05740c3875f0e7a04bc44548578d360b0415c88c68533112c3598175004a005c05f88570532217c1a8872b0b1600a400f80250b0e1604172822b032647ac13281c921661b7c1f3485f8b1600a40128587248e0b940c9826508aa42ca14cc69b02ea0a6442b835511de0b1c456485782ea0a640128017017e1cac2c58579004a161c2c083f907f6441c1f181c5070a0ec436f86d10a3e099485988ef11ce5024439872102ba044c8d54299804a161c14c821f19a207241d8826522b90a662c580290b0e0a6492382e503263cb214cc72b004a161c1fc83fb10ae0f9c1d886d104ca0a64a7e915c90af18441e881c9039a216c87187190652163a363c3f707f604bc098891d23be253a34dc86710ae21ac3988fb7004a161c00b884d017e1a6c132915d03920f9c85986df077d1a6e42b886b003e160434d87fb0d8e481466881c921c6394c1aa8cd08d8f3edc42283b1221221b234dcfb7108a21341d383fb07f24784431815d03d6148488d880b030a4eb442f886d0e3a1a6c14086c690af3edc42281eb0a421c842b187fb2236202c426905710ae0e9c1fd83f923c2218c0ae81eb0a420614946906aa0af1c840f5852102b60e540c2905720d721b442fc54710be045442050578bda4b2a7dbc93303f6161c39792af0b1e3edc7e7d0b9296d3ede397854d0af2))) (q (q (ReplayFast.packedGroup 6 0x2352012c0250b9a23bc014886b054e242c15e812680530094958869b07f624842c5802905ca099c4ad942b149a0e7c1c388a712be493c495402587f6218c14c802507ea391a156c72f05590fd600f85810456099c00b83f510a6020407d83f7024e214434a82111c250fde1338841025e2b2443343f58e5a007c2c0822b04ce4684156869b055623dc483872527a61d7a156c01f002e21847d5402585320fec01282ad058624da012c017003e036c040885d10c6005c00f80db010203ec14c83fb0b0208ac1338579004a0fd41fb83f917ca384c7188be71c6a084434585cf0c5218b481a90df1c76166c15c82c315be049c34d8e1d1da6334214cc863003e0fec2c0822b118e22cc14c884904ce21c4097927f03da1d5c3fe88c304ce47d4564856111921a6c29091410b2622fc4464299a34222c400b801f010603ec438812f08ee22e406386090aae0f1c13388c3160a07c47b291f50ea61d5c56488bd11921cf43fe869b0a02526c0aa856111760a64450486da54a4aca431c86308f2391a431c3c310da21c21fdc3fb06a6005c00f88618106217634a80fa878701d41e146c784ce04c43638e5d11c90fee43a8e4710ea218c1fb83fb23be11e443083e5234e37dc42e486d80e62102430c1d71bf20fdc1fd91df10bb460c13383f710ba21c442488db10f5217613383f705862184420885d00ea21b243ac5cd10e921ee0388e3290eb256c431887504ce397243cc72523e121b62048e3290c7218c43688758b9a23ba436c69b0e5e049c43648638d361cbc093886310db469ca8783e490c7049c34d92b10b9a242c153886a8f4709242e7478388e211ea3b5c531132d0f6609382a910f1099e133833707b2049c34d872f1f56210443c893f055a222c2e6887087b30f643b58267058621c21ecc3d904ce21023afc871055621e21ecc3d30ed625341ec83d704ce162c2bc85870b020fdc1fd88711102221c121833f23ee21ec204875e8ed7099c43a82bf0b9a222a3afd1df1105099e133833729621e0a1e1c0711091099e13385790b02173c13383c3234e0cdc396875f0d36441c0e383e512a51d7e133889f07870d1c093426787860cdc13381270682049c3af858b005208643b542678f46099a422c7070dc91e8e1e1858b00520b9c9748783868e1a6a3b5c2e71239099e1e183370ed61a6c19e801f0b0208b4012858704ce005c03f8911128623dc3c185790b0e3de40fd8923043e2344300892104a217b471147838052005c44b8121022637bc1468dec8ed70d0442982b111ed1d7e72082c910a51ace2a3878287870d1c19b869b0e5e0f0c1f143e58cda0cca1e1c3370d361cbc1f28127078622441a4888d112a4ac4153884487870fec1fc91e107ee049c34d833711461cbc1f287a30d66477c4a5838503ca044ca58886302ba0f0c3b5890f11e621b41e480c3014a1cf43af818090c7240c43182a711cd0f0e0f2815d0a5a49ec3af911b0ff647fc36383c28d670e146c8833d03ca1acc4918917123623dc29690510aa605741a4891924f622cc098875f25621cf406188529b230cf444b43e5875e0f923d1c33711460fec1fb8d9123be00a425180170246140c3d14de98a9e492a6c8c33d0b1600a417283371146128c2bc865f002e048c49188970c9e045478182ed1dc1254e19e83491165228e6c8869a9143228c29185311141228e451852b12a536461d894c698bb1ec48774c3f8e0a1b92606c1132875250e03888528787228c1e1886702ba250c39e4bfd8e563eaa5eacecb1dde0bec77c4957875e24524aac131277d25460668c6e929f18247e8494d9bee11dca26494b8aaa154c4a64943818a030c4a143998732467a3b5c3f707f604c4097876a91ff0fdc1fd88f723be23fa4a4c52703d61c7492443c387860f240938906928f10248f14943928e37dc483493f85920ad4093887892771d94a1d4937824e23da2ebc66d0d2d095e04780390b3e09c42eb83ff04ae1ec2498c26904f23a4a497c1d50e31249e11e82371ead2476336832e922b05941bd48fd88f2173a471c59f265922764ab80fa8f47162c2bc84a30cbe1e8a41ec30d06163d1a3a4c72f22711ce68808ff88e671c7441e43eb806616646c8820c81f70fd444e8f9f11fa162c01480fb204e1a341a9907505ca498207dc3f5113a3e7c0148017066e238c82780fb1d72448c1fa889d060a3ca207dc3f5113a392401981ff11fa08bc1fb906500a60fec83483f920ce162c01483eb002e09e4070808f01521d1c3a487330e7203ec07c8077200a3ca41a382e727120ebc34d48fd87ea227472488fd047e3e7a47ec3f507ee227483285790b02173c23984af11b5238e1c283d50d36237639783e291b722f420488b8913b236c1fb83f528c62274471887f11ba106c70b88570ef61dc4660827b04f20e9422c8de691bb238c43f83f507ee518c2cf889d07f241f446e83f507ee518c6c3858b005215e42c0868d0d26421c17d830d2012415417282e706a60dac2e786290cc1238e44e83f507ee518c2bc858107f20fec47182470b9e1a3430f862d074a09ec47e841b20fa2ff44f248fd87f20fec7288e4f28be396a471c3f507ee518c2cf889d07f2238c20d823f20fa23768178305060e0bb417f8f31210e402482a937306ce0d6446e8ff091c70fd41fb94630b3e22741fc8e4f1c6e) (ReplayFast.packedGroup 6 0x144476447eb83a624ba3b5c1eb0ed50aae15588b485eb0e1417a453f8d4a14fa3eec04119810cb656c832c8633163418c475fa7de008a108c58d04211be6020886e891b140424645938e4a4eaa2c1c72f25e116069e28cf08923184463743c78d4a4ce21d6c59b191507ce0fb81f287471c945734397812e3dca1c4c58d09210dee2969248865b178c88743198ce2485a16ec3ab0fb9094630287ea83870f1c0e142118ce20b72012c387283d008e103832d02e20e2410882511ec2008c012827b0631008e011837b11d9008e19683971092008a1cbc023004a4504147c28f02e2212c15a88ec871305c41048207004a18341c48855054e234a1c4c209040e009430688d3004602ec196858086f7008c01281710566450446c432d804600948a0832d0412081c012860d06f60e6c469437b870e0cb61048207004a1834492838f11b10aae0b882ab055e24f2011c023042209ac134875e842305c40128211109644fc141c8d910824fca108c17101b60ad49f885cd11d9008e012817100461cac89f83e306aa4fc2011c0230412081c012860d11b20e247eb8f61004e005417c81210b25008e1048207004a1834011821106f62492108c209040e0094306817105060a9c42a4023804a008c89f820704220e547b0802502e20a94154827b127a0c662fe8fec850744fc0124211804605c410882a9114908460b89221054a226a011c207004a05c40118015017e51dc1088843056a229418c85fd040e0a0c7b54319804a081c2fe8a7a84230e542c04025863200942c18211065a226c2998938865b0cb41bdc2a502e10c661cb832d10920cb4108828f82e20a941538858804b0094196821102e20a3c1528924851f0e5c1968171040e09447f58319051e3fb218cc207065a0e5c0b8825104f63d82147c45f0b0100961968171054a081c1cb832d040a0e8c012884f072e0cb4103828f23323d82147c28d02e10096104820706f6059405182111136160c01289350a5a2144489815506fa1a641cb81710792081422f90011fd63f2c49c8319051e1c7437c43a3872e160419643978b060cb41088209040e0e8c1d68397122a226a2c1c32d02e208441528940865b160c19681711083173415988ec8ebf05c410282071ec20a347a9459382e208141038ef3051a3b9a2c1c21111b10cb610882a3a7e605c2108c1710412009c1028207002a213419682a3115223c4108859312ae223c2c183ab022604847734593854605c4196884d11520844104820511a6164c1698fbc865b1d7c910832d10810a8e423884d0ebe48840b888c5054623b2428c209040a081c1be837b0e0a3a2a427cfbb1ea609cc7e6484da5621d7a424c0bb0b01211e1548170908305c448f82a9119d1d7e363873d86aa2372363d3f102e1160e2c6857b0b12160c43946178af6160c2e745938b260e4c1d488d28b2723c41c7892c87434a948d24171874205c42c98205040e4fe4875829b108e21a40e492af10b20afc4254593874205c41028207259a43ac30b85931189185e0b886c7259a1c3430b8207040a0a6c0e4873d255e244a39ec1710ebe1b1c103820521d61cf449e8721245e21f239ec207040a0a6c0e492ae8d8f1d7c0b8884105920d641e9873d0d8e4b343868617123e50ac1a08888908305c41648209040a081c96690eb05361c1c8a789288ebf05c41d088c10e7a2564102820727f20a6c43281c905924abc49c473d840a081c87543a182e2081410390eb07411bd669883b6874315ec2c1822f0b9d0e261c4888f0716234a1c4c389074222621cbc8d912820e5c49246c791da24f41c489288d3715ec10285830b9e19ee34a824c8b270b04060458b8496173a0b8c8cb02e223ec15e82bf109e11e44844587964e3e6a2c0c20708ee12be73a826d1ec111de13482791d1d05c64658171115e4ac442785cd058224220b8c32d11ea05c447c84af045e11da196c35104120814197832d0dfa543a257c2d3095d15e60f6806f029112be104833b04163dba23bc8af041605c447c8209003a081400a835111ea0b4c7a78239010638120b8c209040e255c4498171022621da0b8c209040e255c23b860d121a12bc44983ab004a05c448044af91260eac1048027002a21dc090811319d23b4223bc209040e255c4498025120205740138015070a0ec448688cb0a5a21dc090927b02261d9441b84770c9a2f54482871d04de49e223bc025120208241038957112605c64a48904804b05c401243fb88121bd21fcc5b5049245f21fbc4ef24690f662f393968787140499242ad8cf61a1c38c4267a64e03bc878805900ae20fa093c047010103ee00b86ab0d5e4212014c52b0a6a14c45e940258412081c3588382803f272462590bd1309005e00b8025110e00a41338e5d07b1005e00b8029004a007c093869b01f61c84156812f02620aa447f42ad80520f0c95882ac8787099c8f783c307eb1cbc34a8faa81f7007c0938029004a0aa4483401f80520afc01240178052009413380fb095e01a41fb80170e460e6c36391e8802f227407d8017003e0fd21fbc89d01f6005c0148267003e221c72e83f58d364ac404142ad804a0aa416082bf024e214214cc721287900a62c585790b0e1604a0480250c3e00a423d8df7004a233415a884c805300a434d92b1055900a6133942b073e0e1c46b88f322c6)) (q (ReplayFast.packedGroup 6 0x18dc04883850132113436d8c69194e18fc46840998a4207540e68491034e18dc9a380bb07b6026446a80b504f6110c3b340b58d1632ca04cc52103aa073424881a70c6e02441ed83850d6a0b5404c8ca71b4e09cc673948711a10246467852103aa073424881a7017602f41ed86370ab202d40e18319018a271446a86b505aa0af422984591726326c65f94ab007e165c1ff809119110c6605a88c5016a070c211852103aa073424881a701760f6c31b8cc5119a235435d8459197d070e46784a903864d1c65641c3919e1e149cf40c5816a108c9a388cc816b233c2ac80b5018a14bc29481191481031646780b50a4207540e68491034e02ec1ed8637018a070c18c8119148d0c661da81191459070e15e811912d9031646780b50a4207540e68491034e02ec31b83850ab2148c06289cf076a0c14a1589ba818b0f6c15e8523119e156408c8a2b0c6e15641da8a42816b14840ea81cd0922069c05d83db0c6e02d446a80b5119e14840ea81cd0922069c05d83db0c6e141c2848319069e03141da820b255e2b82062c55b0aba2e445c389b706220c1417c820b03ea03140e18acd16d20d4c69c93471a590d3e1c2830505f21ebc3d3879d21ee0af44e583b313610c664e38bc7076a0d3a05ac8cf0a4207540e68491034e02ec05e80b507b618dc2ac88d3138e2efc182820b0a0e2b7418c834f857a2e5218cc55b177a15645df83af17061e7c5ba834f063245ec69648d38a4207540e68491034e02ec1ed85590a4a27141058adb057a4abc5c948cf8a4207540e68491034e02ec1ed85590aba233c4698c6d1892235c633850704162b6c46dc5cd08f5235e9ae844d18a209cc63d48d58ab227145e183b5057a2e4a469c4910ab615649aa94a5117d233e29081d5039a12440d380bd0ab615644678c6d294a1a7e34f8c72919f129c2528c7f18e63274630478589221a7c25a84a9096636fc3c28d7a8d3f31fc25384b118da1e1463044918c6e0f6c0ce9357186a09e465943db919e0f6c34f8529092218dc29087090e0207340ea81a7017a02ec4cc8b3f11b60ed458f82c9167a17f4370934718da12cc6d78c9d1acd233e24886372692234c1da88db163e233c69683471411234e1ed869f0a52124459f48cf8d2a36ba34fc4910ab22cda248c3db0c6e1564297852309222cec1da8b1c89230f6c2918637070a50ac2ac8347140d0f6e2ac8b2b119e2cc431b8b2d070a14840ef855b039a07541d983b516222ca458c869f03ee1c941ed8b0311a6069c05d899505920ac45978af50586124455648d38c6e0e141da8b190ab62ca4596872507662c4434f81f707b62c0c29087130e12076c380870f021e234c19882d126e643dc370879d0bfa1e9c59787af05660d1457a92371559234e2ad8b29066e1ebc3d4875712aa280a467c5251659232e34a8cb30d1a232a31bc55911a6233c31b88d51662149459548d58a5e148c59d463783aa14840e681ab035202f446988cf0c6e235429785230e0207342ac839b07ce2e9a46ac1d50a4207340d581a9017a234c46786370e022354292839b07ce2e6246ac55907522f0a31bd3491a8a114c22184591a7e350c6a884a50a0e4d9c31b922519fd233e0ea8521039a06ac2ac88d711b6235422984431a7e233c6a148db8ab615645998b3708fe2cb246ac8d311ae0ea446a48d791a614840e681d503524d240d58d4511ae110c22c87670d822cfc1428cac91af156459b83a917a523562ad8559179e2f4c23f8bc691a714840e681d503561c2438084590dcd233e28384a5177d0f6e332833905a650cc1ed4275919e234c9ae8cf5197e09d464448d38ece0a1c46648d19a8634240ce82f918cd233e61e8c11185e09cc2838c16919b329c2838cac91974dec6e848c99a9232cc1868dd0918f367c2838dae918b156c2ac934926aa529465c48c3826250f2460cd0f05f232ca45fc8bd18fe312417d8c54917b4e9c68d82f9198922ee274937d09bd22e62a38659231922d638e91f091670e3491945fb8bee17ec2c846c78bf217fc334419b8336021a147c6c70b9a0a3a458c3111df522be35294a0914f19ac34b428f851e185c00e801506aa01fc7cc48a58d1a0932451c71d0acd04ce2d381329133150c0b388988cbf168c32f48a18b421802032c0652795227e39091c6913b07e405d854910e721cc0d3489b813e17a4131489983f244ba44bc0d7005522562ac854121ce463438c412780ba049a2a5c27901c200cc2a58bac9127477420491e3168922462629176911b16d410285a30d0a439c31c87a38bce16422dbc5b50f450dce2db93f4802f005c1b9488b802e2e5a444c01724b1221e00b8d009107005c6114881802e542a337c0170cdd04ee00b813a8873005c21c487d802e53da43dc01729d905ae00b816a90ef005c8d44875802e44a2439c017243921c600b94908cd3005c334486f802e4212435c017251d02be00b80ae90d3005c90f47f7802e1fda433c01727a9219600b92c090c7005c9354861802e440a42ec01722b1216600b922290ab005c915460b802e182a419c0171065207600b881c90a7005c8994851802e445a427c017217d213600b90c09097005c85a402b802e00aa2c8c0170b2121261c992688c8b191428784a0908f005c87385e72a15210e14a89da908309e413d8eba90134c3c40492d08a23) (q (ReplayFast.packedGroup 6 0xccc1508029016a024426984d107fa0314228843d08421f143e487d90fce1ffc1d78d39060a31fa200d0d50fbe15ba1d7c091005202d425f855b0ab2157435c86bb28ea1d9c5e488931769082e01480b5080603140ed870f010a523c9a783330416024401480b509a6134417288be841700a405a84010afe23f205ac0910052139c26a80b51af603146908307193502d627388bd008a343445d84e7041622f446380b50b36207c06280290946076c3878333190a0ebc32892d105e21ad465f8c8d0b42040417285850c0217343b6c47901090ebe2d68201016a166c1f78821104a1db43db83af075a32fc22c8c10918f024401484d5198922f645d881f08362f7a45dc20b012200a427384d50946167c56a87b90ef222ec37c830705da0bfc68d8d57282209e462148bb841608bc11982410122139c01484d5060e301c6a38cd8841700a404884e709aa03142518d390b3622ec5f3804519220bec56a830d19fa1ee468e93890e9e1de4a088175183a22f4117820b010a036c05548bd84f21be245dc41b103d139e01485211176139c9aa88bd018a4d5462c8c7f05e23152462c145180d22ee3458090903f0144650809100a203146918029060a318c18384d51b291e7e2ad855d08251e161838c8c84530bc41768cc48123024411445fb817637c2114c70f018a1c0434b81db066608a42c7ccb30c6e429c1768d0e8b170cf45b64229818a07540ef81db039a34ba048c0c500521c04387820f0452092434b92c501224e02114c5b5041e0814028858b018a00a4380870f0b9e187c34b92c50b1e22042fd85d108f208a48c380910f090fae13d823f07d51e160628d2317c2363c920824104f60faa048c0c5039a00a429081d50ab21a7c26e8453034e277c0ef81db039a0754048469f97f2106c6b54229818a00a4290871303be076c2ad870f0ab2003c0098403045608a49d2833121b2096c9b94637860a31ca2c5c5a30b15163e06280290e021c3ca3343db808a04821a7c3db1aae0bcc68d40c5869e031412386950d1a1c4c0ef88cb0642498c8b393a11191162e01485210aee169445d434f8d1a00a42908695069e138a284cc070d763002248c5b50b9d11362ad855d15162a5a18cc6951965031634680c485ab0c5417241c38bbe1b6c30040c5818a070c16a83190b4200a4290869509be22ec081857f089a012405d8120889b077c0e684790b1603d21edc2fb061a33fa18cc3190aba11ea18cc62d01890b560e1852100521a5427441c388a203162ad855d03860314a848d94818b070c18c8029018a0b540288c6309a6361a004d4c50012544a16ac55b0aba54246ad40c5818a00a41fe81c30a420bec16a869509bd0b562ad855d26aa542468341c3818a0c6413a83db0d2a0fbc014852109be22ec23e93550c62070c2d682fb1991070e2ce80290946070c56a82fb1a09070e2ce81ff0f621db417d81c30ba6175416a935d19b50f6e18c80c504ea0fbc0ff80290946148466c8ddf1af616b48f38ad50f621a5445d86310eda174c2ea93a884eb00a413a8c7b09a6372a13ac02907de07fc38087090a421b842ad85590aba16641ed84d3097e31fc6268c6d0d7616b4319827520ee2f2a13acc6d0a0e319c9ae844704ea31421edc7010e1214843708dd107de15642ae86bb199e31cc2d6935f1b5e18cc1ed9077118e4d742238ceb04eb09d42ea873e87b7156c2ac8bcb087a231a062c3190052128c6628c85197e31242ca80c504020ebc2268ca707b60fc43b6882125a111366628cbf0d7603142ca935d191211349a98ca0889b0ebc10083ef0b5a09bc39f40b58c6618d405a8cac87b7156c2ae85ab0b5a104465043af8ba61754653935d19110c660878319069f4d5445f4319821e00a4290869509c50b562ad85591a1244b46cc41c38ab6156468b912d1b710316318863326fa32b205ad355191902466978bf9028a31ca014c0290d1602d42ac80910e0207340e19107290a077c0ed81d51a5e0d1c06241c38d1a00a2062c0b50122277205ec25b076d02d601480b5095202f434585a925b631ca05ed377016b00a49a38091016a359c259812518d902d601493470b5202d496d8c6c816b00a49a393a327390266025812880531c04384852100521b842208098814f4bd46244029812200a40538a948053156401480b50a4614a454f40b58ab200a454d852f1531026604c80c5016a4d2405e84b50d3d02f663f84b30179031625384a5017b11446bd40b59b7e12c42288d66813302440e68559014e2a542fe8099016a2a4c52e82bf290a0aec9578a4e816b02440538a950bfa17ac2ac80b50a4e07ac5e08721103e15642ae8baf0c0a1c8431240b58122029c54a85fd178a2cb42ac8bbf0a0e0afca4280b525620b044e340b5965a2b7410588c51959026604880a701322a52053c0910ab2029c99f8a90814f1564299852d177d02660488dab014e30ac29087090e021b9404c8a9102f6049463340a7994e0c4417d8c671bc2342204cc5fd0bd615642ae80990a4e07ac5d7858f178102662fe80910ab22974549845908a230ac6b083ad00761ee43a782c1014e4e1c1d882bf290902460488099016a36ac4678311194d02d629081d5039a124422181a681330244467852103aa073424881a7268e026425484b31b32111c6b340998a4207540e68491034e) (ReplayFast.packedGroup 6 0x6c1ab83cf257618dc25f837705cd00262ca85d307e2141c319876f0ae21f4439d800891833c0418882f9202522fe7398f8902f63b3a307c3b727923ffc7cb82ed2039035e1e6870b0dc20ef2040c5a50c1e011c21e847508e2035c040460f8c1e2bca222c02f088922f671f841b20a90df69f5837c9177034c064847a912707e42ad488d891244aa0b6c25902da47f486c486186ce439242ac06300be07820c6c18d03c1214e42988551e8212c47934855894a129c79748539e7e3d2a423c6a707621b9241fc0f10ab1039e07680e705d6078240ec5a1103a525a412c4cb21f91e8e1e592e90c6e15743d14821a88e3832006c00d2301207e006888c86e700341b94267801a099a404c00d108d0ab600682ac8fcf0034a60479f801a44323c2c00d24e51d9e006920c8e330034538432b801a0caa389c00d1a3d1c3e0068c568e13003469d4701801a2b1235cc00d20d91a7e00693c28c8300343204639801a18e2330c00d1dfd190e006944a8c6f0034330458f801a4f1a2b7c00d27c1157600686428ab700349484559801a2182083c00d020d1426006885489cf003490444bf801a444222dc00d107d11360069178889300348984447801a214a210c00d21cd0fce006903a875f003486f434f801a437207ec00d01f90cce006871883c300340f043198cd21a5a175c00d031a4372032c00d00ca105213ac00d0bc6211a12bc00d040a1b2436985f922f21642114c039006e3b3a105c5df04c2031644d91ca816b016c12491d0814f448488c40518afe15dc2e7402982ba46aa006c0c500a231cc05a8029001a0684053938f025213643cf869f1b0d029e05a80a7005200340288d0f18e604040efc1a107b501460288dd1062232ca0edc549078107362d381c2816b02d4028c68d00a102d605a8dd1018b1a5402840b580a202d434a8d488133016c04c40b5861a0c640284099848e4bea028c051016a34e404c8d1d061a324204cc051016a34e40538cfd00520034648831118b204040d080c51a42136404c40c580a203146998701039a441c0ef8cdf0052003405a8d3919220c4462c81a10ab2156c0538cfd225a34b425581db183a43ec1ac83b683b70144648820b014e33f405a8d3906223164080802903b60032105c05119221c040e691070052003405a8d39062231640d083c0818b1c040e6910700a2077c66f8029001a02d469c8c91062231640d086df08924d0c22d80c5077634a42518d21183a0d6412b41df80a202d469c8c91062231640538cfd06ce00a400681a10e02073488383b683b7151c97541d58042099205ac05103aa077c0ed81cd0d1634ba053c051014e0bdc1798cc50d1a3242053c0a705f2014464880a7021e0b4445f868f1181029e1688051014e02d462c88bf0d1e31ca094c00f249902d6014800d03424e1405a82fb224e3742062c02908be003205ac029001a0684014800d224e32ca053c0a7069e3252053c0511a3a1a3c6a44091899e4f92028c029001a02d40538051198a0c0c64a81a1224e02d40484051816a029c062810100a20c1c17f937f1aae0244014800d0342133c9f28129180e012c20d8d7a818b08a43c28d1a816b1a2c05a8cb305fe0cdc38781db0b1e0cc4014800d018a1b746a440c58c7e00a4006865f09b631ca05ac3051965014602880b50c6e014465980b58d16029e0538cc506123122053c30509cd014619b870f03b6083c1998201005200342ac9363014e08a405a84cf00a24bdc062830705fe36fc68d8d951af6355c1f9810124c616b42cf81a126860b941b3854f1bbe18c467c86b50baa09cc39f40c5814e08a4014800d26c632b46628c8d19360c0c080926309563254975835906ce4d0c6088c8921f632fa05ac3370e1e076c1078333014e1c0434b40a7866e00a400690a7270a4e4c64682eb1929024665983071ba100a605a8451014e024401480b509a6031413a820b075e3002105c20b018a024401480b509a2134c0538275089a10842b78447097e10f46334447841618cc01480b5014e128c5f7935d088e2f8c4048bd8897f03140a2843d1a51113669c88c518fd108613a80a7012200a405a84d309a2031428483af0d7634e40a28c7e875f31ec0a28d3284eb024401480b509a21c0438485210dc2073426981d50ab2277c22981a68417024401480b509a6031405384bf09a2014429087090e02156c2ae8d8118da34b45f98145041610843708a35081228fa105c091005202d426984bf18da031469680a717e605142688dbf039a14840ea85590d6a1aec4ef92fd1b71029e0488029016a12fc13a8cad04ea082c1d7856f014d09d60148091016a134c2688051018a113435c8029012202d42018d0d09a2108413a46b9812200a405a84d1018a0c441828d388adf024401480b509a21c0438485210bd61b842698051018a156c2ac855d0a0e2edc5e58409089b348c6ca830918c5029e0488029016a134438087090a420ebc2f586e10416024401480b509a6014429081cd03aa32846538447034e029c22643af88420eba273c30718fd108622880b4875f024401480b509a613440628ddf18f60c24699420b875e1aec10580b508a232fa1d7c20b012200a405a84d11989082e10584530169082e29081d5012200a405a84d3039a069c35a8069018a1c4c0ef81db0e1e15644ef820b0492)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e5a12fc4d70802097c1f0845d09e6500a26bc25f01de117413a84011926097c0119403250e177c0088019013a09842d0808309ae4dd4353847525ba0ebc2b4cacf10cd100622e827504f610049cb85e727724a2497383af20bd1006200827904f6097c1f0845d04ea3ad4279c6230c5a093455f440184be03bc13c827b08ba09d475a92870bbe004400c809d04c2020c20084d78c4e135a200c25f04f609d413c8eb508ba4a1c0088019010616842ef8261183e4dd4353847507e2171430e83ae84bf237422e82750ad21004126862b0c46500c04b825f272e38246f884530c5e3e3c1f9841b1f2e13cc7c8462b8c4609ec13c8eb51c86237404b825f272e188c6f884530c5e414c1f9841b20be4164279c4f32469188e2da8023250e177c2d08019013a09842c88ff70d560dfa2b4c4010c1e15a422e915f21ea4a1c3b194028ad3100422e827504f609e42b4860f8b9a37c22f9c3051e4515a68af90f5250e1d8c75a44cd86123e7222ec275099a17cc7b0826f04da3e6c73a845d1f1e15a41268e090c5a324c40e841b1f2e183c7c845698ad217cc13a8f6104da03bc73a45698be609d47b0826f0ad23e6a2f9c4cd04ea09a413d84771fda11747f285f3049a387c3168ce1103a106c7f48fe70c1f51741d745f38be609d407784768be709d4134827b1fda15a646e84e78c5a37c2266c27508020f8455f84cd1ec209bc3168f9a899b10041f08abf04ea09a413d862d1fd912063168abe84eb09f4135827704ea39c413f84591ed509d62668479099a0f8424085df04c24a1c0108011251209f413a83d504ee139c35391630242397c35993ba89cf2afc2e58600899b10042e684cc89af008c2e185a10c56139c2c844cd8902177c6b694c7114112066d693970bce4ee413f827719760ebc7d94401930233444c4427584ea09dc135827f04fa3d7c7c592891ce50fc67718fa286e3040401542759efa09a413d82791fb6407c9448e9e842f085c08c811b12c1085e4b5811312f1038e0fc8165034d002e02392d50016043c86380e3003a0dec03c92b108a6085c64e84d70cb209d40d6889d03f2069c1dc83710ebd09d632a865925620cdc08783c104ea183c1f7d35905c604d41f242758b8a008c44083cd015e1abc13a8380842f114c00e837b256201e42e6845101c6431c00592d5008e0fbc087821711b227fc44e811314b50fbe10b80c11b820d1c572437b91b6007216ac9fb13f228042028a04842f0c1418490ac840321f428b41ff820a04fa071c0e3021b092c00e40e381c608bc00e40e3887a0434071800b021e0c447c18f8908a6114457b8e73117e3e2c01b808f0ba6332a086c0e300164b5426683111f0d038e863843d01c503e65528aab155e101455140e380164b542519431008e113c0718c9d098e114c22890371f0e3a9c13c808f007a043481f904901f205ec2009452821b023c01e81ff0b32174c3a587710eee43543a694c5015a05ec8188fc7207a01542d6848081c73e3481c904b007a114c2288af71d5a4134047874b02f64bfa005c04725aa0074125800b01c6043478a8c9d1e1d043626984dd208d038e005801d0492092c11792d5286210f407184a308a6113c2288af7021a3d447c08ecf1f123e2c10085ad099200247c2410d842e398c0868f12842f128c26984c9208a07fc0868e871d463a9410b8ea8821b174c01c874b0ad21dc43bb87750ef61d34885931b10520ad4818808b1f8d038e78584d3206d002e22882d500164b5408684dd09a6007411783ef213a137426982ff01c600e41f840e38ba6166413d820d0ee21ddc3ba90d507e21d34885808f0ad24c6c2f994c5015a188c071837a87e3114c76243ef860e002a16ac00b060e4b5408684dd09a610f4847400ba5aa0434269800b087a3ea2005d2d5021a132426e84d909a6007412484a32862002c7da8fb11f4a11747d68fb31eae080410bc5ad0011002e96a810d09a639fc086821725aa132426c84d3003a092411784a3286211447d88fa507e2002c7d78f550ba60a042ca86bb040216b4414873f101e18c431a877b1eea215c08082d4801718cc7d98f570ba616540054217a5aa13742698fb4821b0074124822f25aa50c40238453089e114421e88d31dba3b547648ed71cbe3b7c1f780550b5a0a040868ee1193a3b6a086c5d30402128c35d88290012165439f880f1db218c431a877b1d9a085c08682d491a723544698c9d1e71235677b830711aa39b464e8e6891ab23542cc88d711a123560478039041a1dc43bb87750ef643543a6910b119602b447285d3223253142f982b50a5a2352472cf4d11af32747a248d59e66022c77548d3860e3cea468c5990b3a3d323c7c0390f1e232a467c2691cc1233613e826d1da23b2c2ef91ba919700e498d48c98e221c0c34b48c791020c62462c5d321e520ee7c382311f891dbe34a8f708ae30c44830443b8aba0b921bec5e508750dde43e851c803b00740424173879a03ec199401d808e4a6402d801b003a11e42d7888902e61a541bb4173a5320074023805b003611e42d788890b4a173c079845102e61a341bbd4b1064d05ce00d801906ee0f2ca58872f097e11241f3837122920ed4457817286ef007402d801b111215f400c82630b6215fc1bb86fb0e4e1a4c41d82e506fa0ee47b843778b621a5c2bf805b00b2) (ReplayFast.packedGroup 6 0xa9449e46b18d625152489c06121662bdc1b3833d25d22402167c2cf1fc209a47c542cf84f60b3a488c5fd266d003602180950019243e47986368b1317fc2fc86708af716242bd8600921b43fc91a48d591aa09a413c8e9092170dbc13049098c8245c2483c1cb03ba03d2480cfbf1201241688290a11475240e93882c10552259a47fc8ff24e2044c7f74901935a0a9c5a348ff85820aa4a4a48fd90aa089247dc279279923e60fc81a68903287c19e834709011b668da827b1c051b4636886d891ef03c407481e091eb19c419948f38e0a0dac19848e180c2238439586cf11e30f4414e90d900be2362470d4991bb652f2115c05f04550aee47082b9057625ba2c3c0190b0d23be7008f8c91cf1c9c31b48e58096432a470c963058227d246dc611051605c41e8872d0cd20cca46cc44d0455235e67182791d8a39a425a8ec091ab3f547b148cf919e397a469c4b310a5230642984b7212d22fe2c58a2c913b1aac2c84587801e161a43bcd710ce61642435cf0111824ff47da445b88b62bda42cc1f112d1122e3258107091604fa420d16108c109fe13f8e588db31b64199483f8a8e11820d1c1a3010d20a641484b3096a40b2414d029096e412a3ccc4b11e211e061b984148b7b01841c285bd233652149dd8a27172a496c53f46759e663cac20d8dfc8ce319d4338859082d721f40b5851c8ec7274c86b475f8f9612fc9d8473f8f3251d2359c841295119ee22b84e885033bdc72f82811dbd18d633e8689066518ae6e2829c871301e403d828b02e209641b3884b071249442814627a2b611ea30cc9311cfe09b47b345f38dbe0f022edc28b02e20f442ef829507ed02761b6809d270516f60308385057e51fa279c6cf0dae0cca257c3af0bb60fda05fc0bf003211cc20a448185522d0a12fc25f1c7d11de71790190836406a1caca85072a2df222dc5cd07e110062de88e087ef09f430043f1943e09ac15f82c1067a26aa135c26b057e3cd213fc1451e8909ae4b482c1145d097e0a28f1e80c71c9c371406184be09ac20085f300c649541fb827f00c20fc4704406184be09ac20085f300c60fdc13f84531f1e495420d80611f210fde12f806324aa100425785f304d60fdc70783f187e2438c23d43f784be09ac20084af0be6114c0318fa124aa106c0308fa680c7100425784770be6114c135825f07a20a4c031845b0c323e6c7c7803f09e6382420d84811f220fdc6bb945b1f2a3e4c23184ad10321ec486a9365285d1866257825f07a210042f984770526018c22d826b04fe120434a83011f1517ce200825f019a17cc150807d234203bc2578af30cf612022f9c40101de09ac30c8e0908a63e3c20d85f28c33100407784af04d609fc70784531f42106c9298fa68be7494c7c84587803621da257c459080106a60e881c9035112061358fb304fe3e5a23bc26b095e161a0ffc0cd07a202dc0b2924f0ab6216442a884d03fd116e1358edf04fe3b42031c09700c648f2200c40108f2097c20080cd04d6500c24085df004609dc0118e5505421bfc3838619111651ca200c26b2806120412f80230c5a09dc1bfd25508f50dee1bd90c724a909de2d085df08ed09ae12f827704d209ec13c826b1d6a3fb404b8401019a116c8d082a127ce01f4579837f049a1a5482f437f8e0e008c02180ed00f202bc435837e88b7100413d827704d209ac7f682791d6a097c22d80cd07a203bc721841b20b2417c0338695107e17cc80f440184f609dc134826b1fda09e475a825f08023f34118845b1f9a49543138e4308364164030c06108f5189e1e8828b2862416404587810f6e115c1338ca920c612cc791440187a20a4c2798e430802116e2299052880316d404b841b20b2417c91c845b1e461a5420044f3808609248c34401860a407a031c09708b60654031855884eb40841888f0484d718b4135426f820210ea135c26b0bbe097c011826f019a09d420085a108ef117430044018046100213ac25f04de033413585df04f209dc01185a10c02117415086ff0e0e21743298eb70dca15342a3812504e911761e882950b6a09f2137c45904dd100672a82a10bfe21743298a5287e303549d8427d8cd2111a137c26b0bbe09e413b825f04de1684300840104fa09dc13c8e890462097c92a828b07e23a7c12694311d62022c3c087b719520c1425182ed1cca489c74c43f18d2a0fc2200d457104e1cac6e6427d88a23aba137c26b0bbe097c1e88023052a168440e860108920ebc334881f0e4e1a5a135c27708b211da12fc45d04be09ac316845d04be09bc2d0827d080211642404401880244fc9ba426f88ba097c135d40304de09ac13f8f6b197613ca137c45d2806097c6498f9b04de13cc7b0427d84be1174313826b04fa4a2434a8f6684fb189c13e825f157e092c6f8845d0902378c943801908a211d48b48e788c4f097c22e86951f2d188e31c8590895f09ac13f8f6a890312bc135827d1ce1117612f827704d209ec13c862308ba097c24081fd0d260f9a240c45d04d209dc12f848125121a547f4448184f209dc23b9287003212041258de508a211d4757916908363ac222ec27904f609a413b825f08ba188e7f68d4d1d6a13ce9dc93970bce112226bc4730821117612f84e70c5a10061aa898884eb0c44732425f88ba097c9cb85e72772100413a8c93075e)) (q (ReplayFast.packedGroup 6 0x7ec0428453017e16cc1d2426b8b9a035c135826d048e0dfa135c5cb0b8a09b41e885cd01ae0a3c030826b21660fc433f845b1ed211ec30d83af088e52fa30cc5012715116e2e680d708f60fc433f826b04da035c30d923708b50fc6857826b84da173406b806104d6120423d426b84d6114c397806101ae09b41e88095049a09b41e885cd01ae0e9423d945d246a456c335881f0d2d09ae136806101ae0f4404a824d0432173413586190d5e0fc4167461980c2035c13683d1012a172c2e2828f04f64e640ce809327161bfc30a88c68b7b0f44150829d075e03447b9458b86ce0b8c2c293b489ef096c1b38671066909b606b85cd1be20f2c030826d255e1cbc87a81c9012a42cc23d890b113646cc23885bb066509b606b85cd1be20f2c0308355120609b4859890b215e0ebc489907284db173406b8df112060d542e28061049a09b413d82df092d09b69cc941100324ba411640bf81ae02fc1d2421f83f6087a0edc4f7066502fe2399507017d035e03080d708f2076c2d081e3157e0f4413641e38b420f2ca58872f0d021e7c0f1860084db41fc30086d703c71b3c2b785ce83b7035c0f1826d08f20a941e881db2166018494b851d9ee60ebc857426d83b642cc23c80d700c22afc48583cb0b1652c20f1c1db04da033423c80d7054a0a842da85cf0b4a494c0f1426d83b6241c23c80d700c22afc0fe94b101ea1a0406490b323661c620edc06101ae076c136851d054a0f4415f91c48b170a94224451d84da0f440ed8061237a184415fc39708910a8e1e58097057d09b60ed868100c2035c1518abf07be0f2c28e826d0ad31b3ca2b83328a3b076c340806101ae0a8c55f83df079609b41c4c5a105510afe9dc8718854718b4136c26d03b61a547fa426d83b601841cb92e7277211220edd4b104da035c151806103b603342d0907f28ae0a848e2839711b609da0edc26d08f2035c06682a5054216d42e785a500c247141e886af01724d3c23a81da854b01f4579427989d6125a136c0d708f22afa110c59b0b3e479c7dc40d7a562035a0f1c6b321c1070e2da8660837f22741dc40d780c20e142e682a501ae17ac2d0883f037e01a4124824b0b8a09b4066942124aa51446e08e55002e093c0e181e30c061b7c1c4916127060edc1bb80211b3623e49f2832d021e1404096822104f2147415f8725146607dc8fb451d944a28ac514851d144108860308385044215a415f81ef179a4e345dc86ed28c115a65d18b8b173a2dec28ed1950f424752110c1f10442052c3ac87570f921ff42c98b8d232a2e7a136c5cd01ae20fc0df85c504961684152851d0cfe1a44228826d10c514762d082a500c218640f1c5df26ea070c33486d70d2d06fe41f80d70b4217ac2e682a500c248eca07890708aa15a4066907f08a2500407a860103c61b5c36d86cf088215bc28e80170cd20fdc30181bf0d2a093410c82951fe6287c2c5822104f1162e50f82bf0442162a0dfc697066e091c0df4279945a0afc52241bf837e518c13c8de7286a3af20dfd2d7248a04a40df88d70b7915a641f890701ae16842e682a50ad2171433f869110c71e7c2c8943f07ed15a62e680d7107e171448385a1054a11d42b483f70bbe186241fc45901ad0b7e97382de8d5f0e5c04b9449075d12061e8915b0c360e0e1cb83ae84f7208413d827f20890b7e1cb93b9075d076ea2d83a481af1734152806101ae0b7c2e58383049242cc0ed92551b82002c42e90af0d16140c1c483b722c228f20edd0af2166226c030850308ea002c41f81db08c10e0e16f85cd054a01844838383019a500485984810d2a1abc3b1c2950499120616f806101ae11d41c180cd2802438485985c50822241c359844f0902091c421881f10b652b41e04481849a3704346947887070b7c23a89070b9a018485990af12161a5448d83ae85d7032443142df81de02cc05d80b90b9a0a94030848105d60f442e586950d5e09341db885d052a086c16f802a85d7120405d80b90b9a0a940308ae30d2a09341078bf50d5e1c1c1db93b90db20b3c0a2876328220e0c0e281d105d5125e36c82cf028a1d8a240c0d70b8a114c23a8411074b518c13d83a483b31c3437f869681af1734152806101ae07e405d847503b22454124824b10d250c485986770b9619ac345848107a203346e0885d03c21c1c24b838909e2502a240c48115ed24560ec80d7017607e4030923b120e03d406690b3065a242c1d741d981ae02ec85740d78b9a0a9403080d70b8a246448f824900f642cc07980eb08ea501c0ec8715076e178c48a82590c39076634586910a0219ac35782a1079a07641de93e704c213fc45780211b15247e48c869501ae17341528061120e11d435790b312373a541264919a15e035e07780d691f7221c629810681af23ec2e682a500c21a44345845701ae51e4357c5cb0cfe171422383af077a1aae35586af110523ee2e682a5017202cc42688fb00c219ac99285cb08ae11d4a2d824d0d1a0edc1e083cd2766111a47dc5b3298522761e6833307e70fcc44e46b38d66106c47d86b3083639e413d8ebe8ebf40ac71d841b20650256021809521ea1d7a136cc81123209a41368b5a9233321c13c8c12922f0cf4480448189022b8a154c79f0c010a960b882a9054921d605888749217179c4854915815e21340f042a582e2) (ReplayFast.packedGroup 6 0x21202dc76d010a0254a5882ab01d6016c32d86550b6e19c6338832680b702143b6809529620c9c042805b0e0303046e0405b8eda021404a86d9234603ac0798701252e217c34883cf0b6e168402d884321b209947b9832b1ee1217e9f180511b8d025634a809490673d747b64095810a0254916872f291e20ca35ec85f13a902563b68357079e468c9f1948f0d1a02546e386bd0891219e3d1888090c7139427481070a7a128242fc9ed0aca27da423c349158120fe2d3879f0d92180241dc18f10bd05a60b48364868b0d241a289fe8f970d241a2833b143102d6a1589f280b7016c05a88430f950a8e39582a2906720cc41cc68d10d51ef61e580c10f7920ce1e580c10875125624a84fa905703048e28326904f044c0a743f587ea02123eed48913cd161e0608587064d1f2e31b88d88f93111c27980228f7b13cc89f46518e5e19b432847a38bce178c31a47a1868a0d245134759879e19b43cf413fa39204fa01ec04100791c6639386e48deb0f3c47a46e79d8205e47a146dfa66a0ba2153d15b22c21baa13dc2a704f51b662be85750b9d0a9e1538b01068627fa35ec57715e51ae65a78aba807b00e401e8e668d67129484942b7a8562b0c57482b713e50aae30a82aa8d5f15dc300467190ba0a82330c01322fd09a625182688ca30d4495141738e5a05ca12bc5ff04ad191e0f89436802f185400b4281873620e2016c02d050119160068f5a8c87185441942cd801a0b3216fc64705bd18c6356888c81030204005416d81a205b2313c72b108d186600687dc891b04dc2464615a7f20a3a136c20f04d905661d581588c230f2c38c45f583de4e32195c3cf0655163e25190a08abf0e4c2af45698bb2190a060c00d0181147e58c8aad05862652185c30b061a3c5228ec15b24f50cc619893dd109d12a625488d320dd05a6324816921c9127601c8d82892f147c4488376892740a4818841b1c71122e8138e3708b7106c817444d917e0d1c19c8a1c886704240f043f1a636484488c4025804a2dba1d2d097118246744294095812a13a21c1d45b0b6619dc208436581e603ac0f0433f90ee0cca175c87108910a061408365164508e61758e0704723d4219ac6111f910bae118823f047a384a16fc36b05c50b3e23b86bd20690b2e493883a857b0f0444983b8857738dc11f8f86856f04bc56542a786960cfc4fd42a58d16084c21042a38d4a0cca14fc7070dcd0a061cf839d14cd08ee37a83c084672fd4140823b04662f6a140cbf517ca08d4647427b9552279c1a08aa484f3083c113826d97ea1132135c0e3077109a624e877e84c30f3c427802b03c2042419a4211825e20c20dfc58f05d504fe35c94c30b21035e2f38332817f20ac53d40958c8a1392030d4bb04c100b61cd83a707522a1a006c0d7001a02fc0168989104e018404a835128ae238204ac061005a035c05f800d104e262439791070392515c86c4061805a035c05f8061001a209c397898907a2168414785df26ea19a42b4402d812a035c01680bf04920dfa04ac02d0496035c05f8df10796018400685a1027e092448192af012a071c7f983e5122d066e0f6897a829b0bf47b7413f829a4dd2016c0bf01ae06fc31380bf001a09b41e58355049a207495781c9038e07147b4872f0b8a06fc2d080d7051e240c1358ff3033609a4345867f075e3a5c3cf88671bb623fc18386310d6a10cc19e8901027e04e4108802d04f24bdc09288d50946166c651865084f3003446688ce84d302fc006881d0e5e168406b828f04d2049409488c7045a176431b4269817e035c481882104d223fc77a426d837e02fc06b86271ad909ae22c800c837f02fc00685a101ae0a3c0308c810bbe4dd433485c5088e053430d819b817e035c23d414da3f20ec46f8413f8ce20cc205fc62d001901f60eb85f50541003613580d7051e018400680bf027e0534859807d0d020d4415283d10e32004400c8021296a222203ec07d001a018413580bf027e035c0a682bb15ee0214870814505024bdc397910703f642cc1e882a50b7a0ebc35985b51ee6019c30c8416829b04fc39780bf07a2003413580d7051e018430885c70b8242cc3d194bb0a3904fe05f83d1001a09ac06b828f00c2476c30885c70b821cb4857867f088e06fa05fc00d216609ac06b933713020f2c030890b215e18a41d7407da15e003613580bf001a1a547fa806101ae1ef4340868d07a20a3c04b8397089201f4308861510ba0a5414b8827276a52ac95683dd06a20d9c1d8800f0026184c196848b0c960b2c09f814d092637a2006c0bf07a209ac06b806104da1cbc883819b057609e49cc800d04f6125c33f8397054a0cca13cc26b01ae018405f826d0e5e441c0cd82bb03920f4400c8097288a09e414f941125d109ee13580d700c202fc136872f220e066c15d83d12732003413d419b83921cbc14785c70b8218448ae90e30f46066c00794b484db02fc1e8826b01ae01848ed826d0c220214049939904f60e0c24b40bf84d6035c0308981017e1a0434a82a31fe902fe13580d7266e02144c083cb0b82171c39880a3051e01841c2910703f602fc33f82df0db20b3c12182a70c5201c40a28447130e25c48e1898a854f035c4f482a712c500363e5800c84db09b415e82b913dd09b606b8969056e258a05fc26b01ae4cdc4c08731220e))) (q (q (ReplayFast.packedGroup 6 0x21f424b41ff840a1172058c0b103fd20ce393889489ef081c27b4009894e0022337c5a70cdd20a61fe88c090130ff446947dd967e2cdc2968a628ce319c42bb91768f972c8c4e08b408f4b003457e899d056a2d0232fc65f28391e66150862b03a245d212ac08d198e455412a478387222a9a3b6c3a705020e3c53a43a987360e3c1d48b7e8e83047c08e802a8b0f177445044cd801a295415a8a64861f0c3c1d3839d163d0c3e531839b15050c2e52d8a65059225ca181c999167a0b2458f42e383e2161a084c2e505c604248b24297852e4ca2180c2190ced0bfe15a89ae84eb09d417f8301099a3b42180c30306023b8213ac27506163e341878ece85ff0c1417f83071e49076e26281da85c3041417045718ae220f49ff8eda8ae33c7c2b88f968e730b24535405fa1761bac02f4671a68a059c338470d8496016a0abc197031e12fa009c01302ad1ace02a86b28e130f3417046bd9c52401420d90088d670a3428a441388264c42250c4df0c821282321c8850de9104e8ad864281ab491406a80d90825190e321945b0ae64322320d30109d1127e24f83911709076e32081da8d5f48d487693108d3f2de41c88a7e8ce345dc9a2857f06ed190e8ad945b0c86528c14d422583a207240d2402599aa29f4012405f8b7e08947e4805f08e1034e06988968cbf1bfc422450f8dfa30fa0f0c199032207820edd1850a1e076c3209176879f257432f84b1079d197e359907489d71bf4275465188821e0a275c7050e1a0cfa24cc499159e13aa24fca9f072629e217bc49f0ca20bdc97c4651a0260bcc7da449fa0c23ffc17d8f96879f129c8344339952202944e341d58bce0dd40ea870885fb2bc48f18b1685bf0384a5942b780364b82137c8510dc508e6080869e846743e4753413593ae0d0452b40b5816a0f3c48e83e50cda04d4314872d08f20a3c0b9869e816b173423c80b50796084c04a868b1a6a08cc1868c8e816b18a42e683230cfe09bc04a865f070a127c2e385c108f20a3c1d7844705be08e432880b500e238f415b8e2515a62b5c17e871d242909be2e6826f001a0cea137c72d220e07ec24f85c70b82173423c828f064619fc3148173088e08e419c867100e209ba338c98b130e0b744b8465f8b9a127c3968479051e0c8c33f862902e61f9c7b8449f8b9a1a2c191423384660f441e58be5093e19464c1942b130d16c64148f070f323c5206bd2e701ae4ed22c5c6a7076d079e0f3896c8b0f07d40f58960893f01c424f45099c7a0c446f944eb8c821262254c8bd209d127e4f782b113d10e962d292da812b1f2c04a4345874a0d121fac4dd11590aee1038809065d090e15d83f504860aea210c5b51ae50fe6941802a87df169424843e187c209f204ac847012909be7038e3d05f60c44712826f1be50f862fc88b8872b42ec89a9324865f1a1433c84470c72197a191c00d06460e54197833b0e5e19b434b83e11b46383418283e31baa37ea1cace371b4611e412985cf089e16cc2454323801a0fbc1ca847906450e561ca86790d0a168c00683ef0b9e16d499d85b30b6a2acc4f38ab50e42084c71b8f871f8a40bc2b7803300e2106c41f9027208a114c2cc8ea7041a1dc4455877b15fe215a1fac23d1c190fbe1f78213072a1a140068da31c1a0bfc18282ed0182108431c8e3f1bf638a41b5937087df0e541f0c4790426168c342867915e60ccc00685a308f2173c2da8051065e0cec1f0891d06d60fba1cac39503b223241fc8e37093e0fd423c800d1b45127e1fc90471c6e410c7c381d910b60e54a5690450d76127c23c872d1b4618dc13982871fbe3a9c2c58738893f094c2e785b52676003455b44338b4a51aa1fcc85b03b20034197872f0c6e0cee1fc8349067627ea1fcc9e7067a2a921fac6d90b4218042e785b109e50f6e0669328872b0e941ca800d06450e968668f9706063ed213ac2751ef90e561a283e106d3003419743459f0e40741869046865f0d143ee432b85ca1d0478643239b4638da17ac4cf29b90b9e5ea883305f20c447ec40ed8b0a1aba073c12f16e1016e042847901ce0f2c173805a81cf016c2758059010a010c07380ec85cf161c27540ed80b6021407684eb097e010c9a782e70e5e1944a5883e706d20fd441c42e780b6021427584790b0d09863368260855711e4380832684d34dd4279917482d300345758a0a820b0414219408394a20e54812405b81060f2c02d8085291a4a5ca4780f30a1220ec1ed40838eda016c02285870105016e8d1808100b502661d28853096a12a202dc05b010a468c3b680990a06523c1fa86950d1601440b482e504d21ae455e82ab143e211c7ac82c5141d0aae17a8c452856127c44c93bb1d9e1e9477d42698132468c042805b0a061a540b483f90e0105a60b490fe816b02d44f74169879e04f40b491de81330214075876d013209a41fc868500a21a342d1948d1f5619c2134c09900b602143b6922d0cda0aac36c868500a21a342d1948f0cbe16dc57986f5065e1a9c9ac409981321db4028948f05ca21aa04cc05b010a03cc07591a30eda48b49f18051291e45c43bf86b9013207646e090d910d60cac1734099a3464f8c8b8877f0d7221ac04c832304d20b9c568942084d30c841348dc10d710ce635e89f2812b27ac19c89ee80b7021404a94b10eda0c9c02d83f90e02) (ReplayFast.packedGroup 6 0x7f49588351105202bc03c81fd0e5e0f9c1a892b1011a012402283cb281e48ec9e081af001e043c19b8091080e106419690b313ce2a8c5558a49154a478c0f2812f23b21f6a048c079024a0114024923b078607f49588351011a0f2ca0793c1035e1a5485780f8811b11e40fe872f03c60f9a03cc3cb08f24504958807900920114046914103fa0f2c19b872f06a242e4414829921660244057c69510fd024655289e7156e0844559408d808a047c0248479079607f40d7872f21720a648598af5155a0abc59740798ad2228201ec3491609009e01384750015009e01e808d004e016c958800d288627fa01ec08d00b64ac4124824b0cee024403c806907ca04b401e8e2b0ffa1f1c02d92b100d211d40068b1b232a2c5a048c08d00b64ac40068b1e811b016c1248027068e4ac4380885880f3009c1eb808d00b64ac423a8069171601e40488b9c80f306cc0da80788123009c02d92b1011a092412586770899023602d92b103ee07c403dc00d13fd01e61fd87c5232900f623c8b9f08ea2e34a3084090dda47da013c47500b6092c124800d01de08bc06d9431004e1a2c01e8f870d1640bc34585cb0b8a08bc813868b08f2036c37c87710eee1dec3a68ea704263f1404588cb05760a2c88a9036807b3e1c7ef80af0ad6167c7508fc32046023437f4027a862016c1258249001a03bc11780db004e00f404480791ce63d447c08f7f1ebe00ec03d407980f202bc24e8e8c807b036c02d822f01de00f407980eb012201e40578cdd1d1a3f8c07e88ab0e1e212c0ba84a329dd02be4f08ea11d0e3a8c02085ad0d65024607980eb00b6323c7a88f5f01fa0a340b8884a807b00f47398f511f023d7c114807ba63216b402a86b7269900f601e807913c202ba03cc59d0b3e40b201ecfe306223bc2013c05b0496092400680f301d601e403d822f01b6081c3ee8091007a098401581df020e009c6478f8d1d9e0b840a64027840e077c37c88e30eee31143a68026820f0b6c1708c02804f041c0139317119634920efc0fd110e0b6c647884311c500f607780890042027c23081df044211e406d8345007a08343bb874d0f6e02a47508ead21de398a1a2cf8b1ce63e347bf8f831d9e08a421d90ee815f3ab41888e6281231f74103805b0496092407580ef00f6024405782751ee24e249128549259102468b093e708c2008413a809106891f76640805b0b8a172c23c85df040e1f2606083f6850705c400682828eff0b6c4718b5a8efb409c4718f868e1f238c2ce8fdd13c23a82085c10b162d1bfe2d6877c8dcf42a4821429f8dfe0a7a2f1c5a104f913f62528ca8864b0ccc19287e6895300e4106443b8f621ee486a874f08524c6c23193508857103c27e4405801a32bc52442278652089a200c7dd16790bde42a8400853348ec07a80cd0e1d019603286810d261e7c2e585c508f2228406087c882172c6c5788405160101961a9842b08f21b9c032810b03f211d4a0986950d26178c17b8acf020210ea0c7c54d0dd1042e03286e7256210ac092812929261a54016847522d23acc7cb905f1c7e152c254843d20b501963738353256210ac08783370efe07e423a818f2826171434a86810d2648ec0329325070a11e419690b305aa042c14c878b0fbb50ac590477fa56210ac3ee81248dcf10ac078c049017603c20dfd23b281e07e40df94008ae3133c269846081e303a4078834e885710ac34a85708b1711e43b6811310b1126624c92a10dcd126678f8eb302f64172215d2b101c70cdc2e285cb0d2a1a0434980e308560304279442b8d0210aca07849901821b4224cc8f90b1652b2215c0bb076e1a9c060844881c70e1423c83c107720aa40fc80bb113211d40718165282648ec032844f0a920cb499290b309321dfc215478b801a2c7c3c58b3c865b242c1968332853320ec14c8b1e90771c8c2fa43978e0e0e5c8e244e595fa2c8c1598b4089c7138c22784e4878f0f1ca4c83768edb00344238a5a85030a043b6883a8f4711e43d14859801a11e45b5477d851a01543be47eb801a1faa3d1c00d01822c645978dc105662bd21bec8af06fa1b82371c54d03551a2637f87070dc50b861b382e08c471664a20874a8b5316a434487a30c450dce1b98416905711e44154853987243fa423c8eb14c91e0e3c185310a5e299a3f5c8df165d0de63f5837901ad0886110907a908b0814033802a8f072cfc29a8a62871f0e3c3c18a488c3b18743e448439a5634d241fc02310a21c6241ec87b09fd124e3af90350d76124a41dcb0f0722296a41cc7050df620fa414c3cb281e06bc47e47dd87820edc2a386a729591c2622980f489bb4a7c3ee41f383e613720f6c1f30e1207b44de41e783ca079a404c89d04711c260f984dd145918ce5588ab30a4a2ada2f1c2f7216e15c2283c0c11be20f4419944dd83ea216221dc709087512560c7812084574574115829c890f51f4597438f874e0e3c525442b963250ac59643a98aa215542ab8bb285eb07b407242a3a51609d214bc0ff05e904de4148521101100c61d48b1480130f2c1514005826e1252001c5e3052d0006019802f006a39dc0348031074a137474284c91cfa18cc2518003087a39ec26c8e810a0e121c39d8001000a114474180090ada1f4c215437184120dc224bc28f08f223b2013c02711f5078e95881e288bb)) (q (ReplayFast.packedGroup 6 0x1ce44bb409b8426026c2f0809b284e0f7c16d80a316b60f84006871707ae0f941fd802b05e6354a1fdc4ab11c50f961ef80a316b61c5c1eb8dbb05f6342a04dc3d707ca375c05183df001a0f8416d80490efe128c255809a87cb0f7c16d83e101462d6c1eb8bf50c321ddc3db800d00921dfc27e84a309624b7c6dd43e1845e016c2c043dfa5ee084a1ebc68b0425026e96f8db08007026c00143898d2219fc1c440ff81fe12521bfd16f16bd09c601c8271263109b608992a8844f1c1437e826d044d0ca639783510bad0afe27584f8842b0dfc99b4145848e0fba09ec13d0825049e01394ea814f040c8a884ef09361aa4a84846d075d019e2cc800d014e1862015c02b1f823dec118800d024e401c2cf861911c61ddc3a687b7028a405c22c844108aa3a74033900d202a08a407084fd096605d4716900f20263c0c0abc045218905167bd802b1f82049c80386190eea442c3bb87b70e9a1dc43bd90d3046200344718041028a110c21f8e9d202a0fb427e84b31fb2403c8098f03040e027c0ab85f10c4615b415f80a9000e0854145889a857f00ac7e08f7b0462038415a8e2d01162e048054157801a34643608535200602ac0708e2d008a221c0ab90c4828b3dec0158fc1024e401c30c8775221608c400688e3201a436c0a28457202a12cc36085351e06400c0ce806e828b3dec0158fc10c321dd4885800d0b3e403488c87770e9a1dc486a877b04623a74033854b08520ad47168463011650c4805412780563f047bd8231001a114c228843d089e3a7480b900d202a1d2c2cc85d3011e08a43b8862321aa4a52015c02b1d3a0d3c0938e2c80cf3a741948f7a80570f5c0a28d1907be402c01582470b7e54442dc82bf21b100ae1ef900b00ce16d420b945b028a08147bd8ffd21fe4c442098097060a3c0c024802b109a040c24084fa87bf106c229900687af38b41a7c24900b505163b79012824f3dec006823f01c2051480b8127200e1be43bb874d08820ca6465900c824f051480b80e11ef608fc194834f024e3c0a1a7cffd060a3dea194c5a1001a091c248847912fd05160708f7b047e00340198599175a22ac3bb81750e8a1d343db80a9000e01dc0a28ffd0d2a404a0a2cf7b006605147818125094620640939006864b50544b24127874a134c8094081824e0202190c24500b50bde155898085cf0cfc1b9429d8e561ca48ed427ba9322ea213cc5df114102761e580c10e56027413d827903261a9c2ae832111b2006c94d427b813a1cac060827b1b8a0ec46e68910813b003423c913f156a0ec404e427b81820a7448842798bfa0d3a04ec0c1001a279c04e862b1b8a0aac55183cb227e2ff48a0872b0db61b3c046806f02260c94173828d0a21027602d800d154e030413d8337013a2aa441585df276a42c4a00806f071651c204ec20f17ea44fc3de81fd0e561b3c19482f7013a09e213dc05b001a2a9c5fe8aa91056093c2ef93b5216248eca00806f15660e2c1ae942b05a22a8413d434f801a0d3c4bf409d813a23c21a7c0c101b64cdc31591db0e56003445485f90bfe11049a882a70c86017a137c0230e4e17142e5826e868b194c441434388f20a3c438432d8dc20c2e35186a111050a66a4083fe84c30e0c8ef422980724c3425440039ee6000c1994221998e48446044211a66e468c37541e3894645c41e741b590d2016a0aec1ad093201ba0a6c15d22d501be03789d6820f1ec41ff406f80de299453180f314ce1c74a3a87fd0eae041c0a68a49253a0b1452b922d14b506ce3369236829b041c53180f314ce1c74a3a88050f5a4a4c9588a5a820f041c531897300de29940798a670e3a1334164814d14b5041e309806f94c603cc533871d018211e44b9872d020e1734524806f116a4f4c096840514ae160c31b835102a323cc1df41078b9a06ca01ec06f007903ce0838a4902a211e44b982c314b60f2c39480c1111e03cc52f866b10e20cca079c88f018205445318107149211e44b982c314b603cc32c81df14ae06d40f880cf0ea61d5c3c987fd0ac2148431391a514b1077e43888e6836b041c0d9c349149105460838a4914c607c45328e2b0ffa1d5c94e82c514ae296c1a894b10c25041e0838a5b01e60f2c060888f0b9617141f08446829b491c9178a56820f1c9c1a38a630e4a0f4c060888f0b9617142e68851061651d431b87fd0eda295c3ca83d1019a04bc18f844681e703cc4b9810714b60b0c52485cd0615047e097833d0c8d041e0838a4901e625cc531811f14ca52bc3fe8757099a491c52b833d2435047e08385cd1491041e1e580f314c629740f880c1111e041c08f8a57253a1d5c3fe85610a4629842fe81358d4a20ca08fc72b023b21c431b4107845e184a079ca5d14c603cc23c8a650e424ac45248bab00ea0d2490a40f394c611e4532872128ea1ff43ab8a5b058a2924531847901821db46e0821914ae03cc097864681f304c493f40f394ae04d41a18a5b25622922075c05b0645033e09881508123130496f408d8d2a023403c84790c2e0d44048800d03fa0f2c1a78121019a033c24680f88123016c03c81fd0796047443280f101e902369e88079021e0cdc23c808d13ce2ad45568ab715661c6c29788c324de2abc55292df21d902360fe83cb08f21d241ef812500b642e40ce829903c642ca03cc0450092) (q (ReplayFast.packedGroup 6 0x932109c09b01820774791889b1e36152c73283d9075d0846779889b1e35080e0ee8f23004e114c6fa8e65087a3c6c2a58ed083bb1154228862d03ba3c5c790800d08b2110423d8e65035a3c6c231808f00de080c21385270a56266459e82c7001a238c76842039e36023c00687d70e9e1de42228df5042208bc37c8ed083bb026c78b8f21001a036c0108ef308b2110473281ad1e3600ec98c87470e9e434c86a87b904064c1c1d6828d0a0a3c740178ee70c7a095c26e41d3813618b425741a58a0254320becc970236275204dc09b17ea083c38a81dd0e6a06940be824d29d6002c0e5c43d08e10696013809b03ba072c384417d8d2a084a05fc391135d026e12080bf001a0f441e581a519c2098c23c8267013617ec22b8c4f00de05f467641a587a22fd410783cb05ee4b9c0d240bf817e09a20d2c2670c1d02fe05f8241001a026c5fa83cd0396074c1e883cb051a2bbc57881a507160e3403786e315f9069604d83d10796353413384e6817f17ac120824f034a026c05f82db17ea0f341e883e1051a2bbc1108717183e0d6c60c4221879a0f445fa828d15de0f2c57885970076092c13b8c93071a08820d2c24105b6072c0e98c53001a028c0d2806f04ef2fd41e683d107960a341f68af115de434c1c587710c32324a120c24104d3314c051826704c70f441e58df117ea083c2e682f68497167c01d820d0eea442c3b890d304962782120c70b079a1c0c1e583d704c61484134862d048109a6381809b04ce0f2c388870b0a0d004e02284cf0025099e013890684c70f5c997826304ce32d46eb82fb1a21099e1e683cb05ad098e1eb83cd0796098c0d083b684c71c2c1e687030796090637083b88247090403740138026048a125d113056a4b92122c02700fd09061208f231cd605fc7a44241848205f40bc8ec684833ad40bd906281cf04c40734229889e3c82112c36b0c6d02c60fc80b081131664044400383ba000a078c09b01e1088e2cb9118829b14ac0a6413f8df604fa105c09b04cd081604d855883e719cc21541ed83e607b20f3c1eb03cd0656013837a804311e4010418d832a026c0c641d58b460cba0d4c1f910e902c610280b0827f1c1c0ea40b98b460aea054c38327c50276434940e812f012c26491b08043009c05485df07b6025c1118c81013a081c10a81c703f20af42f985ff0d9e1b5c05c82630416004400c802108ea11441bf8781027e126c1e787ea8173025c2ef83db044608540e382bd0bfe07e41db81a901720a5427b41a98152177c1ed8223013a32041128323012e177c1ed8223042a071c0d482bc844707f410a409784f244fc13c82230bbe0f6c04b8c810152027411281a9064508960328356844747e404e82790d4e115438c409784f217fc054809d0bbe08540e281f9012e115432f80b904c61ecc0aec00d02b902e615082230bb5025e10385890bfe320404e92891b6a025c05c8a5304d20b641fc421588b203d2054c02704f208540d480a8842b0854054820704ed085605494571b8106a61e8809d0bbe019412685a103fd02a62ef80a9114104de267938a815347e435385df19021c9c2d0867f0ade11d430e409d813a1b4c36485df040e32042b7888a813b169c9ba409980de1e0c598853316590206006851e80cf06a422f8224805f3d1c77080811e760b3479780671bfe00d40178f4d08363cdc2d9809d1cda115c7a5800d0132090434a8f148133174c2cb820d11c61dc43ba90d52216436c04c852909de10942318410813b00bc7a68067015102060338dff005e3d341668f2f08363cdc2d98d7708d23bb42088235088610fc2778e6d026e0a1c471402f80ce168404080c1005e31f47a3869b071202742da824d042a2ff4155409d90a20eba040c229005e020413d809d23b60aac01785ff092108a6770823f0495020606082cd1e5e3b842cf8041001a31f4117820d0eee1d3411480db00ca09146e080ef1cda3b84006827111960202114c2cd1e5e3b84020859f001a08bc106877121aa00bc22c8e6d11c611542208f4b1e76023c114852b084e118c23d42cd9dc210f479d844f1e9611447a684531cda0b344688088859b019c6ff85a5005e08bc11a84911dd902a62a58dfe8113023c3a588c50ba60a1c114852d0c4500be0338dff06ce39b4070802f001a18b47a6861f1dc208fc4688bad0eee1dd43a6878d059a0a2c1f589e10152174477c808904c50d9e77080671bfe08fc006862d11a200cc106877522163d3430f911908863cea125c0671bfd03de1d78449064502b6117805a81033be444d8f3a80cf009c0338f2f08a611440058081087a39b47a68463045e3cec2148ee129e21f5a033c067004e016c117824904963b847768f150c321dc43bd801321ea02b479b80550b5a022c42b934d05160c5418b8ef900561b7c1b388dd01ed02b602d8ee104923bb430c87770f6e1d343b890d5001a167c020802700ba205ca1893b11e76118c736808f08524fa421380ad1e9a14ac22a8f4a80cf009c03382490109019e013862f0c5218b47a683fb1e5e0f9479b8eed010a16b402a800d0c3e31f4117824b0b8617247708f150df2019c3b88f3b0ef6215c9a683171df200ac2ae918a87f711cc00543e58c5a3d3430f91a3102e3b841248f3b00ce3bb2176c2ed00550f7e5ae8bc4833f067c37442f3950a) (ReplayFast.packedGroup 6 0xcc60580070962115461b40078aa2001c61b84cf001a2cb2003c5570aa615542a882730f621ed43dd90d50fbe1fd42138425090614dc003856d185a1ad4206829b184d0b6e106845108b200cc22a8d690b36539c1118c3284e732a4607420d834611442208459006630a46af8c65041a11546d0420d8aa615441d684b10f621ed43ef87f5090614e46cb817504e635f420d8bed02ae0832139c27309620eb43d887df0906365c35a8d9d05374544277857f09ae03b20d1c03308b2110422881a2850b154c2a894ce83470b6c1428c2518521684316845521de30dc3d887b521aa1fd421681a3182a1ad49ba428585b6154c2a8829b1abe11548778da1050a1ed216dc4b7096a11546b7429b8536166c111429b8aa6154422a94d129ca35ba142c17b29c109ce2a98551075a12c4a414235811e53448748444844753443e693e8841b166c01d83ff0f624354a688d9c8347154c2a88536814f12c425b8c748067330c0198ddd034630142288d79088236a422c8c4129a243543d8841b1b2611546ec8d1509fa128c1108dbd014e373a0d1c0331bba11446bc81a3198608346d4845508b2376462094d121aa1ec468a84fd044236f49858dce841b00cc2208ddc8347364c0198ddd0aae155422c8441188236a4a6887cf0e6e168431685b70ee6335a077c00d05bd015602a94d4810f10a402ad0cf044500ce6618055010e35e4019841b1b2500ce0778c41050e01540198557034636a421494b30fae01cca7841a380aa021c6bc85b31b9e03bc620828708d235dc21f841119ae3764277823511c612946de40ef83461dc486a94d501dd068e02a80330b32003411f820c810f021c2298c40810f015421e854b1b5101566028087188200e414385990de6155c0de81b70dde068c6bc8055087e36a421490d10fae43543a787b1260a05649f440558346021c2f58461102e364c05680548347021c620843d089e00746d48dd9045e0222043c08708a635e2043c08701df110c6d44087808603bc04385570aa6174c21287d70ef202b437c40878aae154c2a88273050a110c67b8d551b52021c229819d0346174c0ba8d791bb2109411094e280ab155c2aa870d1a6e0d3c66b80550b5a10343e187790e960c14620820b005d084e2f382d883d315242a188530a0502fe05f8976803f1ae400f81a9851602c207aca3902262a42058c47901ea02c40068b2f058a2ab2058c0f507a60b6c05887a3018209a48e2416d83525002058c17101ea0b6c0b683d303d202c423c8027042608640068b2f165a0a6c1b3421380ca084a1a0c00d05372c0c1a08a0282db03340139428820b019412640b1870a02c414d810481630f4c855836d070a05b4058810587360e7c59840b183f20334058924f28020414425436d873a0e6c037429b819a370414d80210d11084e0668dc104260a6a1b3d2850f5620042c942db81ea11e41e987ea81eb03d410ac00d15e903d61fd81fd019a4ac402d80f50e5e0f9c1f494b10176115c10a8701019a016c07a839707160d9c06091c506fe0db4a5683be80930b6c022804901e90fee0068b18869301d41a4882687f30e4428e43f78b32473410642f991de0fdc01782f900550fde17d88b086c3056c1b043f3a1ee0d840ad8a8e8137026c74d43ed8136218a1c4c09b0711029e04d80a685cf026c17342bf81360afa1f5c09b0f91038e04d80e280cb026c03243e58136178a1b9c09b06e506fe04d81be85c3026c17043e1813618721edc09b0b510f6604d886687af026c40441db8136076a0f0c09b03c108e604d823883ab026c0ea43d18136242205cc09b0171041604d81048553026c15441a9813606a21e7c09b10710bae04d82ea879b026c279436581360d9219fc09b067d0f2e04d86d08387026c0e143af813623da1c5c09b11b10dfe04d863484fb026c13e437b81360fda1b3c09b10a904d604d813486b7026c40f42ad81360ab2199c09b0fcd0cbe04d879e862f026c3c242f781361d9a16dc09b0e250b6604d83ae85af026c31c42cd813615ba15dc09b097d0a5604d8448851b026c22340fd813603f213cc09b066509de3b084890a3509a604d8295103d0886259822084cf0c1c0174263a76a210212bc3910115092e0eb93d8821304243064241885e1baa11bc2c3058a267423c8b4081ef026c07b42298e0a0fca109c0270ec50846280885282c704c43928162840744f436141958136168434286790b8a1e7c44582a8827f48d424688448117022c78b84531da2022c78b81dd1e46399409f8df500160074231822f049206543a58ee70ee2434c86a83ed0852084209fced1047e022c78b822901163c5c0ee8f231da2022421e8f1a8117022c109834f1be9022e1098df50e1a3b9c0458f1901363b4430c877100aa16b478f8f05046e1dec42b83171dfa4d347798315018204fc1d7408b842637d47738f05046e3b4430c87710ef6022c46e82131bea468c101860e81173b9c1459255011650c478c42139da2003411f86f90ee24354125824104263c82120c00d047e090478f424b83ba3c8c006823f1e3e1be43ba910b0c3e088c78d843f1e42090647184b10d1600ba110c4b1005d084e10181dd1e4610fc22b847b1e364c7473242038136080c78b800d01823b440138df5047e106c78f8f1924a63b9c6e082131de60a34551868b00ca))))) (q (q (q (ReplayFast.packedGroup 6 0xd401984b5299610f4614403f8072004c01f8c2d000e30ec01a8033089e4ef461b403f802600e46078013007200d4264804b000e30ec01985530aa210f42278c29186e535435d87d30fea0bec29d8c1b02ea4e6a01cc453006b004c0198039006a128c01f8c251ade12d462f8c99061a509469e403f806a128c01c8013006612c40538c37196e0c34a128d4a806b00e4021803f006a025c0e98059000e110c0438dd3009e3682043c0330b360ffc3da87f50f62435400385530aa2021c29b8da50d7e10b46a7923f19e5016601c8043007e00d4003803300b2041c20d87df090605bca6f4107808600fc01a80330b36041a02cc007006631d40438c78808700e40098007006630946ba80591add00fe01c8013000e00cc01f8c251aea35bc0218059a996110c6af4043807e2fa401c8d6f002630940e98033096a129c6b48c5f0086359201fc1d3007200cc0f0803f096212ac05394e717f636cc021d27502ae016402b818c807f078401c8007007e374c65b8041009e066201fc1e1000e00cc103803f010e2ffc0038033007e021c1a78cd30086082c6c681910f763172105c1d32405081e0e981e1040e001c0198cbd188e2f74a6b92751aba1fc402e8c830f76064464f4207800e00cc020808718f2082c5ff41e1806600e40098c370962025c0208c0e83a7155c2a8800d034711d4592419988863682043c59b010d05be019859b07fe1ed43fa804f29ae36cc6d08d89040e370a04bc0330b36004c0038c3b186e021e14c94d6809f4da4a6a40398026001c0198457087e30ec6128c290ba6535486a87b1101e43bc60580131866303c0098007187600cc3f185e11841004e01981a30b2a004c01c803b229a0ffc11187b50fea535c0278d97087e36ca027c013007200cc0d185950446154c2aa8551009e021c21f8c65098a36745df8bbd0a8613bc0ab8272810f00ec2ca83ff0f6a1fd4a6b87b121a632dc18682fb1a96344c872886106b2455c677404f8066068c0098039007616541ff83110f6a1fd4a6b804f087e32da027c5950622088c6524039806600e4027843d010e043c04b40878072013c227843d1b42021c63284c904e2367204bcca506223192043c04f0072004c0d18033010e365c24187e10fe6535c2278da0810f10f4027407f8aae15441d484891761013e01c8d5f0026068c0198c9900fe35949de804e80ff10fc6b794d70fea204c186930f05f634f467288611a0500e60098033034616542ab85d308521f5c86a874f0ef2203c01c8c99050e232c3a582c70bdd00e6227855708521f4c3fa94d70e76120c6d98cb70aae10a43eb874f00720a1c188930518ea05d404b4013834600cc2ab8297002601fca738d6f087a32dc0438da080ff004c0d1803300fe113c0b7843f1abd05be2ab8c99010f165414394da80ff155c01d807f087e367421494b3010e1f5c16380ef8ef21be4658407f850e32c2009c033034616540e9829b01de004c2ab843f1abe00348684013853603bc0b784a30066068c2ca85570076453425b819903c2004c21f807f0509004e0b78d7f18d6004c2a685570aa6154421f84750a82365c4e68a99014a4342009c16f0aa615445e9841b0a8611d40098bf083c313bc23784f518d6078409241998aa615542a88bcf0a822f220c8c5570aaa1dca03fc29b01de05bc251850309de13c416d8157008a06640c8809b057601fa16dc1a3087e00cc2ca8557001a4344139cbed083635f20b7c5570aa615440b78bba81df074c14b84a30066068c6b780a7007645346d9810304e600ec2ab841b1b12081c0778da08537193c01941d38066193c0d180330b2a0a5c2ab844f087a32dc0e98da0852f128c01981a30b2a155c35d84b1094e12d414b82711aca10f465581d31b2d0a5e25886bb0b2a155c6b4843d1962074c6ce4271834600cc35d85210b2a028c2ab829705360b6c623843d04e10b6e2ab843d25b615dc8a88c9f03a635f214dc0071ab2081c23042978d76165414b8c5f19321aec01c828725da2fa45d687c10aae1554029823f081a15b41fb4297887a155c1d28285988e09c663281d3850e43420d1c0070066068c6ba81d30946113c6e984b5074a31e2106c08f0aae154ca66828483a7001c0d18d75087a36942d2808f000e068c6ba80330aae154c21387d30e761fd42418db729d231e4142844f1ba5068e0038dc90066166c00381a31b1a074c6db84ef040e36945f58222840f13bc23483a883a7001c019859b0956088c2418da50e7610fc3da83ad1ba5068e01d80330b36001c0d18db7095633ec24141a3800e106c5ff80270066166c0d18dd3097a074c25b8c7902ae49d4022829703320aea0e9c5530aa2088c5df850d1b49068e00380330aa615441d684b10f6a1fd429c817502f6055c63c404f887e35ba003c451000e00cc10682db08b230940d18c5f08aa35bca6887d70fa61f3c3a7873b0e6e074c0278d65094e120a027c5a1009d074e103828f19ca326406d8270809f0a6c6ac82df009e16442ec81d2809f155c2aa85ab081a013c0298be9004e49d216fc5770b0a15fc31683ea85374544277829b0afe16142bb858d082211b413e400785b6083422080330b36001c11184a3095612c422a80a71b66040c16f8d8922a213bc2bf858d082e19c484f42df883609ce9f28bfa800f0b6c10681a308b2) (ReplayFast.packedGroup 6 0x1cbc1c283e6807f003419b8037006a030402d803f133211e459e82c5055e2c7c57c81fd238a06bc049872f07ce1a04308403f822a07940068ab90a6206e40978561131e1fec23c911b1616060c16282af01462c040d78aec806f0cdc006803703ca045401f8ab90a6206e40978561131e1fec88d8185070a0b742618b0d227e2c0201fc00d133211e408a84a302ea030409283550f160c3c6e0808b06420f041db80e30d4e0dfa01bc00d141214c419b800d12ca11e45058721113e20143d6840b06aa27fa01ac9e7156651ec55240338182003401989511552279c2618ab2806700343c58af109862162009c721105a2ae2003c00700261a2c01f40138066004c01b80070b4600d42d980330086173c1178013001a110c6ce94d501de1f5a021c0070d0a00cc30f84790c520a3c15282d710de179400680551b3900d601a80331b0900fe00984531ad100de22c8dc8806b00cc01b8d690026110c01f8033006a1efc3e88dc929aa367201fc459002500de2298012806b064420d80070d162fdc1a78ccc802715442a98035007e2a640098557176a11d44e680a5166d00d600980070c9a1bcc2ab81bd0dde154403c8521087e115429e85410086478401a803717622f1c0438b8308ea11cc0bc89c7178a1b14417879d06c6093c8ad8039856a085201bc037000e00e43458c708073046c01ac04300f2150429e8455087e00fc00980350076155c2a88a8915222a7c02c8473153a17b40538039095a365a021c0790a82115421f803f000e155c2a8804315122a7c23980971539010e00380790a8214f422a843f0a4200fc00980350076193437b86f30dde1544021807f178e11d423989c706722f1416388e3010e05e43628835101a32940278624810f00dc0098035007631940278c78808701e422a843f006e004c08d804280f301e423c803f0026155c2a884731512270c0528b2480f3003403c85570aa2068a03cc03f006a0ff400385550aa201e423d842f08c2169c0378b33010e02ac36d86010cd61cbc19740ab806e00d41fe80131a820774a82820d1a95021e01b801302f205fc63a40798aa20c0a01fc007007e11d4239828f00f2169c2208455010e059c1e34079807e11cc0ba80070aa6154403c843f0a8615345e88bd3012f1a2c00980350076372404b8d9c814f00dc00980350076319463c80978bda00e203cc03f006e00d41fe93d708c211a40559325007e10bc055846908d600dc9eb800700f2058433586870a020c5c27f40798aa600fc23a8551139a11cc5e88037034e07ec1648ba280b3001c3458dc8807f00fc2a985510aae2ed41d48037006a0ff421f80590912140427040598aa2155c2a98bb502ce00dc01f843f034e07ec5c58a31035a0e140e086ef0bea15442ab8bb1023228c201fc5530aa2155c5da8167075200d41fe80070a8a150c28c8461091243f201bc087006e01e401a83fd000e18f404b9177014e11d414781250c7a150c0b384610b4e016433790a52146103c01f40a7814e001c01b8079006a0ff42ab8551177603fc412846081ff154404b85571762021c37981bd036e1bbc2a181591511029e00380370c7a021c03c803507fa1a942a084610b4e016436985f900460b342c8403780f2021c04b803507fa001c01b932b0a2e118431d8c68806f021c03c91e1002600d401d80a7006e001c03c868b1b39029e04385410a42043c00980070c9a1bcc2ab81bd036e1bbc2a880a7030a1d9441b86c5177611d44e880a5167d029e04385430a82154424f4097810e01e400384db0996135428b85190e0a073c3b083a908e60f3c1fa40878aa615440068b3680f301e421f80070aae154c2a880ab010e2ed404b866b2646049420a93cf02ce31dc095872702060c5a04bc551010e155c2a98bb5086e02ac003868b006a155c2a889450cd63614907841b008a2fda043c007010e10bc969408788d202ac019950c80f3001c26580ab00f211a40d24079887e001c26584d50156155c2a98551176a25143188097057e21ec04380070996135405380ab0aae15444a28bb90aa62ed46bb921908f6041c5c58fab03fa0f9c03c80ff1cdd041e2ab8551056637045ac40a7814e02aea7994f4814f11e4147800709aa132c21f85570aa615442398bb50c62168c09d85b3057d025e32d800680b3132c31e81328087010c6324035812e10f404b8013006a016405384511b49029e003922918ca113c6d0817b001a029c5f680e101561d343bb8bad1949029e003922918ca043465283051a4d0166003922900b21144021c04318f101660038557089e016425184c7041a36cc24287e10fa210a42168dd319de18b40e64059800e4b64228804300b22ffa01bc00d007100d604b844f08a2001c04b9229035a004c01a8c651b4236946a0817b051201ba01ac007012e48a400980351ba631d46a5803702f20a2401c4035800e025c914801329a21f4c3fa80a718f200d462d40a7802653443eb874f006e05ec00693048087001c021868b1961025e003868b1ad1021e37d827680b3003411a40438aae10a486a880f0fae1de43a78599050e1d2c46582c7223100fe21c87f70afa07cc238883d0a260ab201cd4d121d24c1201ac5530aa205fc360853a80671a2c0034013800e1a2c6194007802600d401c8007089e30da003c013007200fc60580071876)) (q (ReplayFast.packedGroup 6 0x16c0069401098601ba009c04d004a11e402180510b261fec88d800d014602ec03780130a620f548e74051801a2c7c0068aa9009a009423c8327018207c43908e2b0ffa1d5c1b4805116024a0c02c802508f20c9c14580b1009a00cc155882b0526016c141800d0a0601d40b6921300dd01660068aa9009a00cc28080cf163501460068aa9253a01360128479001a27fc4f382c51415004e08a8531002500ce012805b064611e4193882b018201f4349868100660de41d74033804a016c19180c101ee1a4c23c82ab0d1a0c9c145882b0526014406d800d2802051403780330162017c030837504b2016406a90bb1aee04fc876846103b60132030c025055611e441585b500a24584230853d228e173a02fc0251056014402d80c101ee1a041558479064e0a4ca00814500be0a2c06d800d00de00cc058868d2925017e0608f7306de027c1de83cb08c10166a3186bd05f64daa012c025053a476c4c082830182000c31685c70b8221c408e827d054a23c405e8062804b0094060805b0646476c3968283001a171c2e082950d021a3407d80310772368c7228e0905f60c4471383d71be9009602c8081001a016c6d1802509a2134c34a80f0804b260402d91db05060304030869513020164040805b23b60304396863708e6140406a800d1b4607b4141868b01f600945548ab7289e2acc38f91f6804b18b402f80250ebe124c16781e9077900960ab823d004a0ef47044059801a01cc02c80730e4a07dc2b388050f5a02bc05940618e5a171c2e080f7045608a403040b3801a2adc039929313cd02be039872503ee159c3fe875723b61cb414180c1001a017c161852f015e263c31b896501f60d2c4598990815f4a744b24073801a2c8c5548993163e1c740fa852f0ac61ff43ab807316024a744ff4073801a264c554807303ea1c7429785630ff21fbc8ed872d0506030431b86990b8e170407d91f710fa2c3c2038b1d1046057c28592431635017e006823716450146010882a803302bc239822f01d24cdc0578473015e49542da80c122b602e4397805107c6447c074822f00b6003436c83ef1752368c19180f71ee60dbc00c82a704c64b8c06a81371c9a1404059405181d202bc11783510d2a1a34239816f24aa16d40a294b5072a017c00d843f085e01440f184a1016505be117805b06a21a548b3887e81d311d405740b3801a121a057c72f01660f8c057911f01d103c607880ef0a1103c670393db1bd503a623c828f045e016c06080f710e203ec1df40b3815e11e414785c1045e0d4434080b3066a0a54210817300c3179c03040b38d2a08bc02d887e815f1cbc0b4822f00b602bc117847b0e5e05bc1ee805b06a220a407480db001a50a4059845301e201bc01981710cd6199c11386830cfa0fb40d4417181821844210416f87ce07f423d41699f5611ea0b0d2e309de006c34883d0816b11eca2d80b482b3228c38e820282af0cdc396911f0b9a0da209dc1311dd104ce01091c48257084c4414123817606fa024c12503f20122087c4090cba107205ad4310169042e382866b06e501860308264820f015c23841038826093207fc00d035a048a07ec22111c503be182826681c710d410040df9bce393c7068e590112395a068c45d269503262cd904081571ce4a0240a782260e7404540a59f0e410c8228ea7011240da04bc46d0821024e23c828f0c1500de145817110b9000e01b805b01260c8c345800281271a340014007800e1da2043c007256d01fe00380de80f3001c40340558daa1b3413c4037800600dc02a828f0d460d1202ac00301820a92027c3710661000e0278037228237c42e68002809f030402a854d009e000c91b8219231a143c1d9862a80ab01542a68003006e0a3c03386c70799019e393832c80ab153400186e900aa15fc10e8799054242dc03340558a9a000c2e5883e809f000c01b828f0b96171434080c1051900fe2fc85b307c9000e0278055031e06849d98003006e0a3c8a083570e4e04748ed4003831e1c9c8a0803700aa00fc1d981a1231a1b8400193b300b60c8c03c92f7130211848ad80d106f901e686c8980800706840cb916100063dcc07e8019231e0c8c51b846080ab00dc8a091db053a030402a83b3051e21c416c811d066621aa02cc99905862aca02ac18f009f00dc8a085fd23b500de05d854d006e07e40139401281e032c06481a7009e1d041d2404fa2820a0a01bc54d03f200dc01190a3035606d4a00403788ea1c9c23c91410766013c2309161018247143c5800d070a00dc366837d0192009ca00403784f219ac3368036809f0a0c0608385001a11e401086d70d9e17e42ff91c50dea0cfc01b878a807f06740cf403785aa269c0854035a0963e2417d8ffa80670cdc0068035006e079408a803313322ae4298856103721fec88d8185070a160c1ce8992806700d49168479006e04540f28035066e0304006803312a21e2c298856109861fec590911b007e496a019c03508f200dc0f2832700860a2c298856100661ff43ab8348808700345598b3d058a2c7a01fc175245a0304006802d09861dac58786a711cd00de01a800d12ca48b40068479141603044ff8859058a25444f3403589460cdc0068037006a00fc504853112ca05d400684791416016c0b4889f058a1fec4ff911b03fa06bc9fb80a30312) (q (ReplayFast.packedGroup 6 0x153a062c0c1000a254400692b1160203141a389fa818b0034060800512a211e458592b116021c8c4fd8dc10266033c062800301e61c9c057811308160e7432c853f0f562c2449d8b06818b0034060800512a22c344fd92b1160207bc06280c91035033e123800481931eac40085931611031600280c112a2003470c800d00060e7c58640b996020b2458540b7801a1f2a046c15b24cd0146006847925620d44397801913ce2ad40468aa515661c840f88aff00de000c85c8aa71132014202ec05d020d02d606981ca8167136496d40afa7ee049401240ad8e3e1d6a052c1b902824eba030c06923de4854096811306ca21a40374059866e018445b4041867a2da201fc03f1c6e0d3c01f8e37004e02948228f871f8a0b2c006800500b2173481380410c321dc43bb90d50f6e11ec231877d015a410c37380c90966411c01292d30a0a10bca699036815b115c21f8ea7085240da052c005051e1154821822f08a2409c006862d0efa12c40ca904681470134248403f9f0e028c81380a5208a00fc0348243001a1be43ba910b0ee243543be844308ae0c8c20d90372086093481785d321b6516c29484630849029622c803e8147114c01fcf871d4e01a4191822f049a00fc822854b00b240dc8138d7708b500fe2288069064617340608f99046608bc7c38ea704a6409c2cf841b13c240bc01f93751fbd027e09e9234812f090423d408f842e4eec1648904810b150c06286b081030494045407d836206e40dd807101ca05dc0a54079809a01e403e8df10d221a5488f869511ba0efc21e8079051e1a4434a804d220e05a40e480c100be10cc238407d80f20a3c3488695009a10f42d2807d11ba05a488f83bf24aa456c375861b07de086c1b7825b05cd01f603c868b0d2a013497b844f08a6169413a83c100fa16bc24885bc80fb0a3c0d683b92462017a03cc68b0d2a4bdc2278453296201d41e0827480eb09ac0d64073a4760f0a035d31104d2104a01dcf1300764132031c1f910e5018618382ec80bf1aac16c405ba46a093202cc453089e10f4052404d8b9a0012021c00d0f0d00ee1888f8a804b0134012844f1e0d0096026802508aa3c4a012c04d004a115c7314025804a00ec2cb83fd009a010c30f84790b9a18a4317800d087e3c2c04783f122322794070880f102a128c6f990d50e9a1984a6293050a0a05d417b935b1889010e02c8df300760ff4026841b1e123c3c21f868b1e16010c40187b10f7243543a7842908c602d406d800d26350166013805b04923b94767805f0c31009602c8df3015a01646f98027004a3b3c78282890df2017e3b890d5009a11ec231843f08523c2a012c5cd19a2009202cc3fd00c101360268f1308a201640308df2809b01646f98ecf00c6398c2a5804d087a3c2a02cc027010a018c7318f1100be3c4c767800d045e0224785843d1e0e016407e40639e1e114c7888ecf1e0e00340268df3069e3b94118868b01f901860268ece80bf114402d822f08aa3b3c0068f0711c616c402cc68b1e1d01360068f07047e238c787841b1e121a2c021c5b309463114277809702c10016006801300322acc00980190e5e010c30f80c1001a0014552922d07d24ba42c18637266e07240fd82d1070a0dac86c806f154e093c1ae4005801a004c00c89e70e5e030418a833b009a2abc3358279000a42e43538058800b004c00683150032279c19d8005156207c40218721154e0144001806f071e044c29392be80a32ac455b863323a62122026c00d0086004c00c89e703e204bc33280510f2e0c54397833b234a0c7455382d12172064c02c4005801a004c00c89e703e2016c3978043000a2abc098804d06460cdc1a88aa50cca01443cb91a5063a2a9c16890b92a020ec402cc06f05ba2ada028c72123c901360218721001a004c00c89e70e5e01343368683154a447c57f806e809b0034009801913ce001455781f10e5e010c06082791022002434c8aa7156e0134299806f03f6447c1f483371c560e84552404d87260f1400680130032279c0f880430e42158c8a187f90c4201e42b2866500de24cc5524005801a004c00c872f018219ac4088009154e2adc00285010abe2ab2002c043001a004c00c89e703e238ac3fe87950eae1fe4060866b00122adc30f827b0e5e204455382790d521a6402d8323000a0cdc1a882e9154a04bc169920107263ddc8fd9011232e0c7418d806b0b32198c28a4043801a00cc55a89e700862a94097847912fe2acc0268ab700a20cdc45a4051806600340268ab71566004c55a89e708f225fc10f818b00dd01360068033156a004c028804d19a101460068033156a125c06082ea809b0034001806f0066004c55a89e70226010c19d8aa5025e11e44bf8385076201fc5534043801a004c021893300dd010e0068033156a010c55b84970182077a021c6b502ea004c0068033156a1cc406083e90b0618dc1a881c702a100ce00c8013801a0a0c0128479055620ac193805b041e0a4c026804300262c8455a834b006650a4528942a806707c423c800d04b23854037800303f2500405b855b1682213c42688a3161621b459a4013804a11e4021804d00660c9c145800d00a20b1400980b10a022abc02c816300dd01660128479064e0aac415829300b650a2009c01300a2009423c8043009a0aac193882b0526) (ReplayFast.packedGroup 6 0xa403f8b7716e60304004407f87a6289c0898385067a04bc03f411596ce044c19e812f0af20094085c355158d041e00689948207076434b885b00d2463200fc503007d006600c801e81d300142e680e9020602d2074c005004e008c03240bb817603a207ec38501fa1b92081c695002d03f614086a7005903ae0f382e30335005e04e80eb0b964abc0e494b1051e1cbc08180fd0afa16142ee85d90bf217dc3ac832f002e16ec3358471001a1e9401882d482071cbc88381c91f5616847cc80fd0bb217dc2ef87590206194207ec0230e5e0c62011c5a30b9a008c33c86850551016ea7f805a8047173436d8023032903ee327869d0726499206ec6670c9502ae17980ab12f903564d08b4b056226ca05dc0310175034e35486ad1105025e0068006810f097c80e4083874e022a03ec1f10ac644941fc4007967a282c0038b21068e020a003c00700de00be7b48004800f001c4cd80052562025a003ca0b000e149c59c853316821a9406980050182125c0348098800f0014003838500fa2c8401788dc80fb0f54041400781b6034c00280c1000e04b4097813116162cd40178aa1259e12342808df106521cbc46e890f26b1001e0f58005018200bc03885610ffa1fec3ff88050eae446c3a8807d0296061c06e8087000e0f2458581b315f5034e0028b2f01f600bc04b88dd25623da41c2899b14161fb4037409796425064041402f866e0d540178b2081070f4c01780fb165e034c03785271672035405880971ac6020ca1540d5805e0f4c069806f0a4e2ce42908df101d2522c1c291d701f9034e29080031682149459c816701a637c496483850801034e0018b41000a034c058899b012e0c045858a0b00e2480204bc0d5012d03ee298852f01f601ba017d233005e506a07ec3d301062c4c001838d168103ee0018b40805f48cc001836c80570be40158307005d03de136817c81e70534378813a818b03a4062408d87220232021c0e9008503c610893e2808f011c12240e981622162019c22f00650396058858a819f0efc96384dc805f0bc41848ecc805700bc01582ef05f103261dc8003076d0116486891c802301140258015001e001406080110b9a033c06285cb0b8a00c405b80c910a21c9c14680b9052a0b64085833d0915033e00285cd002202c40228859018200540078031015a09342da822d0176032633685cb051902ee00684e4816b033c6f840ad8d1a0192008c0c100221cbc2c192e90c6e0dac11c4011808a001404e824d0b6a173406080150022003c11685cb0e5e237495781c921b23dcc1ad80c904f20c6408585e908e205a204ec3550009026e3078004810b10c423840698e4e1b1c13c406390b601862e281d480b30a3c05a847a806b016401a404f8d1600fa024c051296100c6002804f1ed2003435a80ad03e21c7407280f108f201240748b2115e238ac3fe87e500620cdc19e8b010cda04e403087eb0faa046429784b908fa11d458b8261129e2c6a030c00d08f22c8414181f11c561ff43ab806100d2048a030c005017606fc04e8549017607e48f6806323e60d92018c005009e3da405680e501e21c741418061009e00147b486b5010a00c40b280ad03e2003407280f108f203a45908e2b0ff21f643fe87e50eae01243f587d5023214bc41884bb029e04b420d809b05f9021635a8005009e3da405681f1001a0394078847901d22c8471587fb10161ff43c8804901e61fac3ea81190abe454c1898b0f163a0b4404240f3800a013c7b480ad01ca03c438e828300c3001400680bb00c206fa074c0e9015903c6006899301d30d1c1cf942a81cb1c74002804f1ed2030400680db245e4ad440287ad25262c041a9866d246e183a056c6b5000a013c7b4800d163e0d1c94987a90eae02b44cc91c101f2486c59992cf161102b623c80490f15013e006806f01ca01c4027818b015a2c7a027c0c1000a0d5439788dd255e071c35a83bf121e0394027828f001a01bc0c58b09067a017c01f40e5809e003403780c10d6a266416e8337064a0d1c4c988dd25d21cbc11283be809f003403781130756079400286b508f20124958878b05060f0416e85330116442419b833d068e04a43d987f90ff62c845808af10f12446c336804f0c0e0e6493d8045161e06ec0aa824d0d560e04107829081af00142e680d3800a0d54067c0cf016200140628353017204bc05e8337001a034c590872123e1034e0588005018a0d4c05c812f017a0cdc43c40cf816200344c980cf073a0e7c0378003016d033e058800d132602f4066c337285502e600680b9131d03160069439141502f60068302816300140608dc1048e01240018005018237048e2813317fa0d6c13785cb017a07fa04cc6590a8e019a024c049004e00345048005256227fca1180c48093012400280c11b8208748e28615004e02641ec8064813302c406686150182009c00294131b82086c8e28049040a0d6c22980990cf502c60248005256203046e0821d238a254430a81f90162096412e83bd11020a8a058c0c50182471430a8005018202c4064c05f24fa0b62058c33d007d0266348805f0cfe035a024c0cd00920a2c0588005018a03046e0821d238a033430a800d004e50a40378099022a032406783db00c9033e19e802481930334a1491c51b82185423a945b0eba19d416c812b0d52)))) (q (q (ReplayFast.packedGroup 6 0x7e16882ef21fe007a053cb95152204940538a38811b0e1c1ce8a76810b02349348a8e80d30d4c0d940578aea015a02ec521019d015e2be80d0805b11fc016401780ae013445085df0712005c055915b00e9015e00280d5018201a2023c2ad007d007621e86eb00e9002e21e92d5024e011c02b85a5001600742e2805f0caa043402e8451089e07649d9807880bf017c043808481b751a40324021a7761a7c04540018002008205ac00101d501fe00080b4801300040044023804601fa06ac0230615034e01180d2817b000405e409b8002026a034c02300d102e600080b88133008c04c40618046018202cc00100b102de00080b6811f000404740d18046038a05fc001017d019e01180668197008c35540bb8002141a058c0010f4902b60008216815700046f840a98046220a050c0230cd10256000899e81130004989408780461fda03bc0010c8901d6000847a80e700044ce406d80022662032c00112c9018e000899080bf008c2c84053800225d2028c0011319013e00089a2809300044da4041800226fa01ec001135500ee0008960805f00044d4402d800226e2014c0011379009e00089ba80470004147402181562694043811b04ad006e1a08041144d0056172832b056d004e01780f4801f030409a4001801a11e4003804901621e2c390801300061db406281f128ea20143d68001073a0d1c9424001801a11e4003804901621e2c39080c528ea1fe43ec87fd0eae004c001876d15fe11d406a80e503e2001411786b5001e00040138af116020bf44a7920b080e2c6c12885d3002a053c03683f7015a516200ac0c1066e04d40784013809202c405d400f8182001409984790026003c23a85f90b42171433f83e0801f004c0748455001e001401180010c8213a40018121002a01fa009c005004616840078001004e11e422c858701da52642bd838908ea115427484df01ce48eca07945b07860342007c02708f2003c98185030d160304348869b05b20cbc06085a101d252c4000802708f2228440e837b08aa000c1e6830b0cee16cc07e809508ed003e23c80e9004e00147cc85c50b4203041bd85dd0042018c22c940f001e01a422a81332962004c9648125005a126401e89e28027009c91d8021057a01d49f680cb00220dc2007c8bb01410006000800f00960244013845324760004228843d001e15c4281930311ca15cc23a844b04961054a00909e801f0124002844f08a611440078013005609d4104806700e9004e3458000801f0004013868f00c900060008051004e1a340328012800300fc2278029004e3e64229940f0b8a0304a5880f7000202c4073822d0036003c914835b250208ec0ae400f804e114c01480010162039c2e2822d089e3e6407b8129004e11d42298029000202c400792ef01ce01cc2278f99087a503c2d285c506ee138c896802a801f003c07385c5045900a600094b101290006013832301822544228844f045e009c23a80a907060c5401d8453087a036c06f80010052013c02980770e861e6c1a6847914660acc5098a10809f3af483e908301123e92014c44f08a610f4013822f08a211d405494b10cda4f742d280c1005204e44a8804f0b8a100c0b580df0286051c00083fd08f2017c1d185670ffa1fe43e387d9083a0d1c23a847901fe2d5c5c68947173d03fe01d844f08a610f423a802701b603fc2048ba116a22e6c1e480c702461ccc54040ff971e2e242f68525211652cc760405f88ea02a4a5880c112a20ff423c80ff068e2e2c5aa8b9d0c0a017a07fcb6317722f34304805f818e043a027c3a501821144227866d27ba169401494b108a601d40ae403b80760cdc227845308a2009c06085a5000a3e6407b92b10052013c97b805f077603fa027c451089e00ec19b80c10b4a00140138f99009e00a62e28067005209f2027c44f00760cdc00280271f3210f4229940f0b4a17141bb80f7001a013c22880db211a3b0c84c8fb313be1e3c13f859d2452427207bd40f02460e9447c4073a8b601ca027c03b066e11440138479045e0fbc70d403b800a013c228802700ca00fc97b803a80eb01d41e040e7804e229408240e1a37249b48db40bb88f202ea06ac00d0221021e06a8b4905fe03545be40838f4227c41a38acc80ff1c9c081407b813a2372027c68d009d00b61e0802d024a021a01ec07b056600e600689f8805f04648c940298d460a9200cc479051e21c41524009820e0f4c513802f012e002400c8029151a04c4a5787fd0eae00f4527872107a6289c01c922f14e500a601783d3144e03ac08380090032049408980288073491c01c4029812e00141e98a27056a085439e924701ce52bc3fe87fb0eae446c0a58385001a03848e1818102b604541d88b30803304941e98019144d00260178125020e0f4c513800900332a440898019004a1e8419e8add16ea491c1ef401986aa006456e4009805e0024014873d0032293a014c009005e1cf400c8125155a03dc0414009820e0f4c513802f00120ec400680311661002604b8721024a0f4c513800900e24ad491787fd14e61f1c1a88c31080e107a004c385012e19ac397800906a230c487f838305a252bc3fc879d00520d8434c82790c3600e2014c00d162100261e98a27031600245b38113067a2c4401282b9021500261c280970e4219ac1e98a270226) (ReplayFast.packedGroup 5 0x76401a804b0202010201ad2290b4a091c97b885b29d20374054801f0b6a10c402f86eb03a207240eb8aa1038500460068011009a0244033868b0076035c34883e3223e17849c4805d006900ee003803b0062036a033c04d0031004e1d8801280cb003403240018002019a030c013076a01ba02cc001115d015650a833d16890136001802102490076026801c809f013404b4007809a001a024c04d0179011e02680b88083013402c403d809a051201dc04d016100de0268a16805f0134017402d809a2d8a014c04d16c9009e026809d00fd008600b80990009007e02680748033013405b80310189003e00d80050b9a003c03880970592001405580c100d202e40978097001a000c04480130e4e044c19e80c902921a9c3a980bb0f2619ac18f8b1b01b213b458b400f801e000c541804d05922a72007c013070a269c00c8013070a001400b80710006022400087270226007c41392c30eaa1d5c390911b0ffa30342b085210dc2003c1a18ba4803f005c00983850002019c29085610ffa1fec3ab911b014a052a00dc0050b9a031200cc003001a01ba009c0050002005c13740018cb2000400b8013053e018400240138cf2030402a40018ca6195c00c80010dba004c32c8003024a022c2c780030cb202b416093f680031b7403d8021003e000c05a80130232194c32b801b012600dc04386030dba148432c864d0eda0e741c880270ac21ff43fc87570fd21f943ec87ef023e12e423e800116ae2d245a18b4d01c24edc211840723c2477c5a980f316a1000623e85610ff21f6409280c3056a000404a8b8d08ce482c203842323be47848c840278036195c329803701261e2a010c01f0ca6195c00d8093006e021c30185210026000c32680210eda02d408c839d0052010405f804f00921c842b08aff018e1ff43fc803d27be1f943ec84070972119423e842323c2477c016802680431b7403d401f8006007c01d83a700c9007e32986570036024c01b8003003e278c15a89d8803f0e7432986570036024c36e801f00f628ba00fc3a70ca6195c00d803728d1006e36e86cb06fe531c32b86cb0e4e09e405086370dba194c00182810212096c04d401380261c9c00f8659001218dc00d8013003e0dfc023401f8cb200243298657006e024c3f5401981260062009c6a70cb200240018013011a1a7a009c65900061b3404086590012000c00f879d0f4e1a9c366801300421ebc04185cd011d007e36686590012000c00f80a680130134004401f8d4e1b3432c8003003e00860928020803f000c32c86a50d4e1b3434c808d019a049404580cf07e6021400f8eab1435033e511811314ed)) (q (ReplayFast.packedGroup 4 0x2e1e9802f0016003c014400b805a00dc38f802f11d24ad2003c039002a013c019800b002e001c0128721001a007c00080610a4201f2003c00d0066002c7b48025009e1c6c34e8033001602d40088a6f00a61cf49578385038e03ec10a94af0ffa1fe43ff87570f3a1d44003850114da01c407c81310e7e0bbc184811706be4af40ac85d50376095417a4007804a29bc07d82150066002c1aa80b50d3a00fc19e8a6915420ca4003864d2556148492f4011804a013c38d803300160d542b292af038a071c0a98113042a004402a8aa105a243945eb85210a5a2d842478057015100960068aee804700cc39e800a803f003457e401d801a2bc200ac00d15f1004601f80110049002e0068aa2800f009c01a803b003a00f401182750056001c91a800b21da13ec04f81d7038e0b82005c01d004600f401580070c9200542d28023007a00740039235114e1cbc00580a30432010c41080ef007d0076003923528b61694051803d00d60114876863f098e021c9fd80d30549001e0068007007a10f4060801d003e01dc23881c9254d00ee22885a50146113c00080788047169401d8023014500ee0138035801609340024023874a1694a7480b300964bdc9148247004600d4a2d805b027e1abc18088a722b6096439783b9054500d697b9229048e) (q (ReplayFast.packedGroup 3 0x4c290807d00c50026006800700ca00c40394007800a013c001800d00160d547b4806f000e005c15a94af00221fec88d800f141a026400980090ed627f2007c0030e5e0f8c1c2804f001a000c390872f002e2bfc6068b0d00b22c1a005c00d0006013c1aa8f69000e282459f8021015e0cf458482b50021001e0138003009e1ad47b4872f11ba4abc1df81c901960ad4060800b04f2003c33380a88007001402780c1002a006c006801900060124037872115fe011c0348006802b0a2c04d4011a48e001a007c25b000d002e86c80078016007400780070762007c0188038801f002c011801c8017002c00682c900a1) (ReplayFast.packedGroup 0 0xa00240278003001a3da4037800700ca01b439080170002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32401 : (runProg 6 (evenMask 217) (s32401,get4 s32401 0) p32401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h44 h76 h82 h86 h88 h90 h100 h102 h104 h112 h116 h124
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32401 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,Z7584,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4944 u76 76) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1755 102),Z6024,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2801 u86 86),(R Z6748 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4092 u76 76),Z7783,(R Z190 u100 100)⟩,⟨(R u24 Z1092 24),Z5142,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2102,(R Z6170 u82 82),Z2102,Z2102⟩,⟨(R u124 (R u116 Z3106 116) 124),(R Z6913 u82 82),(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4350,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1300 26),(R Z5341 u86 86),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u124 Z2271 124),Z6410,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u127 Z3251 127),(R Z7102 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z692,Z4769,Z692,Z692⟩,⟨Z1497,Z5688,Z1497,Z1497⟩,⟨(R u113 Z2532 113),Z6580,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3505,(R Z7229 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3842,Z7642,(R u65 Z28 65)⟩,⟨Z960,(R Z4991 u76 76),Z960,Z960⟩,⟨(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),Z6059,(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52)⟩,⟨(R u24 Z2863 24),(R Z6788 u44 44),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z244,Z4172,Z244,Z244⟩,⟨(R Z1180 u88 88),Z5191,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2135,(R Z6200 u82 82),Z2135,Z2135⟩,⟨(R u127 Z3151 127),Z6972,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4460,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1369,(R Z5370 u86 86),Z1369,Z1369⟩,⟨Z2348,Z6456,Z2348,Z2348⟩,⟨(R u63 Z3272 63),Z7124,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z716,Z4801,Z716,Z716⟩,⟨Z1514,Z5742,Z1514,Z1514⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6615,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3595,(R Z7255 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3976 u76 76),Z7677,(R u1 Z45 1)⟩,⟨Z984,(R (R Z5047 u76 76) u112 112),Z984,Z984⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6099,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2952 113),Z6835,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,(R Z4238 u112 112),Z300,Z300⟩,⟨(R u24 Z1198 24),Z5236,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2166,(R Z6230 u82 82),Z2166,Z2166⟩,⟨Z3197,(R Z7027 u44 44),Z3197,Z3197⟩⟩,⟨⟨Z568,Z4550,Z568,Z568⟩,⟨Z1400,(R Z5416 u86 86),Z1400,Z1400⟩,⟨(R u102 Z2382 102),Z6503,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3352,Z7162,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z737 15),Z4858,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5844,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u124 (R u116 Z2678 116) 124),(R Z6674 u44 44),(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,⟨Z3649,Z7331,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4028,(R Z7726 u44 44),(R u65 Z127 65)⟩,⟨(R Z1071 u86 86),(R Z5083 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u102 Z1975 102),Z6132,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3018,Z6886,Z3018,Z3018⟩⟩,⟨⟨(R u24 Z365 24),(R Z4284 u86 86),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1282 u90 90),Z5297,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2184,Z6306,Z2184,Z2184⟩,⟨Z3224,(R Z7052 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z645 79),(R Z4733 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1470,(R Z5499 u112 112),Z1470,Z1470⟩,⟨(R (R Z2476 u40 40) u44 44),Z6540,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3452,(R Z7191 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4917 u76 76) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1653 u88 88),Z5968,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2738 113),Z6713,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3701,Z7432,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3769,(R Z7600 u44 44),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4948 u76 76) u86 86) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1770 36),Z6030,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u63 Z2826 63),(R Z6753 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z194,(R Z4110 u76 76),Z7793,Z194⟩,⟨Z1096,(R Z5168 u112 112),Z1096,Z1096⟩,⟨Z2110,(R Z6176 u82 82),Z2110,Z2110⟩,⟨(R u124 Z3110 124),Z6921,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u65 Z449 65),Z4358,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1304 26),(R (R Z5348 u86 86) u112 112),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2304,Z6420,Z2304,Z2304⟩,⟨(R u127 Z3255 127),Z7109,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z696,Z4781,Z696,Z696⟩,⟨Z1502,Z5727,Z1502,Z1502⟩,⟨(R u113 Z2536 113),Z6587,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3536,(R Z7234 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,Z7648,(R u65 Z32 65)⟩,⟨Z966,(R Z5006 u76 76),Z966,Z966⟩,⟨(R Z1894 u38 38),Z6071,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u116 (R u104 Z2891 104) 116),(R Z6813 u44 44),(R u116 (R u104 Z2891 104) 116),(R u116 (R u104 Z2891 104) 116)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4190 u86 86),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1186 24),(R Z5197 u86 86),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2143,(R Z6210 u82 82),Z2143,Z2143⟩,⟨(R u127 Z3162 127),Z6978,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4502,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1376,(R Z5397 u86 86),Z1376,Z1376⟩,⟨Z2354,Z6464,Z2354,Z2354⟩,⟨(R u127 Z3292 127),(R Z7132 u44 44),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z720,Z4810,Z720,Z720⟩,⟨(R u26 Z1518 26),(R Z5747 u112 112),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2575 113),Z6627,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3616,(R (R Z7267 u44 44) u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3984,Z7683,(R u65 Z66 65)⟩,⟨(R u116 Z1006 116),(R Z5057 u86 86),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u102 Z1958 102),(R Z6104 u82 82),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2958 113),(R Z6843 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4252,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1202 24),Z5255,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2171,Z6244,Z2171,Z2171⟩,⟨Z3208,(R Z7037 u82 82),Z3208,Z3208⟩⟩,⟨⟨Z586,Z4640,Z586,Z586⟩,⟨(R u26 Z1408 26),Z5443,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u102 Z2392 102),(R Z6516 u44 44),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3373,Z7168,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z744 79),Z4886,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5853 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 Z2686 116),(R Z6683 u44 44),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3656,Z7341,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z141,Z4038,(R Z7754 u44 44),Z141⟩,⟨(R u24 Z1077 24),Z5089,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u104 Z2004 104),Z6146,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6896 u44 44),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4298 u86 86) u112 112),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1287,(R Z5309 u112 112),Z1287,Z1287⟩,⟨Z2188,(R Z6330 u44 44),Z2188,Z2188⟩,⟨Z3228,(R Z7063 u44 44),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z656 79),(R Z4740 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1479,Z5601,Z1479,Z1479⟩,⟨(R u49 Z2509 49),(R Z6551 u44 44),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3460,(R Z7198 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z761 15),(R Z4922 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1657 u88 88),Z5991,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2745 113),Z6729,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3719,(R Z7439 u44 44),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R Z7625 u44 44),(R u65 Z20 65)⟩,⟨Z922,(R Z4958 u76 76),Z922,Z922⟩,⟨(R Z1812 u100 100),(R Z6036 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2841 127),(R Z6763 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4128 u86 86),(R Z7833 u44 44),(R u1 Z213 1)⟩,⟨Z1155,(R Z5174 u112 112),Z1155,Z1155⟩,⟨Z2119,(R Z6188 u82 82),Z2119,Z2119⟩,⟨(R u124 (R u116 Z3114 116) 124),Z6936,(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩⟩,⟨⟨(R u26 Z465 26),Z4424,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 Z1308 26),(R Z5356 u86 86),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2328,Z6434,Z2328,Z2328⟩,⟨(R u127 Z3259 127),Z7114,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z704,(R Z4787 u86 86),Z704,Z704⟩,⟨(R u26 Z1506 26),Z5732,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2540 113),Z6598,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3566,(R Z7239 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,Z7656,(R u1 Z37 1)⟩,⟨(R u24 Z971 24),(R (R Z5032 u76 76) u112 112),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1900 102),(R Z6082 u44 44),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2912,Z6819,Z2912,Z2912⟩⟩,⟨⟨Z275,Z4196,Z275,Z275⟩,⟨(R u24 Z1190 24),(R Z5203 u86 86),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2153,(R (R Z6215 u44 44) u82 82),Z2153,Z2153⟩,⟨(R u127 Z3166 127),Z6983,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4528,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1390,(R Z5402 u86 86),Z1390,Z1390⟩,⟨Z2361,(R Z6476 u44 44),Z2361,Z2361⟩,⟨(R u127 Z3299 127),(R Z7140 u44 44),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4842,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1530,(R Z5819 u112 112),Z1530,Z1530⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6658,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3632,(R (R Z7283 u44 44) u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3992,Z7693,(R u1 Z91 1)⟩,⟨Z1025,(R Z5069 u112 112),Z1025,Z1025⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6112,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2986 u60 60),(R Z6869 u44 44),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4264 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1235,Z5263,Z1235,Z1235⟩,⟨Z2176,Z6280,Z2176,Z2176⟩,⟨Z3213,(R Z7042 u82 82),Z3213,Z3213⟩⟩,⟨⟨(R Z590 u44 44),Z4692,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u124 Z1427 124),Z5458,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6528,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3395,(R Z7176 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z748 79),(R Z4900 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5863 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,(R Z6688 u44 44),Z2700,Z2700⟩,⟨Z3665,Z7360,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4056 u76 76),(R Z7759 u44 44),(R u36 Z159 36)⟩,⟨Z1082,Z5099,Z1082,Z1082⟩,⟨Z2029,(R Z6151 u44 44),Z2029,Z2029⟩,⟨(R u127 Z3057 127),(R Z6902 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4310 u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u26 Z1292 26),(R Z5316 u86 86),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2219,Z6336,Z2219,Z2219⟩,⟨(R u63 Z3237 63),Z7070,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4751,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1483,Z5632,Z1483,Z1483⟩,⟨(R u49 Z2524 49),Z6556,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3488,(R Z7216 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z765 15),(R Z4930 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6007,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2777 u38 38),Z6735,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3742,(R Z7456 u44 44),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,Z7633,(R u65 Z24 65)⟩,⟨Z948,(R Z4980 u76 76),Z948,Z948⟩,⟨Z1817,Z6050,Z1817,Z1817⟩,⟨(R u127 Z2850 127),Z6775,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4142,(R Z7844 u44 44),(R u65 Z227 65)⟩,⟨Z1174,(R Z5183 u112 112),Z1174,Z1174⟩,⟨Z2130,(R Z6195 u82 82),Z2130,Z2130⟩,⟨Z3124,Z6960,Z3124,Z3124⟩⟩,⟨⟨(R u26 Z475 26),Z4448,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1356,(R Z5366 u86 86),Z1356,Z1356⟩,⟨Z2343,Z6446,Z2343,Z2343⟩,⟨(R u127 Z3263 127),Z7119,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z710,(R (R Z4795 u86 86) u112 112),Z710,Z710⟩,⟨Z1510,Z5737,Z1510,Z1510⟩,⟨(R u49 Z2548 49),Z6608,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3579,(R Z7244 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,Z7666,(R u1 Z41 1)⟩,⟨(R u24 Z976 24),(R (R Z5038 u76 76) u112 112),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1911,Z6088,Z1911,Z1911⟩,⟨(R u113 Z2940 113),Z6825,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 Z286 102),Z4224,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u24 Z1194 24),Z5211,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R Z2159 u44 44),(R Z6220 u82 82),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3189,(R Z6996 u44 44),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z555 79),(R Z4538 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1395 26),(R Z5409 u86 86),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2370 u38 38),Z6492,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3322,(R Z7147 u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z731 15),Z4853,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5832 u112 112),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2633 113),Z6668,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3641,(R Z7292 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4006,Z7703,(R u65 Z116 65)⟩,⟨Z1063,(R Z5076 u86 86),Z1063,Z1063⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6124,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u124 Z3003 124),(R Z6876 u44 44),(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4270 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1273,Z5289,Z1273,Z1273⟩,⟨Z2180,Z6292,Z2180,Z2180⟩,⟨Z3219,(R Z7047 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z620 15),(R Z4710 u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1447,(R Z5484 u112 112),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6535,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3436,(R Z7186 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z752 79),(R Z4906 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u24 Z1624 24),Z5956,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2727 113),Z6699,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3680,Z7422,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z173,(R Z4064 u76 76),Z7765,Z173⟩,⟨(R u24 Z1088 24),(R Z5134 u112 112),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6163,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u124 (R u116 Z3099 116) 124),(R Z6908 u82 82),(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨(R u1 Z415 1),Z4322,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1296 26),(R (R Z5323 u86 86) u112 112),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2236,Z6348,Z2236,Z2236⟩,⟨(R u63 Z3247 63),Z7081,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z688,Z4761,Z688,Z688⟩,⟨Z1493,Z5656,Z1493,Z1493⟩,⟨(R u113 Z2528 113),Z6567,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3496,(R Z7223 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4937 u76 76) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6012 u44 44),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u102 Z2787 102),Z6742,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3758,(R Z7573 u44 44),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,Z7587,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4945 u76 76) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1756 102),Z6026,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2806,(R Z6749 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4098 u76 76),(R Z7787 u44 44),(R (R Z191 u76 76) u100 100)⟩,⟨Z1093,(R Z5144 u112 112),Z1093,Z1093⟩,⟨Z2104,(R Z6171 u82 82),Z2104,Z2104⟩,⟨(R u124 Z3107 124),(R Z6915 u82 82),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4352,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1301 26),(R Z5345 u86 86),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6411,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3252 127),Z7106,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z693,Z4773,Z693,Z693⟩,⟨Z1499,(R Z5689 u112 112),Z1499,Z1499⟩,⟨(R u113 Z2533 113),(R Z6582 u44 44),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3517,(R Z7230 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3847,Z7643,(R u65 Z29 65)⟩,⟨Z961,(R Z4995 u76 76),Z961,Z961⟩,⟨Z1871,Z6062,Z1871,Z1871⟩,⟨(R u24 Z2874 24),Z6791,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z247,(R Z4176 u112 112),Z247,Z247⟩,⟨(R u24 Z1183 24),(R Z5193 u86 86),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2136,(R Z6202 u82 82),Z2136,Z2136⟩,⟨(R u127 Z3152 127),Z6973,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4468,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1370,(R Z5372 u86 86),Z1370,Z1370⟩,⟨Z2349,Z6460,Z2349,Z2349⟩,⟨(R u63 Z3273 63),Z7126,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z717,Z4802,Z717,Z717⟩,⟨Z1515,(R Z5743 u112 112),Z1515,Z1515⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6616,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3596,(R Z7256 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3978,(R Z7678 u44 44),(R u65 Z62 65)⟩,⟨(R u24 Z987 24),(R Z5050 u76 76),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6100,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2953 113),Z6837,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4240 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1199 24),(R Z5243 u112 112),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2168,(R Z6231 u82 82),Z2168,Z2168⟩,⟨Z3199,(R Z7029 u44 44),Z3199,Z3199⟩⟩,⟨⟨Z573,Z4552,Z573,Z573⟩,⟨Z1402,Z5432,Z1402,Z1402⟩,⟨(R u102 Z2383 102),Z6504,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3355,(R Z7163 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z741 15),(R Z4879 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5846,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 Z2680 116),(R Z6675 u44 44),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3651,Z7333,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4032,Z7728,(R u65 Z128 65)⟩,⟨(R Z1072 u86 86),(R (R Z5084 u86 86) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1977,Z6136,Z1977,Z1977⟩,⟨(R u63 Z3036 63),Z6889,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u24 Z367 24),(R Z4288 u86 86),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨(R Z1283 u90 90),Z5300,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2185,Z6310,Z2185,Z2185⟩,⟨Z3225,Z7055,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z646 79),(R Z4734 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1471,(R Z5503 u112 112),Z1471,Z1471⟩,⟨(R Z2477 u44 44),Z6546,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3454,(R Z7192 u82 82),Z3454,Z3454⟩⟩,⟨⟨Z758,(R Z4918 u76 76),Z758,Z758⟩,⟨(R Z1654 u88 88),Z5972,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2739 113),(R Z6714 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3703,Z7433,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3771,Z7604,(R u1 Z15 1)⟩,⟨(R u26 Z875 26),(R (R Z4949 u76 76) u86 86),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1783,Z6031,Z1783,Z1783⟩,⟨(R u127 Z2834 127),(R Z6755 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4112 u76 76),(R Z7808 u44 44),(R u1 Z195 1)⟩,⟨Z1129,Z5171,Z1129,Z1129⟩,⟨Z2112,(R Z6182 u82 82),Z2112,Z2112⟩,⟨(R u124 (R u116 Z3111 116) 124),Z6930,(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩⟩,⟨⟨(R u65 Z450 65),Z4360,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1305 26),(R Z5349 u86 86),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2318,Z6426,Z2318,Z2318⟩,⟨(R u127 Z3256 127),Z7110,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z697,Z4783,Z697,Z697⟩,⟨Z1503,(R Z5728 u112 112),Z1503,Z1503⟩,⟨(R u113 Z2537 113),Z6588,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3546,(R Z7236 u82 82),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,Z7650,(R u65 Z34 65)⟩,⟨Z967,(R Z5007 u76 76),Z967,Z967⟩,⟨(R Z1896 u38 38),Z6072,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u116 Z2896 116),Z6814,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4191 u86 86),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1187 24),(R Z5200 u86 86),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2144,(R Z6211 u82 82),Z2144,Z2144⟩,⟨(R u127 Z3163 127),Z6980,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4504,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1381,(R Z5398 u86 86),Z1381,Z1381⟩,⟨Z2355,Z6470,Z2355,Z2355⟩,⟨(R u127 Z3294 127),Z7133,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z721,Z4827,Z721,Z721⟩,⟨(R u26 Z1519 26),(R Z5749 u112 112),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2594,Z6628,Z2594,Z2594⟩,⟨Z3618,(R Z7271 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3986 u86 86),Z7684,(R u65 Z70 65)⟩,⟨(R u116 Z1016 116),Z5061,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u102 Z1959 102),Z6106,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2961,Z6844,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z331 79),(R Z4254 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1203 24),Z5260,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2172,Z6246,Z2172,Z2172⟩,⟨Z3209,(R Z7038 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R Z587 u44 44),Z4664,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1411,Z5451,Z1411,Z1411⟩,⟨Z2393,Z6519,Z2393,Z2393⟩,⟨Z3375,Z7169,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z745 79),Z4888,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5856,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u124 (R u116 Z2688 116) 124),(R Z6684 u44 44),(R u124 (R u116 Z2688 116) 124),(R u124 (R u116 Z2688 116) 124)⟩,⟨Z3658,Z7349,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4040,Z7755,(R u36 Z150 36)⟩,⟨(R u24 Z1078 24),Z5091,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u104 Z2006 104),Z6147,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6899,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4300 u86 86) u112 112),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u26 Z1289 26),Z5311,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2212 u44 44),(R Z6332 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3229,Z7064,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z657 79),(R Z4744 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1480,Z5602,Z1480,Z1480⟩,⟨(R u49 Z2510 49),(R Z6552 u44 44),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3463,(R Z7200 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z762 15),(R Z4924 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1659,Z5996,Z1659,Z1659⟩,⟨Z2753,(R Z6731 u82 82),Z2753,Z2753⟩,⟨Z3721,Z7440,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3814,(R Z7626 u44 44),(R u65 Z21 65)⟩,⟨Z936,(R Z4960 u76 76),Z936,Z936⟩,⟨(R Z1813 u100 100),Z6042,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2846 127),Z6767,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4130,(R Z7836 u44 44),(R u65 Z221 65)⟩,⟨Z1167,Z5175,Z1167,Z1167⟩,⟨Z2121,(R Z6190 u82 82),Z2121,Z2121⟩,⟨(R u124 (R u116 Z3115 116) 124),(R Z6941 u44 44),(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨(R u26 Z471 26),Z4426,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1311 26),(R Z5360 u86 86),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2338,Z6435,Z2338,Z2338⟩,⟨(R u127 Z3260 127),Z7116,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z705,(R Z4788 u86 86),Z705,Z705⟩,⟨(R u26 Z1507 26),Z5733,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2541,Z6599,Z2541,Z2541⟩,⟨Z3572,(R Z7240 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,Z7658,(R u1 Z38 1)⟩,⟨Z972,(R Z5033 u76 76),Z972,Z972⟩,⟨(R u102 Z1901 102),(R Z6083 u44 44),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2920 49),Z6820,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z277 102),Z4204,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1191 24),(R (R Z5204 u86 86) u112 112),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2154,(R (R Z6216 u44 44) u82 82),Z2154,Z2154⟩,⟨Z3175,(R Z6987 u44 44),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z531 15),Z4532,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1392,(R (R Z5404 u86 86) u112 112),Z1392,Z1392⟩,⟨Z2364,Z6488,Z2364,Z2364⟩,⟨Z3317,Z7141,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z727 15),Z4846,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1536,(R Z5824 u112 112),Z1536,Z1536⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6659,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3635,(R (R Z7285 u44 44) u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4000,Z7695,(R u1 Z92 1)⟩,⟨Z1045,Z5070,Z1045,Z1045⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6118,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u124 Z2992 124),Z6870,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4266 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1236 26),(R Z5264 u112 112),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2177,Z6287,Z2177,Z2177⟩,⟨Z3214,(R Z7043 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R Z591 u44 44),(R Z4696 u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u124 Z1429 124),Z5459,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6530,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3432,(R Z7177 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z749 79),Z4902,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1606,(R Z5865 u112 112),Z1606,Z1606⟩,⟨(R u49 Z2706 49),Z6695,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3666,(R Z7365 u44 44),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4058 u76 76) u86 86),(R Z7761 u44 44),(R u36 Z160 36)⟩,⟨Z1083,Z5120,Z1083,Z1083⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6152 u44 44),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z3061 127),(R Z6905 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4312 u86 86),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u26 Z1293 26),(R Z5319 u86 86),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2223,Z6343,Z2223,Z2223⟩,⟨(R u63 Z3239 63),Z7071,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z669,(R Z4752 u86 86),Z669,Z669⟩,⟨Z1490,Z5633,Z1490,Z1490⟩,⟨(R u113 Z2525 113),Z6562,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3489,(R Z7217 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4933 u76 76) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6008,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2778 u38 38),Z6736,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3745,Z7459,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,Z7634,(R u65 Z25 65)⟩,⟨Z949,(R Z4984 u76 76),Z949,Z949⟩,⟨(R u36 Z1822 36),Z6051,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2852 127),Z6777,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4146,(R Z7845 u44 44),(R u65 Z232 65)⟩,⟨(R Z1176 u88 88),Z5186,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2131,(R Z6196 u82 82),Z2131,Z2131⟩,⟨(R u63 Z3127 63),Z6969,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u26 Z478 26),Z4452,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1362,(R Z5367 u86 86),Z1362,Z1362⟩,⟨Z2344,Z6448,Z2344,Z2344⟩,⟨(R u63 Z3266 63),Z7120,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z711,(R Z4796 u86 86),Z711,Z711⟩,⟨(R u26 Z1511 26),Z5738,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2549 49),(R Z6610 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3585,(R Z7246 u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R Z7673 u44 44),(R u1 Z42 1)⟩,⟨Z978,(R Z5039 u76 76),Z978,Z978⟩,⟨Z1923,Z6095,Z1923,Z1923⟩,⟨(R u113 Z2943 113),Z6827,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u102 Z288 102),Z4228,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u24 Z1195 24),Z5215,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R Z2162 u44 44),(R Z6226 u82 82),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3194,Z6999,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z556 79),(R Z4540 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1396 26),(R Z5411 u86 86),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2372 u38 38),Z6494,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3324,Z7151,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z732 15),Z4854,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1549 u90 90),(R Z5834 u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2634 113),Z6670,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3642,Z7296,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4008,(R Z7707 u44 44),(R u65 Z117 65)⟩,⟨Z1064,(R Z5077 u86 86),Z1064,Z1064⟩,⟨(R u102 Z1967 102),Z6127,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u124 Z3005 124),(R Z6877 u44 44),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨Z353,(R Z4271 u86 86),Z353,Z353⟩,⟨Z1274,Z5293,Z1274,Z1274⟩,⟨Z2181,Z6300,Z2181,Z2181⟩,⟨Z3221,(R (R Z7048 u44 44) u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z621 15),(R Z4712 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1452,Z5489,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6536,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3437,(R Z7187 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z753 79),(R Z4910 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1629,(R Z5962 u82 82),Z1629,Z1629⟩,⟨(R u113 Z2731 113),Z6700,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3683,Z7423,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z179,(R Z4072 u76 76),Z7768,Z179⟩,⟨(R u24 Z1089 24),Z5135,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z6164,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u124 Z3100 124),(R Z6909 u82 82),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u1 Z426 1),Z4326,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1297 26),(R Z5324 u86 86),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2238,Z6402,Z2238,Z2238⟩,⟨(R u127 Z3248 127),Z7095,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z689,(R Z4764 u112 112),Z689,Z689⟩,⟨Z1494,(R Z5659 u112 112),Z1494,Z1494⟩,⟨(R u113 Z2529 113),Z6568,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3498,(R Z7226 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4939 u76 76) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6015,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u102 Z2791 102),(R Z6743 u44 44),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3759,Z7574,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,(R Z7592 u44 44),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4946 u76 76) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1762 u100 100),Z6027,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z2814 63),(R Z6751 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4100 u76 76),(R Z7789 u44 44),(R (R Z192 u76 76) u100 100)⟩,⟨Z1094,Z5145,Z1094,Z1094⟩,⟨Z2105,(R Z6172 u82 82),Z2105,Z2105⟩,⟨(R u124 (R u116 Z3108 116) 124),(R Z6916 u82 82),(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4354 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1302 26),(R Z5346 u86 86),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2295,Z6412,Z2295,Z2295⟩,⟨(R u127 Z3253 127),Z7107,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z694,Z4777,Z694,Z694⟩,⟨Z1500,(R Z5704 u112 112),Z1500,Z1500⟩,⟨(R u113 Z2534 113),(R Z6583 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3519,(R Z7232 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3848,Z7646,(R u65 Z30 65)⟩,⟨Z964,(R Z5004 u76 76),Z964,Z964⟩,⟨(R Z1892 u38 38),Z6063,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2880 u40 40) u52 52),Z6806,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨Z261,Z4178,Z261,Z261⟩,⟨(R u24 Z1184 24),(R Z5195 u86 86),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2141,(R Z6203 u82 82),Z2141,Z2141⟩,⟨(R u127 Z3153 127),Z6976,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4470,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1371,(R (R Z5393 u86 86) u112 112),Z1371,Z1371⟩,⟨Z2351,Z6462,Z2351,Z2351⟩,⟨(R u63 Z3274 63),Z7127,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z718,Z4806,Z718,Z718⟩,⟨Z1516,Z5744,Z1516,Z1516⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6623,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3613,(R (R Z7260 u44 44) u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3980,(R Z7680 u44 44),(R u65 Z63 65)⟩,⟨Z1004,(R (R Z5051 u76 76) u112 112),Z1004,Z1004⟩,⟨(R u102 Z1956 102),(R Z6102 u82 82),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2955 113),Z6838,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4242,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1200 24),Z5244,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2169,(R Z6232 u82 82),Z2169,Z2169⟩,⟨Z3200,(R Z7030 u44 44),Z3200,Z3200⟩⟩,⟨⟨Z579,(R Z4634 u112 112),Z579,Z579⟩,⟨(R u26 Z1405 26),(R Z5439 u112 112),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2384,Z6512,Z2384,Z2384⟩,⟨Z3357,(R Z7165 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z742 79),Z4884,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5847 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u124 (R u116 Z2682 116) 124),(R Z6676 u44 44),(R u124 (R u116 Z2682 116) 124),(R u124 (R u116 Z2682 116) 124)⟩,⟨Z3652,(R Z7338 u44 44),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4034 u112 112),(R Z7736 u44 44),(R u65 Z129 65)⟩,⟨(R Z1074 u86 86),(R Z5085 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2001 u40 40),Z6139,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3037 63),Z6890,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4292 u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1285 u90 90),Z5304,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2186,Z6311,Z2186,Z2186⟩,⟨Z3226,Z7056,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4735 u76 76) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1473,Z5507,Z1473,Z1473⟩,⟨(R Z2478 u40 40),Z6547,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3456,(R Z7193 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z759 15),(R Z4920 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1655,Z5982,Z1655,Z1655⟩,⟨(R u113 Z2743 113),Z6720,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3710,Z7434,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3773,Z7611,(R u1 Z18 1)⟩,⟨Z887,(R (R Z4951 u76 76) u86 86),Z887,Z887⟩,⟨Z1791,(R Z6034 u82 82),Z1791,Z1791⟩,⟨(R u127 Z2837 127),(R (R Z6759 u44 44) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4124,(R Z7810 u44 44),(R u1 Z200 1)⟩,⟨(R u24 Z1130 24),Z5172,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2113,(R Z6184 u82 82),Z2113,Z2113⟩,⟨(R u124 (R u116 Z3112 116) 124),Z6934,(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4366,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1306 26),(R Z5351 u86 86),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2326,(R Z6430 u44 44),Z2326,Z2326⟩,⟨(R u127 Z3257 127),Z7112,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z702,(R Z4784 u86 86),Z702,Z702⟩,⟨Z1504,Z5729,Z1504,Z1504⟩,⟨(R u113 Z2538 113),Z6595,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3547,(R Z7237 u82 82),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z7651,Z35⟩,⟨Z969,(R (R Z5008 u76 76) u112 112),Z969,Z969⟩,⟨Z1897,Z6079,Z1897,Z1897⟩,⟨(R u116 (R u104 Z2897 104) 116),Z6817,(R u116 (R u104 Z2897 104) 116),(R u116 (R u104 Z2897 104) 116)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4192 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1188 24),(R Z5201 u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2145,(R Z6212 u82 82),Z2145,Z2145⟩,⟨(R u127 Z3164 127),Z6981,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,Z4510,Z512,Z512⟩,⟨Z1388,(R (R Z5399 u86 86) u112 112),Z1388,Z1388⟩,⟨Z2358,Z6472,Z2358,Z2358⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7135,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z722,Z4835,Z722,Z722⟩,⟨Z1520,Z5751,Z1520,Z1520⟩,⟨(R u49 Z2610 49),(R Z6654 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3619,(R (R Z7278 u44 44) u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z3988 u86 86),Z7687,(R Z87 u82 82)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5062,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1960 102),Z6108,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2965,Z6847,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z334 79),(R Z4256 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1205 24),Z5261,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2173,(R Z6275 u44 44),Z2173,Z2173⟩,⟨Z3210,(R Z7040 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R Z588 u44 44),Z4676,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1419 u60 60),Z5456,(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨(R u102 Z2394 102),Z6526,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3378,Z7172,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z746 79),(R Z4894 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5857 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u124 (R u116 Z2691 116) 124),(R Z6686 u44 44),(R u124 (R u116 Z2691 116) 124),(R u124 (R u116 Z2691 116) 124)⟩,⟨Z3661,Z7351,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4048,Z7757,(R u36 Z156 36)⟩,⟨(R u24 Z1079 24),Z5096,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u104 Z2009 104),Z6148,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6900,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z390,(R Z4302 u86 86),Z390,Z390⟩,⟨(R u26 Z1290 26),(R Z5314 u86 86),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2214 u44 44),Z6334,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3233 63),Z7067,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4747 u76 76) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1481,(R Z5604 u112 112),Z1481,Z1481⟩,⟨(R u49 Z2514 49),Z6554,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3465,(R Z7201 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z763 15),(R Z4925 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5999,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2768,Z6732,Z2768,Z2768⟩,⟨Z3724,Z7442,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,Z7629,(R u65 Z22 65)⟩,⟨Z940,(R (R Z4962 u76 76) u112 112),Z940,Z940⟩,⟨(R Z1814 u100 100),Z6043,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2847 127),Z6768,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4132,Z7838,(R u65 Z225 65)⟩,⟨Z1168,Z5177,Z1168,Z1168⟩,⟨Z2122,(R Z6192 u82 82),Z2122,Z2122⟩,⟨(R u124 (R u116 Z3117 116) 124),Z6944,(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨Z472,Z4428,Z472,Z472⟩,⟨Z1341,(R Z5362 u86 86),Z1341,Z1341⟩,⟨Z2339,Z6436,Z2339,Z2339⟩,⟨(R u127 Z3261 127),Z7117,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z708,(R Z4792 u86 86),Z708,Z708⟩,⟨Z1508,(R Z5734 u112 112),Z1508,Z1508⟩,⟨(R u49 Z2546 49),Z6600,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3575,(R Z7242 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,Z7659,(R u1 Z39 1)⟩,⟨Z973,(R Z5035 u76 76),Z973,Z973⟩,⟨(R u102 Z1905 102),(R Z6084 u44 44),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2921 49),Z6821,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z282 102),Z4210,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1192 24),(R Z5205 u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2155,(R Z6218 u82 82),Z2155,Z2155⟩,⟨Z3177,Z6990,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z550 79),Z4534,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1393,(R Z5405 u86 86),Z1393,Z1393⟩,⟨Z2367,Z6490,Z2367,Z2367⟩,⟨Z3318,Z7143,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z728 15),Z4851,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1542,(R Z5828 u112 112),Z1542,Z1542⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6660,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3637,(R (R Z7286 u44 44) u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4002,(R Z7700 u44 44),(R u1 Z104 1)⟩,⟨Z1046,(R Z5073 u86 86),Z1046,Z1046⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6120,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u124 Z2994 124),Z6873,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4268 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1241 26),Z5265,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2178,Z6290,Z2178,Z2178⟩,⟨Z3216,(R Z7044 u82 82),Z3216,Z3216⟩⟩,⟨⟨Z618,Z4700,Z618,Z618⟩,⟨(R u124 Z1438 124),(R Z5460 u112 112),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6531,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3433,(R Z7182 u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z750 79),(R Z4904 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u24 Z1617 24),Z5867,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2707 49),Z6696,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3668,Z7368,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4060 u76 76) u86 86),(R Z7762 u44 44),(R u36 Z161 36)⟩,⟨Z1086,Z5127,Z1086,Z1086⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6155,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z3062 127),(R Z6906 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4318,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1294 26),(R Z5320 u86 86),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2224,Z6344,Z2224,Z2224⟩,⟨(R u63 Z3241 63),(R Z7077 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z671,Z4753,Z671,Z671⟩,⟨Z1491,(R Z5634 u112 112),Z1491,Z1491⟩,⟨(R u113 Z2526 113),Z6563,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3491,(R Z7221 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z767 15),(R Z4934 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6010 u44 44),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2779 u38 38),Z6737,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3746,(R Z7481 u44 44),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R Z7638 u44 44),(R u65 Z26 65)⟩,⟨Z950,(R (R Z4987 u76 76) u112 112),Z950,Z950⟩,⟨(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),Z6056,(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52)⟩,⟨Z2855,Z6781,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z237 65),Z4148,(R Z7848 u44 44),(R u65 Z237 65)⟩,⟨(R Z1177 u88 88),(R Z5187 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2133,(R Z6198 u82 82),Z2133,Z2133⟩,⟨(R u63 Z3128 63),Z6970,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z492,(R Z4456 u112 112),Z492,Z492⟩,⟨Z1364,(R Z5368 u86 86),Z1364,Z1364⟩,⟨Z2345,Z6452,Z2345,Z2345⟩,⟨(R u63 Z3267 63),Z7122,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z714,(R Z4798 u86 86),Z714,Z714⟩,⟨(R u26 Z1512 26),(R Z5739 u112 112),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2550 49),(R Z6611 u44 44),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3589,(R Z7247 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,Z7674,(R u1 Z43 1)⟩,⟨(R u24 Z981 24),(R Z5044 u76 76),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6096,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2946 113),Z6828,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4232,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1196 24),(R Z5218 u112 112),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2163,(R Z6227 u82 82),Z2163,Z2163⟩,⟨Z3195,(R Z7004 u44 44),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z557 79),Z4542,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1397 26),(R (R Z5412 u86 86) u112 112),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u102 Z2379 102),Z6495,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3325,(R Z7158 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z734 15),(R Z4855 u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1550 u86 86),(R Z5839 u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2635 113),Z6671,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3644,Z7321,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4020,(R Z7723 u44 44),(R u65 Z118 65)⟩,⟨Z1065,(R Z5081 u86 86),Z1065,Z1065⟩,⟨(R u102 Z1969 102),Z6130,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3008,Z6880,Z3008,Z3008⟩⟩,⟨⟨(R u24 Z356 24),(R Z4272 u86 86),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1277,(R Z5294 u112 112),Z1277,Z1277⟩,⟨Z2182,Z6302,Z2182,Z2182⟩,⟨Z3222,(R Z7049 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z622 15),(R Z4720 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1468,(R Z5490 u112 112),Z1468,Z1468⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6538,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3439,(R Z7189 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z754 79),(R Z4914 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1644,(R Z5963 u82 82),Z1644,Z1644⟩,⟨(R u113 Z2732 113),Z6711,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3684,Z7424,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4078 u76 76),(R Z7771 u44 44),(R Z188 u76 76)⟩,⟨(R u24 Z1090 24),Z5137,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2083,Z6166,Z2083,Z2083⟩,⟨(R u124 Z3101 124),(R Z6911 u82 82),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4328,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1298 26),(R Z5326 u86 86),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2240,Z6404,Z2240,Z2240⟩,⟨(R u127 Z3249 127),Z7096,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z690,Z4765,Z690,Z690⟩,⟨Z1495,Z5660,Z1495,Z1495⟩,⟨(R u113 Z2530 113),Z6571,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3500,(R Z7227 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4940 u76 76) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1712,Z6016,Z1712,Z1712⟩,⟨(R u102 Z2793 102),Z6744,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3760,Z7577,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3765,Z7596,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4947 u76 76) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1765,Z6028,Z1765,Z1765⟩,⟨(R u63 Z2815 63),(R Z6752 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4108 u76 76) u112 112),(R Z7790 u44 44),(R (R Z193 u76 76) u100 100)⟩,⟨Z1095,Z5147,Z1095,Z1095⟩,⟨Z2108,(R Z6174 u82 82),Z2108,Z2108⟩,⟨(R u124 Z3109 124),Z6920,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4356 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1303 26),(R Z5347 u86 86),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2300,Z6416,Z2300,Z2300⟩,⟨(R u127 Z3254 127),Z7108,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z695,(R Z4780 u112 112),Z695,Z695⟩,⟨(R u26 Z1501 26),Z5725,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2535 113),(R Z6584 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3524,(R (R Z7233 u44 44) u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R Z7647 u44 44),(R u65 Z31 65)⟩,⟨Z965,(R Z5005 u76 76),Z965,Z965⟩,⟨(R Z1893 u38 38),Z6067,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u116 Z2886 116),Z6807,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R Z269 u38 38),Z4180,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 Z1185 24),(R Z5196 u86 86),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2142,(R Z6204 u82 82),Z2142,Z2142⟩,⟨(R u127 Z3154 127),(R Z6977 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4472,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1375,(R Z5394 u86 86),Z1375,Z1375⟩,⟨Z2352,Z6463,Z2352,Z2352⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7131,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z719,(R Z4809 u112 112),Z719,Z719⟩,⟨(R u26 Z1517 26),Z5746,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2572 113),Z6624,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3614,(R Z7263 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3982,(R Z7681 u44 44),(R u65 Z65 65)⟩,⟨(R u116 Z1005 116),(R (R Z5053 u76 76) u112 112),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u102 Z1957 102),(R Z6103 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2956 113),Z6842,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4244,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1201 24),Z5251,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2170,Z6242,Z2170,Z2170⟩,⟨Z3201,Z7032,Z3201,Z3201⟩⟩,⟨⟨Z582,(R Z4636 u112 112),Z582,Z582⟩,⟨(R u26 Z1406 26),Z5440,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u102 Z2391 102),(R Z6514 u44 44),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3372,(R Z7166 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z743 79),(R Z4885 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5849 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u124 (R u116 Z2684 116) 124),(R Z6682 u44 44),(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩,⟨Z3654,Z7339,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4036 u112 112),(R Z7743 u44 44),(R u65 Z130 65)⟩,⟨Z1075,(R Z5087 u86 86),Z1075,Z1075⟩,⟨(R Z2002 u40 40),Z6140,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6891,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z380,(R Z4296 u86 86),Z380,Z380⟩,⟨(R Z1286 u90 90),(R Z5307 u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2187,Z6320,Z2187,Z2187⟩,⟨Z3227,Z7057,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z648 79),(R Z4736 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1478,Z5591,Z1478,Z1478⟩,⟨(R (R Z2479 u40 40) u44 44),Z6548,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3458,(R (R Z7197 u44 44) u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4921 u76 76) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1656 u88 88),Z5984,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2744 113),(R Z6726 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3716,Z7435,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,Z7622,(R u65 Z19 65)⟩,⟨Z917,(R Z4955 u76 76),Z917,Z917⟩,⟨Z1808,(R Z6035 u82 82),Z1808,Z1808⟩,⟨(R u127 Z2840 127),(R Z6762 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4126 u86 86),(R Z7811 u44 44),(R u1 Z201 1)⟩,⟨Z1142,Z5173,Z1142,Z1142⟩,⟨Z2115,(R Z6186 u82 82),Z2115,Z2115⟩,⟨(R u124 Z3113 124),Z6935,(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨Z459,Z4368,Z459,Z459⟩,⟨(R u26 Z1307 26),(R Z5352 u86 86),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2327,(R Z6432 u44 44),Z2327,Z2327⟩,⟨(R u127 Z3258 127),(R Z7113 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z703,(R Z4786 u86 86),Z703,Z703⟩,⟨(R u26 Z1505 26),Z5731,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2539 113),Z6596,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3550,(R Z7238 u82 82),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R Z7655 u44 44),(R u1 Z36 1)⟩,⟨Z970,(R Z5009 u76 76),Z970,Z970⟩,⟨(R u102 Z1899 102),Z6080,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u116 (R u104 Z2902 104) 116),Z6818,(R u116 (R u104 Z2902 104) 116),(R u116 (R u104 Z2902 104) 116)⟩⟩,⟨⟨(R Z273 u38 38),Z4194,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1189 24),(R Z5202 u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2146,(R (R Z6214 u44 44) u82 82),Z2146,Z2146⟩,⟨(R u127 Z3165 127),Z6982,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4524,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1389,(R Z5400 u86 86),Z1389,Z1389⟩,⟨Z2360,(R Z6474 u44 44),Z2360,Z2360⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7136,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z723,Z4838,Z723,Z723⟩,⟨Z1529,Z5818,Z1529,Z1529⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6656 u44 44),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3620,(R Z7281 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3990,(R Z7692 u44 44),Z88⟩,⟨Z1023,Z5066,Z1023,Z1023⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6110,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u26 Z2984 26),(R Z6858 u44 44),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4262 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1206 24),Z5262,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2175,(R Z6276 u44 44),Z2175,Z2175⟩,⟨Z3212,(R Z7041 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R Z589 u44 44),(R Z4680 u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1425,Z5457,Z1425,Z1425⟩,⟨(R Z2397 u112 112),Z6527,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3380,(R Z7175 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z747 79),Z4897,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5859 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z6687 u44 44),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,⟨Z3663,Z7358,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z158,(R Z4052 u76 76),Z7758,Z158⟩,⟨(R u24 Z1080 24),(R Z5098 u112 112),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u104 Z2010 104),(R Z6150 u44 44),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3056 127),(R Z6901 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4304 u86 86),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u26 Z1291 26),(R Z5315 u86 86),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2217,Z6335,Z2217,Z2217⟩,⟨(R u63 Z3235 63),Z7069,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4748 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1482,Z5605,Z1482,Z1482⟩,⟨(R u49 Z2518 49),Z6555,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3467,(R Z7215 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z764 15),(R Z4926 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6000,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2776 u38 38),Z6733,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3733,Z7451,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,Z7632,(R u65 Z23 65)⟩,⟨Z941,(R Z4963 u76 76),Z941,Z941⟩,⟨(R Z1815 u100 100),Z6044,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2849 127),(R Z6774 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4140,Z7839,(R u65 Z226 65)⟩,⟨Z1171,Z5182,Z1171,Z1171⟩,⟨Z2125,(R Z6194 u82 82),Z2125,Z2125⟩,⟨(R u124 Z3120 124),Z6945,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u26 Z473 26),Z4444,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1343,(R Z5365 u86 86),Z1343,Z1343⟩,⟨Z2342,Z6444,Z2342,Z2342⟩,⟨(R u127 Z3262 127),Z7118,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z709,(R Z4793 u86 86),Z709,Z709⟩,⟨Z1509,Z5735,Z1509,Z1509⟩,⟨(R u49 Z2547 49),Z6607,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3578,(R (R Z7243 u44 44) u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R Z7662 u44 44),(R u1 Z40 1)⟩,⟨(R u24 Z975 24),(R Z5037 u76 76),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u102 Z1906 102),Z6087,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2932 49),(R Z6824 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z284,Z4212,Z284,Z284⟩,⟨(R u24 Z1193 24),(R Z5207 u86 86),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2156,(R Z6219 u82 82),Z2156,Z2156⟩,⟨Z3188,Z6991,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z551 79),Z4536,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1394,(R (R Z5408 u86 86) u112 112),Z1394,Z1394⟩,⟨(R Z2369 u38 38),Z6491,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3320,Z7144,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z730 15),Z4852,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5831,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2632 113),Z6667,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3639,(R Z7289 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4004,Z7701,(R u65 Z115 65)⟩,⟨Z1048,(R Z5075 u86 86),Z1048,Z1048⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6122,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u124 Z3002 124),(R Z6874 u44 44),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4269 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1242 26),Z5267,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2179,Z6291,Z2179,Z2179⟩,⟨Z3218,(R Z7045 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z619 15),Z4708,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5461,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6532,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3434,(R (R Z7183 u44 44) u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4905 u76 76) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u24 Z1623 24),(R Z5870 u112 112),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2719 49),Z6698,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3670,Z7412,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z162,(R Z4062 u76 76),Z7764,Z162⟩,⟨(R u24 Z1087 24),Z5131,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u104 Z2066 104),Z6156,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3063 127),(R Z6907 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4320,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1295 26),(R Z5321 u86 86),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2229,Z6347,Z2229,Z2229⟩,⟨(R u63 Z3244 63),Z7080,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z676,Z4757,Z676,Z676⟩,⟨Z1492,Z5637,Z1492,Z1492⟩,⟨(R u113 Z2527 113),Z6566,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3495,(R (R Z7222 u44 44) u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z768 15),(R Z4936 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6011 u44 44),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 Z2782 102),Z6738,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3756,Z7567,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3831,Z7641,(R u65 Z27 65)⟩,⟨Z951,(R Z4988 u76 76),Z951,Z951⟩,⟨(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),Z6058,(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52)⟩,⟨Z2859,Z6782,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z239 65),Z4164,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),(R Z5189 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2134,(R Z6199 u82 82),Z2134,Z2134⟩,⟨(R u63 Z3140 63),Z6971,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z503,Z4458,Z503,Z503⟩,⟨Z1366,(R (R Z5369 u86 86) u112 112),Z1366,Z1366⟩,⟨Z2347,Z6454,Z2347,Z2347⟩,⟨(R u63 Z3268 63),(R Z7123 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z715,Z4800,Z715,Z715⟩,⟨(R u26 Z1513 26),Z5740,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2551 49),(R Z6612 u44 44),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3593,(R (R Z7252 u44 44) u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,Z7676,(R u1 Z44 1)⟩,⟨(R u24 Z982 24),(R Z5046 u76 76),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6098,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2947 113),(R Z6834 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4236,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u24 Z1197 24),Z5219,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2164,(R Z6228 u82 82),Z2164,Z2164⟩,⟨Z3196,Z7007,Z3196,Z3196⟩⟩,⟨⟨(R Z562 u76 76),Z4544,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1399,(R (R Z5414 u86 86) u112 112),Z1399,Z1399⟩,⟨Z2380,Z6496,Z2380,Z2380⟩,⟨Z3326,Z7159,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z735 15),Z4856,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5843 u112 112),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2636 113),Z6672,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3645,(R Z7327 u44 44),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4024,(R Z7725 u44 44),(R u65 Z126 65)⟩,⟨(R Z1070 u86 86),(R Z5082 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u102 Z1970 102),Z6131,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z3016 u90 90),(R Z6884 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4282 u86 86),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1280,Z5295,Z1280,Z1280⟩,⟨Z2183,Z6304,Z2183,Z2183⟩,⟨Z3223,(R Z7051 u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z634 15),Z4728,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1469,Z5491,Z1469,Z1469⟩,⟨(R (R Z2475 u40 40) u44 44),Z6539,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3451,(R Z7190 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z755 79),(R Z4916 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1645,(R Z5964 u82 82),Z1645,Z1645⟩,⟨(R u113 Z2733 113),Z6712,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3697,(R Z7429 u44 44),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4080 u76 76),(R Z7782 u44 44),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1091 24),Z5141,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2084,Z6168,Z2084,Z2084⟩,⟨(R u124 (R u116 Z3105 116) 124),(R (R Z6912 u44 44) u82 82),(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4348,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1299 26),(R Z5340 u86 86),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2241,Z6408,Z2241,Z2241⟩,⟨(R u127 Z3250 127),Z7097,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z691,(R Z4768 u86 86),Z691,Z691⟩,⟨Z1496,Z5662,Z1496,Z1496⟩,⟨(R u113 Z2531 113),Z6579,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3501,(R Z7228 u82 82),Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4941 u76 76) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1737 u38 38),Z6023,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u102 Z2796 102),Z6747,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3761,(R Z7583 u44 44),Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32401 ok32401)
