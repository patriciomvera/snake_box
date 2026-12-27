import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s32610 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260675) (lf 114361826410556) (lf 57349)) (node (lf 8191210140627507527822) (lf 107214061568046) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489772093634) (lf 1117015860944044076) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 942147) (lf 15838576735) (lf 942147) (lf 942147))) (node (node (lf 5033271307) (lf 3506491) (lf 127557308317776) (lf 5033271307)) (node (lf 90068884532266470469812234) (lf 123156241973344) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535523139655) (lf 9150548944137946316878) (lf 44535523139655) (lf 44535523139655)) (node (lf 15638257865) (lf 8117504218126684389388) (lf 15638257865) (lf 15638257865))) (node (node (lf 10134659219) (lf 3195235) (lf 10134659219) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 8264843990133075312664) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605092925651) (lf 909808494965243924) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315731) (lf 7305793448880598712356) (lf 16846315731) (lf 16846315731))) (node (node (lf 6107389979) (lf 1008913528579162128) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393259) (lf 8265096193911231774748) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029675162) (lf 105015977869372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 8707746001783609655338) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1335435) (lf 3408153) (lf 8117477227315245695044) (lf 1335435)) (node (lf 1008894837687255184) (lf 963872585778118714) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 128107132035271) (lf 1008901981559586862) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990819) (lf 8707529812508821061644) (lf 1990819) (lf 1990819))) (node (node (lf 3020038157) (lf 3260743) (lf 15838642284) (lf 3020038157)) (node (lf 59926403964965) (lf 7822122127965194256400) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125265038) (lf 1117009263874408532) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906726091) (lf 7748515297854340235284) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321931657363) (lf 3482023) (lf 86321931657363) (lf 86321931657363)) (node (lf 103366442385556) (lf 8264961083723387158552) (lf 103366442385556) (lf 103366442385556)) (node (lf 51132995624981) (lf 891802892548751396) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 114360215797796) (lf 8121147447) (lf 8121147447))) (node (node (lf 51131384569877) (lf 1008913529116033048) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107741) (lf 981880382318559276) (lf 8389107741) (lf 8389107741)) (node (lf 68725987057693) (lf 1062957271447494724) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606910172) (lf 101167015591986) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 10000375941) (lf 3178789) (lf 8707908145663846449220) (lf 10000375941)) (node (lf 1368103) (lf 954876383787122766) (lf 1368103) (lf 1368103)) (node (lf 120410416439435) (lf 1008906379606097974) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906676933) (lf 93467883945996) (lf 15906676933) (lf 15906676933))) (node (node (lf 3154239495) (lf 3457359) (lf 3154239495) (lf 3154239495)) (node (lf 3154436111) (lf 8264925050528321617936) (lf 3154436111) (lf 3154436111)) (node (lf 7584096337) (lf 129755190755423) (lf 7584096337) (lf 7584096337)) (node (lf 138554371817700) (lf 129752305074196) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1677910035) (lf 3219847) (lf 1677910035) (lf 1677910035)) (node (lf 9076653869361651925158) (lf 9150593950447406153752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117112082825364) (lf 860290894329774122) (lf 117112082825364) (lf 117112082825364)) (node (lf 66528440393833) (lf 8560136018197622521894) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 103914386137229) (lf 1008895937198424092) (lf 103914386137229) (lf 103914386137229)) (node (lf 581699) (lf 954865381221548076) (lf 581699) (lf 581699)) (node (lf 1008927827197329564) (lf 1044946171204460618) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105591) (lf 8560172056890246201400) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355901063) (lf 3178801) (lf 7748569370736682729546) (lf 13355901063)) (node (lf 1368229) (lf 1117009268907638868) (lf 1368229) (lf 1368229)) (node (lf 6241738765) (lf 8043744296414825070664) (lf 6241738765) (lf 6241738765)) (node (lf 16577781959) (lf 107761535320076) (lf 16577781959) (lf 16577781959))) (node (node (lf 10035389081661512728588) (lf 3539287) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 925741) (lf 954842293356625936) (lf 925741) (lf 925741)) (node (lf 1008921229322158224) (lf 990896930777956364) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1076488969238724782) (lf 6936804524210208047140) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 31337759301653) (lf 13087146019) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515673) (lf 9150404801462079504412) (lf 1515673) (lf 1515673)) (node (lf 51133398278219) (lf 936849883938816056) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754200363192) (lf 129753513033766) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 778267) (lf 119859854393388) (lf 778267) (lf 778267)) (node (lf 56630151028807) (lf 1135020364117164076) (lf 56630151028807) (lf 56630151028807)) (node (lf 12986944728738600452128) (lf 14093639762) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658067569) (lf 127555697705016) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 155655) (lf 3326211) (lf 120958896275516) (lf 155655)) (node (lf 6509830173) (lf 927841589735833654) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489704943750) (lf 1135043453861691436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925349) (lf 1826932) (lf 1925349) (lf 1925349))) (node (node (lf 10403029131) (lf 3408193) (lf 8707908152260916215888) (lf 10403029131)) (node (lf 129205167022219) (lf 1135030264486920288) (lf 129205167022219) (lf 129205167022219)) (node (lf 100949364644900102929432590) (lf 9298140911126400680014) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1117020816129425608) (lf 115458116829196) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 12013723795) (lf 3178857) (lf 12013723795) (lf 12013723795)) (node (lf 12685041829) (lf 819738698689380376) (lf 12685041829) (lf 12685041829)) (node (lf 133605361377491) (lf 945837291984273428) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867123) (lf 8117450188125295378468) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14698127515) (lf 1135014318145765392) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 963856089681149980) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555817045) (lf 936856487451033668) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926889558125) (lf 7674755355251759988778) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 7158066364012550996100) (lf 3522841) (lf 8117504248913009967172) (lf 7158066364012550996100)) (node (lf 417827) (lf 107214866874426) (lf 417827) (lf 417827)) (node (lf 14027399365) (lf 837769593765707830) (lf 14027399365) (lf 14027399365)) (node (lf 7852597349) (lf 7305649320498383061004) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321394720907) (lf 3424585) (lf 86321394720907) (lf 86321394720907)) (node (lf 4094009381) (lf 819734300642869264) (lf 4094009381) (lf 4094009381)) (node (lf 6510223439) (lf 1008923971792142422) (lf 6510223439) (lf 6510223439)) (node (lf 16846250187) (lf 882786898610257940) (lf 16846250187) (lf 16846250187))) (node (node (lf 14295408787) (lf 3277173) (lf 14295408787) (lf 14295408787)) (node (lf 65424633258023) (lf 7600959361861928157208) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327672045637) (lf 12819136548) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986667575) (lf 115459727441956) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736280076) (lf 1135014318682636312) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021021) (lf 1135002771930857516) (lf 139100906021021) (lf 139100906021021)) (node (lf 8389369885) (lf 14966898758) (lf 8389369885) (lf 8389369885)) (node (lf 1139548160517701820) (lf 8707755013380910923826) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13221666949) (lf 3309861) (lf 8117477228414757322822) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 1008919577168183374) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 981897982089117834) (lf 9298276005921082507318) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1892455) (lf 7231952416195958210572) (lf 1892455) (lf 1892455))) (node (node (lf 9731956871) (lf 3244369) (lf 9731956871) (lf 9731956871)) (node (lf 131403384971407) (lf 9150404794865009737744) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750363153) (lf 860285394758287372) (lf 53331750363153) (lf 53331750363153)) (node (lf 138554371817700) (lf 8707908119275567382548) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5838921751) (lf 3506557) (lf 5838921751) (lf 5838921751)) (node (lf 1515577) (lf 819740897712635932) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672278) (lf 12819185706) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259515496) (lf 107763280150566) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 6936696433977169445004) (lf 1135014318951071772) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630403) (lf 927851479636181036) (lf 1630403) (lf 1630403)) (node (lf 1135030266232471708) (lf 945870283775557712) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2056439) (lf 8560181064089500958776) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1253511) (lf 3195187) (lf 8707800062571324244042) (lf 1253511)) (node (lf 1908903) (lf 1008923977362178134) (lf 1908903) (lf 1908903)) (node (lf 5436383245) (lf 981894677446475848) (lf 5436383245) (lf 5436383245)) (node (lf 66528037642343) (lf 7453376395475658784780) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10805715085) (lf 3473755) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 963849492611383312) (lf 1466419) (lf 1466419)) (node (lf 63227757764691) (lf 105012756643852) (lf 63227757764691) (lf 63227757764691)) (node (lf 7584194641) (lf 101166076067876) (lf 7584194641) (lf 7584194641))) (node (node (lf 1261038683667218452) (lf 89619861700624) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1531963) (lf 7822257242551085383708) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 14966784056) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615675) (lf 7231952432688632627242) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319067) (lf 10939662380) (lf 1319067) (lf 1319067)) (node (lf 56629748359175) (lf 1117009263874179116) (lf 56629748359175) (lf 56629748359175)) (node (lf 123709890896033) (lf 1044950569250971730) (lf 123709890896033) (lf 123709890896033)) (node (lf 8658034785) (lf 8707908139066776682552) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1138821) (lf 3440913) (lf 8707854098070271393852) (lf 1138821)) (node (lf 270353) (lf 981891933365026870) (lf 270353) (lf 270353)) (node (lf 57729796874311) (lf 837765195719196718) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925351) (lf 127556167565416) (lf 1925351) (lf 1925351))) (node (node (lf 13624270987) (lf 3547567) (lf 14093811794) (lf 13624270987)) (node (lf 1053944578863022218) (lf 1135043458626453624) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405666967751) (lf 1117005965339525198) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315742763) (lf 129751768203276) (lf 7315742763) (lf 7315742763))) (node (node (lf 14161436819) (lf 3342697) (lf 14161436819) (lf 14161436819)) (node (lf 12685090965) (lf 963853888912719896) (lf 12685090965) (lf 12685090965)) (node (lf 8929206034056162730178) (lf 1062954525352886292) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867093) (lf 108862657576996) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14698111115) (lf 107212584615960) (lf 14698111115) (lf 14698111115)) (node (lf 1548349) (lf 1008892085954936860) (lf 1548349) (lf 1548349)) (node (lf 6241869909) (lf 945863680263340100) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672658288700) (lf 8560226092389193351210) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630618117) (lf 3490077) (lf 8117513256112264724548) (lf 4630618117)) (node (lf 1466531) (lf 963880284506996808) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 900819988549009462) (lf 1663051) (lf 1663051)) (node (lf 7315693637) (lf 8560027917512914272268) (lf 7315693637) (lf 7315693637))) (node (node (lf 79174300680324) (lf 3244363) (lf 79174300680324) (lf 79174300680324)) (node (lf 7315365933) (lf 954842291477250064) (lf 7315365933) (lf 7315365933)) (node (lf 62127843434569) (lf 9298276023513268551766) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941613) (lf 114359142055956) (lf 1941613) (lf 1941613))) (node (node (lf 10268876933) (lf 3375481) (lf 10268876933) (lf 10268876933)) (node (lf 11437512781245968597014) (lf 8265069170114444247064) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 12544308438262509879316) (lf 1044925280483532836) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130743) (lf 11006804004) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506572230805) (lf 878304192388087836) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564855) (lf 954863182198259756) (lf 1564855) (lf 1564855)) (node (lf 139103053766869) (lf 936859779543466058) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056863) (lf 127555295051826) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4765048839) (lf 3227943) (lf 115462009143366) (lf 4765048839)) (node (lf 12282355879) (lf 1117005970372755534) (lf 12282355879) (lf 12282355879)) (node (lf 5436432453) (lf 7896134315027861192776) (lf 5436432453) (lf 5436432453)) (node (lf 7047274535) (lf 8117396131735627300876) (lf 7047274535) (lf 7047274535))) (node (node (lf 13892706443) (lf 3277139) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176664227982) (lf 7822347307946563190800) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123709085573321) (lf 882782499154460684) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584210991) (lf 6789167521225479897124) (lf 7584210991) (lf 7584210991))) (node (node (lf 14429659287) (lf 3408255) (lf 14429659287) (lf 14429659287)) (node (lf 8120639513) (lf 954848888547016732) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164759) (lf 105014769909802) (lf 135804116164759) (lf 135804116164759)) (node (lf 13872528070710125199416) (lf 7748542329347709157414) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 8117414155484147122316) (lf 109955994976291) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5704851525) (lf 109958679560236) (lf 5704851525) (lf 5704851525)) (node (lf 778327) (lf 14966980688) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 8707773031077955321912) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1253509) (lf 3326259) (lf 120959835799626) (lf 1253509)) (node (lf 127555698213028) (lf 117660831318102) (lf 127555698213028) (lf 127555698213028)) (node (lf 7315628101) (lf 1117002666804641864) (lf 7315628101) (lf 7315628101)) (node (lf 66527500738633) (lf 8707754992490189996044) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 936836693155233932) (lf 3375457) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 11289920815357025861650) (lf 981863891120898064) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 63227623530515) (lf 860285395295158292) (lf 63227623530515) (lf 63227623530515)) (node (lf 8255348851) (lf 7231970443788607258660) (lf 8255348851) (lf 8255348851))) (node (node (lf 12416393367) (lf 900827137522073616) (lf 12416393367) (lf 12416393367)) (node (lf 67623924949035) (lf 7600959364060951412764) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357961242) (lf 105015709433912) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 8707691958588081111082) (lf 16980599027) (lf 16980599027))) (node (node (lf 1826977) (lf 136352529055788) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768226848834) (lf 117655261069356) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9445746397716005126304) (lf 115461539659858) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1056865) (lf 107764756545596) (lf 1056865) (lf 1056865))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 108864805060676) (lf 1138823)) (node (lf 10805813393) (lf 107214598438966) (lf 10805813393) (lf 10805813393)) (node (lf 1477237857751474244) (lf 954858786031042606) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 1990891) (lf 6789068428839538032652) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 129757136912476) (lf 7453250302387237781643)) (node (lf 3020251149) (lf 6715299469142098378768) (lf 3020251149) (lf 3020251149)) (node (lf 131405532717199) (lf 9298122900026426048596) (lf 131405532717199) (lf 131405532717199)) (node (lf 8255266859) (lf 101165002326036) (lf 8255266859) (lf 8255266859))) (node (node (lf 46731190542357) (lf 3285391) (lf 46731190542357) (lf 46731190542357)) (node (lf 103366442500260) (lf 1134990677302935576) (lf 103366442500260) (lf 103366442500260)) (node (lf 8929206034056095482002) (lf 860288694903832612) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936101522781798484) (lf 8117477209723059650596) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 15944730714125) (lf 900827138058944536) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064438813) (lf 900815587817930796) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057749) (lf 990899676537126980) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180221) (lf 120957688315946) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1155205) (lf 3440927) (lf 129755526299716) (lf 1155205)) (node (lf 1315106069256880132) (lf 109962102440008) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6107521035) (lf 954863184077553718) (lf 6107521035) (lf 6107521035)) (node (lf 6778560549) (lf 91268860657676) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 3391821) (lf 1171471) (lf 1171471)) (node (lf 59926403915789) (lf 79172353753104) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843434513) (lf 1135030259722092640) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389533805) (lf 8117513229723985657876) (lf 8389533805) (lf 8389533805))) (node (node (lf 14295474325) (lf 3473785) (lf 14295474325) (lf 14295474325)) (node (lf 135801968418983) (lf 9150539907251877609496) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330671253) (lf 12819152934) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 7674611237864660615206) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914654638229) (lf 954870333855924252) (lf 103914654638229) (lf 103914654638229)) (node (lf 1056825) (lf 1116992771199516716) (lf 1056825) (lf 1056825)) (node (lf 123709890928797) (lf 13556768842) (lf 123709890928797) (lf 123709890928797)) (node (lf 974959) (lf 7305793459875714990136) (lf 974959) (lf 974959)))) (node (node (node (lf 1630343) (lf 3244331) (lf 129755660517446) (lf 1630343)) (node (lf 15503646887) (lf 1008922877850550356) (lf 15503646887) (lf 15503646887)) (node (lf 6241738821) (lf 9150512912042392404040) (lf 6241738821) (lf 6241738821)) (node (lf 16577798375) (lf 103363488743436) (lf 16577798375) (lf 16577798375))) (node (node (lf 7600842263877932630150) (lf 3408215) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 385041) (lf 927820695592353808) (lf 385041) (lf 385041)) (node (lf 123159329751240) (lf 945832893937762316) (lf 123159329751240) (lf 123159329751240)) (node (lf 16040943791) (lf 7674611236765148987428) (lf 16040943791) (lf 16040943791))) (node (node (lf 14429642887) (lf 3539327) (lf 14429642887) (lf 14429642887)) (node (lf 16711622839) (lf 1116978477548273692) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568553951382) (lf 882810542673657912) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315186360) (lf 936839989743452198) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 270351) (lf 113262784528428) (lf 270351) (lf 270351)) (node (lf 1026930679425286276) (lf 963883575726948396) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1827031) (lf 1062963868517261392) (lf 1827031) (lf 1827031)) (node (lf 1958079) (lf 8707800052675719594040) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1646745) (lf 3522871) (lf 8707908148962381332554) (lf 1646745)) (node (lf 32438747488267) (lf 119857707090010) (lf 32438747488267) (lf 32438747488267)) (node (lf 12249124504285802479684) (lf 8265096221399022469198) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 13282196222757368004680) (lf 8117477196528920117260) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5570224147) (lf 3490145) (lf 5570224147) (lf 5570224147)) (node (lf 12550824083) (lf 1134986279256981520) (lf 12550824083) (lf 12550824083)) (node (lf 102158438002440724053245970) (lf 882786897200971796) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332403) (lf 103365099356196) (lf 8255332403) (lf 8255332403))) (node (node (lf 828750302635278484) (lf 954870333050617872) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11585104750433446281242) (lf 8265069172313467502620) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 121510733373595) (lf 12819333180) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 8560136020396645777450) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237135) (lf 963877534318641198) (lf 1237135) (lf 1237135)) (node (lf 118211393167559) (lf 119854284357676) (lf 118211393167559) (lf 118211393167559)) (node (lf 942181) (lf 15570821224) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 108864268189756) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 8560226102284798001212) (lf 90117)) (node (lf 2214830105) (lf 1116999921649516590) (lf 2214830105) (lf 2214830105)) (node (lf 7896134315035445444742) (lf 1135030259721961516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 942115) (lf 15839518828) (lf 942115) (lf 942115))) (node (node (lf 2885804043) (lf 3522875) (lf 129756331606096) (lf 2885804043)) (node (lf 102816082649227) (lf 123158389456992) (lf 102816082649227) (lf 102816082649227)) (node (lf 61028331806791) (lf 9298122896727891165262) (lf 61028331806791) (lf 61028331806791)) (node (lf 16712016101) (lf 8560226075896518934540) (lf 16712016101) (lf 16712016101))) (node (node (lf 10403094675) (lf 3260771) (lf 10403094675) (lf 10403094675)) (node (lf 12685090995) (lf 702645112269930520) (lf 12685090995) (lf 12685090995)) (node (lf 118211795902611) (lf 936853735786283028) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315699) (lf 7453367401470543560740) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537361555) (lf 89619862257680) (lf 10537361555) (lf 10537361555)) (node (lf 102816351084699) (lf 9150539909450900865052) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029609626) (lf 891820491177246788) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 7674737340853250474026) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597579) (lf 3424537) (lf 8560199085085080240196) (lf 1597579)) (node (lf 303139) (lf 1008908582051905594) (lf 303139) (lf 303139)) (node (lf 14027399367) (lf 1116988373153480750) (lf 14027399367) (lf 14027399367)) (node (lf 8929278100447367282850) (lf 6272631652368769122316) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1946263557) (lf 3293511) (lf 1062970466124005468) (lf 1946263557)) (node (lf 33538124898317) (lf 7895909104260166680592) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092016033906830) (lf 1135023662652325972) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906726059) (lf 107762072190996) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268876947) (lf 3506545) (lf 10268876947) (lf 10268876947)) (node (lf 1499191) (lf 819738702581776408) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 909817291058266148) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896983) (lf 8560226089090658467876) (lf 7986896983) (lf 7986896983))) (node (node (lf 51131384569869) (lf 89620399128600) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570745373) (lf 1008901980485435436) (lf 68723570745373) (lf 68723570745373)) (node (lf 8389369941) (lf 107764958265412) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609606910140) (lf 103366038880306) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 11074117765) (lf 3195173) (lf 7674755370644922777670) (lf 11074117765)) (node (lf 30239724199943) (lf 963883580894396494) (lf 30239724199943) (lf 30239724199943)) (node (lf 129206509461643) (lf 9150593966940080570422) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906676901) (lf 8560054939110678544396) (lf 15906676901) (lf 15906676901))) (node (node (lf 5301723143) (lf 3490127) (lf 5301723143) (lf 5301723143)) (node (lf 11142328842320922066958) (lf 783705507516235792) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6510223377) (lf 860268902083624972) (lf 6510223377) (lf 6510223377)) (node (lf 138554371817700) (lf 9933062164) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1677910023) (lf 3375485) (lf 1677910023) (lf 1677910023)) (node (lf 9076653869361651925142) (lf 1116976278525575192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990909030104334484) (lf 882810541734133802) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528440393785) (lf 7305793449980110340134) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 121506572181645) (lf 1008913529384468508) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 1008908577555300396) (lf 614467) (lf 614467)) (node (lf 9298167940976811344028) (lf 1062960575552520266) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105583) (lf 8707746009480191049784) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13356032135) (lf 3211569) (lf 114362765934666) (lf 13356032135)) (node (lf 15637733541) (lf 1135023667417153620) (lf 15637733541) (lf 15637733541)) (node (lf 7315480589) (lf 8265105225299742343240) (lf 7315480589) (lf 7315480589)) (node (lf 16577781927) (lf 8117450174931155845132) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956877) (lf 3359067) (lf 9731956877) (lf 9731956877)) (node (lf 7583670289) (lf 9150539902853831098384) (lf 7583670289) (lf 7583670289)) (node (lf 123159329702032) (lf 1044912086343999500) (lf 123159329702032) (lf 123159329702032)) (node (lf 7584211049) (lf 7231952429390097743908) (lf 7584211049) (lf 7584211049))) (node (node (lf 10330428900450345598996) (lf 878285499884830736) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2039993) (lf 9297978754052024352796) (lf 2039993) (lf 2039993)) (node (lf 67626206978123) (lf 945860937456959544) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 11141021734) (lf 2056315) (lf 2056315))) (node (node (lf 188431) (lf 123156241842220) (lf 188431) (lf 188431)) (node (lf 43435608825863) (lf 963886874261880876) (lf 43435608825863) (lf 43435608825863)) (node (lf 12987084341976450695200) (lf 14966997074) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067553) (lf 129754720993336) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 127555966140476) (lf 155659)) (node (lf 2214797329) (lf 927848737836482614) (lf 2214797329) (lf 2214797329)) (node (lf 1646665) (lf 7822239238048180518958) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 1044956066809110620) (lf 1990885) (lf 1990885))) (node (node (lf 11476770955) (lf 3440961) (lf 120960372670546) (lf 11476770955)) (node (lf 837765199679471754) (lf 136350381572208) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912858300615) (lf 1008919573745631310) (lf 114912858300615) (lf 114912858300615)) (node (lf 1925227) (lf 8117513225325939146764) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 3211625) (lf 14161207443) (lf 14161207443)) (node (lf 12685041813) (lf 900803493190008856) (lf 12685041813) (lf 12685041813)) (node (lf 120410953375891) (lf 12819005460) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306159701) (lf 8560172045895129923620) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12550627475) (lf 878287699444989976) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 9298122869240100470812) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321755) (lf 936856481008582724) (lf 6510321755) (lf 6510321755)) (node (lf 68727329366109) (lf 7748542331546732412970) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1089541) (lf 3375389) (lf 8560226106682844512324) (lf 1089541)) (node (lf 1351843) (lf 1116999922454822970) (lf 1351843) (lf 1351843)) (node (lf 15638012101) (lf 9297996782744185028662) (lf 15638012101) (lf 15638012101)) (node (lf 7047258181) (lf 7453223273088327909388) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321394720901) (lf 3457353) (lf 86321394720901) (lf 86321394720901)) (node (lf 3020201997) (lf 837748699420786704) (lf 3020201997) (lf 3020201997)) (node (lf 7583965263) (lf 9298167937122211463254) (lf 7583965263) (lf 7583965263)) (node (lf 16846250155) (lf 108861583835156) (lf 16846250155) (lf 16846250155))) (node (node (lf 86321931657349) (lf 3309941) (lf 86321931657349) (lf 86321931657349)) (node (lf 11437233557518980268054) (lf 8265042148516679974936) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 51132995510293) (lf 11006631972) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130803) (lf 120957285662756) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663780156267462668) (lf 107212853051420) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091037) (lf 837769590141796396) (lf 16980091037) (lf 16980091037)) (node (lf 123709890978005) (lf 1004423676470984774) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153060608667254972) (lf 7748569357542543196210) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 13221798021) (lf 3326245) (lf 114362497499206) (lf 13221798021)) (node (lf 10847144912193109418018) (lf 1008919579315667022) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1053955576127045770) (lf 9150539925943575281722) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449944167) (lf 7453313345080875483148) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745239183) (lf 3342673) (lf 11745239183) (lf 11745239183)) (node (lf 855780147877691534) (lf 8043681215233716191248) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843385361) (lf 860288693293219852) (lf 62127843385361) (lf 62127843385361)) (node (lf 16913375460) (lf 7674593222366639472676) (lf 16913375460) (lf 16913375460))) (node (node (lf 10268893331) (lf 3539325) (lf 10268893331) (lf 10268893331)) (node (lf 3825655833) (lf 837755296490553372) (lf 3825655833) (lf 3825655833)) (node (lf 12618104422856248573974) (lf 11409285162) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259515448) (lf 8560172046994641551398) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8117288054694580748428) (lf 95668450738220) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663171) (lf 954873077803057196) (lf 1663171) (lf 1663171)) (node (lf 1826911) (lf 945870277333106768) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 7674755362948341383224) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1646727) (lf 3227955) (lf 115462277578826) (lf 1646727)) (node (lf 1515685) (lf 117655261069347) (lf 1515685) (lf 1515685)) (node (lf 7315628113) (lf 9150566955237920948296) (lf 7315628113) (lf 7315628113)) (node (lf 62129454243913) (lf 7674737324360576057356) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14026940557) (lf 3490139) (lf 14026940557) (lf 14026940557)) (node (lf 32439284424723) (lf 9150548910053085855760) (lf 32439284424723) (lf 32439284424723)) (node (lf 47834460741651) (lf 738671709124853780) (lf 47834460741651) (lf 47834460741651)) (node (lf 7584161873) (lf 8560118002699601379364) (lf 7584161873) (lf 7584161873))) (node (node (lf 1261038684137005078) (lf 107212047745040) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 33539064487979) (lf 8264979100320919928860) (lf 33539064487979) (lf 33539064487979)) (node (lf 67626072629275) (lf 990896933730746424) (lf 67626072629275) (lf 67626072629275)) (node (lf 8255332443) (lf 7674674290458467172394) (lf 8255332443) (lf 8255332443))) (node (node (lf 1319063) (lf 7516741676) (lf 1319063) (lf 1319063)) (node (lf 56630687948871) (lf 1135023662652096556) (lf 56630687948871) (lf 56630687948871)) (node (lf 1153045214564942032) (lf 1062964973599031378) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1056889) (lf 1062950674914705464) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 8707908141265799938108) (lf 1204357)) (node (lf 6509830161) (lf 1008906383028650038) (lf 6509830161) (lf 6509830161)) (node (lf 57729796874309) (lf 9297996778346138517550) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 129755190820972) (lf 1990887) (lf 1990887))) (node (node (lf 11476885643) (lf 3178821) (lf 990907374527807570) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 5756068777307456864272) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405666967695) (lf 1135020364117442638) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449960523) (lf 9396191244) (lf 7449960523) (lf 7449960523))) (node (node (lf 7748434236364146507923) (lf 3178861) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416491669) (lf 1008889885857513496) (lf 12416491669) (lf 12416491669)) (node (lf 8043744303020015894674) (lf 1062930883168428052) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727329300565) (lf 8707755005684329529380) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14698373275) (lf 878297595049787416) (lf 14698373275) (lf 14698373275)) (node (lf 4094124077) (lf 1116978477548830748) (lf 4094124077) (lf 4094124077)) (node (lf 6241869853) (lf 13154902084) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672121417788) (lf 8707800044979138199594) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2483200005) (lf 3522845) (lf 945863681672626244) (lf 2483200005)) (node (lf 1351717) (lf 981894680869027912) (lf 1351717) (lf 1351717)) (node (lf 6107553867) (lf 8043708257722201391158) (lf 6107553867) (lf 6107553867)) (node (lf 7315693605) (lf 8707601870102859120652) (lf 7315693605) (lf 7315693605))) (node (node (lf 85771571798154) (lf 3260747) (lf 85771571798154) (lf 85771571798154)) (node (lf 7315234829) (lf 963849490866208784) (lf 7315234829) (lf 7315234829)) (node (lf 44535523123217) (lf 1008926170815397978) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584194667) (lf 8560226080294565445652) (lf 7584194667) (lf 7584194667))) (node (node (lf 117108257235077) (lf 3408249) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512780695877238806) (lf 927825093638864920) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510330785989) (lf 1062954526426628132) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880279) (lf 8707854084876131860516) (lf 16577880279) (lf 16577880279))) (node (node (lf 103914386186381) (lf 927831143905607708) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564847) (lf 963870381587218476) (lf 1564847) (lf 1564847)) (node (lf 121510733455517) (lf 945866985240674378) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007735) (lf 11946328114) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1171591) (lf 3309863) (lf 8707809067571555745862) (lf 1171591)) (node (lf 11745419399) (lf 1135020368882270286) (lf 11745419399) (lf 11745419399)) (node (lf 6241787979) (lf 8043708267617806041160) (lf 6241787979) (lf 6241787979)) (node (lf 7986798631) (lf 8560117989505461846028) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222791) (lf 3342675) (lf 11745222791) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 7896134284241535614992) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858284177) (lf 909832137485139980) (lf 114912858284177) (lf 114912858284177)) (node (lf 7449960495) (lf 6936741473815424745508) (lf 7449960495) (lf 7449960495))) (node (node (lf 12282159251) (lf 3441023) (lf 12282159251) (lf 12282159251)) (node (lf 1405189058262908952) (lf 963856087935975452) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 135804116066455) (lf 12819251250) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775456441) (lf 114360350015526) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8117414157133615890572) (lf 109962102112300) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 97926681115941660810297348) (lf 1117002666804314156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778319) (lf 990906273606893648) (lf 778319) (lf 778319)) (node (lf 2023647) (lf 114361557975096) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1646725) (lf 3359031) (lf 127556905664586) (lf 1646725)) (node (lf 1400875) (lf 1117010368419266646) (lf 1400875) (lf 1400875)) (node (lf 6241689613) (lf 1135017065582559304) (lf 6241689613) (lf 6241689613)) (node (lf 66528037642313) (lf 7674755338759085572108) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1204243) (lf 3408225) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 1008885488885170192) (lf 12550856883) (lf 12550856883)) (node (lf 63228026216531) (lf 860288693830090772) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679251) (lf 7305757420083579682852) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805780629) (lf 927831143100301328) (lf 10805780629) (lf 10805780629)) (node (lf 67623924949019) (lf 8265042150715703230492) (lf 67623924949019) (lf 67623924949019)) (node (lf 104576584825608357357895706) (lf 882810542942093372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 7231970447087142141994) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269911) (lf 138551552344108) (lf 1269911) (lf 1269911)) (node (lf 98530627489893313900199942) (lf 1117010363385823276) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153045214564843680) (lf 14765514844) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17249050873) (lf 8560172059089269456956) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 8560181070686570725444) (lf 1204359)) (node (lf 15100813469) (lf 1116999922186387510) (lf 15100813469) (lf 15100813469)) (node (lf 114912455614661) (lf 8265105211006091182126) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925315) (lf 7231790286609372577804) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3162439) (lf 14764900444) (lf 1155085)) (node (lf 7315234859) (lf 684626315713904656) (lf 7315234859) (lf 7315234859)) (node (lf 8781650092566125297862) (lf 8265123246295321624660) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7181262891) (lf 8707691946493453205524) (lf 7181262891) (lf 7181262891))) (node (node (lf 10182981044251920580612) (lf 3375473) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103366442500244) (lf 783709905562746904) (lf 103366442500244) (lf 103366442500244)) (node (lf 1744981) (lf 828752497765449764) (lf 1744981) (lf 1744981)) (node (lf 13724936103172250566740) (lf 8560199067492894195748) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 18143888187405) (lf 927848735823216664) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860061) (lf 927837185984806956) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555767837) (lf 1044942878508122180) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224653533) (lf 127554758180906) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1220741) (lf 3473695) (lf 13154287684) (lf 1220741)) (node (lf 10773348923200854310916) (lf 109964249923656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979607051) (lf 9150539923744552026166) (lf 58829979607051) (lf 58829979607051)) (node (lf 15906709733) (lf 8560036924712169029644) (lf 15906709733) (lf 15906709733))) (node (node (lf 3154255887) (lf 3359055) (lf 3154255887) (lf 3154255887)) (node (lf 1433647) (lf 1116971880478507024) (lf 1433647) (lf 1433647)) (node (lf 6510223433) (lf 1135043453861691504) (lf 6510223433) (lf 6510223433)) (node (lf 7584194605) (lf 945837293393559572) (lf 7584194605) (lf 7584194605))) (node (node (lf 14295408773) (lf 3506553) (lf 14295408773) (lf 14295408773)) (node (lf 135801968418967) (lf 963853890657894424) (lf 135801968418967) (lf 135801968418967)) (node (lf 120960574963908) (lf 14966636582) (lf 120960574963908) (lf 120960574963908)) (node (lf 16577650871) (lf 7674674288259443916838) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506840682645) (lf 963859940924637212) (lf 121506840682645) (lf 121506840682645)) (node (lf 1441222253529727008) (lf 1135007169977434156) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 139103322218653) (lf 14966931530) (lf 139103322218653) (lf 139103322218653)) (node (lf 974943) (lf 7453367412465659838520) (lf 974943) (lf 974943)))) (node (node (node (lf 11208351879) (lf 3326251) (lf 13288505414) (lf 11208351879)) (node (lf 100617059360903) (lf 116555749425187) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315480645) (lf 9298086864632337252424) (lf 7315480645) (lf 7315480645)) (node (lf 15638257863) (lf 7453367388276404027404) (lf 15638257863) (lf 15638257863))) (node (node (lf 1187857) (lf 3424599) (lf 1187857) (lf 1187857)) (node (lf 925743) (lf 9150512881256066826256) (lf 925743) (lf 925743)) (node (lf 1008921229322158224) (lf 12818939916) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16040911055) (lf 93469494558756) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429905047) (lf 107212584542232) (lf 14429905047) (lf 14429905047)) (node (lf 12416639129) (lf 783712104586002460) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553853078) (lf 891817741928415288) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140754200477880) (lf 115459861659686) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 778273) (lf 116561319460908) (lf 778273) (lf 778273)) (node (lf 1026937276495052932) (lf 1008919572671741996) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1827023) (lf 1062972121565462608) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 936849885348102200) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 900803498022584452) (lf 3277113) (lf 115462680232016) (lf 900803498022584452)) (node (lf 90067113590792198824411146) (lf 119859854573658) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249052440094292082700) (lf 954876378217087054) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 13282196226605860028488) (lf 8560199054298754662412) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 3422773267) (lf 3514795) (lf 3422773267) (lf 3422773267)) (node (lf 16308986035) (lf 702645107706527768) (lf 16308986035) (lf 16308986035)) (node (lf 102158438020455122562727954) (lf 891817739512496148) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7718199347) (lf 8560136017098110894116) (lf 7718199347) (lf 7718199347))) (node (node (lf 1269787) (lf 963877532305375248) (lf 1269787) (lf 1269787)) (node (lf 11585104750433446215706) (lf 927827292662120476) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 120410684874907) (lf 12617244732) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 8707709972986590625834) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564823) (lf 981891932828155950) (lf 1564823) (lf 1564823)) (node (lf 127007486189767) (lf 1117012562409111596) (lf 127007486189767) (lf 127007486189767)) (node (lf 876647) (lf 15570108511) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 8560181066288524214332) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 8707800054874742849596) (lf 155653)) (node (lf 2214830097) (lf 1135014320159031342) (lf 2214830097) (lf 2214830097)) (node (lf 8486430125394151096454) (lf 136347495825452) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 106994141370981130044981282) (lf 1564788) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5033517067) (lf 3350935) (lf 13959594064) (lf 5033517067)) (node (lf 129205167055019) (lf 1117015863829921888) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644900102929465414) (lf 981897975981359182) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15638241481) (lf 8707800028486463782924) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013707411) (lf 3309923) (lf 12013707411) (lf 12013707411)) (node (lf 12416606373) (lf 9150287705672744402968) (lf 12416606373) (lf 12416606373)) (node (lf 133605361361107) (lf 936830092729516052) (lf 133605361361107) (lf 133605361361107)) (node (lf 16309182643) (lf 7674728330355460833316) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537361547) (lf 107212048302096) (lf 10537361547) (lf 10537361547)) (node (lf 138001260109995) (lf 9298113862040845713436) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956382669815962) (lf 909834889686761540) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 108863060230186) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1335443) (lf 3473689) (lf 8707773037675025088580) (lf 1335443)) (node (lf 319523) (lf 1008913531397734458) (lf 319523) (lf 319523)) (node (lf 15638012103) (lf 1135002771931398190) (lf 15638012103) (lf 15638012103)) (node (lf 1876069) (lf 6789140486433576091660) (lf 1876069) (lf 1876069))) (node (node (lf 3020136461) (lf 3342663) (lf 3020136461) (lf 3020136461)) (node (lf 59927477723179) (lf 702640714223419408) (lf 59927477723179) (lf 59927477723179)) (node (lf 1712209) (lf 8265123247394833252438) (lf 1712209) (lf 1712209)) (node (lf 16040943819) (lf 8117450179329202356244) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108257235091) (lf 3178869) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772796967) (lf 9297978751853001097240) (lf 31339772796967) (lf 31339772796967)) (node (lf 46734814781461) (lf 936838888822538276) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896951) (lf 8707800041680603316260) (lf 7986896951) (lf 7986896951))) (node (node (lf 85837127537679366701088780) (lf 107212585173016) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685107357) (lf 95665028186156) (lf 12685107357) (lf 12685107357)) (node (lf 6241820701) (lf 13289119814) (lf 6241820701) (lf 6241820701)) (node (lf 1153060609606779068) (lf 107764085456946) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 13221601413) (lf 3227941) (lf 7748542346939895201862) (lf 13221601413)) (node (lf 56628540203047) (lf 963883583041880142) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314768011) (lf 1116992771199991862) (lf 129207314768011) (lf 129207314768011)) (node (lf 15369543845) (lf 8707628891700623392780) (lf 15369543845) (lf 15369543845))) (node (node (lf 5301985295) (lf 3539279) (lf 5301985295) (lf 5301985295)) (node (lf 96218744414351) (lf 9150368766067990708240) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965201) (lf 666609717040283660) (lf 7583965201) (lf 7583965201)) (node (lf 15906717924) (lf 8707854076080038838292) (lf 15906717924) (lf 15906717924))) (node (node (lf 3691192343) (lf 3391869) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 1134990677303492632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120960574849172) (lf 936842187357421610) (lf 120960574849172) (lf 120960574849172)) (node (lf 70926621122665) (lf 7453367402570055188518) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 121508719730837) (lf 107212853608476) (lf 121508719730837) (lf 121508719730837)) (node (lf 680003) (lf 102262098051116) (lf 680003) (lf 680003)) (node (lf 1135030266232520860) (lf 1062960569982378058) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105567) (lf 7674737348549831868472) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1187975) (lf 3244337) (lf 8117504252211544850506) (lf 1187975)) (node (lf 1515687) (lf 981902379597906006) (lf 1515687) (lf 1515687)) (node (lf 6241787973) (lf 963880278936961096) (lf 6241787973) (lf 6241787973)) (node (lf 15503777959) (lf 8560172032700990390284) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697059469) (lf 3391835) (lf 114908697059469) (lf 114908697059469)) (node (lf 925713) (lf 8043744265628499492880) (lf 925713) (lf 925713)) (node (lf 1728595) (lf 1062954524816015372) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 7453313358275015016484) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1261025489527685140) (lf 878287698908119056) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 16711622809) (lf 7379535384781250838556) (lf 16711622809) (lf 16711622809)) (node (lf 51133398212635) (lf 12819300408) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615723) (lf 8707908129171172032550) (lf 8389615723) (lf 8389615723))) (node (node (lf 778263) (lf 123158389325868) (lf 778263) (lf 778263)) (node (lf 56630687899719) (lf 1008922871206674476) (lf 56630687899719) (lf 56630687899719)) (node (lf 106390194929471084095471648) (lf 990907379560972370) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1056893) (lf 12348981304) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 129754989428796) (lf 77978150488493595035746308)) (node (lf 270361) (lf 954863187500105782) (lf 270361) (lf 270361)) (node (lf 44535120453701) (lf 819750797209681966) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876163) (lf 1062970465587028060) (lf 1876163) (lf 1876163))) (node (node (lf 13624254603) (lf 3506497) (lf 127557442535506) (lf 13624254603)) (node (lf 1053944579064422562) (lf 136352529055856) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131405666967755) (lf 9150593980134220103758) (lf 131405666967755) (lf 131405666967755)) (node (lf 8255283307) (lf 120955675049996) (lf 8255283307) (lf 8255283307))) (node (node (lf 12013756563) (lf 3228009) (lf 12013756563) (lf 12013756563)) (node (lf 12013838485) (lf 927825091356885016) (lf 12013838485) (lf 12013838485)) (node (lf 133605092909203) (lf 9932890132) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329415253) (lf 8707745998485074772004) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14698111123) (lf 89620398571544) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 8265123215508996046876) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057755) (lf 1004417079266902084) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366077) (lf 111062083518506) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1409392645) (lf 3391773) (lf 8707800059272789360708) (lf 1409392645)) (node (lf 1368227) (lf 927851487487967304) (lf 1368227) (lf 1368227)) (node (lf 15638077641) (lf 7600959378354602573878) (lf 15638077641) (lf 15638077641)) (node (lf 7047258149) (lf 7674584201973245181964) (lf 7047258149) (lf 7047258149))) (node (node (lf 702640716170477700) (lf 3490121) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7315234853) (lf 900799095143497744) (lf 7315234853) (lf 7315234853)) (node (lf 5436465169) (lf 1117010363386036310) (lf 5436465169) (lf 5436465169)) (node (lf 15772246187) (lf 8707754996888236507156) (lf 15772246187) (lf 15772246187))) (node (node (lf 10537345173) (lf 3342709) (lf 10537345173) (lf 10537345173)) (node (lf 11437512781245968695334) (lf 900803495874592792) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 64327672045589) (lf 14966620196) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130791) (lf 127554355527716) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736230924) (lf 878297595318222876) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138551150198940) (lf 900819985864507436) (lf 138551150198940) (lf 138551150198940)) (node (lf 139103322218715) (lf 1062958370959122502) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056887) (lf 114361155321906) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1105927) (lf 3162407) (lf 8560226107782356140102) (lf 1105927)) (node (lf 10847144907794593103878) (lf 113260637323342) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1053962173196812426) (lf 8265105217603160948794) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986815079) (lf 7674674273965792755724) (lf 7986815079) (lf 7986815079))) (node (node (lf 13892722831) (lf 3162451) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176664260774) (lf 8265042144118633463824) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192721) (lf 846753702135431180) (lf 62128917192721) (lf 62128917192721)) (node (lf 1957999) (lf 91270471270436) (lf 1957999) (lf 1957999))) (node (node (lf 10268893319) (lf 3359103) (lf 10268893319) (lf 10268893319)) (node (lf 8120639543) (lf 900805692213264412) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164807) (lf 14966669354) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872496543863466164280) (lf 7674737338654227218470) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8117414157133615939732) (lf 107214061027372) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1728707) (lf 981894675969933356) (lf 1728707) (lf 1728707)) (node (lf 794719) (lf 13960208464) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 111063023042616) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1187973) (lf 3277107) (lf 8117513259410799607882) (lf 1187973)) (node (lf 1908901) (lf 117658683834454) (lf 1908901) (lf 1908901)) (node (lf 6241787917) (lf 9298140907827865796680) (lf 6241787917) (lf 6241787917)) (node (lf 66527500755017) (lf 108861046964236) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 114909770817677) (lf 3539291) (lf 114909770817677) (lf 114909770817677)) (node (lf 11289920815357227327522) (lf 9298122862643030704144) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 63228026200147) (lf 1004393986301149204) (lf 63228026200147) (lf 63228026200147)) (node (lf 111225898279995991999184976) (lf 8707691955289546227748) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1261038684137005076) (lf 878297594512916496) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 67624059232307) (lf 837755300114546716) (lf 67624059232307) (lf 67624059232307)) (node (lf 104576584825608357357961290) (lf 1044940129259290680) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8255266907) (lf 101166478721066) (lf 8255266907) (lf 8255266907))) (node (node (lf 1319055) (lf 13087146028) (lf 1319055) (lf 1319055)) (node (lf 47834057990151) (lf 981902372551442476) (lf 47834057990151) (lf 47834057990151)) (node (lf 1013431976714698912) (lf 1062964968028889170) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 8657969249) (lf 7305793462074738245692) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1335429) (lf 3490065) (lf 7453376426261984362564) (lf 1335429)) (node (lf 794657) (lf 1008913531129298998) (lf 794657) (lf 794657)) (node (lf 1477224663142154308) (lf 900815590502498350) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1892547) (lf 129750157590623) (lf 1892547) (lf 1892547))) (node (node (lf 13624369291) (lf 3260741) (lf 1062964968565866578) (lf 13624369291)) (node (lf 3020251173) (lf 684626311150501904) (lf 3020251173) (lf 3020251173)) (node (lf 131405532717255) (lf 8265105231896812109908) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449960491) (lf 8707854071681992327180) (lf 7449960491) (lf 7449960491))) (node (node (lf 1220629) (lf 3195245) (lf 1220629) (lf 1220629)) (node (lf 12684927125) (lf 83570400264216) (lf 12684927125) (lf 12684927125)) (node (lf 8929188018558074372242) (lf 1062972117538930708) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936103172250681428) (lf 7748542328248197529636) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 8043618171440365453450) (lf 878301993096364056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094124061) (lf 819750793317302316) (lf 4094124061) (lf 4094124061)) (node (lf 68725718605853) (lf 13154115652) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792886373586534460) (lf 936842188766707754) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4630683653) (lf 3359007) (lf 120959433146436) (lf 4630683653)) (node (lf 1315106069726666786) (lf 1008916278633300040) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 7181295691) (lf 8265069186607118663734) (lf 7181295691) (lf 7181295691)) (node (lf 7852564549) (lf 738667312487628812) (lf 7852564549) (lf 7852564549))) (node (node (lf 85771370446980) (lf 3293515) (lf 85771370446980) (lf 85771370446980)) (node (lf 33538124849165) (lf 981863889644126224) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192783) (lf 9150593986731289870426) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389501035) (lf 8707800032884510294036) (lf 8389501035) (lf 8389501035))) (node (node (lf 14295441557) (lf 3424633) (lf 14295441557) (lf 14295441557)) (node (lf 135802102669463) (lf 7896161310237346398232) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330785941) (lf 1062939679261450276) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880247) (lf 8707908128071660404772) (lf 16577880247) (lf 16577880247))) (node (node (lf 121506572230797) (lf 927848736091652124) (lf 121506572230797) (lf 121506572230797)) (node (lf 499769) (lf 1008906378532012076) (lf 499769) (lf 499769)) (node (lf 139103053766813) (lf 945866978798223434) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007727) (lf 103366441533496) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1237127) (lf 3162411) (lf 120959567364166) (lf 1237127)) (node (lf 15503581351) (lf 981901280086278228) (lf 15503581351) (lf 15503581351)) (node (lf 7315529803) (lf 8265069196502723313736) (lf 7315529803) (lf 7315529803)) (node (lf 6912794663) (lf 8707691942095406694412) (lf 6912794663) (lf 6912794663))) (node (node (lf 13892706439) (lf 3424597) (lf 13892706439) (lf 13892706439)) (node (lf 385069) (lf 8043708236831480463376) (lf 385069) (lf 385069)) (node (lf 123709085573265) (lf 909804096918732812) (lf 123709085573265) (lf 123709085573265)) (node (lf 7449731119) (lf 7231889378995314442276) (lf 7449731119) (lf 7449731119))) (node (node (lf 14429642899) (lf 3473791) (lf 14429642899) (lf 14429642899)) (node (lf 1515703) (lf 1008892084880769052) (lf 1515703) (lf 1515703)) (node (lf 1108007568553951430) (lf 14966734898) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956185273) (lf 8560226090190170095654) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 270363) (lf 109964249595948) (lf 270363) (lf 270363)) (node (lf 1026937276696404162) (lf 1135017065582231596) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1843423) (lf 1004423677142073424) (lf 1843423) (lf 1843423)) (node (lf 2023615) (lf 8117504242315940200504) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1253521) (lf 3424567) (lf 129755928952906) (lf 1253521)) (node (lf 32438747504683) (lf 1135024766928781398) (lf 32438747504683) (lf 32438747504683)) (node (lf 7315431437) (lf 7896161339924160348238) (lf 7315431437) (lf 7315431437)) (node (lf 13282196226605860044900) (lf 7748542315054057996300) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 3422724115) (lf 3440993) (lf 3422724115) (lf 3422724115)) (node (lf 12282388627) (lf 9150593946049359642640) (lf 12282388627) (lf 12282388627)) (node (lf 50033618214931) (lf 860290892853379092) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679219) (lf 7453331372673524531236) (lf 7852679219) (lf 7852679219))) (node (node (lf 12416393365) (lf 927848735286345744) (lf 12416393365) (lf 12416393365)) (node (lf 11584825526706189451290) (lf 900805694897848348) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 121510733439179) (lf 936852082962071612) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 7674692304856976687146) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269903) (lf 878301994572759086) (lf 1269903) (lf 1269903)) (node (lf 98531217821732469624815622) (lf 1135024762163740716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843877) (lf 14764728412) (lf 843877) (lf 843877)) (node (lf 17249050849) (lf 8707746011679214305340) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1597575) (lf 3326229) (lf 7674755369545411149892) (lf 1597575)) (node (lf 15100813465) (lf 1135014320695902262) (lf 15100813465) (lf 15100813465)) (node (lf 128106595147973) (lf 963865985285799982) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925283) (lf 7453151215494289850380) (lf 1925283) (lf 1925283))) (node (node (lf 24740957921293) (lf 3211591) (lf 129757942218856) (lf 24740957921293)) (node (lf 33538124898341) (lf 9150269686876188377104) (lf 33538124898341) (lf 33538124898341)) (node (lf 8191291231262545068174) (lf 981901274516242516) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040960235) (lf 103364025614356) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182981046450943836164) (lf 3441009) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101167016476820) (lf 9150368770466037219352) (lf 101167016476820) (lf 101167016476820)) (node (lf 51132995625029) (lf 860290893927120932) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 8707773020082839044132) (lf 2023543) (lf 2023543))) (node (node (lf 33537050976269) (lf 954870333587488792) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094009373) (lf 954858784151683116) (lf 4094009373) (lf 4094009373)) (node (lf 8389402717) (lf 1044942872669577284) (lf 8389402717) (lf 8389402717)) (node (lf 141304224653501) (lf 129753781469226) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1351813) (lf 3490079) (lf 8707854102468317904964) (lf 1351813)) (node (lf 1351813) (lf 1117002671837872200) (lf 1351813) (lf 1351813)) (node (lf 99740291233317385788735498) (lf 963870383332311094) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638241477) (lf 8707610877302113878028) (lf 15638241477) (lf 15638241477))) (node (node (lf 5301739535) (lf 3408207) (lf 5301739535) (lf 5301739535)) (node (lf 3154468903) (lf 1134986279256424464) (lf 3154468903) (lf 3154468903)) (node (lf 7583965257) (lf 105014367084580) (lf 7583965257) (lf 7583965257)) (node (lf 8389500973) (lf 120956211920916) (lf 8389500973) (lf 8389500973))) (node (node (lf 7822122132367603810436) (lf 3539321) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968320663) (lf 8265123213309972791320) (lf 135801968320663) (lf 135801968320663)) (node (lf 990909030104334484) (lf 860285396771553322) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9150697582724241866934) (lf 101166210285606) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 103914654638221) (lf 963877533110681628) (lf 103914654638221) (lf 103914654638221)) (node (lf 1597507) (lf 900822184887795756) (lf 1597507) (lf 1597507)) (node (lf 139103053717661) (lf 990902981514461258) (lf 139103053717661) (lf 139103053717661)) (node (lf 14093889000144529899614) (lf 7674728341350577111096) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 13355835527) (lf 3359023) (lf 8707908146763358076998) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 116555749425219) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5033730061) (lf 8043735289215570313288) (lf 5033730061) (lf 5033730061)) (node (lf 16040911047) (lf 7674728317161321299980) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140973581) (lf 3473751) (lf 1140973581) (lf 1140973581)) (node (lf 7583686673) (lf 9298086833846011674640) (lf 7583686673) (lf 7583686673)) (node (lf 114912791167120) (lf 9396019212) (lf 114912791167120) (lf 114912791167120)) (node (lf 16040911023) (lf 8560054952304818077732) (lf 16040911023) (lf 16040911023))) (node (node (lf 7896026202252887867526) (lf 107214597963811) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622839) (lf 6863008536317934354460) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 909832140437930040) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905708339384) (lf 120957419880486) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 221207) (lf 117660831105068) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 113257214492716) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 114362028032080) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 115461069619256) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1138699) (lf 3359035) (lf 945870278742392912) (lf 1138699)) (node (lf 90068884532267570048622626) (lf 1117012567442522202) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12249124504285802479628) (lf 8265105228598277226574) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 136904835915977) (lf 8707773006888699510796) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5570256915) (lf 3539297) (lf 5570256915) (lf 5570256915)) (node (lf 16308920467) (lf 6715317487938654404632) (lf 16308920467) (lf 16308920467)) (node (lf 102158438020456222074355730) (lf 1004411578487455764) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880275) (lf 8707709969688055742500) (lf 16577880275) (lf 16577880275))) (node (node (lf 3959660571) (lf 981891930814890000) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648939) (lf 7896161312436369653788) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675210) (lf 1044940129527726140) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 107763548586026) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564815) (lf 1008913530592428078) (lf 1564815) (lf 1564815)) (node (lf 113812943986823) (lf 1135026961187029036) (lf 113812943986823) (lf 113812943986823)) (node (lf 942183) (lf 15571083368) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 7674755365147364638780) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 115461338054716) (lf 286725)) (node (lf 270365) (lf 900827140072210486) (lf 270365) (lf 270365)) (node (lf 8486466154191170060422) (lf 138546787516460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892581) (lf 950367) (lf 1892581) (lf 1892581))) (node (node (lf 9597722763) (lf 3375425) (lf 8707854109065387671632) (lf 9597722763)) (node (lf 129204361715851) (lf 1117015865977405536) (lf 129204361715851) (lf 129204361715851)) (node (lf 100949364644900102929465358) (lf 9150566958536455831630) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712016073) (lf 936825696092291084) (lf 16712016073) (lf 16712016073))) (node (node (lf 14161191059) (lf 3342691) (lf 14161191059) (lf 14161191059)) (node (lf 12416606357) (lf 783709901133545496) (lf 12416606357) (lf 12416606357)) (node (lf 120410819158163) (lf 1004417076045676564) (lf 120410819158163) (lf 120410819158163)) (node (lf 1126035163082014898) (lf 107763145932836) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 12550643867) (lf 1116999919636250640) (lf 12550643867) (lf 12550643867)) (node (lf 7010609527555859234970) (lf 8265105201110486532124) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810525) (lf 909834883244310596) (lf 1810525) (lf 1810525)) (node (lf 68727732084797) (lf 8707755008982864412714) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1597587) (lf 3490073) (lf 114362363281476) (lf 1597587)) (node (lf 352291) (lf 102265521045562) (lf 352291) (lf 352291)) (node (lf 128107132035269) (lf 7822257256844736544822) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315726437) (lf 6936714439023520940044) (lf 7315726437) (lf 7315726437))) (node (node (lf 80999653353768227677749252) (lf 3375433) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403964941) (lf 783705503087034384) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465225) (lf 981902374027870294) (lf 5436465225) (lf 5436465225)) (node (lf 16040943787) (lf 8707745989688981749780) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537312403) (lf 3195253) (lf 10537312403) (lf 10537312403)) (node (lf 30239992635415) (lf 837753101091291160) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135158293) (lf 945846088077295652) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986798679) (lf 936838890231824420) (lf 7986798679) (lf 7986798679))) (node (node (lf 85837127663781805736280084) (lf 1116999920173121560) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 1116988373152940076) (lf 16980091067) (lf 16980091067)) (node (lf 68725718556701) (lf 13288333382) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513899808129212) (lf 108863597101106) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074183301) (lf 3260709) (lf 111063962566726) (lf 11074183301)) (node (lf 56628540137479) (lf 981897981551394894) (lf 56628540137479) (lf 56628540137479)) (node (lf 1053962173398212802) (lf 1135007169977909302) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1062977070777794724) (lf 6936804511016068513804) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 9731956875) (lf 3211601) (lf 9731956875) (lf 9731956875)) (node (lf 131403384971431) (lf 819734304535265296) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192777) (lf 765688908842614796) (lf 62128917192777) (lf 62128917192777)) (node (lf 16913375466) (lf 990873289667346452) (lf 16913375466) (lf 16913375466))) (node (node (lf 5838675991) (lf 3416479) (lf 5838675991) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 783712100156801052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 945860936517435434) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 7674728331454972461094) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121508719730829) (lf 1116999920441557020) (lf 121508719730829) (lf 121508719730829)) (node (lf 1614019) (lf 1116994970222805036) (lf 1614019) (lf 1614019)) (node (lf 1135028616763703452) (lf 111063493148746) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105535) (lf 108863999754296) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13490069639) (lf 3162419) (lf 8560226109981379395658) (lf 13490069639)) (node (lf 15637880999) (lf 1008923975214694486) (lf 15637880999) (lf 15637880999)) (node (lf 7315529797) (lf 8265123239698251857992) (lf 7315529797) (lf 7315529797)) (node (lf 1908841) (lf 8707745985290935238668) (lf 1908841) (lf 1908841))) (node (node (lf 14026940559) (lf 3440987) (lf 14026940559) (lf 14026940559)) (node (lf 1369155862459154448) (lf 8265105194513416765456) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 50033618231379) (lf 1062926485121916940) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584194665) (lf 7674674287159932289060) (lf 7584194665) (lf 7584194665))) (node (node (lf 10330428900450345598996) (lf 79167790276624) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622809) (lf 7600896313666168111132) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694859) (lf 12348809272) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615707) (lf 6936804527508742930474) (lf 8389615707) (lf 8389615707))) (node (node (lf 10551960966120767406094) (lf 7516553251) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 47833655336967) (lf 116555749425196) (lf 47833655336967) (lf 47833655336967)) (node (lf 12987084341976450596896) (lf 1004423677276291154) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658034801) (lf 8707854095871248138296) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1106053) (lf 3375377) (lf 12617416764) (lf 1106053)) (node (lf 6509830169) (lf 963877534855512118) (lf 6509830169) (lf 6509830169)) (node (lf 57729259987013) (lf 9150404811357684154414) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 1062977062656868447) (lf 1876131) (lf 1876131))) (node (node (lf 11476787339) (lf 3522881) (lf 129756465823826) (lf 11476787339)) (node (lf 1053937981793255562) (lf 138551552344176) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 114912858300559) (lf 9298167932724164952142) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315742795) (lf 127552744914956) (lf 7315742795) (lf 7315742795))) (node (node (lf 14161240211) (lf 3260777) (lf 14161240211) (lf 14161240211)) (node (lf 12685090981) (lf 954846689523761176) (lf 12685090981) (lf 12685090981)) (node (lf 133605361344659) (lf 14966489108) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727597867109) (lf 7674737337554715590692) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12550627467) (lf 83567380365336) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 981870488190664732) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555816989) (lf 945863686705791044) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329235005) (lf 114360618450986) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 2483134469) (lf 3440925) (lf 115461874925636) (lf 2483134469)) (node (lf 1400995) (lf 954873085252239432) (lf 1400995) (lf 1400995)) (node (lf 1044949476249747652) (lf 8265042165009354391606) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7852630117) (lf 90169349013516) (lf 7852630117) (lf 7852630117))) (node (node (lf 702640716170477700) (lf 3162443) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4094009357) (lf 927820693310373904) (lf 4094009357) (lf 4094009357)) (node (lf 53331750412361) (lf 1135024762163953750) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224444023324234301610) (lf 8707773011286746021908) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108525703317) (lf 3252619) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437512781245968695318) (lf 8043708241229526974488) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 64327135043605) (lf 1044940127917113380) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130775) (lf 129753378816036) (lf 16712130775) (lf 16712130775))) (node (node (lf 86322065875085) (lf 878301993364799516) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564859) (lf 927841584031383596) (lf 1564859) (lf 1564859)) (node (lf 123709890977949) (lf 1062972120894373958) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056879) (lf 120958225186866) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2617368583) (lf 3211559) (lf 8707800060372300988486) (lf 2617368583)) (node (lf 10847144912192639614982) (lf 113262784806990) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634058124478159274122) (lf 7822347338732888768584) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7047274567) (lf 101164465455116) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222795) (lf 3195219) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260750) (lf 900799097828081680) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 101553901350691461298454544) (lf 882810539720867852) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584211023) (lf 8707610890496253411364) (lf 7584211023) (lf 7584211023))) (node (node (lf 12282175639) (lf 3383707) (lf 12282175639) (lf 12282175639)) (node (lf 66524279136281) (lf 927827290380140572) (lf 66524279136281) (lf 66524279136281)) (node (lf 118211661586583) (lf 1044940128319766570) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710259417144) (lf 7674755353052736733222) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 8117414157133615939724) (lf 107214597963820) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 1008916274136809516) (lf 1613893) (lf 1613893)) (node (lf 778331) (lf 13959422032) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 8560199078488010473528) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13490069637) (lf 3309875) (lf 945866980207509578) (lf 13490069637)) (node (lf 1908921) (lf 117655261069379) (lf 1908921) (lf 1908921)) (node (lf 7315529741) (lf 1008916275210747976) (lf 7315529741) (lf 7315529741)) (node (lf 66528037642341) (lf 8560181039900245147660) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14027071633) (lf 3318163) (lf 14027071633) (lf 14027071633)) (node (lf 11289920813158002606098) (lf 8265123208911926280208) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 50033483997203) (lf 860280997248581652) (lf 50033483997203) (lf 50033483997203)) (node (lf 1990771) (lf 828752499174735908) (lf 1990771) (lf 1990771))) (node (node (lf 10268893333) (lf 878301992559493136) (lf 10268893333) (lf 10268893333)) (node (lf 32439015923739) (lf 9150422815860589019164) (lf 32439015923739) (lf 32439015923739)) (node (lf 104575551798932480008470554) (lf 1062954527768805432) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255135803) (lf 8560118005998136262698) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564833) (lf 136350381572140) (lf 1564833) (lf 1564833)) (node (lf 56630687883271) (lf 1008923970718318636) (lf 56630687883271) (lf 56630687883271)) (node (lf 1153045214564941984) (lf 1062972121699680338) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056881) (lf 7674728343549600366652) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 7674737355146901635140) (lf 1597573)) (node (lf 10805813401) (lf 100066497790006) (lf 10805813401) (lf 10805813401)) (node (lf 1477237857751474246) (lf 927837188266770478) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 1892515) (lf 129757338304620) (lf 1892515) (lf 1892515))) (node (node (lf 13624500363) (lf 3293509) (lf 127558113624156) (lf 13624500363)) (node (lf 4094009387) (lf 6420151563962208682000) (lf 4094009387) (lf 4094009387)) (node (lf 113813078204559) (lf 963886876006727764) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255266891) (lf 8707908114877520871436) (lf 8255266891) (lf 8255266891))) (node (node (lf 46730922074131) (lf 3244397) (lf 46730922074131) (lf 46730922074131)) (node (lf 846777896962130068) (lf 1116976278525018136) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 8929206032956583854226) (lf 105013293514772) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724918087124272316500) (lf 111061680865316) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1286173) (lf 878304192119652376) (lf 1286173) (lf 1286173)) (node (lf 8389107771) (lf 837765192095219756) (lf 8389107771) (lf 8389107771)) (node (lf 6510321749) (lf 14966882372) (lf 6510321749) (lf 6510321749)) (node (lf 139105067180253) (lf 115460130095146) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630814725) (lf 3408159) (lf 127556503011396) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 1008916280780783688) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7181393995) (lf 927841586313281590) (lf 7181393995) (lf 7181393995)) (node (lf 7852564517) (lf 7674593209172499939340) (lf 7852564517) (lf 7852564517))) (node (node (lf 85771571798148) (lf 3342667) (lf 85771571798148) (lf 85771571798148)) (node (lf 59927477723173) (lf 1008885487811002384) (lf 59927477723173) (lf 59927477723173)) (node (lf 53331750412305) (lf 1117015860944175200) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584194661) (lf 115458653700116) (lf 7584194661) (lf 7584194661))) (node (node (lf 10537312389) (lf 3449251) (lf 10537312389) (lf 10537312389)) (node (lf 100617327796375) (lf 954846691403137048) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112149942421) (lf 105014367256612) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 1062939679798427684) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521223348365) (lf 954852741669879836) (lf 88521223348365) (lf 88521223348365)) (node (lf 466977) (lf 100063074762796) (lf 466977) (lf 466977)) (node (lf 139103322218709) (lf 13557555274) (lf 139103322218709) (lf 139103322218709)) (node (lf 1007711) (lf 8707709980683172020280) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1368199) (lf 3195179) (lf 127556637229126) (lf 1368199)) (node (lf 12282290311) (lf 1008922875703066708) (lf 12282290311) (lf 12282290311)) (node (lf 5436432397) (lf 927851481917931592) (lf 5436432397) (lf 5436432397)) (node (lf 16040927463) (lf 828739305035202572) (lf 16040927463) (lf 16040927463))) (node (node (lf 13892968591) (lf 3359063) (lf 13892968591) (lf 13892968591)) (node (lf 3154485265) (lf 8265069165716397735952) (lf 3154485265) (lf 3154485265)) (node (lf 123709085524113) (lf 945860934504169484) (lf 123709085524113) (lf 123709085524113)) (node (lf 16040943823) (lf 7305676355290286866468) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282159239) (lf 3506559) (lf 12282159239) (lf 12282159239)) (node (lf 12416639129) (lf 85769423519772) (lf 12416639129) (lf 12416639129)) (node (lf 999917328870719638) (lf 860290895269298232) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140754200477928) (lf 8707800042780114944038) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 270359) (lf 113260637044780) (lf 270359) (lf 270359)) (node (lf 954873085387358340) (lf 954876376337989676) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1827035) (lf 1044949469739343952) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 8560226100085774745656) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1646737) (lf 3506487) (lf 13556940874) (lf 1646737)) (node (lf 58827026571307) (lf 1008926176385433690) (lf 58827026571307) (lf 58827026571307)) (node (lf 7315628045) (lf 8043735292514105196622) (lf 7315628045) (lf 7315628045)) (node (lf 13282160193960349040712) (lf 111060070252556) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5570207763) (lf 3473761) (lf 5570207763) (lf 5570207763)) (node (lf 16308953267) (lf 1116971880479064080) (lf 16308953267) (lf 16308953267)) (node (lf 102158438020456222141603906) (lf 882810540257738772) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986896979) (lf 7674692301558441803812) (lf 7986896979) (lf 7986896979))) (node (node (lf 12416458905) (lf 954852740864573456) (lf 12416458905) (lf 12416458905)) (node (lf 11585104750433446281258) (lf 8043708243428550230044) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 138003542139091) (lf 945860937725395004) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 103365502009386) (lf 16980598971) (lf 16980598971))) (node (node (lf 1564827) (lf 927848737299611694) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 1008926169741606956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 876645) (lf 14967079004) (lf 876645) (lf 876645)) (node (lf 17249018081) (lf 7674737350748855124028) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1204363) (lf 3375385) (lf 111063828348996) (lf 1204363)) (node (lf 15100813457) (lf 927843788759089210) (lf 15100813457) (lf 15100813457)) (node (lf 13490512069) (lf 981880383795314734) (lf 13490512069) (lf 13490512069)) (node (lf 1990851) (lf 81373255860236) (lf 1990851) (lf 1990851))) (node (node (lf 1946296333) (lf 3227975) (lf 15570206824) (lf 1946296333)) (node (lf 24741897609229) (lf 702640709660016656) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297806) (lf 1008922872280514644) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846266603) (lf 7453367392674450538516) (lf 16846266603) (lf 16846266603))) (node (node (lf 10182981046451145187332) (lf 3457393) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 103366039732372) (lf 7822239225953552613400) (lf 103366039732372) (lf 103366039732372)) (node (lf 64327672045651) (lf 882810541331480612) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 909817292467552292) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129237020685) (lf 981891931351760920) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389107757) (lf 963865983540641836) (lf 8389107757) (lf 8389107757)) (node (lf 6510321693) (lf 1062957277017636932) (lf 6510321693) (lf 6510321693)) (node (lf 139104127525053) (lf 8707908131370195288106) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1613957) (lf 3522847) (lf 990899677946413124) (lf 1613957)) (node (lf 1876133) (lf 954876381639639118) (lf 1876133) (lf 1876133)) (node (lf 129207314800843) (lf 8265123229802647207990) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638241445) (lf 7674611223571009454092) (lf 15638241445) (lf 15638241445))) (node (node (lf 5301723147) (lf 3440975) (lf 5301723147) (lf 5301723147)) (node (lf 3154468879) (lf 7895990169053459496976) (lf 3154468879) (lf 3154468879)) (node (lf 5436416017) (lf 1564767) (lf 5436416017) (lf 5436416017)) (node (lf 110016824881924623630630956) (lf 127553281785876) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 1008889886931681304) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120960574963860) (lf 860288695306485802) (lf 120960574963860) (lf 120960574963860)) (node (lf 2039929) (lf 103365233573926) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682637) (lf 981891931620196380) (lf 121506840682637) (lf 121506840682637)) (node (lf 565315) (lf 927843783054671916) (lf 565315) (lf 565315)) (node (lf 1135030266232520916) (lf 990902975072010314) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105595) (lf 107764488110136) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208417415) (lf 3457327) (lf 1062958371496099910) (lf 11208417415)) (node (lf 12416508069) (lf 116561319690324) (lf 12416508069) (lf 12416508069)) (node (lf 7315628107) (lf 954873079682203720) (lf 7315628107) (lf 7315628107)) (node (lf 16040911015) (lf 7748515293456293724172) (lf 16040911015) (lf 16040911015))) (node (node (lf 5435957261) (lf 3490135) (lf 5435957261) (lf 5435957261)) (node (lf 368657) (lf 7896161305839299887120) (lf 368657) (lf 368657)) (node (lf 123159329751184) (lf 14966423564) (lf 123159329751184) (lf 123159329751184)) (node (lf 16040714415) (lf 8707628904894762926116) (lf 16040714415) (lf 16040714415))) (node (node (lf 1253401) (lf 123158389325859) (lf 1253401) (lf 1253401)) (node (lf 136901614297241) (lf 819740901605031964) (lf 136901614297241) (lf 136901614297241)) (node (lf 1794139) (lf 936853738202202168) (lf 1794139) (lf 1794139)) (node (lf 1153058410315186360) (lf 127554489745446) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 221199) (lf 119857706909740) (lf 221199) (lf 221199)) (node (lf 47834058006599) (lf 1117005965339246636) (lf 47834058006599) (lf 47834058006599)) (node (lf 12987084341976450695248) (lf 14094426194) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658067577) (lf 120958627840056) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2885787659) (lf 3440955) (lf 120960238452816) (lf 2885787659)) (node (lf 90068884478223274941366282) (lf 1135026965952036954) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 963883577471844430) (lf 1695823) (lf 1695823)) (node (lf 16712016103) (lf 114358605185036) (lf 16712016103) (lf 16712016103))) (node (node (lf 5570453523) (lf 3162467) (lf 5570453523) (lf 5570453523)) (node (lf 133603213598867) (lf 6862891440528599253016) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410953392339) (lf 909832138022010900) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880243) (lf 846766897684250660) (lf 16577880243) (lf 16577880243))) (node (node (lf 6107144219) (lf 1008895936393117712) (lf 6107144219) (lf 6107144219)) (node (lf 103916399583387) (lf 8043735265026314502172) (lf 103916399583387) (lf 103916399583387)) (node (lf 8191345281055680184474) (lf 1062954528037240892) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 8560172049193664806954) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826959) (lf 95668451278894) (lf 1826959) (lf 1826959)) (node (lf 127008023109831) (lf 123152819290156) (lf 127008023109831) (lf 127008023109831)) (node (lf 942187) (lf 15839256684) (lf 942187) (lf 942187)) (node (lf 3252619) (lf 111063291478076) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p32610 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19047f182230c4a18246b28d69020a3e8437a90cb1082210c3fd87fd10ce218c1788369219a44e47b68293109a3cf4162913b21b6393c07481b7015d21363048fe500064474774860f0c1a43d47df803f005204147d080f304461bd431286411fc6432c42087fb10ce0bc41b491391eda0a4c15d81071fba4494426851b0ca209340289126a2770aec01f8d651ad20b1486d86e702e60b9c06d80df00f610a47e95139a23a3ba41118fe50006183c30690f51f7e00fc01481051f421bd407986250c823f8c86588410ff6041c7ee912511fe146c1e286910c0a193c893cfc7083e0f5a866c60f0c120a8486650cb844635946b4910f1c9e08d415b90cb1f69443e111802f221d44961e28841108e1fec40188cd125213ec38c911b0abe1e0c3c58fb51fbe14e40e285c6a1eb3f943068609224a21043fd88cd224e00e401d8e4f1d321174239852f1f9a3f7c87a844ca24f44944248807112e211c4018819223a3ba401b83bf00063f94312860f0c1a181c01480f3224e3a6429783d30236102c209840f02be3f4c7e3807b080a03ac24591379c9e44d622e8fcca24f03cc4248807112e21043fd88cd077e3f943128105020e3e847ee86f50a4613e41e98547224d449688e8ee9006e088c8925133832e0472897c223053a08ea88ec6431fc619147df911d2259449e30686070816103c2038fc6a23b00f43218fe30c8a44747df5121842e05e288ec467225d43460758fd2a19b0a447b650cba256070486d80e30159000e89087ff1fc6000c7da90cb0c8a3efc01a83151d31432e89087ff1fc6000c7da860f0c1235946b48ee9005e393c8658f6d224e0a42865d12100ae3cf43ff8fe3044a01647e3864f009a0af486590d08fff190c3208ee9006e3efa001c6251fca013402b8f3d00b23f1c327801b22421ffc7b6911d1dd219147df80311c9e103c00780030ff6242433b86e5225d000e152869100060894307860b219944761528691000608947f286250c1e182c11a88410ff64336426885510ce093c14090cd06460da41808fa08fff448402b8f3d044a18943ff8ee9006e3efc3208fe3223a0adc11a47ffa24201647e3805500a6003c7f2860f0c1235946b486450c863efc7f1840f006200d47278e99051e0aec3ff9131815a06bc0db82008fff036c3ff512780aa014c007912b06fe0802890d12100ae3cf48918fbf224e3ba43218fe3001e11d42338e4f225f3f4c07580b0922f24bc48b512d88ea393a895c1bd225303a4056512780ae3cf411291258c4a08e2891c2250c4a191411c8ee8a243013402c8fc710821fec42680571e7a0894327824d223a447e15e8f6ca23b182430780591f8e193c02b8f3d10821fec426804d044a093415d828ea2371e3438c5119855a3f8a88bc45b08ea44567e6808d1c9d444e07580aea223116c7e648d191a214b42938fdf0aea3f72468c8d1125243d438c878b1fbd443e15c823aa21b1cec0ad8342a217104c7f051099fba15d428b51079f8e122c20251058c8a3ba4017823aa1e70a8415c8f6d0116393a405c6411fc6202c2318e4e90171914774880b1d3235946b480892201202e3208fe30d1e0f0c7f2862500fa004411183c700664414727808b1eda0f5c150851b21f6210442387fb10061fe442a881912520a0422f8fdf0a6643cc7ee817d0de603dc38c878d1015441632084631fc5440e011801107b1440600c8011010e03ac03d90ff82e605bc10048218c3e182c1ed480b823a046c0068203028606a4416880b104205aa87ec52701ee047287dc637047543e639d815b0ab143de10481e70bc620d44a788f0a1eb157c2ba8fdd078a1bcc07b84faa1e7088c28d85331fba03dc11d90f1823a43be4238d6792322062060c02f0446146c6b3819f033606647ef85331fca3f741e286f301ee08ec42088470ff6200c3fc8855119a2064494800d04fe13ec08d8719028603043b3857321db079c4728947106d43ae02283d8a1d3051c38f90e782d61d3c872c82711f624ea871c1450e420cc43a790e190e6253c49850df8eea160286ec08b015917ce2ea85f2922b0f2c3568097089524363bf83888fff1b9c31382b10f1a0b9c43188650ffa1ffc48a890d0d7e17ec33b50db8206040410050d18536434286ad0d51099436636f849e859f0ecc16747ab8bb61b7c25147a98f521efc3d550d78bb6127a457d0c50401228e47788a2913724fc45740078ff6226a000c0070002194412650cd800e001486650d5927e2422869c93f10a9434600380030d2209fa867c80311a1242e3fe890aa19b0dac37a82f090db200c436489d8ffa2272427c84f128221a2865c857049943264a0884e85970ecc16548b5900e22d242bc84f1282215a435c93f10992166435892f10b1204e49088128d9705540ac80288d8f1b2c30486c6a18f055c0a98028a18b05340a58028a1871dd40c48580a183019403680289c8b0ab415582951c8942fe79782b31c5d42f637586e91fd142ee0c28189089942e685c8fd108ea3eea85cc46308ba3f0a85bc1ed03ea073a11bc223046d42ae8558a0105b2261285ac6e90dd6404a859d0ad215e42c663784c3159d42be25d84bf094e2b5a856c4bd098212ac62a50ab85b60b944b650a98f8e1f1402dc05b00be0802853c04507b542668538e9108e64262853c47508e23a32852c2150775) (ReplayFast.packedGroup 6 0x464601a83d291bf23ec46f4875926e21d28c7c71707a6225c495518d81ea45128c5c81b1255462632083daa30f018c3328408a30b08c43bb87710601460e06980cf00510f4e1df83d2a30317343f885e2a2ff16dc2f7459b8fe2166c08c9093221245f275bceb70a4e148c7514eb79d6e14bc8174515879a14528bec207072a05f40d3517b8a4e40c28bcc191018e08028bbc7e90ba245d427388e311ca253c4a388f111b2178c0eb854890672244419517583021dbc2738570a2e71ddc1c445e78b9a179a8b8c3b1029e0cfa8b7c183005145b647a8935926e24d2849c5cd0412166c2f1503f9d8e40fc2929092a28b0efc01a811b228a0f4a28ac7050a2945ae1e683c70a812dbe8b38b6f07262d6228ac1110a2945a61e586ad0c45459e1ce8395178d0e2e1d7838aa2cb08742f7485b910a216a8b1c04b07b54586083851698973ca428e8f068cc70c040148283031e0e3232fc6630cbe1f6a177c22905dd2e0e5c183951895457e3bb838aa2bb0f3428a515b8c461a743d1438d875e0e328acc3af0eee0e328abc187039d455635680970521454e2dd84e285a30ecc16846798c5619e28a8c22700fe09ea8a7c2cd229b1b7436c8622a297452c8a68e6308b63a528a6d14b229a1164733514d88be452e73e8e7908e2396a810c46d08d2115c810514982a215628a3c46108ba40f2140c227010a0a0244bc8ef112d206e477881aa28b226440ec8851039127e2ea84d5019a127a8a1c0cb01e145063f283baa27f18cc348822700fe443c13f913da1a6210289dd1070fe61f6a3aac3c90bb6176420447538ea61d543ed513985a6024406b844aa26f021413f4867927e219a893c1350a8944960888518a2470f2402e80d70811447681384751cfd44660468448a22f176436580290306080242ec94f10b944562e685e5034a4426479882d928e20b2883c7730ee2188a05bc6a50dc102ce0598011016d4416046844aa0d341a481690f3203941a6834845d08b63a12834d06908ea39ca880c6a90896111c01087790c4543d60bf8572a1e7118c22d8e5ca1b3176c06b90d8a19b023422650878ef214142c04913922640b42398e84922711c423b8e5c91f33d5c23a8e3690ab3a0484384752051213631d86a10d89202e446880791f623e21fac04121b600a20e9c5d50b7217ba0e8c1d103d2074a11dc52f01ea047211cc62d0471030632a805107e9000e31280031fc218fc31e8ee91f7e088c01b80c10476000c7f0863f1dd218ec88c4803856e08ea060c0031fc218f47df863b1fc611d472780c1100e3ed2060c847100624a40018fe11fca18f47df863b1fc61894306860908b6445c2388fcd1fbe0304226911b0aea1bcc7ee480788e2119c7ef8fd3038e445c0018fe10c7a3efc31d8fe308ea393c01c91128fff1b9c35f47618446210411c475d8ec21f043ae47fb838e02d2301c223047118060e180b488ff235c4a7881e818314bc29485231d323f7c7ee81071225000e0018fbf0c8a190477480c11fc5000e001847f219a3f7a23fcfe510161bcc7ee8003003e183430586031f9a023448985751c9e1464018854708fe11a47e9447f9fca1bcc7ee85750c0217f4312860d0c12111c23f848b1f8e103c1e983f1000e224a301cfe510161bd47d086f31fba180c30085ff000601f400f80110c4a183c3058d651ad21174727808901163db422d84511fc63f4c32187ff01d63ba442690f31f6a44bc42088490ff6201c42a889705020da418090f506420f4c2059100a1eb022400f860d0c1635946b4851b0a5e145474c815b0e764404211855aa1e7071c05b484d853a02dc0e38fb49017000c4058fe30c823efc8668fdf109a3db40458097226d4336239845922292136312880b1fc61ffc3218ee9109a212440388970c823efc1df8003003e00647f2860d0c0e43347e6808d1226393c1e984690816103c8838fd2a19b18944058fe30ffe190c774884d10821fec47f8855052a19047df83bf0446000c03e80190c1e18343038d651ad21174228869b1c9e3f4c302827f0112021c075864f0ca20aec7e38f3d04ba108c203815b040217a427149138c1a182c28d8523221123463cf86c6909b0a5411b480b800603047748645222e3efa3fec60d0c0e108c20240c18d62000c33382330c8e030440584290ff920663028913127e23fa405c80b0ffb11547e940c180063f340468e4f005e025c7b686910cce1ac4119864721e6088c03e80110c4a183488288471006206423784771fa63f7c21483d70a3614cc29c8fdd1d3203dc060811c80073f94312860f0c1a1824001911d1dd2088c87a8fbf0c8200fc7f180290ffa3a6401990cd109a3cf432891231082211c3fd880311fe23441e1868f0c0921367f280030c1e183487a8fbf007e00a4866884c91a323447e650cd8de61bd47ee81111f41432e3c5852d0e31213688e8ee90ffa3a640198fe50006088c312823910821fec47f8855108e200c307860d21ea3efc01f80290c823f8c3038d69109a3db434882a121963f341e180850c0a09fc32782bb1f8e097420f840707ae140c87c50cb8c4a183430488d191a21132426c003223a3ba487a8fbf0ffa3a6401982230c4a08e442087fb10ce183c306803f005203cc307860905220da417882f91f411ff6001860f0c1a3f9488e8ee921ea3efc01f802901e6)) (q (ReplayFast.packedGroup 6 0x44fc0145243807e0f5a920c6ad21ad48fe3308406a47b0f44813523b818e03c291cc21f246f1fd42f9523591b623d2919c119034948c647288f2a45f06a4916c831111947de8fb83d2a39b1fd48e6522b83da17ca914c8d7244f23c42f351b78fea46da912c183030a4302911c0a9244302ac88b480182860504177886d1001487e0c18185005148760c58200a43705442ad5219828a05aa45ec8e51179485e0c39158a42b179c8c9816ca4271ccc3ed521188661b5424346ff8dfe1f6a907c90b1085483644688070bcd482e3fc8841046d48260be83950351481e47a88a9082d478e1cd91e2a40b1f2c1c6437b82fa1da41bd52038d460a3271fc2ab1c7d48063c991ff92522222090c12b024200a28fec8c3120d47ee2f3919302d547e616582d10db20a428fbc84b113147d62d685eea3e71dbc2198572a3e30eec8d2816aa3df031424451ed8f0216128f5c11902cd47a62c2858309fe17228f3c3df0e5247960a4854aa3c705f42d0820911e620b404f81a8a3c3053c1a151df808202ba8eec77b03160bfc1c749498d721f842d4817f0ece10cc3c989490ae5252e417882302cd20ce419894aa3b706043b7837aa3b306042b951d7827e08028eac14f0689474e1fd8622a3a30a3c1c75177a2ee17928e7c64107a9473610d85bb0be1472e10d85f2a39306242c151c78d9e121a8e2c665080d470e0bf859523831d9c2b94949915a25228dfc217025e072a8dec119034d46ee41488eca373032c16751b78b76468a884d109035146d640585e4a36700e48d8c08d016946be0d491090bc946b636783df091146ae10f85eea353135c8d3c21f0be54696413888ca347086c2f751a187be105a8cfc6df059d463e31e83d4a2ff433c44a51798ece15c28bbc79322eb24a4479514f8b0e17ba42dc85b107d451e40488f0a27f014c02a8200900b201441e513983ce241a89bc635231d44c61fc855aa25f1d9c497512b8fc616848cd5115910623f2880c9290f2943ee3c8862f0f25198e1188662a1ef18d43b050f5808244c2879c5cd21ed438e38f9176a1970ecc8a74959841244524abc3cb2271178e3f485e292ab18bc86549538c6e446a489c34f21c521564898854929f17548bf49478bae45e24a2c5cf22e92506231914687b70f2c1ed493f857244fa49bc69b226d24be2e790f4924300cc87d48fb8c6e44ba11cc223047123be22a90f291d700e489548918796440211dc035047509f6113827c84ff089c13f443d878610f22f2c5cd0bc90fc61e083f0849f0894127424b844a092a126c225049909261128248846b088c11a427b844e09ea178c22905e10bb611482ec89f30f1427c43f387820fca1fbc3c107ed13de1e284f689fb0f1427e456f8b9e15ba2b9c5cf0ae5121e2e984868adb173c2b64839912220e2447c891111d220e448888290f3224443c4829912220a20f3c8fb03cd20c647d8830918723ec46148ad91f623aa40ac8fb1029221647d88ac904f23ec413400d910a0032425c885109521c64428870900b23bc402480d91de203248fc921123d230649088c091572484455485f9242217a46ac93711a9236e49b88da915324dc4544929928e2512472c94711c922e64a388b89207253c4814809929e2022471c94f11c5235e4a788d69177253c45d487d929e21f2439c94f10e5246648c892890f7246443d48c9925e2322458c92f116121964978864918f250446348639282218a47fc93f11fd1fe649f87f8919b24fc46647bd92aa1ef24a8c9590f7925364a887bc920f255c3de490592a61ef2481c94d0f79181648186049203240430248ff91fe181241fc9070c0920f6482860483cf20f40f3483b9076079a41cc83f03cd20d641c81e6901320d40f3400d90120032402c80500192006400800c8ff31fe40064803844618bc401519d809214e48cb45718b9e15c22a4c5d10a91152e2e8854a890b174c24244898ba6122227dc3c509f5466e2e685e28bbf17342ef45e18b9a17828c4c3c72311460610a9180a2e70ebc8b950df8bae437a8b2c5d522c9429e1e390a6a2c70f1c8b151498bb245228b4c22f22d1457e1d7915ea2c30f348b042818d360a0288cc3cb223144963829124a19b0f2c86651998c66443a0e9c21b03a51ff602c87fca20b0f2c88240c187820302410c045104143ae1e390eaa10f175c843490d875e2432861c5b521850b361d982cc85a70ecc16944a38bb6128a145c22f05150a3e117828e851b08bc14643d9878e0f622bec5d70af90f5e1e383d6a32f0f1c1ed43d5878e0f52227c3cb089d11261e58448888f0f2c223449d8bb6127224dc5db093512862ed84a086830ec41a0434587620d121a3c3b1068d14461e68510871f0ebc1c74389875e0e221c3c3af070d0976116825c852308bc1484519879a1462289c3cd0a25101e1e484068abb17642ae455b8bb2156a2acc5d90ab10cfe1d8833e86870ec41a1430184620c02149c22f052510261e48408880b0f24202440187921002201c3c90805112e1e5844a889b0f2c2264517879a145a2aac5d90aa9155e2ec85568bdf17542f745858bae16122c0c5d70b0115fe2eb857e8b07175c2c150bb879642ea2f6c5d50bd917ae2ea85ea8be317542f851878792461a8aac22f22a943e62ec90f8a21b0ec4886519582ce464e47a8823926e208a41bc83703cd) (ReplayFast.packedGroup 6 0x65c209855f0602004c00f80af199f03ac6ee455f8dde0efc38582251082233447f84fb0d221a6c2af8e13265e371a4a9cccf12a608e411a803319ee4c44185935892a7333c4208847108a210c869886b123221944858d431b3e1b9c6cf870b0ca219d44a98da29a8700e438586511ae6350c6c186770cea102c3858651052a0af412682e70496013406d834d00f60d846ac4d839ae6350c3858651044a1bac14a82bd1b12093449b80eb00a236146c1848b084613726b9c3af07661a8c9a54953a62e363c3a386f31ab20c0c1838d7319ee149c4a95367909608d29b2c6eb0ced4d8e1a68ac6a6c3193c33b4d3986962e52385cd3904d21c2a9afc1c101694cc630c82929be34c5c6f84d9b838602ba697c63b0d891c2e69c82610e15216e34d885b05011c2e998870b1a5e18b43158d1e9a5f366c31c8d2ea6bb1844360535b86424d4c18c53599a860a746b9470b9a724cc438583b10766015c12e93578c0e4d5630886c4a6a70ebc1d89351820a0c029a2d0e502cd4cde3c78718a66b1a84882518d8a5e463287bc03721ee180a385d3450e16366c68f8d9f266a360c32782651ab20ab43738747046a483c33a470ba68a4cdc6fc870b1a6600dc1328d6f0c061d1c87bc843121619e2385cdf91a5200dc111840f0c9e0efc30190f71092210c44b890b07a619e433b870b0d6623fa9a7cd59269b0ed46b95345a68a37e29a5c08b05254d1669b8d931bfe00dc9a29335055a08dc421890b0dce19dc2078da4a68b0ec41d9864926894d261d783b3268f1ab404b8292a66334e499883b30762181c9a2c05704b94d0e4208234a683212c11c533f8ff21d8299ec61108954cee46f854aa6634cc469c5339a19e228299bd3351b494cc6998803f07b210a46e641e78ba603140f34a99869a2a62877c0f521dd4cc601f933107b14cd61d883b30cca018c12e5331a5f612943e381ef0be64cc43ea875700ee099457a93339aca38143a38df8a6631f640fe83b1076612841fd83fd04b94cbe35090cca65b1f3c3e387830f421c64320851b232d4cae03d9329803202ba993d1f7046d0fc632783f0a64b15d4866532380b2101a990c79f038e0eb298fc19707594c760cb931b8f060eb298cc877104e059a98bc3af07624c56088870506014c4e35086c0963b00fc1ec4ac586964c4c16a82df158a01d458e5313962e2e9c03a82d915754c461d783b3260d4c3e1a58bb8a61b0ebc1d9920290df1bd407a918b05de21bc433881b124a4c2e08d930986a21c5a8c5c34d0696046c8c58716a60f022c14550ef823643bc11c518f80f2463a982c033023643bc3014679881e193c33c53038cb6101a980c6fb01fe13e297fc7c70faa1d6a97ec2370e2e246442352fb807e10ac1ec52f98dea1c5a97bc76912054bd643988869dab3b542078ed6a5e3184c20292f0a5e708bc11682cca5e314342ae46ff8e061bfa977c7690f250bf617e831ca5db027c10281a8a5d71f042ad52e989aa4b9e3e185f2a5cb1a8c36052e383e61612970d0cf0c094b4e38f81470a951ebe05e88dd11ae230447884890f5e4b4a96fc7f30eb545d63f19174a5bb1fdc3ad40c9818e032401452db82fa0de63b48378a5b31f8c2c685e4a5af1fc496952d5840a23c447b88091026066407050a98f8642a416852d3842613242f352d18e52052419852cf828e1c7c2a452cd909620fa965c2e9063d4b2608a8958a58f23d447b8935123e1d3c3dc86ec90f3179c95a887911f94b16863802905ea0d0a961c2f907150fd6045822f07e94b0604580b4a57f131c2578b7aa57b12d45ba52bb841205fc2c79109a212466a95cc34f25494ade5db92b5869e05143908330a2970acc1568e30a1330acc1568e249d2f39541558eec9c3f3cd41558e969283452c4a09099203d068e0d081a31c3d4ace38f92a91276201c46f85e703ae1522958d155045e1614049818d0522186c01450bfa17e4abe15682ab1d214ab60ad855ca2ef1d9c8bb52ab841e05aa954c71f0e954a9e0a2814717654a960a2928ca547060c0e4410b821e042c10052a1a0ea3a4422e9038a53f1aec35c8c0896332c6435c8b14a53b1af435d8b44a53713fc2aa5299825200a294bc13903914a5635c909ca5271ae48065291a13240d2947c42924854a363f491fb841e47ea945c00f003202d2944c21b0b7217b2943c3af030e0802942c18707194a0e12882d2a4830a3c36b9240826704cc65b4af595ea32dc57b84b719212bd657a84cd0972323257acaf5096a2b6a940c6df01ae128292cc14924b106e60dc90daa4ff022c351828ea42f0ea490b527da4f642b465b527b898204ce2548c90824b04940998028a4f300e4056527789fe15628a3c5cd028e451c2f3525d8dbe497293ac2cb03f20d1a939c6ab052149c63b38792a4df05ac41388769297252c0d648819102069a936c03b00f549ae0a9833ea4d344fc03d5267918223da932c599041e45d2931c15b0ab545d68cd91750f2145de3f19176a4c3460c168525f879a0f2c2bf525d81ae0b4292dc18703994966394832ea4af43648aa919ea4ab20e446252538f7e1f0c2c181f521ad49463e087c3249522064188880a49f21f44048379027e0ba41a1524d83ea160a924c251059a0b2c3e89248a4970944168924983f20d128cfc0d7233d019e0338028a48f01148c452458076))) (q (q (ReplayFast.packedGroup 6 0x360e04b86ad089d36061d587a29aff175c2ed8449088e004430491969afb13045994d77926a1d3a6b8c5d90bae355a6b1c343068a0bdc12c8622921f24644874d598bb2175c08385129aaf0f348924d518bae176c6a7c6a1088d351e02c84029a831e040c9838c9a7b1be43b482f09a6f08b411582709a3f018c8e24d178b9a166438885e322da1d2a688c3a722bd340e95f92bd16e133fe1ad834499f70da41484cf780a2093267ac2b9124133ce32d840499930ad46644cf1856a08da677c79f25c933a60ce90fc99cb1dd42be4cd78f1e2e12667c6a30d8933260ce90f1046d330e350844a984f1ab4226492b9ad60674495881b21f9302e13d8236912f025404b838c90cb1cec95648518c12181c24584050032112a204c0590811213e07f82f10f1208da35ac5f9046d0ca612682e710ca214213dd0c9108509e62ba91608487047c18f8d290486146c08f82791992330c67486f501ea09ea13ccd291b26090c08f82790a8a0bae1d7932084f34c4431c8037077e146c385822503f61f5413c8cf119de344468b82a10d221bd411b8841109223fc44b86490caa0f4c67d846708b6102c6818cff011a122c2249277080109e69888639006e146c6a980f504f2354470982a1046e212440d8897023a046c1e9819702be119c20582ea84f337fc1c88639006e1c2c13c82ad046d09e637a80f5077e08944208849108e219c40d891904761c6435a88ff0ca209e419442438486364a3c4c8671081157e2af88410c0617e42fa82ef109e092a2afc86b10ce157a13dc0330c6e1e22121c27b1a52047c1218cda90ff116c672482f9012221a121c2431a1614bc7024243a622090c67793111a7a03d431c80371aa21bd43c4c603075e2124423881b1232047498e871886531bd417782f10e321c5c192832906f61e243a7893510fd090e1218d5285d7333c6cf42798dea03d44208849108e219c40d891905de0bc411d811b0e321c5c192832906de080c2d487df03521d3c49a882e84870a5413a870b075e0ecc5e08b9d05d609e431c8037077e0894121933e84eb0ebc1d883b3184e302c13a8bb084fb03fc13e4b5d8c7200dc11b427d8df613ea13dc27b1af1079e0f3890684f7336c694811f1b26354c01b86390c06210443390d316ba09ec14e931119dd09ee13d8cef269235cc67f845b1a2109ee1b58cd704fa09ec2ff800b05e1335e15e870a96bb00dc31c86031082219c869870b01ea21c414e836b05e217fc15e827c90e34c446a4408385e221c441f404f844a020c027800c958b0ebc1d88c2b07422d722afc24b0bfa0bba08fc11f1a522b141868cf7262e1c2c1128309060a157c66b8d5919e6358c6658d57077e00d429786f301ee4c446b58d3f124a24ac34888cd11fe225c27c86490caa0f4c2a38d5b08ce116c20584011abe122c6ae4cd78abe0c24562830d19ee4c5c9a68cd7076a33d266bccd719b64c4468f83b51a81347e07b86f30a5e00d4385829b057a462c1d883b31729335e1da8d76958b047c66b8d37158a0c146b78309076a35fa562ccf71589303e435824c958b4c3498b83af0f8e1f541868309060a2b146778d471a7e350401a8c0f21fa09b43ac8d4f0e8e459a607c6f30a5e206c49587190f061b1a562c70b075e0ecc5628cf31aae14bc14b82bd173a2e5c2a18397072a2ea42de8b46958b0ed438582bd0f8e0ec43ea83b304da1d646be8747158a303a67bc11f19ee18d468f8d3786120c149a74cf7823e335e69b855f86120c146c083b51ae1047e08f86391b25047e67b8d931b06047c6748d9319ee157c6c1811f19864c5c66b852501ee00dc37986031b0a2124423881b12324c2a08fcd0b023e14942978df09b8f007c00980b0823f00dc30188491036225c1e9840b0166065c08f815f007201ec00c80b09b3f00e49954d8f8026007c0574d8399ee342c6c78d93006e33dc11993170c062124423881b1232336c6cf8d830a4a377a6c1c0370c0621244228865112e206c1e98037075e0ec46c183011b8e03cc8994d8381b61c2c30c8d83199e354425e82bd052a0b9a6e3c039075e0ec41808db3803e02d26cfc0eb007214bc1a4931704620ebc1d880650642371c6cf811b01e603dc1808dc90c3e1144014808d1b65367e2978d9e9b8f14bc98b83af076243f408e8dc901e6119c23283011bd6379430c860b1b471e7c3644d9f875e065c1a8931b0e35363e6c98cf70abe342c98b80371c0a377c6c2cd850c05362631d86889b0b1bcc29380f71082212442388cd1036246427c90fd02361c5c38c82030fbe43a26b5c5270de6446a67bc55f060e0c2c9a7803719ee350e496884b0c0533de66d830b060e4d4c30586190c26041498b823119ee350c39f8d831b0a35246bc86ef0e32010401b861f0e16089447d878f053a210486982bd076a24dc6b58d5d0386023486080ae9b0b00dc70886031092225c1e9840b0d11360e1d783b32695350e98b8cf726a61bbc38b8e0499ef38142918dde8abf08cc2af83070cce1c2c120827092a71d1c38b455f9a16254c01b83bf0e16194498b8225047221044248847103624642af852f1bbe233407b86f321fa046c47f84f909f61c5c38c8203028e10dc3b38593125e1d1c8dd816a8abf33a42af93111aa1157e01b8239262e377c424889710361c2c32883af076203dc292811d07a6) (ReplayFast.packedGroup 6 0x38c43e5823f1dc63b941da87a3242a3bba772c7c30f963bec77087a31dfe301c3418c0506a21c4458a8be7026a0c82771c7c31c6218243e58ef9276618f43d186b905b60ed45d48ee30dbe11d422d8e25220a3b921bdc37b0bcd4ed61288344a7673be471883b51dd54e761288cfe9e37123448a4e318f961f0c3d1823f27660ac49da823f27663cc43c6826f1c613c66390874e9e133c64784845f1e053c6622d84711e3138c615887cb0f861e8c16d8ba90dbe0b9455e86e91e460994075939d1c6224542318f1aa76b301c3c68f30a76708fc77c53b1884a4ebe02c8cf2a75b12dc5ee53ab8eae30129d3c499274e3cba9d4c0390fb21f5c1908319020a4304014805521e94e9e31f909ca74b1f9c39093a38dda1d3c49a891ca73b4e8c942939d168e0e845d453a3a73e4e845d48397172d4e8606582caa73f2af41cb8aaaa73b0e340fa82caa72323dc48f86eca7172ae49c2c2d917493c9e1708f1f85aa308a24cc60927221264158829b047e1ff4769808b051e1b7c48a8ef5271238d622a8ef689331b9c11f939d0cce18243e587c30f46191c6038ef90f1a12649c28f1f08c638d4022938b271d12663e58f2708aa11bc78f8e35112e01148828499271d4e763e587c30f464dec77c44998dbe1264920539b811602c29ccc2db168d4e5e214928f0f961f0c1c4838b063e07a4049818b0a7217bc86084e2a72b03ac9c49393803201ea9c8c23f1e5d4e3e1c69285031e02d29c6c9151e394e2e045938981d64e1e01c80b0a70b1f2c246889708954e0e10c81c8a703051c8fd537f80b210123fec7fd05620abc71947fd9c4e0acc77e449189221ff29bec0f51b5d4dee6038397178948563c68c069eeb024c14743c5878a0ac414b8f92878b401414d8f7483e30f140f8484f8df6213a42dc3c310b545de1079214a28f083c8a349538c52254a664c02f1991345e3ef8d16925718bc495514b8b1a45da3d7c4b30f5d43be01990eea1ef18ac87b4e1fa296387a932c7e324c94db6105921892af0ecc4ab51df8412477a6f2c58f1bc936363158d8c99eb088c67a4ce9805a33a2854c0d3215148460629210a3e706048f951ad896246b22f1c5cd0bc54af63f48912854f0a9c9b6415782ae4af267fc14f19fd4b6e1cd92daa6f31fd44a74937844e24da490c223124142963f890a4a187175c861537783d207d407853758c9e19447a65373881619dc32786511e9e3d3420f845d1e8d3c0620884131e014dc62088f10a6df275c4f184af13a54db603f869104fd4dae8fc828aa6d3034424e53658c564d7601b8602a4c71cec93152fb8c7a4bea9acc721065d4d3e0458087059d4d3600f801301da06fc057534ba13a4d8482c533f83121602995c21b0bd94c8630a860d0d114c760f981eb03954bc600d815525e14c6e32e8404a6171f643e885d902b2156c02e8200a57f12ec25f84bd15e54af612b83449e1f103c2098f0ea577194412652ad860e0c0c0e6520f8bb603341005209841a059a8efc58f23352d0610a820d168146ee35680970b6a11328c3c6d70c45449604a8579089943c604582909c2f1f0c3e587a09bdf1fcc3ab4de582fe37926f3c209034d379610481a89bb7081c9044dd585c20b9455b4dc9869a0d2c5a04daf8dea0bba6d5c7e9041e48a49674d8d881e46426bfd1191b75345626c8dd09a0f00cc878860289b703ac26d4cfb8fd24aea676c223124244f449b4af58382477a48bc867045223fc178868b19f51d56316875511cf483c3014761859e0972002c223010623fc00287608fff186430586c88f9b022c147478b8c8243aa3aac62d26c90fb62078d9683e303fc37d8082814f239c6a88d0f014e34b470188e703e211d46cb41ff8ca2193c89241f19c1235fc04d8dfd07da1f4c3e287570f9a14e43d086451bfa37ac0ff85d503e2176c0788af51baa1e2c3738cba87db0c4c89c40a791ce35446fe91c51086242c31688e70baa176c0538ced1a2a1b9c23786771a0e102c26c40a79bfa029c8e28841055600bc11185d90bae176c6f28449088e01f400c868b0c221d543ff86e717e22fe45ee89eb08ee379c1f68daa8fff212c31682231bde36bc1e2864f107e1bcc70b40a79bfa029c29c85d50bae176c2248447003218443aa87ff09be203603b84d88fff026c0ff85d503e2176c078842f2166376c23a8d8c814f4714422891710922034155802f0c5a17542eb85db089217042df844700fa065c3c1868b014e036c06f84df0ffe376a473c8e71a1e4ab48c391bb0f9a1f143d18dc8a37717542eb91baa30f14e48c352ad9be2461a8e2c02f0c5a0aac11b51638c8a458a8ddc1c50b81170e0cb87830b85462e35182909ab314d46ac51898d3623fa8c3cd9719fb11746dd4ced8bb2176c328864f19da461c67e51399c121d1c6b45133a4aa121a1f6c4f507da1fe22b2c8d70a95158e2b28563227144962ec85db1a76461c6d4511b80924622476c62d005e08da473cdf708c236ea441c5d70bb644623a4c749126a24121bdd16d0e9d013e37a881d0c6a0efc11d80f50e321c5c101817f1a7a0bc417785950ae20e6c0a288e711da21d44418839256a013c1bd4e118bb2176c7084e138c0e4d72708c059083e100a6f8c641233937ae2148b1c9bcb17642eb85db0892111c00f8ddd8c3214626e4c5d50bae16fa6c2c5d70bb6)) (q (ReplayFast.packedGroup 6 0xa20b6c7cb0f861e8a0b4c16d03ae05a20d3c1dd034d034e20280d305951afe9c984e10dbe0a3a249c6bf092608fc85f4499a5765052249c4930d7e1264304823f21ba019407180e91dae09a4a09860d0c121f643eb93a121e20fd476ec37d06393b5e86e80eb00ea019403b86bf092608fc304860704e24ebc9fa941304e21b7c12882c7080a3b74a198ed7082230c41a58b2ca1bb126435f8493047e00e430687d90fae1d0ca08868504d249a46bb90dd2792506aa08c743282209c2a19ceed28630a6c768542f83164302a16c039281950ae3f591f0a853395c1598feaa84f3f6414d8f6a8e870b843a1541da17a3f643738fd6a80b43c404583a5016938cea028e32892709bc249537196760f7c59944938d7e12641878493217d4aee25d8ac29033014495d449389320c3c24980eb275e038c074806d00ea01dc13286bf0c12504c1a486090c0e1f643eb8d772742206410090f1011604fc1d48e299e424dc479643a987222cb4106816b1046222c8a083a918e5124e24c830f1c521afca0e84929daf3b5c14d8f12a84b468c26f4493861e124c85f4d1b85c2346a249c7d90fae00e4934817702e213742498201261702249855423811a02c2a0cd419059538a624c86bf061e38a485f542185be2bda714c6bf09320c3c9d787430dbe38a403982650f8643742f993bd0162022c90a4e2984ca181c7145269a72600e498592689c530c3c9d787431a361b7ca108e1f282e10449bf8e28a84335dc36f830f0fb21f5c3e1803921ba49a40b882010be60b248599214a4d34e4c3ec87d7007223ac934541f81d642fa714ce2905663c4aa0ec4290c8d506e1009419819e02c2a0bcf25056638b2a0ac2e105aa3052799c193071d3c7635e8c729e133c2478e8f0d08b23cca76ecedd1e69504e3e6940ea8230b1ca07cf2f05363b6a719cedf053238ca76ec29b1db9503605893c7819e4f1aa02c2b30536388a9facf25242a0acc16387cd1c594f6e3f5820d27e94ef616f93b395b212a457952159e4a0a6c76c4eef85be129c56c4eeb841a1e12764c7cb0f86485275ac4331ced3ace0a38145187935de0fa93db0595346e16f8ace95870b54610474385be0b5456146f18e861bc267fc6df09b1215e84086e72105206636f88568e871bac3748ec88de33ad43738eb28d7f12641c8823f0e86501435f868500ee01e41388ab9162a082c16c8ba504a22edc1a593e7180a1fac97a92b68d7f2f441c887d127ce30143f586bf0cce09a43788b1500ea33fc55c8bb704220d343908785877635dc44546f18fd608341a883bb1116208c9de46bf87224f9c60287eb0d9a09c435f8b1500ea2ae416c8211174a1b7c1288bdd176e12cc1a68eed0776223440a88c327651afe12087eb13ce27ac1c886250d9a08341a883bb1dda346c775888b110e19b4411887510ba05ac95b81e3174a0b0c3488eef0e82240c3c286f110321afaa05c7c30fa21d7aa02c74309320d241c88363180a1faca02807700f22ae458a8211281550163f583490d9a1f445e8940d162a01d40b8806915720b641088ba507761b7c4468bdd2636230c05e84b30ab65014244540d8fd60d24106940b8776222c411816b028a0d545db5409a4c62fc2a03c20d095e4832a02c3df17e1500e3f49401841e179a994c00f26514ffe25493d4a61706cc05648a3828a47ea42bd31b08020064069930b23f20dfc165485390ae0932060c853114603029fec6b917a94ebe9fe86e9275d4ff679a86eb1e494fee0b8855aa7bf13749ebc21d0be54f4e1728aaca75f1b9c791539380224e4a79bc2bd17291d0e9ef823f09321f449f393d70cce1a149fd8ee904d24fb49f9938d0dbe1d0c374891b85ca0d3448d8075161a2c241a2813f02b62c44767c71f114d246e9e98aa88e871f9c79b8ecf0e86246a9c6caa700ea0b6c583491b9e6e18f478686670dbe246c20693af1e25246e36f82bb044a0efc69a86250d9a3c94376849112363c4c481865500a21bc412690c912021a6434b938d1dbd4fee9eb868527ce0e440018f2f0dd20d449fcc26927ee199c9fc48a787be46842a588d7114d4fe636687d115764fa49fc834b0dbe4e8420b8bb917be09cc453834110fa22ec17482f309122f1c0ef8374a7f31f449f4834b0dbe2ee45ef834507be056c5f953f786a22f4a9fad2b525eb4bd41dd53f385ca2c2c03a8aaca7e30b6c1a58ba704a22ee29f7c34d16114fb655d93eb80ea2c5a9f4c2db174d4f9e3e187d127cb1a0c3ac53e386a2000a9f0c7c30fa21d6a9efc23f04de4f5a8f8c20d23e14f5e9eb8f2ca7bb24c449e8873111e0cc40eb83baa7b70dfc04991f8a7b30dfc14853d78dce3cba9eac20d24194f4e67f93bea7a3042410053cf89a217ca9e6c07d08954f2e10a837aa79307e486293c781160b2a86ec1ed037a437416553c5a32a179a9e1c3df0a954f063ab8abaa77f0b9454a53bd82d604fc0a28345176d4ade1208251256d4eee1a193b9827e05aa9dbc21524194ece05e93a981c2118c24343a9875202d29d3c2e51561202e8c0880b214948363f8920d214948562db87a09dff0b6c5cc4ee58dbe137a771c74721412aee1728aba9297080c4a54aa785b60b945534e31838e02ca55ec2e515791266306860909324e9c7188ee305620a6c11f87fd1da6022c14782c927513b8e3e18499274e) (q (ReplayFast.packedGroup 6 0x1a1420586250cf612442148923046e210c485934a924700dc0178e668cf73a1484491c51086242c33b867b06a219447ec82651ead23e636f93848d67124c00286b30dbe1d0c36f866b271523be413816a8d67124c0028233217e1aca13dccf704f6180a359c4dd0d6520660ad83448d67124c002866b0d661a0c6028ab917a22f7425986090c0e1b8415d86250fa209bc134937f11de2064887884110d6506c1a8834d162a4e745db48199cd6206471b48ef9eae413c40cc93719ed1ace26e8493000a248c3358ab917a22f7425986090c0e1b8415d82330c4a1f449bf88ef04e20d2473f910f1082434c43586b3103205c42ad8bf107be412a40ccab917a212cc9ba86cd162a23e440c8f5291f312cc05e8f4d11f21222477c60726fe182437082bb0c4a0b1c1288265176e38c488788411086434c435890b054e1acc7b588ef1f0538c63e187d11d0639343ac8e870e8e3012491c66b15722f445ee84b309ba420a47cc24b117e208c9b648ef869a193c33a48118c4a2044887884121a621ac15388ef092210a423a8f4b19ee406a477cf551f2233dc48a904d20ce107c47748118c4a3a0c71d8491085239bc491827b19ed1afe2638ab68d67182430386e126fe0aec82682a71f220b1c67b8f548cd74abc55386df06de19ac34286b3085212ac42b46b38d0a2a9c36f82bb0c4a1acc01782371082434c35f86e7054e118c23a9023122a3dfa35fcaa70dbe0dbc25586bf0922420a35fcaa70d0a1acc312802f05761afc11b884110d6416486e88191ec11afe03c8265115e3f8a359c685154e1b7c15d86090c4a3a4437389231cca210486986b308b6204473d89151c8519ae55386df06de0aec312860727a60c8c9bf866b0d7e18f4134902d221e210443590171c62137447c8f46a02f2a9c36f832309ba11d480b502d954e1b7c19193d306de0aec81683e307c243d449b824ca1eb137471b502d954e1b7c19184dd1cd51afe33586e70c0e2a9c36f937f06464f4c1b782bb0c4a1afc816910f108221ac26e8f551c624132816c6e7154e1b7c191902c8d7f1b9c55386df06460aec16386bea05b13747414923846e443c01b8e648cd72a9c36f832327a61894366866b0cce1a0c1348abb0fce1bb448e88a9082e248c49bc86b2685248e55386df06464f4c1b782bb1c6213747ab466b8c0e2a9c36f937f06464f4c1b782bb126e0f3c491826509ba3a148448f57209e471433583e31ef7303c4204eef803601ea491caa70dbe0c8c9e987c30d9a1f443ac8abb0fce19cc3768419110a248a49bc607154e1b7c9bf832327a6137449b4e3187c60f841264937a05a4224207904e90230a9c49b827f279a39ea392c6f911fd1afe26e8e831f221936887913d054d0dbe1728aae86474b9c5e484b91559001624987c3000a0aa415682950e861b7c1918039016602c40458f7b1c6206f4a128f930be24ef2191c2e1000b0c8c04d84930f861b347778ab905b208445d286df17ba02f487a86bf15722e9436f8bdd017a174c1088079162a27ac01c86850136189436680b1095a022c9e380e1048209941288811101e2edc43a88bb028a0d2c198848710120cac7eb8f6b0c9a1c94347836f000943d655c82d9174a1b7c5ee80bd0422026c3e186cd21ea1afe25280e1101e22ec24380b30d7e137a87acab905b22e9403c8b15007202c425693c704ca09447ec834b176d3bbe55386df1dde43d405984df236e1ae455e50f5954e01e401c868501624f1c13288af28393bbe553807900723bbca068aa704ca0b1c4578f709ddf2a9c01c82731dde5062816d02d0dd64102777c07904ca000c457caa704a24aec9df834f27ce2aea35fc433234616bc5fc432386461d0c36f84dd0c1a124c191926904661d0c15482ad052a1afc87a806922de1b7c68d8eef115d1afe36f87d70f86099435f84a521664f5ca08526985c20c8a457c0390fb21f5c8028f9301160b2447588ae8d7f1b7c30686090fb21f5c13286bf00d205dc0b8916f040213741648f928d7f1f5c9349411200a1afc7bd43238136124c11986cd0fa20c8c55c8bd105b208445d286df17ba02f425980e1101e22ec24483dd07be2fc498d921b21e94c6e36f8bdd17a22ae405e84b30d9a084404d80e1101e22ec24483df17e20f743e893fb04ca1b7c5ee8bd1157202f425982110136038440988f70fae504496b8bfe8647124c11987d1154e4f4c36f832321ea01a498d939d09ba504a8b7c039011245bc93c5413954e1b7c97382bb0466189495d941304e218f43418abb069a302e7de941b006e302aa0dcf3b1f8a33de32a8cf6a8274aec134941d27ce0d3455d50f580721f643eb926900f64e4c029805521ea0c82191caa70dbe13741915411807201ec9c9805300aa49e48fc821b250d0c8e13793d3154e1b7c973832306ce4f2655d86f18ce64202191c26504de4f4c55386df25ce0aec01c82330c4a1f643eb807b27260134029805521ea1bc40198237108221ac9e4832306ba092455d86731ea94f261b193c8a7eb07ac2f953c995764efc33987e706924aec39081450e9e24ec498893d104e21cc447832f05d2083490483bb022a0e4418f52e7899612c455752bb85ca2aa286ed09d1d1e11d481b4ed7827e156a12dc3d1207106b610f92e6835706ac0ea81ac83af1f643eb90c7250e08048fc818304b6) (ReplayFast.packedGroup 6 0xd547de46b386921acc13841d78c0e01dc36680010d6218ec03a8f4b0dbe4dfc321862503ae1ac460786c683af1b3435880770c763d2c0eb86f1179d075e065806d00ee183c30686cd1d5a4fcc5a692b904322eb40788251278e075a607c6cd1e961b7c7a682db1e862f3c589867306a23c8c8268fd7046a0f841f182651082303c7aa4f438d9a1f4475693f327ee4ffc95c8395175a2ef41288f429e9b2f247568bda9e973bfc33d8ead27d138f60a38e3c9e8f0bcc6884f4385e634440f983469e8305149ac4f398b0615f40c6915c9d5b19cc10a88849d0f1f2c3e18391073a1e942dd8aa49ce30b7c5634e6f8fe246d485248798fd221e2721c20d25e938f61ef871f0a9538c65918c4116be0e749ea4879841e21e26ecc7ed0bcd2ebe2d68582960f183c3069222931f2ed45d784b5276d248e3a18aa72715124e77f8bd084f72c1c16d8b14828719cc44240018002183c24992af0285000613d86070c1e000403b898f0dbe4dfc065806d00ea0194491849302860a5415682330c1a18243ec87d701d603a46ec82c7011643c41fa82712182062c1a4810b040204243658e3105c20ea2718c2ad05c22ccc59d83df20ba3ea4756905321de149c82f4dd99f3e3e1c7c986eb08222cb213dc60f000201dc4c7849302860aac156826f04f52f1e17082d51635248e307800100ee248a1d4c06d0c1e183430487d90f961f5c074808b21e243040c58201027e04241d4838a9247263c30784930002050c15682ab12463a4413293a100da032c307860d0c121f643e587d701d2022c87890c103160804084838b0c125012491c60f0002248c249814305560a5415682330c0e263c36f937f04f609c416382511c8a3dc47cf8f8701d63e4c208834b186109ee30386df26fe0aec312863d04d209ec119826927420194065860f0c1a18243ec87d701d24f1c87883f52182062c10081090639263e307849302860aac14a82ad1d2218243e68f9c926f436c0ae492385c2050a47cc4d5234d239e390834f0e9d09ee71e8e71124609ea442c7ed2722179a0a1c60f000201dc0a144178b461e520a1c7c30fa2105c137875702851c963f891fa8287050c307800117a21f0c39284a50976469c5ff47258286183c0008075162a105c60287eb041a09bc1a48493046618343668725176e1c840a291f102d60e4440f882702da21cc49d8c0726f64d643a5864705d21e343c393971bb2240a392c355082d1a3610f92e8882f050c9f38c050c1e00040a1807527c62c521bdc10d0401050e307800111ce050c16d87ef17320d8c36f8bc90ba601d4585834917a60d545d68721028a083436691f102d60e4440f882702da240c49d8bd50f0e1d2a0a1c8e7097a0d8c0a1432da20222220a1c60f0002124c47387ef05b601d40a193ed11f201d431286cd0ba619cc4c7834904460d5411a8b0910821c84435874f127624c449c888510e6240c48f84170dda33dc1f0868d0e4a0cb20a1c60f0002124c473837b043e0b6c132826f069208cc312893706aa08d4420886b2742032c3f7806d00ca183c30687cb02862ee40a291f1072205b460483a1072e2d645e38283030e4b0c8604143841a1fbc307860d0fb21f5c33990e902860e440b68e3102d604fc0a282011776024c1d08bb3222e2d22718c825115610641e7864682871f643eb942b027e05140a18201049235dc7a04e1f87be416249bc60f0002124c473837b043e182430387c3126d0dee1b18e1f0dbe0dec25884c717b50dee03a87ef05b60d2471893ed162619cc10a837b0e420d545844e318fde09941378349041a38c4600867306aa2ed471dc721028a439a71bd0e502d538c63f783490c4a45dc6058033028a050c11b884110d609247af867306aa2ee270fc2db271a4fa45d184c725720d545ca4c0b8fda131c8fd48e78f861f449f280030c1e124c11988e704e2000403a86b2926f1b8426a85f28d671acc9c693ed04a24fba473c60f000201d424986250c0e18f413488e716164fdc16d8b990dbe4e849bf8bc9126e12ac605493781d62454488491b896a4ae2473c60f000201d44738002922342e472a8e4908b6392a473c2db11ce12c447c8351174e1b7c5ef48f9a71a1b7c58648e7876a239c9fc93ec91cf09a433387d106a24e3436f891a90ef0d4458346b386a24fc233dc2db174519ae25a8bc90dbe3bfa326c3910f45124632a83f6800b1e8c5ea4001892608cc00286b30d0a193472280010cf609c2000c2ad055619ac11986851c3e1244742840b0c4a099471e86510cee2424435800105761d0a000c651081600043aa44918816189424884291ce2248c40ac8e726c119ee16387428c9b1acc24980050cd62ae432682d90cf520460b5880fa1ca1d2a33dcba50dbe12b45ee464d91f201e458a820b0d0a08cc30486070f861b343e886e117ba0aec05e867b0c9a1244214880f04e21d7c60292b710ee205446193a8901f02f4342840b0c4a1b341328811101e0384887884312164d8433b865108ea3d0a407c80f117612249b093671221193630486070dc20aec5ee8079162a082c3428625126e09941638251176e38c4726864d1ed538c61a793e7180924de20586250d9a204449b910f1082210c869890b054e4dcc33b8651122a3ce249bc0bd01c238dc4078651117619dc244890910d633da33dc079162a))))) (q (q (q (ReplayFast.packedGroup 6 0x1594a15436d85be01dc3a186430c760db42b2c14519fe2b1a1b6c2df15e61fac9de91fa849b07a42c041e3800218ec3e187d10eae03ec12685650dbe075c00087c303c60db416f93df15350db600081d701f609340f18075049a075c3e1800101f61b1c596821f0c820db42f791b7166e1e7c58183d1073a3fc20f1c6070aca1b7c9bf86410c8618ec3e881e31a36508427090af0df20aa416f8a9b15e64e7410a93632419078e30385650dbe4dfc3668075165a2ccc5a18b3f0fd6085425785e711ea23c446d88bb159e4dc459d84890e3e078c9e14acf842a1fac36f8075166612bc2f388f5126a032c03680650c82190c307860d0fb2303c591834d1e324edc1c9839d05520a5c5938b031daa0a0c10c91168acb1d0c03a8bc6849b000431d87c30fa21d5c126436d843e17bc2db86c6849b083407d82df03ae000432086430c76181c3e8824d0e862b3ca1086df082a4dfc56c847f15d20db41d48ed728550ea61cf8e8715f10db616f8ad9159e2bcc27090af280e0aa437c424d81f6075c00086430c76181c3e587c306da1b7c065937f0752087c363824d082a15943d285bb000609949d08c1505062d045b78c71192232b41ef8ff8982b032c307860d0fb21f2c3eb90c123f2062c9e8838a96831f643eb8b410126475a2b2c6df041a0e4460a8c71192232b40a383df02d647c440f87ad0ac930561c887eb28563d0c1288eb2882b33fc718424d8f86087c32086430c76303c4a78e31043e181c36f937f019601b4032820d05aa189460a813f03e6055461491f1285605ac3d68c7119223114650881f104a129c1e8887311563c1420a833107c20f8c12690d50ce938c61a8834b188930a6306860b0f961f0c1c88393073a1e9433185bb07162db260ac60f0c1a182c3ec87d70fa2157408590c1128e145a1d4c36d0dbe03ec0eb80010c8618ec3e88c15075232dc93d8cad0fe2051c8fd834b19fe31121d4c7d10002075c07d836d0dbe3054303937f0196057c321863b0fae1fac1a8800304ca4e846148c650752051c8f88e2985520abc7174c2986a21fac065820d185233fc759868d23e212941548e289853322c23f8ca8982b181c9bf806d0c86183c3068c0f0ab604fc3658b41196e49ec622834b0e492d063f5835123e2000c15482af04ca4f1c717468d86a2057c9ea872525720e4c09f8e3118520864943436d80ca083407d82d503ae000432086430c12181c3708c1518461a343f5835115860db42038c1d028e43a4a15872505523c021b6c3510006182430386e1019a019416a87d906da0d54606436d86a2051495c942b094a0e741b68b5a960f0f7c71e847f11ba076446084888df32d0479140fb83ae0004321863b01f601dc55c82d9174a01dc55c86df17ba02f42e9821100f22c543e187d10df22ffc48e8b5727560d4467f8bb7028a50ac0b5839107420e5440f8c07178a21cc404935902f60ba48af46f98dbe2f743e187d1096e4eac95c8cff176d03ee0eb80010c7618943038b0715720b645d286df26fe03ec58a86df0f864f7c3e8939d176e2ae45e886df17ba2ffc96b88f511b6479c90d8bf081f72f443e187d10eae1b7c5ee82110d9a30141a880fb281211fe0a38e3d06e711fc0b540fb980a0d443f584b3017a174c10889eb13ce2edc390814526da207c43988bb120620241978489090e1a5c1b980fb0df20f840414b078c761f0c3e893ab00ea2c545e886410c121f0c5838bff043e1a345ee86c70bde16dc2d68be717f2111c7ab4b0786a21fac32184bb160d3dfe6038b571e9b16841d0880a960f45dc9ea92b9022a0e445db835506412aae3e191a8915f16dc2a24885886641821b6c219160e03c2191c20f1109075e000863b0f861f441b682e127820b841b689d103ae0004321832300e601e4457891d181e4aec17093bf028a0b9454f820d0f961f0ca15816b07220e541d0881f15562af443987a526b216dc1748d11063e062c09e491da36e1b1a191c7ef05c21b7c35886cd27a60c8c33986ed123a24d460792bb154f0d3478c48af8c8618ec1a488af04e127463a18aa686db075c000863b0c12181c3e187d10d1a1b84363875705c201dc03a86430c761acc7a693f3179201dc3e184ab0ba608345e989d10fde1ac431287cb0d9a303c5d681450e4250ac0b58f0f0722207c33487a510e6238c48185870b5a16ec9ac8bcd169a0db4219817f0eda07c42b74f4d8f86087c320863b0c1217cc2f780eb0b6e16b42238f4d17be2fa45fd8f5787a210cc80f4f4d8ce640dc7a5d07308ba3a3a7a1c7d90fae0e446bb91d723e13c3e3f393a291c3055428b4829828a0f7c394854b11ba23844608829235a07640b54f05a0563c2c07582ab1cc9075e17081d6981f190c31d8cfe83af0004321863b0d621f0c36687d103ae2a9c36f836f181e37543ab84b500f24efc10682e515761acc95c928d1bb24aec0f1814711e22acc45d848907ba498a67fc25106aa09c2607caa70dbe1f0c36687d127a642cc6ea8ead2781075e000863b0fa21f0c3ab807700021ac416d8ba303ae1b3467f8f4a974719ac5d18bcf0dbe12c45ed466b898e19aa0ebc0010c761f0c3e8875703ad2d067878f0483af0004358863b00ee01d43f786410c861b347a586df03ae4fb45a08bd318022f7c4428dd911e222ec35991fb03c605142448bb9081e) (ReplayFast.packedGroup 6 0x279455981f1274e074c54f86c50dda4aec86a8ec911162af41d083ba83e30d4436f836f0ba60b944b380010dba1b6433587ef000a1b343e886ed25761b144ee84ab153e20a438f866f028e1c4435c874b1e1e24ec498866911be21cc48192f7259e4d643b281f093cb2aec00086dd0db219ac17280050f8627949d381d30e9a1b1476482fb157a4e7c1d6929293cb1f4400086dd0db219ac002841525761b7c1b782e50f861b144ee8a9f236e468c55e85af0d72111c55a843320e927760a28351041a1fbc3e587c302324824411888b07760e441d087a31579247e8d2914090532af4412c5bb1c2d1bb61aa89dc882b09440ad90f90e0a0d1a002c2bb000200142058ba3082a375403a8b1316221b7436c91c90dbe2f6c20587d10dda2fbc9178bb5069620a2376c20d0fde27944f186df0f961f0c36687d124464bc45da8145069643048f8816b0722209448f90af0cce09a437693a10d620a0c3d18bc3072e300a588cb1100ea2c4a588cc010ce61b7420587ef0dbe1b643e8820d06a22c4494390e917dd2c461a8820d0fde2ed40a28e370d65277612889dc882b1054586c7c30fa227ce1b1875a931f1f449174415a41a1fb415d800508162e8c36c86dd0dbe00043e882151bb223d44548935082a263c35993ec931f4ba4205939d250e2c3458b8b110ce6468220ac2bb000a102c5d187ed0dbe105448d88a3131d1d363e587d10a021c1a359c673154d105600086df0dba1b6400282bb08162e8c0af86890fa20944943937f0e9a2f7c5f9841507be0d241da86b31ff20c241a0474d842a376447a89350fda1f2c3e186cd0ce63ab41a88f5921d21d3435883910f1a1e8c5fa498f842a376447a89350f961f0c366891b1772263c3398ead07221d34358878d13e54a1e128815b26fe0d1c90a8864a41b1f0c3e8920d250e0d949df52878dbe001415d840b17461f4436e84e100021b64335920d245e4aec1a583631fa548be128835d13b9488e128835d1031483636f800500021b7420584e105762e8c34493c88d6f48bc1dd4005800a2f3c03b8dd48cdf19bc35b8f0e93af010409e478784a2488a002c0050f0e275c03a92691615275e9e993bf06ce48323c3c005250e4b9c3c382bb25191e1e3e886cd0f861f2c00086df0dba1b6497389d725ea08546ec88f511e21fb436c800127d624d42e687cb0f861b34390834d12064edc3a583910f0e43548878bf4a5eb1f4497a8b0b273a2eb297ac07725cd4ba603a8b0893e71e8c5dd49dd85ee0d024ebd0e70fda17344eb89ef23ae188c25a939d13ba273c10a834d0e5237649db86c511ea23c41c8893512061d2c3c387a313e54b9e36c86dd0dbe00043e88abb06de4efc335939d257612d41728215069a2acc6ec92b7a1aa23d2946c07717454a1e002928700ee4fca943c6d90dba00043e88abb277e19ac9ce875125764e9c390834d042a1b7c1b784b50db200043e587c3276e345c1c8910f157942be3e187d106c61d62335c2e5215d0b2628081598ab215540ac8404800b19ac164928d00024a1c2608004a51b0d24906832386962eb2002d0e7041e1fb436c86dd0f961f0c36687d1251a05149e2811524d227549db862307220d8c18d875905f6199c5de8323072e1ac400252af879a0f242aa528da4d22eb2943d3d324d30d8c90642c980021f44128835d0591246e1a8930e8cd749a448d8bad0cd64ae45e9491b8dbe49a403b8abb06de246c95d526984a200043e88355059349241a0822f0592496617b82f3229a008c8fc522382b60d1c87c921584620f343828622a41b1f0c3e886870ebd475e4c689910c4527be4f789f10c45275e4eb89d90c4547264f189e50c4546d636e86df0fa246569bf921aa1ab1ca40a487cb0fa2236c43a90d486cb0d943ad516f86e64b3a89ec20f02324654849510f8d8a1e8a880c1471b564aa429393c4a1eb1dbc0c08570a1df1c7c46b89310e9d2f365ea89491799439e117822d274143562a4925909ca42e617487068ea314048a4474d8ea21eb43a650af92d625a431150618a02155282fc0010d89417628090f89f273e4c90a5053872e1da43888790a09f216c161504d92760f7c0a4933a9bcb08242f088f3014a20b46f2502d88ee3982470c55b11c21552622c20f0b2e14bc622501ba102409c207904a9f270ab47c94f579eae503a80bc2ad1e410cb63ef839f041a0cb47c14f939f260a547924fa9873e4eda7cac4a909762ca27c3c76906ed3e0e1cf835122813d661a893d49eaf0a541568f9c9e871d1c8404e459fae3f142078fbc882f1f7c3888416835702941d18119035538ce7228e329e47208c1c88f1991160eea782c20f1a2e1c443d992649e030d449ea8391072e0e845cb8b47030e0e2c17482f31e822e5276bc5b5239120ce9a2874a83571af42d481ab10661e5276ac7e90bcd31168ca85e098530bcc8864c159f2a0af47ac4c0f829215225a0d3c723f12cee5db8aaf257230122b2c4cd0ac92b3e1288270955f4eb455c4565896a2aba20acc0117e61fb49c043a98ce64e92060c0c119ed078e0a287e725724aac375882712763c620ebc4c7064503ee5ee8bff17e21fc40a384a923f500060eb80fb03c601dc03c800106db0b7c54d4001800218ec3e187d10eae03ec0f180770e861b7c0eb80010c8618eca1082df082a0db41d482df0e86)) (q (ReplayFast.packedGroup 6 0x121208bc4b3180a27a44f6914d0dbe2f74107811717e21d445db834f21aa23d42548ed4822f30143f489e913da453436f8bdd20ba2edc0a2834f042103ee00280c10fa2045c35984b30f7a1b7c3e187d1105e2edc1a580fa905f0d743ad47bd8dbe1f4403a9223162a2edc0a2834b129201d458a8bdd17fe1fc4108d1fb095e01dc5e84117800a0aec06080db05ce21844338001042212cc6028be717e21b7c5ee87c30d9a045c5ff8351043e01dc5e885f3094a2c1a08bc1470dbe2f742e989e913da45343e587c30d9a083c3f48751176e0d3c08b90d5227a301c47a8b5723360eac2c387a48ea327a44f6856b956a4532108c0c1000a0844259c075162908460028c050182000436c86dd0dbe1f4403b9287176e12cc106821089671fac6024211828a0014060835117ce0aec06d82e710c2219c36f8bdd0ba6000436c87cb0f861b3408b8c070d8a1e8c1c8942a822f05143908be1127624c441388731206059c9ac81171a79030636f800517ba174c00089e913da45343e187d1157202f406084b3162a4e745db82110ea22fc40a487ad180a0d342b58bff043a17bc4a781d30b56301c5ab8bf9074245040bf882e8ad72ae41088aaf0ad51eb63e187d106c915ae3f8834d256e179a259cab913d227b48a686df17ba1b743e187d10f5a2ffc2b58c05118a4b743ab8bf106ba199c3438147176e2f4439484b3114d15ae3d68bff1572082c36f8bdd017a174c4f489ed229a1b643e186cd06a21ef45f881470e3e074c5ab86c501663b24256809f180e1f7c55a85a9176e3a3486a85ab117e20d44828bf90ad6121a3dec6df17ba174c3e186cd0fa210542808559176e15540f5872107ba17bc2f993790b5612946038bf909121f7c3b391fc8f5b2ae410589e913da453436f8bdd0dba1f0c36687d1155e1ef44628bf1028e1eb45d18bd08f5b02f41ef87af0912152c45d87ad244d23163e187d117460b223dec6df155e2ae410589e913da45343e88c051daa23d43de8bf10dda2edc1a790d48f7b1b7c5ee8aaf157202f4366820b180a3b5447888bb09120f744f489ed229a1f4483040c1800a2ae45f3893d12921b7c0028bdd017a174c00089e913da453436c87cb0f861b343e88c0501822c549ce821d176e17cc1a682110fd61c8425287bd17e2052486a8bcd111620d41dd817b07224dec407c2fb07151ef610e85f3094a174c8a4921b0a120f745fc8489118a230444787bd07761d9c1c8910f180d03060028c050dbe2f7405e800113d227b48a687d104160d440608bf1028e2f22060c00506a2082c36f8bdd017a00044f489ed229a1b7415d86cd0fa2151c20a8bb7101e12b40604bd596ae0e84603480f882a2edc0a2820b17ba02f42e9840b101e4db40ac8c07103e14248db880917f205fc5ab40c1828a1c845ea8be1180e46dc5ab811902ce207c43988bb01812f863ef87110e952f5649d8931118621cc060c48901820cc25e4cbc9180e1bb45db87eb095a2f3638f85d30f961b3486a88bf106a2414243817b0ad610c45d78bf89793051c10587df0e2238dc9544ab58fa21bb2407c7df0e221bb45db834f0e42203c9b6493d800a2ffc5f38001156a1b7c557926917a2138449e4ba38d0e1d5a59dc5e11623464c0b24ab595722ffc10986df155e2f9c5ee80bd13d227b48a686cd0fa230143f485e711ea23c445d848907ba2ad458a939d24362edc5f8834d21a92ad636f8aaf1572301410987e90bce23d449a87d1156a2fc4880834f0dda2eda55ac41516752ace00b8023016907c63ec87d721b604f2002c00503e225263e886b2927b0f5491e4795a1aa3c62359c36325b90dbe76086e71d7d07c636e8001000a07c403b8689043e439c36c86df0f861acc362879506de19cc49e436f8db21b1436f87c313aa253c1b7914c8f2b1b6436286dd0dbe1f0c5ef89ef1d924a7c0e98c0916b20e844a485a90f2a2fea4f2c25113bb49641a0493d8bde42742db85ab0d72111c5fe8be1086641ca1b7c1d317aa1ae45a683a10b520dbc3cac5ab210e40440c983ac8d6707c403b86b317a62fa400086dd0db21a2436283d507a2279437390388d671b7400081f100ee1a243ca83d527e619cc4f287e700ee1b7c3e88b0f17ae4e748da8bb117c61c8482686b28f2b1b74000800503e201dc34486d90dbe1f2c3e186cd0fa21b141ea879513ba19cc4f284bd0ce61f9c03b8bd7041a0d443378be3250e2ec41d486b30d7224f45f5888f0b760eec1c887a693bb01dc87393f713aa2f2c8a689dd236e2f524eec6df1792174c3f387cb0d9a1f4438886ed175a1c840a2874b126221cc97b9359177a0ba40c383a507151e5600081f100ee0f5436c86c50dba1a2436f87cb0f861b343e887950ce627744f2c3d1206d277625e86730fce2f5c10683510cde2f8c9438bb107521acc35c893d17d6223c32683ba8f2b00040f880770db21b1487387d127ee27548a686ed17962d34106879517aa04643f387cb0f862eb44b3c14511bf482479187a28f2b16943f387110d720e843ca866ba3fe0eea1b7cbc9179a2d320f8c6dd0dbe00043e8866b08161a241b78abb0ce607c49df939d25760d848ca840105ca2acc1a683df1f9120a60c38d108cdf43bc71e466ba7a607c403c93be8cd33f8c8968fbe83e3001436c86dd00021f0c3e882e50fde08343358abb06a2) (q (ReplayFast.packedGroup 6 0x143e1942106a20b7c57c820d1f062224494888d1062222c49a839f13d62b840e980b3154a16a405281a90d7a05fc74a85ab15e127ae3f5871113d62f8455287b30436453c3c8474d961a15ac36c86dd000a00043e88cb715062a0465c87df229a0e7c1a8820d0776222c49a8b0710ea1f443768c410e42051419790d505d21d346544b078fbe327c3888be125521c8465487871881252e3e587c3069e0514326894a956b045c76449dd8002045a46fd3450e9d231618790be8d1b19cc84e41ab8e2206aa2b5c0050d1a15ac1708b428ad71a340008b070dbe00145868b2d166612bc2b58b23069a4edc7d4839d168a2314581456b934626942b54375841205f46ec911506e91a360008b070dbe0014346927b161a2a2c5468c711922453455a8e31280e3ea41ce8cbb118a2e4a346cb07000a237c58689dd0d1a12ec36f8b958952315a346c0cb0fae177434649dd91be00044ee49e5a1ce032c3e889e491bf083c0008b070cae177436f80050fa242cc2708ed511ea208c68d88df0de21bb4738834f26da2e52583c077160d2e6e84c8e968ecb0bec688408381ea1d940414b07800a2c34a108b0d000a0db45838b0d0bba1b7c0028e71277a4ae25cad3b71f520e441088af8961b0b840024b078fa21bb403b88de93bb439c06587d104a20d544ee493385c22a3246fc005000220cc8a68805000920ce17082df1305201617082df13091e9e117822d046249d23a8c2e1151d1026204842e8cd7464c2f04005961a001207dc4af07be179c93391ee800b19ac07d8005270a01d455c466b91be03ec60288050f861d440e98351100a1d4410d80fb000a00043e587c317ce045c3358c070dc316ec1d587a68cd708343f587cb0b461b845db882f178a0e5c33590528dc31c4410687eb0e4220cc3a5811512661b84494905317891d46402875106a203ec00280010f862e949c28b57041a2ae410f81171d92301c1d09141111a230c2f785f30b56129426a8bf924222f72557c1470fd60e848f848638ba647cc3b78862834f080c0d383ba8ea303ec0008b5706a22f9c3f5820d023227ac60381170b4a05b41c883a707761d445e24967841a1fac3e587c312cd27ae08c820d0742169c8a081a7911622344118831034d20ce0a287211065201607d8b1501f62014602498f83d61562402c0fb17fe20144c780011189263e4c7880493cf12a4908498f86a203ec0008b5704220e44480c59f1015201607d8bff06a2201448080fb000a263c10c813913ce1b860c386e093cf301c5e283970b3a202a4c7c0fb1efd25261c48f750715201607d8804927b063c1474805841e1f2c6038be706a23d347828d1716ae4dec390882f176d0fae1f58804926307e4078490181f62ae400280fb270923e6280855891bf2c5407dc00501f64e3245fc1150349218608c83d11d4507c610f806d03e11b863e583a5250a20d40e440fb961a03ea1d4d193233503ee07d80050f860ea430986190dc223e443048818f961f0c2de87a090c3001433d800511024fa2259c3f90aa90ea600293e9110219ec1d491b7000a1f0c9f488810cf60ea40e9800527d212cc48d87ad110219ec1d488610d72000408b87210fce1b3417387110b462f8470a90a31262240c2d7876705b62e821d4c00527d212cc48d87ad110219ec0a2800127320ea443081171d92000408b800504061f9c3e587c305ce046446f43a9800a220433d80fb0f861b348d483a91dfd2206002888110c20004108839109823d62440c20f000a1f2c44047ad85b62e521d4c6b9097a0ea2361c69d0d8512ce3e184b30f5a074c45f48dd85b62e6a45fc7ad000a4fa400088bf10c223161d58210917f00143e5867b041e22063f384c10bce23d443a82db1e0120be0c383a505e60e2a3d6c005096600043d6811706aa20bc7648860905f00149f48001022e1ae41a88fe28f5b00149cc93e90cf60d44002882f10c200041088391110200043d648a7845a08c41a048818b0e202a417c00506aa080c3f387d10b42466c47a88f1104621f441793ba906b1a9c3e6482f85d20bcc96d882e84231f2c3e182108f5b045c70b41a7834e059a259c355096600149f482e70002045c33787ad06a220d23d6c00510c119be3e587c31b0112ce00282e727d212cc33787ac90c723944a6466f800a4e641a88119040600140a3871f0fce03ec0b38827127619bc3a747ad85b62e7a259c0050fa24fa4173835510321eb425987830e221ae436390a08967001425983ab10c30b6c5d448358f061c4435c86c71fd51eb60028355221a0bcc17487d110320b9c9f48005105e4e641018119106a1eb425948358b4e1ef2417c2db172d1ef696d839b02fa22023d6c0052732046410187e70722169416d835107762e5c3a8c88d106245f232bc6570d1119be33980771dfd12ce002800105b61f0c3ec87d70f96197c11689cd22b62ea2173c2db173908463d181178d3a1b1207dc00513a1030636d9186800b00043e882bb0dbe1b7400289e913da453406080db05ce218c07d8117118a1eb45f88b1524d22f4410886b317fd084610686df17ba1fc425785e711ea236c4c791e7176d045e4f489ed229a1bbc36f8bdd0db21b7436687d1180a045c5ff807717a21b147648c070fbe0b245f884b307be129c4f589e706a238f433788dd0ce219b44608901086a) (ReplayFast.packedGroup 6 0x5925fdcc4106962cfa4f9c7c30fa227cc0414bc3820a04f25b5cbc316d60e4c5aa4be3873a0e545e24bc3873a0e545e14be1910e1c1a5e6c355114e358a49ed173127a457a5e4d00f0e8e402a580c215041a081c5804111822215025b0c76702fe16542b84b0596c20d2c5824ba386020c7a5d0c8b911e52e7e6e48c42865319541944a1b9436269a5cec21d279d2e4e22e8fca971f07cc0fc809921892d16109809f0b3e46ba59bc17f228d2cae028824e964f04e40e84b238b4e46f258dc6b925dd2c362db87a490c7164443144ad895a322a16cc2e505b23062583cfd316073d0c8424afd84263b522f3c2150bcd1f5e3eb802895e7044428b4ad98b5a1e82564d22d11111e16390834d0f0912460288490953b00e403d4a99953a0d4454c4a9d953a0d2c5644ac18fd64f2a55fc1e90be12ad656c8ac1157d2a6e54d8ab495b30b6456c4a9b85ca2a6a56cc2e518392ad655a8af295830b6c5744a9b85b2308254bca9b05ca0b6c54b4a9b95360b6458d4ab585b62b02557d0272106116c8314aab802a00840574aa59c720af47204a6f8dd64af2535cf951656129c5984a5d869a2bf24cac34d1329296e7e38fe1081e3efa50dc34b143527ae7df840d1f8d27963cf91aa865301441944967822a45da3ebc7d90fae04241bd494f831e50ba4a5c21f019a135407849338fde0eea498c34304ca0d1a480c231021a4302444c7eb0775221e083813c910339647ff845d1fe1218680286e72005215e22e8ea690671ae48a54831819a12723c2c7eb0f09143e2878706904b0d3459148058fd63baa3cac8570dd61ba484e478782ae4b123b2cf61057a3e723a8cf99057a3d723a6d1ab09b1100632e84008ddf18ec32b41a78fb21f2c3eb87c3034d1b86352844a8dbb0224043820080bb017420246a78d4e0a3a338c0930401020e0418079000a0b8433882df15ee1f440418743273a2b1c1a686df15b21b7468d8361232a2ba420083df1f8d027604e92c88ce301d404141a78cbe09720c1c217025a0d840e6807100d2060c0c28029045608c418b4083800a020c0d38bc68cdf188428b41a7800a0b540d3466d85e634440f983428c9b0f341e3853a882f010405a82c9803e04f2108c21926ee072a0d5c1f5071d069e58682c90106001400087cb0f86308c0d38b5b022e06ac10886e1158508461088881183108461a8820d0432165c2f1880b11ea0e4c4118c11242e061c35382108357020c58681a716b6308c00287c3184a1af4106839f1f06223444488071252105c60c81ab03a62b0a0d5c7df0b3a466a0d3cb0d0106308c1648005035630940d387c3073a15ac561821f129d15ae1a88900834f2c340418c23000a069c60c41ab961a020c61182c9000a1f0c2b5821f0d7a16a40d58c1907461f7c1018f83111224a493885ef0b56307a0d5c7df035515ae58680831846308423fc3511e9910560f58930865f0d4455742c981061d0c002425b8b1e05fc87942118fb21f5c14780c7277208020f8c6a70519020e00280010ad6020c58689a513462d0c59f914d05be2a6c03b81f1022e3b2459b866d16460d3410891b7160508463f5839d040e169405283bb111a20c40d48ddb02f61d9459341f180ee2cb44d189a5229a1b7c36e87d10d862d140f882c926e2100435e905883e301dc596825b166d020e00080830422045c764841500020cbc0418211022e2c341ea847f104a31c465080cb172607c4430447f961a1054000832f0106084408b86d90dba1b7c00287cb0f861f4423f866d236e1932336c117043e1f0c4f2806d04d617cc9ca90be8c9b1fac36f87cb0f861b340d38b7b16be1c843d18e17074e161c2d68b6d10c62e3a0d3c3510fd6069a23fcc5f0c9a31ec1a887eb041a0eec44588db1c7a325c3c38c39028a50aa0d3c39d023216940d34415865e2aac108c32f01062c342b58005000232dc1a887eb041a105410883910776223441881171102385c5c885870b6202940d4817f196510568738a83229a1f4464f8117082a1bb4620441586a2259c08c866f17210cbe58680052842020c2b5832f00022ad43e88005000220cc402914d06a20b7c10687eb15c2045c20a8ae90dda39c47438794882b1f448db8415154a39c408c85a5014a252a197c2df15e5020e58686dd0dbe001400087d10d8627ac87380831266324465d914d00ee31c419782c9195a100435e8e1e865f01dc638825b1941020e0008005161a1d344f5820d21ce1b7436f87c30fa20d448d4832f01061d446498c73229a0b2423f8cae81070d4410686dd0dbe1f441cf91411116236c336914d05920d441cf820d2282222c3f586df0d9a1f443388083028e47c2041c6ef06a20e7c1069141111624d443a8823110e1fac5358c7f14de174c3768c3d1d661c8404146718fa2319486a86ed186119b651d8a4f1c7a4abc538432f80021f0c0028b0d0e9a27ac36191a921ce1f441ea832f0ea2328c639914d07a219b43768c468cdb0d443f5814520720ac48f8432f86a21fac106839f2282222c444893512520cbc3888be10f66168c3c8432f86a20e7c1069141111624d443a88db1046221c3f590e70db21b7436f86cd0fa2317c52f8a5d18f6296c71e914d0ba6325c377878718721c840a28083954e0cbc48192f7241219b4338808284b70f5435e825a93d71d3400086c3161a)))) (q (q (ReplayFast.packedGroup 6 0x35ac23780db1af633740e38045011a02ba1f8c23908ce00ac6ca846b08de37d466e8533214d08e611c863f1c0233041f8924719b90fc6703802b07e214cc28d8c9f19ba107c87543f18a3600ac70384a5007e2c7420f8df519ba369c1f888a1113e433c46488b11a623784662928124fe352c0428db9265e023427f86eb22a1331622993351b71330611c863f0056381c01f8b1d232e107c28d846d1bea14cc64fcda7193e378265ec52d1a19327e1f893391a6118fe6ca8e010056114436286a11b7102162e985cf010a1a6c21e42398056102c2098b1d1b2900ae703802b0c8218fc700863d1bf6102c11c92431bc214cc44e42398c8a00fc20583d70a3634ac698889d11a614e442582391a1922762358df4847300cc11c463f8056381c31f889c8c8f1fdc838463f8c4a18243228647197a1b940228d2b055a18fc2e985cd099e11ac22a80db1bea36e404690cd264a02bc2d98de10b5e070c64f85271a1932f63208e009197006c09e46478c8e191469546478c8e337244ec02b0c7a37ea422c5af2655191e2e985cd0dd6471406f912c8c7f211411a402b805636521f9c041226500ae01584651be900ae23486470c7e381c8b9860f0c1a182431285cb19ba232c2918d351a6200ac01a88cf113a0fc42338451197a190c6898dad198237140e183f3198932f6307860d0c12172c65e8ceb1a42348c02c81c3198b02348828029020244a2465c6471196190c69548cb8b0e1824233845119cd191e31f86671c0e45cc119864708d21b1c22880370ba617343cf8cc501b61bac26793411195331631280371a6a182c6628cd51b6a02cc6e385b50b7a145a662c625006e34d430586091c16336466685751bda309c6628cc7053a14bc5ba4e0ba64a433486180b28c7f381c8b9863e9bdb14d48b042798a6a09e21f9c5d30ba2013402c83f31b5934d62918dec8c7f18fc294852308ce11a42288d348c7f1894234846508ce114431f8d351bdb0f4c8bf8d309a6b1824673863b19c6382c6e093251bd1339e7068ce71b8a4c946f64d318b9e174437984f68c7f00dc698863b0c7e34d2698c0371a62190c2338e0ea2e745cc6ca84131bf544a601c90cd092e02342bc9129040146560468028a2e745cc6ca518781121b7487f80e9153945ce31d915b88ce38028a8c5d30ba2173425284cf01b602bc9958ca8a29f19141ec514b810e023486b43f18ba617441f85147820e00a289ec1eb0aad44de3979148a26707048d8512d899e2116464884485df1bec1775115855e0dac15e91509cdf085473741f183e24d1c86b510f87621cc43ed43318e3a1f44198824105a1309e04b8c26a203153c907466580c61992879c3ab0f5143be39787588043005401080b080b7016c12e50e38c36183436450d59cc239b42078e8e8ccb19942024ec58e6e156a1c0c38124e53a9e31b92fc8e033b1475384591d5d1bf638086fd0fb542be06782ce9c2f190470b83d89ad3049c09b91829acb35a46b282008e5b1cb43958622a15b3f747f285231f7d428e1af91d4a13316dc2f550718e5e1d5a834c3f9226241860fc84a0a0bb1cc49ce50538882128a826c4d107f24a02812c21927061e7c0e550118e5e156a7fdc6610fb5100668f82d10dbe10027e4c7f70bdd346e97980292306015c16842d3845a0b4a558cab105ca0b7c5f34af79a362ab41728bd095c32bdc16f8c0495632b841708ab093a7274c4ea802880bb184c02e4fb98a360f4492190269f5301241eb4f998b7a1ea27cac7bf0f921d5a7c1c7f70be53dfe31c85251eeb03dc9824e4583be121a612ce45184a3f042068fc89ad718bc6b5492b805a24aa7a1c58921c5360631c8d809a7b070c69e46a78fea1a9a616c777185923e639988f8975f1dd45d746ed8e6a1bb27a0c73124453c8e1a78f409e331ccc8304f0f8fee46a276bc7751dad206639d88188ac7173c2b14f058ba644ca400c14510013c0623784551c9539f68348e7d08ce11bc22a8e5a9d671b7c1e58eb30dc13bfe22a8fba9dd740d4746845d20e13b5610f85f09623083c5884ec994e229ec2738a5e9d731a942234e7d9cfa115c23490249cfb399c2288e7c9d6700848a64ead9c6e406a752d0271d2f11cc73f4e87a016104c7f84e739cfe418c22e90269ce345842da88869c7b10342098ffa9c6f12f425d84a71915387e3208b1c993711647394b7b8b26167c64d4b7196f62dc25bac037264d2dc65b884ab16e9385e0088cc29c2b0bcc8b94ddb88de115473b4dd596a20e545e04dc996ba18e401b91f69b670c845e183189b0318c43158f349ac718b43198639208134f60208535110d345e0098db299731bcc38c4cb7994628d42608a38994712ec25e8a8098e31b5c86688308d4f16dc2f842c7858e1a9a3ebc2310fad2bce01a852f226d1c163828af298af505c1568e850556505a623ce330009310e25e84a717b92dee25e84a716f52ef6638834d18612d965b2839d072a2ef25b2cb4d07262d92620c22b047a00a261ec91b27de2c5a61cce5508ae3f42616c3a707193096722841308223ee2582ca5d16092f8e085851296db2f8c5ab839316d929761a88a5c973f42b46374b219b922e7c1a88b2094374fdc5854995932a286a60eceb90a463a9260cc17f0b1e379a608c4811459302611f86c4932b0d444ca4c03986212d46164bfd841a) (ReplayFast.packedGroup 6 0xd963f9836480df174c2e68a4b1492174463e8495077608e4015889d00de13fc2a0803b099e10946ce8ccd08ce11a4707933519c501be703802b04720eec24a889d0ba617345258a490ba231f42e58c791bf64ec4280806f0aae155468481f303d607ec0aa863f0b0a1114922406f8b9a174c24a867d00de2b5c2628c8a8cfb381c01583bb092a174c2e68c7904722274252842f0a02174463e9263186a14245258a490f4207cc0a886cb1662227c46f8583088a188c33e87bb191914062e985cd149629243ba877d191e19f4280489f8ba217342e98c7d18f21e840a88e0700560eec24a889d094a10bc2858575113e323c38886871919227e1dd8e070b6a33423d0ce0700560eec24a889d094a10bc2e885cd0ba631f42858a4b1492156c80887c10f9218fc6468711191e1e842ba85b5113d1e862e985cd0776381c0158495113a32343888c8f0ba231f428587a50f420eac350889f80f2334244ec5d30b9a292c52485d118fa107c01f84cf232d14063888c8c899f13fc78c929b0aae1f2439b81f30d96188c2228584892b00ac2e985cd092a31542678b1d0a99133e2808239099d14069bf8495877600ac2e684a5092a0f3462e85090a0228d4060878507fe188c21f90d7019a2b342628c6e8f0b030424d84a1087e07e476286228a0312541dd8c5d09fe00ac28083d50a9b36542068da68a0312541dd8c5d0a1213fc1e6802b0b9a0ffc2a6843f07aa1404311454d9ad6129486c8c5d092a1534015857921ae03342e68a9a8af31f0c32b826f0eb5144e32d9322892b125462e44cf8cb637ea24ac3bb094a0fc426787d10f96125497185588a03295c1e88d94899f08e46fd84a507e2133c2a983bb03f2435c21f83ff079200ac0fd8b1d0a2600ac2e5857922761b04280457980561a22289c5cd113914068ad8d94899f12941f883ff07920eec01585cd0ab21f24399849721ae10fc3118a351ad612941f883ff0056156439991690776110421f87c9092e1cbc3ea83c921f208e470385cd0c7e00545428a1307b212fc4bf84cf031215e429d807514ae227c68444cf8462172c0ed85cd04020e3c10c8a2313820e543c2449783ea125c2c243bb8b9a0eec46443f18aae15540fc87d109410eee1dd85d10b9e329c25e8aef18c10eee5198501047200ac70384a50776146c28987b7099e0fe41ff868907e11ede7c1872f131d0eee51984a50a02381c3db85d30b9e076c3d88acb0ab245242aa81eb0bda3e0c2c388b10b722b545bb8b2f190e3224642835107421ae490083ba95ab2b2c25285010ab207ac2f987c31f0607e42aa8a33047200ac1fc83ff21ae1a249898e0f163a08e42338d9c9163173c6898c9d07f212f44584acb8a0212943e085f303d6155c10e85eb0b0e472c8d3872f1466173c56585d30b9e07840ed87b116ee2b545978c8719120d441d092ed245a0eea519c4a50a0208e470385cf159247343fa91a70be607ac10e8a3321f2144c2ac872f15ca2b2e1fc8aca95cb174c2e78c7716ee2cbc6198c8702321eee1a587ba9467173c2e88ae5098a329a280ca330a022bbe2e885cf194e131403b8ae495931fd484c4a338a021294703823915de28cc2e983f90b9e3214172807715a928ce2e985cf0a2628cc2f987c10f86156c0fc807709422b541728c8494674a242e985cf03c2076c0f581ed043e08742ad90110f821f442f590990942161c6448c87165e2ddc56a83a106a22b2497645138ba6173c28981eb03da087410d855b20221f442508c77190e2cbc5bb811918d5144e7c185f30f821f0c3fa855b20c2344a280c51315de32cc1e682390056174c2e785d1094a2bc43e187f70fea2b2c6bd8c6118a628cc6348c6d0a02127c25086b907fe1a2431186a11c1d35ee01585d30b9e12946b586890cb6128425e8c849ad708e46fd4af195de12942e791a71595144e2e784a51c0e2bbc659851315972bc45658c6895e312fc25e8af08a27172c8d3821f0f861f1c3fb87f50bda042c68985c70a26145c24f84a10c32153c85d82009a27174c2e784cf18ed32ce2e985cf196612f462980cd159713145654cb38ba6173c6428c69019a12fc5784aef8b9a23262e788c90b9a173c65984c500ee2bba684cd131b2214bc6844d138a46344a1f8c51b07e1352e24d849d0fa207e42ae4d358ba2173465485d10b9a129441884c515cd34863ba85849a27149c67c4ce7893612743e5924c99b300ac1ea4193832647b2668c5cd0ba62de428d8b31198204646c38cf908ae04f40208cd099ab13fc2d88ce4957f1fd455f4ccd9b8211446ce4cc795be131464b44cf8ba6173c2674abf8b5a2afc5d74cc588aa3682660c4650a4611a4228852f1b7e33546808d3d1b69328e62c871118b51df63bc877d0c45327e31b851f0f1e32e2635c3510f75237e297852d1b311eee3dd81db03ca1ec446f4c67819a1282631c6351a6931762e885cd18c612f465448cf95da1c4457548c998ce12f465948c7812a1132458cc5d18da1c44635489f913e18fc365813d0aba041432d87070c45227e00a802502790b2600882c8913b328c51a463f8cb21ccc31144cf990e1c4464443f19bd20f542918d9c87b714cc01f83da847308e42338d95113a0fc401584cf08162c72267c2390dca00ac70385d30b9a11546f08db9233a34342938d31119e23344638925099e)) (q (ReplayFast.packedGroup 6 0x1a84226467d9fe63fbc2088fec8cdf19fc34186228c7f24dc10044cf899e392472684511c95133e2678fbd08ae3eea267c46917250cb630b860f0d11043e23384ce820f4cac08781c30baa086c42285f30f821f1c0368107065915e63828318821f211499585b9043617cc3e0806d065a4abc3e391cd0baa15e40878415038e19bc118831e821f1b1c31f92af0ab2156c02c810f0402483c06380e3089239f22bcd1cd04364cac2dc806d065a21142f987c10c7e17543e392af045619bc36385791cf919be07180a9036a44fc910410f821e19bc90f4107836210542ac81070c4237b2083d2af0ab2080408380c88c7f490c8cb841f0c1623822fac62b0c6a427a2afd11d08de119c730432d80ee0cb22a6c54d1bb6418c2318e7e8a9b420c748845720e9125e94f8c050d7a32ea215d027210a148c83d43fd87fa4062196c06d043617cc3e387c30fba4cac2dc8587108a3e0c8e685d52486157c07180a90386071c0da86c717c644fc100854d027e319c03a85f50c7e00a48638109065a09b41378316865b1b1c3ca867d065a2cb45de8c73073e47c2196d01b1d0e129c158842b092e324c648832d166519f65f38bd117ba129c7dc463f845e185c307822b0d121e547ab89e88beb1b1c9908795151e3b244f686bd211d172e30e860f0d8116a630384068abf086c422855f0af3252c91d84488aef184430486888abf4cac8e686c70b72490c73e42d3845e0b4a2a6c403080e127c308844c86f70ec40a9837b0a131cc41a1450585ea0cfa280d21f0391136e1a58b148493157c420800910d60922267c3cf10aa11a42328e94897f3b0481c8525211d012e025914e894313045ed4495857a0fe2222c5d50bb6136a20ec6371a8632e21ffc04126bd0ff682d852320a10fee07b85270de613ea1fcc07f07ab0f542fb85f507e3214c13f43d5846e0eec42085fb21a609fa1ddcf7b046d0b662d0820922e908e6397855483c3239446c4191841244220c6c5ad21bd04ee0c8818c80df00e48ca4067843e17b2015c4a51c0e00ac11c83bb00ce01bc09d85f303da078416c83fd21ae12746fd87d107f215e216cc1e100ce129409d85f303de07b40f583bb0bd616ac8d3806f0056172c16c897912ee0fc41ea87d1018214242ac43d58efa1f6c86b8733087e188a16cc1e100ce129409d83bb0bd616ac03784c5097e317c82682d883c3019c1dd84a5027617ac2d591a70ba60fec03384a5027617cc0f781eb077617ac2d585ad234e01bc0158e070ba6172c222872f20221d5c3db85770fb61b0c0f0841d07a90786703802b0776019c252813b0bd60ffc2f9821d03c1111624a84c5092d0ffe2ba8445233a133a1fdcc7b098a2b4209dc3ff094a0eec033806f0f820fec09d85d3094231ec262807715a112862e98e0700ce1fdc3fa813b092e131424a807707fd125e64987111921125656e871115b50ffe25283bb00ce01bc3e083fb02761fd43fb82391c0e174c1ff842b194637ec9d8854c8857313c25e8c7a87ff12941dd806700de1f0466c83fb8b5649dc0f585ec82771294037813b0f861f04834413b894a00ac1dd806f0f824abc1f880670fee04ea1f8c6130c2e0ffc3c2413b8d1235aa037c0670056174c2e8806f02761f0c3fb87f5190232c465684c50d720fc4575413b894a019c2e985d1234e0fec03383bb094a17ac2d591a70ba2331c03384a50be607b41dd85eb0b56469c11c802b1c0e174409d844521b22ad20f0ccc1198a361a09dc3d50a0237ec20e849c80df019c1dd802b1c0e174c2e884a502760784388806f0bd617cc2d681ed19060ff486b406f9c0e0784388813b00ce0eec01585d30ba21fd4641806f093e0ff6280844483c3129403383bb0ba617440f08c750b5617b410f83fb98fe131456941e18276019c1dd802b094a07842d58ac90c9a17ac99585ed24a607a40f6821f087e4c4c84384a10ba20fec25f84c518ca29b48e943fb8ba22bb45748aa30d7216a470641e18776019c09d84a5005617440f087f5192e326426286b915be0fc624f93131c0107862e881e103b61ec42f591a7239617cc2c385ad15be2df410e8c99013e2cd41d083510d6d04ee03383bb1c0e174425287c30bd6469c2d685ab198e01be39f8711119e13146574067892a019c11c84251bf5019e252806f1c0e0eec2158067088a125424d849d0fa207e48988d3480cf10ac0378495077600ac2e885cd094a141403383c907f20ff41fd8a67192a1df429d8541092e161c2d885b3022a32ac5c383f1088204ec94c43f18ba2173453381db0326435c62687d1018242e43de40678a0a01bc1dd85d10b9a12941f88c9500ce11049b4406787761294015849500de10ac21785cd0ba20fc45348a670a8218fc3bc803b2502306c33e84a10fa232a438384c5020a019c573467d8ba2173406687a115cd18fe060849b087e1a043114505885601bc1dd802b0b9617442e684a5079a18fc33e8a67192a141c28280c109361284220857b0aea07b40fe92450a8918fe1e6806f092a0eec01585d10b9a12941fc83fb14ce325428280c10c4610fc86c90d71836033431f87a185ba32a233ec50909fe295c3c2442b892a08e42158dfa8c7f17442e6897f15ce0fe428487848a03146c8cb8049197a37d42ba84cf9a1a149c6f0418d831a00a2222cd950a4614a46f085751be9) (q (ReplayFast.packedGroup 6 0x1bcc293811e823b00b40058d9301ea354c98b8ddf1c0a1bcc6f88d73248e342c6a4851b01ee066c6948033023e23ec424881b074204720cdc0f51aa607ec0fe81ef03ee066a016c3911c0a03d46a993171bbe002c6c981fb03fa1f1c0f781f707621f5466d827d1bfe37c468581c9005a06746748d67108e22746948305048909f670280f51aa64c5c6ef800b1b2624ac6858247a6a6182c8ce42459aca1d6c0bc8b0483370c1413e411f8c6e00cc6a1871881eb002c6c9811f1a5219140cd919d0e1607bc0fb81fb03fa047c694819b0626359419287d50f8e1d6c70280f51af2002c6c983c70f9e0ebc1d88df30f4a1e3c6248c2b06a20e54592818316c5066e08f8d2901ea0ba413a411f875e0ecc08f8d49261a4d1c9888dff1b6e118c66d411f81ea35e408d870b075e0ecc1b582bd172d046e15b829d048a37fa07ac00b1b261c2c0fd81fd03de07dc08d8d2901ea0c446b28325033637fc08f82b9054221c466d419b823634a438581ef03ee07ec0fe80f506223594192800b1b26047c98682951a91047e3ea87c70eb60ec45dc8c3d266604d48c740f58016364c08f8cdb048e37fc32080f507820f0c6d28db70d421b24429879f1b9a11b46f940f5823e336c08d8d29048e37fc9868d49053e01fc0058d930c82342c07a80330e16089401f8e05124221043fc805103363692123c11f19b6046c6948d0b00661c2c1d783b3233218cc42082a31a924d1c146828b1b6e1a2c03e83c3048e3812151c11b1a52047c66d870b057a24fa0cdc41f07b1047e0058d93008a342c07a811b1a5200cc1d7811f1c0a1bd4490863710822124423881b1232066c6ff924705d6146c996931f0239066e37a93111a92002c6c980450e1625543488df3038e46c405a8db700fa0f0c123411fa622352408d82951a51046e0058d930e1607ec0fe87c703de07dc1d887d5062a0c3c7028d0b1aca05e43ad86f501ea0c946d78867187a249408d8cdb2622352414d8dff248e146c4a9826d1bf1046e14c8d49261a0acc6ff400b83f607f43e381ef03ee0ec43ea800b1bfe046c9868d49023e066c151830f1aca05e43ad829918790a8e1538d530336342c08f809b001637fc9868d49075e07bc0fb8d7903920a8c0ce836b16950a9e0cd8d0b023e026c08d83cf03f60ebc0fe87c703de07dc1d887d5262e0c141848e050a823adc6b281790eb635e40e48b83033a29720cdc11b062a35e40fd81fd03de07dc153411f823607ec0fe81ef03ee066c6bc811f054f0c4c13ec3b51ac9047e1e7811f0236066c13ac26b0635066e1e7811f1aa6046c0058dff19b64c346a4870b03f607f40f781f7062a0c3c1758e051a1615146b2852f064a09d208dcd291c0a09f408d819b1af109169868d48833700dc44e884121a609146a9870b08ba36dc9a491151a91046e1228d531c0a00dc31c800b1bfe1c2c0fd81fd03de07dc9868d49053e08dc4208867023614bc68583111aca0c946d780090929046e0058dff0c7238141228d53006e4c346a4829f046e21242398df30f3e211c48c881b108201fc37a83bf0e16089465f8ea708ba1c646db87df0d4209fc6fc93330ca2254c3a0831111fe342c34a869901ea08ec08d890703362004477427f8c761b0213ecd29001637fc1e78cdb048609f46bc82eb07e637cc22c8db684fb002c6ff83b324fe35241228d530dea00dc31c829d11f60dac4208847109e434c48c8ddf050236dc350932f264a230499b8df2848b4c5c6ef8e050de6148c1e7811f006e18e40058dff0f8e1f541229353060e0c2c309875b1af20ad45ba8ea7081636249994245a62e377c7028523079e047c31c800b1bfe07ec0fe87c703de07dc1d887d51a1603dc6648d79261a0c0c6a48d6502f21d6c14f8c3c8017002c70241e1857a0a9a005c3af076609f41228d7905de34a401b81e10a5e342c2918ddf262e354c318870b0d220a8411b884121a6219c1768daf00160af413f42ed8e1607ec0fe81ef03ee0c941888d64848b0bbc694803703c2148c6ef93171aa61bd431886b1077e1c2c11287cf075e1f1c1d983910f1a200c3d1884110ce116c6db93491a921a441b582ed11fe091460942ef83c2148c6ef93171aa614bc68585291be61ac438581fb0f9e07f43e381ef03ee0c543d18d7908ea336c98881c31a920c4c1b58d65064a2b120f0c3af0766078413ecd49268e116c6db424790ce089437a80f511fe1fe41238dae83c3078423a846708b611c466d8dcd1b6e37cc020808d0386444a0f0c4751a161a4431883cf077e1c2c66d8243023e010c6a986f501ea116c23888c91b6e377c0f088170476065c8d841e1844a219c46688ff05de0bc413e93010caa194c1b891d903c24792464c6f500861a4431883bf0e160894233845b08e237346db8df3011a15d4224848b1b4a195447f88170476065c05a48c18a4614a46ef85751be522c691491e6913f176490945738dfe0c020ecc4330ede06048f9857311d207644608486913b18dc67848538916106c70b4845811a06b424f483384320732407ce3116851f8601d91468f7b051441c47bb898220ca3dbc7b7167e12ac59847b7895235f23d8c1f307151e862c584330ae7179491885728f0b1dec407477989862d12399c7e1163519c6145808f0ce10bb637a836b05d911ae236846b1ccd1ade07f82ee8d03) (ReplayFast.packedGroup 6 0x212c46684f909f60f941f3883f08761fe229ec2230c661a3c9668236849f0f1c1e583cd049e295412783cd0a7a147429490908a7b093c1e583cd0a7a1164835453d800a093c01183c9079614f4823840d20c611cc9c48e768a7b00143a8824f0816007400b807b0ac216641e683c70a791d4612783c707960f343a88a55a03e40bc2b08b3f0a7616661e583cd14aa165492f89c10afa298c0f487bf0bde166259fc3cd078e40bc28f903a8ea30f1c1e589d308b2119407590628a7b04d429e424f800a0f1c1e48f2b206a41542079097078e40d401b863907924154011861b04de09a411b8fdf1eba21040288655077621ac15d8751049e0a4c1928faf06fa0ed48044aef878e0f2c577903a96570bbc739901f08ae398258dc3c707962202575d0e313b34a8458d901f08c639824e9ceeb1656407c2308e608cef008c00b8d9a800b0014013801d0046005c1e483cb13a619dc2168aeb1e2e3c44790848113b2297456d89cd12d60b744f64aeb8046009c00e801713a6187c306861b0c2a0f2c1e68dc915d60bbc0588ab315b6041c4ec91c9095241fc83d81c30a4a3ac233bc023004e007400b89d3000a0f1c1e483cb085e19dc8239389166b11747364b1b88b62c6a33bc023004e007400b89d3078e0f242178005166a18e433b4b3587963c5c0119389165d19de0118027003a005c4e983c7079210bc1e58b5d1086242c9c48f4b0c1a186c1e383cb0c9e19dc37386c525410016013801d00460f1c00b83c920323c1c4e98005166a10b481b864f0c5a08d403b884312d6242c1728676966b0f1c1e5901f07924064813849b090227621fcc02f07f12cc6306861b1b4642fa597c45d1c5d2cae22c84731ced2c964f991b8963711d473b47b185e60d0419f87c90f612bc61e383cd062a150456e8a2e95df3a4c22e907695d70f2c1e684590a3a41aa573ca5d14052b961e383cb079a407c291906a95c31f243df875a95bf19545954add878e0f3453aceb720763b0c2929090943b28744328a7495b70f241e584d310612b561e583cd1a412b4e0e2854095a31354418492f8b1a24bc4e44acb8b5a1652562c11522d52aee1e483cd0aad2ad63628e32954728544328a68950b25bc432897a94ff29fc54387ed151929fe3f387e9150526fe1e383cd150924be4978a88937326bc43289bc925f163c53f45a78c1a186c362459587960f34672458d8b1a16542d08a768b1b270c2c689be8b3316642d385a114b116664dc8599138522f68e388bd125d2a6e04f811c950b04e42a14a678b5e270252ec6df14b91ebe1ef87af23cd29761e483cb01ae128a51ac3c7079a28d252bc72f255d28d684590350a46426a519c3c9079a288e0a8855694270f4481a49c18312497a4c7c5a30b2229fa4bcca5f05c2276a3d5c0d70f551426179850892ab38a477c493f9dba0c8249bcd1f24ba351a495c79b0f2e1f6a477c6fd0a2d23a6330873b26450e660be859f073202940c848e1a04e42142978eb091bf162c2cf859716fd236623a845d1b85233e4678e2b00623c0a467c02f006e396a464c6610e5e4c8a460c47308ba36f244ec21f1f0521c634e869f0fb50dce1b98ea508da3982430c145069e4aaa429c2c5243a462a428c2f30759213e3df87069093421475890631e4233b47c7481ba43e086410080f10152431a40bcd110d8d200e3cb854490031cc43afc7f30ebd1f3e34e86a323711e3e77c82ab1cb11dae55c93ad17fd1d5601987548dc34974370876a8db30a1c36c91b88f1b116c7e5476b922a0b323a0c5030d83055406142eb81a20baa313cd631b023c343138f0a8d333b8c84e447b88f63f4a34ad34f24f11a2e10f80f088f711ec7df465383da05e2318cae105c22aea309d25d122915be48a8e7c8a7342d443044f58fa21f0c3ab8082892b3a242918e9285db1a8c17644858c6a463223ec6a11f9911ee2338fe287e70334063844a87d7447c79e43c19fae11447e743bfa69e02c2182c45108b6420a177c30505dd0dce2328e9686e33cc47618315201d0c16228845d1cfd0bbe83184691ced0bb68c5828d011e0b42175c44321ad0ae63508c08856f148c84f42b5828e0dcc96942a78fee43ba152c0cb05a10a8e03d803d04e1030e3978558817f10cc0bf892f014a15bc3da876b0eda11ec0d2847d09ea121c2428631006a02fc06183ea853b1a8c878427d898e481c6ec424789161992122cc27233e1122048c091091e11220f8c5391f510736428848b07b2003c008933d08090686245840483370944168411f8e62428a08ec17d073606a208dc28b01a207c207ac34b243100b6840826f1fa5002e07a8d53262e377c0058df3005a35e408e8d0b061a34a47028c9f0c6e24b4425811b046904760168d79001637cc07a8d53262e377c3e787c703de07dc08a81a10a42073470287a50a7e335a016c1f701ea354c98b87cf001616046f981ef0f8e17bc6ef81fb03fa1f54184830b060634a47028d0b1aca1d6c31b80330a3e03dc20e93051a0e16542d083511969002e07a8d53262e377c0fd81fd03de07dc70286f3001635e4184830b060634a46858d650c6e00cc29380f70c064c1442389192611002e70280f51aa64c5c6ef800b1b2607ec0fe87c703de07dc1d887d5005a04746ff878d048e342c08f8d29060a4c446b2875b02f235241528c3c823f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9b42fa826107920f3484690571ebe195412542b7844a09b4135875d056e0c5418480071f661d1c7d842b7856e0894136826b0eba402c8078fa30e8e0c3400342b7876a089607c800504d609b401183c707920f3452d8fdd1fca148c1128fa1061a0c248b58fb5145e0abc21793891c9d089607c826b079a3f747f2852304c23cf41368fe10ca20f241e38a5b0eba17d41128327056e3ed418a8af122d6001c03c899d0e8a47c215bc00504d60f347ee80ff1fca1bcc1308f3d04da3f8432883c91f8e0f1c52d80f90bea008c1de82971eda245c48482e126c10a0643490c915bd09de13083b51e7d093e07c862b0ca2092e1928224846f0f341da9006844b089400280230c360ef41e486fb0d6e21a443690c90c0a2b7c125827705760a3c7c240f9800a0f1c1358fbf04da40dc306861b20761d743a38007062a3fc415886c52071001e56e916b14c100161e38005000e09b413590371f7e40ec3ae874713e1001e00383cb000a187c306861b0c2a09b413590731f9a41dc3ae874713dd001e22e8006810303fc1b582f110b20a02003c00500460f1c00b826d000e398481b80b100130f1c1e5901f0792406403b80eb204e20c42088c10800f001413683c70792001c252842f056e2752003c007001201dc4ea400992d60b944f64007800a09ac136801d078e005c1e4840b21aa296c07e901b00f60ed40038ff9081e402a003c023078e005c0409127046e276a002c01d002e0f34002840b049e001c00480f906a601ec0af83e1081e0f8c7ee8ee91c9e19dc7bf833287c7057c1e483cd04de05d413f908d1efe3afa1f0c15f07920f348288f111f8e05d47bf8eaa86a70f2407e826f1f8e393c20690d081fb0f1c1e490d501d60b0207cc005000e03e42078009079603f4839826f1f990cce74c826f1d7d03e600383c9079611748234009800e0014205801d002e0f24004807b01f20ccc59a83c901d611448254333800a00241998269000e008c30d840d07c20d4c7a98f2100a2195431c803707760aec15e828f1f1d0f8607e80f9876a03e21a9c0050816007400b800900f603ac1998269000e008c30d8e2f1c7218e401b80510caa0eec15d828f15490cce00b80050816007403d8007078e0f241e58333081a103c80d80eb1e950cce00383c9000a0f1c1e5904720ae104c80d80eb08ba4352160d01b056f1034209905684ff3c442078f2c846f0f1c1e483cd07fa103c15b908c80130ed407c800901f2093c1e6823707c209fc3cf90a10de6423a13fd0070de6403a11bc007000a186c1e482371ff2103c805845b04fe403211bc007049e001422e82c081f3001c12780050046005c1e483cb079a41ac8238f171ffe1034207906320e6020407c861b078e0f2c19940f9806e1e0c83b8523083900261da8007001203e422e8007049e00141a98639006e08da1a9c023002e0f247888ef91c5e10340408f20846f001c1278005046e1e7c22d83c920b210341a943e188b6001a1a9c023002e420c0408e90846f001c00283bd07923be47fc8223081e08dc805884111fe09a432a8f3e81f300241da8007049e00141de83c901f2088c31c8037046e210447f80fd05823fe42078655201609a479f42c18046186c1e3801707920f2c160808121aa0cce13f89d88583008c00b83cb0ff60bba07ec45d000d03e6003824f000a008c00b83c91e223be42068f21165e02060e39112801b0f3479485250a460dc2004c3b5049e1834347869b00123be47978cef1db5002612783b50d1e1a6c004860d079a401c8478cef1f2d00260af8007006e17dc11b884710f6246442088cd0d261a5c34785fb07720ed41278587000a003400480ff01fa03e41e8843709ee17441db8081120a25344a888db10ea24a441c854b0f26103c65c874906a60ccc16083ba81031ca438f8352801b001c01b85f7046e2104466800507a210dc27d4007800a0ef41e383c907960f3480c901f205e3c1c21d800709da13bc0068e6107c210dc04043e1878e1582040c02f0446166411b83e9259900361f183e7049d001e1f1824f078e3c1c1e6902f0796407c1e4901907ca0f9c730802f001a17dc2fd85ff046e210400388cd09fa002421a83f6801b0f1c783824f08760f8c1f38e61005e020411183cd205e0f2c80f83c9203200141de800d09e240ec31b82371082226c47f83e108790f9e01180170c010f9612783e301020f1c783843b04460f3481783cb203e0f2480c8005077a0f941ef83e709d613a4319843d116a20f42b0c637207502061e383cb203e008c00b80810ac118ce1e383cb203e008c1de80170bee16642b0c6011cc10f8e56e843a801b088c2b083e307be00343fc88d3108218ca2b0c223087a158445b88b307ce212c86786338d6a13f22b0c00d116e10f221dc3c720760f341e3902f0ac203fc78383cb203e0f2480c8005077a18dc21d8ea30c663efc11a83cd078e40bc37d8841108e219c48c86b712a60c9481b82691e9118ce1e383cb203e0f2480c840b003a0ef400b817504ca01ec7a4826f00a240dc2cc84111cc203ac8134599844616622b0c3c7077a00141e490190796407c1e6902f1e0e3e9481d843b1d46102c2b04599805e02049054561879a0f1c81786f30c6e0c1c7df85610e2e4d9c4964561878e1cfc3a39321206d10ee3798637044600cc49080f71082) (ReplayFast.packedGroup 6 0x2fe4ad861f0c1a186c1de8615017e475a21dc98b12c6027c1fb899f1316187c306861b0c2a33ec1ce91d6813b001404e916a886f10d400341a5800e0fdc4cf817f078e0f34478882b07fa26842db8543022a164c103861f0c1a186c30a81a5014a475a1fec7e923bd0ad600383f7056a051c21a83fd14ed10d61e383cd0b6e14ea20ec9c3130205fc08e8808856b001c1a881470e3e17443c1851b077a1fac106816b10220ad4874881f104618a432788d7259e13cc65c8925124e2464435890b081a4d84207841d12c2181220ec3c707961db448286930da63eec67b82651e891036170800487fb083c1e383cd22d614ec08a858702ca464c2f143f78b6216521f4c00707c716f44df43e18976130c254899912c62b6c4cd427f8196066a07ec0fd02870b541708a0081fb27b416d89cc81f71b5407d4007826a001c07e8143138609fc53b85b3138109fe00381431506001c0a18a8707ca2a243ef83e107c6161c13f43e587920f3438f8721154509fe3b385cf04fe241c1f28a4b14ba2b6c1f3c9fd05ba26021f2c8c3115a12ac2198e4523810f8e003814301fa26fc4e143e195062a1c51b867326422a2487192948287050c05143d3930e294405d8ae687470e9492d42d98ba2173c5324277803a005c03d41438b7226fa0a0c3c707962baa08ec0bd017609da07ec1970147183430d80fc800f0f1c1e583cd0bba0f4c00381970282028c0c985c50a8604540a1847f14f9028e0a083d3000e16843f18209233623cc494882d11e221f40cb851b07423d342b58a2b0ed2047496d917d05b243ec051886e87370bcc18d436b87920f345058865148908de1e483cd1509050e2d087e30412466c479882d18320e8c002414187a6001c4d385a10fc608248cd88f3105a065c2ee83c707960f340a089631536027c4cb8193133e17140bf88bf0a85050610483c9079605044cd8a5d15b620c44c98999134a129436886b9028505062d087e30412466c479892911e2238c1e583cd046e267c0c9899707361ccc4d24007800e0f844c540078282271c09c80068283083c1e987e30bba17341e383c907960f340a0881f1046235c47a9403233612942c3854302720dac2c6819324be15f467389b103e61f244da92f70aba120c96989bc82830f4c1e483cd028221941a883e1137a051c9554141932a083c3f185cd0a360ef41e383c9079a0f942a18587233623d4478893511c621840b589af12ba04fc0ee8147028216cc5078a110aba1d9c8e091790e3a240c21b83e30e961d3c32584f90e1e4b821f2c1150272059c0a289ae87c71bdc384874a87c304e48b543d393522a443268ac5041e1fa42c3919b11ea208c0b283c9079a051c0a28a1c86e30f241e689f510ca27e21b5c3c9079a1c7c39089b883cf1b540f342d985b245d4107898a86a70f241e584a5096a20c451643338fe21f94544432793fa0b6c54140818df6020209ac13522d50c960f9817885e3136427182b7819a128a140c28f1c6509fe36786d104ef292c52e89fc849f05fc2198f048497130c4ac4237886644ba114c7670fca1e4207ec6c901f903fe14a82ab1c8103f607c8005156642fa004c0fd01f200141e383cd0a76002407f8add146a312c18882a9078e0f34803851d1fe103fe1b18a6081fb08a407c8023077a0f1c1e483cb079a002411b80fd1e0e3c5c7948f111e6203fc31a85230e2e24941328ecd0caa23fc48b869b1db503f600282ab079a08dc00482290046186c1de83c707920f2c12580fd2032407c817903b01fe18dc38b892510ce0bc41b4826505223d247be8655231103f60048639006e09bc07e424b804e0f1c00b83cd0a362b740ba813d0386092624a8e60846f1bec37a90908013002407c83c7079a3ba47df8fdd1fca18e437d85230e2e08dc49640fd80460f1c00b83c904920f4c07e80b121a9092644c82379096003631c935c80130024127800505c20b54124800d046e09a413b4237849e002400282d50492003407c83c9079a3ca478886b710d2242c33c8236849303e41e483cd04923ca41258f10849318e401b824926b9003607c83cd1d9a3d6c31c86b70f124d72004c325049e0024002834b05c20ed400682691ec5003607c83c9079a09dc7948f2d001a09fc07f862b228a0dc213bc0050046186c1e68639052a4d74420884310ce242c140908d1f3603fc37d82768503008c30d83c9079a19e433a90511f0a17f407f827785220da4178424f81f2001401183bd078e0f241e69019205e3c1c07f86fb049e0c947a48269206e0a54170864f0c5a3df433a89171211093e1e380f91e0e0f3481783c92032001435b88692192242c56f8f4904d240dc327862d05c219d2112c7310681002600483c707920f341129019205e40dc1348f49064a092e14086b6844b002437a80f90c6a08942918717124a24b4433884b0d6e0c949ae8ecd046f09a4796422581f20f241e690511e52423401b82690c063d6c420832510d62b7a004c6f506920ba407c83c707920f3418c800920a240bc87b8f2880130d24333875d000e03e41e480090a4608944a98f11125a212c9b2400981f2001401183c71e0e0aac730800915e908962918679121e254a07cc26d04d61d7411282b701f2092c3a38007062a08dc1278276849703e415b822504c20f34848824f1ec503e615b822501f2)) (q (ReplayFast.packedGroup 6 0x1034514819314f6173c2c8814114fe2a0c04e8ec910ca286439081d9094a177c47888fd0416159c2b484331206293c36681a5094628cc4c280b9134a084c3de420b817e0474206814114fe2a0c1e683cb014628a40c98007013a3b2453d81d9094a16442ef88f5126a082c1e3901e83b316441e383c907960f346a58a4f095210cc80e85df22da082a04ec40d02822a0c1e683cb014628a40c98a7b07920764538809d1a96293c2548884813b10341e483cd03b229c44328a1902822a0c53f809d023a0f2c0518a29032629ec2c880bf000e0f1c25285df11ea21d449a820b206216fc41482e91e4608da105c3c9079a219450c8721146626940a2834f188a1d2a0ecc40d02822a0c53f809d023a0f341e580a31452064c53d8591017e1c7c0ec820b094a177c6d592b311ea26941a488db11aa085c2a48531027e04540bc420b817e047420680a314520f341e5819314f6164404e8141150607641e39033017e047420680a314520f341e5819314f6164404e81411506082c0ecc71f079a0f2c0c98a7b0e222a3c3bb882f1432076446b88f12301082e1e583cd20de114483e4141813a0f341e580a3081a28a40c9811d017e001c1e3820b1d9205048e68a8f21c61c4484a907d08ce40ca0a0c3cd0796028c2068a290326001c1058ec90282293c08e83c709a228ec1e8902e841710340a08a4f04ee0f341e5801d002e0f245198d4b09a201ea0a0c40d079a0f2c0518a29032629ec08e843315ca41da04ec023002e02d420689c5013a10341e683cb014628a40c98a7b02823ad45274141881a082c54183cd0796028c514819314f627140bf811d0b22001c01183c7002e09dc057898504960504102809f10561fd491989a514662e747648a3b07a2397a13bc3cb07920f84418424b94ba280453d89c502fe173c0118017079a02bc4c28205013e02ec404813f15763b24744420b881a0f341e580a31452064c53d89c502fe04742c880bf000e008c1e380170bba1fa484985c111e222ec13b8a0113ce293c15a80af130a082c04f8e630a4a092a15ac11d081a0f341e580a31452064c53d8591078e2b6c5098a3a84ef0f341e5819314f6297452784a9056a27b2105c3c707960f34836903108ba3a2a09ac7c90f49028e051811d800e25e2051c0a30b4628d409a80a3017e1c440118017023a299c05a8aee823b028c05f8711000e04742e4827715dd04d605185a3146a001c08e836b0b8d028e08e80a31392001c531820b026a0dae0a0827783862b72105c5871382263a09ac007146a298a051c19701460476105813515aa0f348618acb06d209dc08e880c84ef07d40f48023002e02d4078420b84160f3409a90c312ca0b7c4d5420b826a2b2c53f8395026a2b540bd8acb041626041cc896a8417187c306861b0c2a1de416f91c8826b04d401183c7002e0f2c1f091cd0b4e02d473e41d989ce303a09ac277017e001c1e483cd03b204d452e820b14be2a0c53d8a01130a3d0c2e681810176130c1098a7115fa219447e8a190f7a08de51989a48417076409a8a5d04160f9c3b785cf14ba29fc05f83c90796162c26085df100e08dc48386cd07c2126a11bc71f0e420dc416e8236841727ec16e897c83b329fc10581d914f60b944be429394f60b6c4fd427786d2047409a8a7f0416076453d82e113c1076613b858b0952076213bc0bf000e0f944318a5884171ed43678a8314f6085425481810f4104d653f80bf000e29045258a4f148e17347a184c10b121dbc1b585df0e4223d44038907126a1b8c553411d8c1a008c30d83c9079629744188293000a03e40758ab4817f187c306861b0c2a2a3417089ee813b02940024007817e0274003811d086a2a1a08ec11d013a082c1e98987026a1334546420b813a04744c380bd086e2a1c25b8135813a04d44d3800707ee29f41e483cd0fe24edc4ca886507c629cc59b89c6823b02741058a87023a02fc13b93b6817f027430f860d0c36185405f89ee84ef027413b8a03026a26541dec25106a727cc152420b813a001c1fb8a7d078e0f241e587f50b6e01dc76a84d5041628f45288a7308660f7c80a904901d611cc7344277813a187c306861b0c2a0b544f7411d813a0f241e584a5106212a452840bf813a001c1ce83e3138d027613b8079000e0f8c13b8a33017e10dc08e8a3106a60ef44bd800707ee29943f489bd02fe163c04e43bd80ea09da1a9c4c714e109de1e483cd077a219421b811d07d24c841fe827706a60f1c1e4901b13324ae450343fd87d2007400b800501f201ec2d3941e87d30f241e683bd078e4abc2ab87d103f20fa41f0842e87d309a403b82d121550ef61de83e18c1a008c30d83c707961b149c489d8877b02fc5388437023a1304306861b078e0f2c182d02720c61b14182420b87920f3489e85ee823b02fc00383c9079a0f945348865146628544d0834f023a29fc54183e31386082c413893b0e9e19cc03b8a36841728cc4d0820307920f3443292191429047651989a107920f344328a15069e05141fb8a771302082c08e881f02d504764c0811d0b9e21cc404841d26b20604174882914490d4e25d8353147502fe09a80be856b0e746f241a587920f2c15b40bf800e0fdc1e483cb07d20ad44cf898b034a22ec47184371342163c10483fd11e620b445c843b13e60f8405f82b71335) (ReplayFast.packedGroup 6 0x8c4116835722e10e1e8808cf2870307e4096817883c70d3c0f1437189aa2112087c4a5021d0dae1ac850886bf1fc42f3435d82a614121a2c3a71c290cce045838085d71b5c17541cd88360732015c02b1a090c9e0158d8a85b300ac6eb42d38056374a163c02b1ac10ad60158d44852700ac6924277805636c212dc02b1b95093e0158dce8497001415d80152305013e2e7804e846f38dc5cf42278a6a39c2105cc7118cd08161018b2283cf0d4440241d986a250aa0d5c22710b506962d28b7a82ff0d2c9ed417d8fd62a9a0bdc0cd21ad059e1b183188293500c1a7801711e9050e08e811f85aa005208ec01501fb0b6c4f440c5846208b41ae8224817b00ac6ba402182a2404200ac0fd002a008487380c5023a12dc4c1402181fa008487380b993060b844b44021802a03f408f82e506d2047405c80bd04260084116822f25e60b2c3e886cd0f9607d40fc87a7142e050c1a4834b069a34dc4d18a8b00f24ec48088a390f5e29b20a1c7f1214a39bc44685871186122424383dd0862156c2c18a6d14f21ca40a48562823f03f41728231045a08bc97982cb0f9606ac513411d8042293200ac01501fa2a0487382e512fd031600a80fd00420474062897e823b005407e8021099a12e452440c5896a25ca05cc9e90726289a03fc51714e9008606b86df05a50056117822d01fa0b2c97981ed0f86439c1158021155617bc00a85b700fd005607e90e7045a08bc97987c3059607b401085ef155608ac00a85ad00ff172c6234015802a183c8cb80fd21ce08bc97986211d66008455580250456145c0628e331cfa277c2e780150c1e465c07e90e7045a497411792f30f861f2c16581f503da18847598231071e00842f7858715561f443d381f901721b3430b84a50ab2448c08e811f09ce01fc2198a0912e6287c4d98149040a05f4876894480ff08ac116822f119e39d47c58f151ea2411414c807f028301441ea411f936e25dc5068a3f040a0524127411d944226ec5368a430ede10cc45e40218f86468c115822f0b76172c0108c4681fb272c17089fe81f3389c14c8ed2818b183c05dc61d0d89009e3ba87a48047087c9bc401d800a03341d8815b0e7624c49078901011203c200bc145104621d40b38f23022a4b2a004c38b070e1aac3e640078b0a15fc3ba85c8800b0014170801d002e001c39f861f004e0f1c1e583cd01f2295c004830103260d8c7ee8ee91f7e18e401b860314e23b2453d88470a3613cc48c87171fc90026003873f0012008c00b83c707923e847d28fa704de3ec42078a3a8047001c34380f9002e001c39f83c707920d8c7748fbf1f8e43dc7f0401d800e0d6400e89a507920f344328a71028e005c00380050e6208340b588230046222c514839325be45045474023802e001c39f800905e63e8200ec01d00f228ea00ec007023e0d7c1e48017078e09a452d4017818a001c1da801d0046005c05d800505be02c44b1821d1f922c6c07c8b308177050452e80c507720edc05d840b003a001c1e690b301fa0b944d28a4f226e417408e40fd94ba02ec20590b3003a001c1e6896312ea26044c2913720ba37644bd80fd12dd050685580c580ea031208eca19150622c453840fda46a479a062c01d13220b844d240bb817601dc05d801d00ea266205dc0bb12e20b7c00240bb800e1a1c1a480c4803b02ec1a4801d0046186c148811d04d24e8407e411d8046186c1488007000a502c8dc8142817700741a480230c360a448559249069602ea05fc7cb0f49007608e834b003a02ee50c82e512dd00761e683cb03260d2c08e8a110b9e02ec10683af02be001c013801d0282282c05f80cb143205fc50a85d514ae087c787815d141e281c1008147235a05ec92a417f869604741e683cb032628440a08a0b01762864367820d096a376447888bb0866121a0a0ca5d017d0476003873101760f341e5819306920f2428482f30cda04fc0f981f9044a09440a0817f06660764251811d03490766003850903e60bcc011861b041506965238a4b04b626d20bfc00706920bcc11282512156001c1a482f3044a09440bf89f703b205fe1e483cb15a105061a480070e6202ec359800705e6089412883cd0796064c14980070e6219b419982f3044a0944120850903e604fc1e683cb03260f2443282d9041a0da40a08a6913fa257c54486d50ece04744e1892f02fe0e8440488371076079c16a894311ca217c391872721f6413c897411d8046186c08e4141800e1cc433683330a1204fc12d800705e60894128850903e6008c30d828f070e0e944d682d5135504761d2828f070d02ee1a580bb14320b844e740bb8696083405d8349000e0bcc1288224818b1d7400340bb8692001c05f8731017619b406240bb8172001c011861b07920f2c05d80bd13ee14241798236818b02fc1a48141017e02e41a480070046186c1e483cb023a06944b6850905e6031411bc1f30946082e3e591d0834b001c05f8731034a031435989fc818b03140ecc2db149d06961e583c9106213541934141800e008c5028989018a14241798a5303e60504112411d817e0d24003802321560474500850905e603140f98225149e05060d287cb058e0e3a08ec3cd0796064c16d89fb076a1eea05fc9f505b62862051c73106890276390834d0e95001e08e80a3017e001c1e483cb079a))) (q (q (ReplayFast.packedGroup 6 0x4e1c9a78039090e0ecc07491b9053a163c0c5810922be1b1a0dac1bf036a08021cfc39f073a2e12316c0cb0f9e193a282c7cf0a090aa6154862d1df1198653a8ab08cbf1f443e187590105187e9a7938685530ab4154861f201919760ae82008c5705fc563461f8c561a8c07c861f0196193c314862b01f2187c363808b053a0ecc0a180e9083a0f1c2c7810922bd193e82f82d08c9710f41ef46398946137a30fc6290c9a18aa01bc0370c72103c40a44fd8f9e1b1207cc65f01f21984327861f0ffa192c14b82b11dbe34cc27e464b8c9e1ff407c86610c3e347477e829b1da613f641a87cd0c22182435584fd0d1103e632780f90c5a03e4330864f1dfa0a6c76984ef1dea192c213845b1de1192e32780f91dfa0a6c76984ef1c6a3bd207cc64f0cc21a1407c927f0cba0a5c76d40f98c9603e2330c63f0c9e197c3fe8661052e0ac476f87cd0c2220d42778f350c9a03ac0bd8f25282a4dfc2088f128cc3193c32f87fd1dfa0a6c76987cd0c2220d42778efb0c7e1984075817b1dee50549bf84111de51986327865f0ffa3bf414d864d1da503e607c8297055e388a0bbc17702e2080232fc65d052e193c32f927f1db5197e32789548cbb3be4327c6290c5649fc15682a9201918ae14a82a91eed187e327861f0c5618a2328c63b199d193e30f86290c9b00e49cd464b999e1ff231fc0770e85187e31f861f1df118fe30f82951eed18d69aa86888c6715a4058461f876a187a316c2b11e5d18ae045828b028600e4032841d00120be4014461f8c3e0aa414b82b1055e3b44776927f1c4918a6714878e8c4711fc1004621820a00a230fcee1052a0ab41558f671f6e49fc72340ad8172185c056461ba02e420a30bc3cb224118564f983de8c1b07bc0fe80f08bff131c2ff460581260fda301c10902b918067188825101d17fe2578c368bfb08c41fb83c70bf7042410041598e5e0562140c281187917de2588b78810341ec7d68f8f2002020483145f5831e17560c58028815f154c91f4041808205bc0b985690baa02bc0d785248bcf17b42f581eb25d5177e263835e8bb7350438245d9824604c412545d78506063c90282ce8bab02e42b48041024202ba2e5c7f523e9172610e85c782a205e22e1c3830401128625584a08a3f18d48c8451d8b86147475d85291d41147628e851f1d51170e60e8ec68b4f1fa447390e510c1168e04982008b330d8c3ae45958b2a4ff45e845958d763c721fec35507f913a63e8866102f61012027c04f09d1163e02788528b1b013c438458b809e23ba2c4c04f1255001602780048aff013c31f457d809e19c22b9c04f0ae515ae027918686f7013c1bd4569809e1b722b3c04f0df9016e027805a8ac7013c8874561809e43fa2aec04f0dfd06e602781b887d3013c1f4410b809e042a1f2c04f07c91496027913e8a13013c32f44fd809e1d4a1efc04f07bd111602790da87db013c3ed4201809e080211dc217263a05e20ffc43d0eb5029e1be82f30ec1013e0ff804f08d21572027ce0903fe013c2058dd1088a0f3c2ed85d91a8e36a41f68dfd03fe18d466f803104da09a469685251a76195402883bb057a35346c28cfc809f14246e88423085a36a46fe804f1bc6029c11d8e08814f13f46fb8d0f014e337c242c0eb038602ca11dc1ff0a4618ac6c68899112a207448c8560809f14246e8842d1bfa108c6d481ff09fa37dc2ea85d90bae13946ac8d711c12343c6aa80350a5e363424286f51126226444a8af310ce207448c8747009e4df411d92b9028a080c8b78ca48ac307fc2978035022a0f3c27e8df70baa175c27290fd197215042e1448583fe35c470484851aa914262ea85db1a2907fe6cb85091ba21f143e98d970ac24bec3ab8dfd0bb6175c6a78e111b5236ec24081ff1a5a09ac3759139192107fe27e8df71b2e00fc2b092fb1bfa07fc32083d9081637c43aa8d0e8ac3365c2848e031ba211546dd888308de337a284c5d50bb614222aeccdf0bae176c2288d7e8a971e141dc4543803e0a42227cddd089d149666f82ab1a59140630c860b0d8913f627e8dbb08b2365c27e8dbb0baa176c28085098852136227ecd5109f9141632086c48a03114c6e844fd8bae176c88c8e0308ee337a0ecc14503b113ee2d68ed487cf33fc12886ed047a08fc1ae83e7096d0b76343875c85af08343f58e3a8173005405c82dd05ad13de397875a864b085c8df812f064913ce27f855685af0b5c4f444f188fe072a277c0970d5a0a3a06ac0d5005113b6055938287370e941cd417d8fd605f41a6872127b913ae2d585ef03d649da274c65d1ff50016002881a896f001493044b5800a1f8224dc0050cdd01be002806e892b00143be413b800a04ea244c0050a01121e0028d1a89070014910447f800a487a21ec0050e5910ee0028d68886f00143eb4435800a2e3a219c005179910be0028c40883b00144a7440d800a48921fec0050f0d0fde0028900830700140c140c1800a0302064c00501910fd600292c4824300140904125800a04921f4c00507e90f9e002914c87cb001492243e3800a198a1f0c00521950f7e002913a87ab001488b43d3800a441a1e6c005218d0f2e00290c48793001436543c7800a4302014c00500510ee60028622876f0edc14a8e3e876f3b6414c8e2c848b24541228eb9215d0e669bb809886af) (ReplayFast.packedGroup 6 0x46c4121817b009e406c93e82d505c20764606418f831e3dc414a8eec831f0ab4a18418b86120e3c0c7818b085d18ae000863e8c4f231407c461f8ad202d2302c0190c5517ee8868d1e8b073a3c3a38e928afb3e4c9d786e90dd60a547cf456798422d6c60f8cfb1845065607285690329158610c81ca80b7184402d40e581da039410045518e620d643af454b8fe6158a283c52b0a39103e28e852f207d006e44f873707710006000801b04c213d4166437d8efe0ee218ac0432735006e1be80010576005407c831509ea0c3c1f3801b0756098416882a50d6607b40fc8179081d14162b384bf82164572207c75d05c60b7e72782b31fc50a8e42b8eae8227386c710845b1c39006e07c8001061e0aec00a84f5047a0c540898261096e0b44152801b03da07e40bc82a282270aec00a80f900020c3c1f384f5047a0c2418a837d04c201dc03c925d1aee12dc16882df03f2044c20784bf0eba18c417194290e222ac428385331b06244225fc1c70d29103e3ae82bb002a12dc92e82e32736103c55885071b062504214854c85bf0b7c1708af8881f152c1598e571c3214b472843bf8a5e14b481a437f9eda0a64727404f809e10121bec0010576005401e826104d61ad2199c7390e6a0ee217ec64d05990b1609d858285230a4430c83008003000416240a789820bf2000c001014e0ccc01c940b077d0db635483ec8667000401c826528190bf626193b2814f029c85f80830002187a15cc5451561000600082c481e72c44a00400181e60ae43ae807704ca0a940008b1c857303a403280cb057600541d98083054a46e49a7826507d20f1c15c831c858b029c85f40f3814e03cc85f42b98c0a17ea079c0f30571019e0338eac857313d48dc40f381d2029c313806501960aec00a83b301f2022c19983e9078e03cc08582b9032e071c99f8c271e120ab438084bf1a0d0ae6045806d01690aae76e9154814f0aac162837d04e2094c12882550cbe15f420580f9014e0b3c0f681f9057217640bc42b98cbe0b3c0f6840b01f22a7433c87f70d09029e17e82b9014d0bf69c9807b231600ec76e42c586fa09c41288255048215f4155836d00e209041b6865f08161b1c07c879d07661e641f683ab0d2a0ae41678679049617642e482fd0e790ae61d3879d07660ae4162918b0ac2007c2b9831c814f0ecc15c82c525ca1584305831d014e0c0400f918a86db18c41bf836c855714141be827104aa01d4036825304a215f4363865f01f21e741d9879907da1e7c8dc82b9019619d41d383ab2316455400f8573063a04f415580ef040219bc2a8853a8557032c20592570d1613a471b86f9055639ac72e840f1d051a3e86a82ab1e5a3c1c2078f1086fb0d8c1be468591a217ba33ec2ed059919c635183b88c5b0e3c1d6457d8afa2bdc338875d04ca18b2338c57d0ce22bda33cd19f216613841db46718afa020c338827104a6095467f83b301f2032c8dc80750cc619d477482ab1c9d19d6074829d07d2029c18e467184ca0a9457b457d8b3215f2337c3b3058a0ae48c582010c57007c0ae457d86fa01dc03c827104a215f207fc0ff1c5e0a6476d457d86da09041bf863086fb020c13282cd05da03e41be82651aee205a1bfc0f907220b7c170862a85730dfc049918a856329bc43c42978f321e741f640af822e0b42030c061015d03e607c826d052e0ae4337829705620ae434243c583e610742be429785721b4c14b8670855f0f1c0648098852f0ae414b86d3055d0ae615c86790e850ae615c86e10cf219d407c80eb0d9650541e286b70826012c34d42b98cf21d0c07586e10cea1e2c347867d00ca03e4135823f05721b0c04186750f1619f40bd935526fd19f633e8e3d2006103c7fb46e18cf21d0c07586e10d1e0ac414b86790cea03e43658f9f078a104c0258f808d9701940a1808b0f9a0a2c355841d0d951b8607586e08ddb002c10046e3828610741c646e18cf249fc33a878b0d1e0a5c07c826b076a1b7a361c4e90ebe384c361817b26fd1b7e7b48f6f08263daa364c6c90ee20ee2347c6790cea505233cc0f90cea012c07c86750cf21b7c27a82a505a20b34047925d0d1e13743708e7c8dbf050c27a82a5047a371c25b46dd887a1d62347c14301f213d411e86790d1d1b4e07c823f199d19d607c826d0ce91b3609380c88ceb1b4c07c823d0cea19e403b874309ea050c3668127096d1b5ea0689228da701dc36987428dab2f247da46d381f208f433c807728191b3e39e85888d9b050c16884b703da4a8a365c42f25860a2a35bcf790536404a33ac0f904da19d234dcf7305363fd2154c38d0efe0aa233ac63f0d6e19e434d80770d6619d40a183e700f21d7417142af855e390235bc0f9047a19e40a1869b0c7e1ad632f868f85a212dc0fa82cd0d1e0bb417c8d108d674f1c93c469b84d603e234bc91513b11a4e0a181f503da10ec0e4468f8c864b92342c2af1d2119e613080f88ceb19d415882af1ca90db6170836c85c718041718a988cef0904385855d067216341dc46759c8e0acc7db46719eee0a6472c466f9cb20acc806405b84821c2c10083cd00b519b63f987a28cc70b84300454b9fd63f9c2968e9a850b0a14154c143047e152a07cc0f9055118a60a282130b1f49bc95a40f98c5203e42c7862d2859193e08b82cc8b1f18a407c89dd269e)) (q (ReplayFast.packedGroup 6 0x12a60058444837b06f40d98200881f0ec4084926a821b12a45ee410982120432151c40f0a3a14b42834189831216cc2b0411382260a8c23184751d3d0db622386a506d91bd628580c287533974230901c82d305a410783a88d9740ac36590668dd3351c99186db02f51b860a183de8223041408846df999611d46b746dd8b722c9a369c7f30db91b363f987a483ff1fcc0ff46cb88ba3a0a0cece8d033a3af2361c9f30b111ade1c1933106011ad68cf91550f550fd639883f48d670c84428831c8d531f2c38380c08d3713bc71945f79a062dcc2fb8b908c6b2f0c5f043bb80a20eea2b5c9f3052d12be28d84ae85af0d4416b43e786aa0f9a1ccc0c707310fe6043856a853f0a7c1fc44898286122214ac4a5052910962128634813b1fac04e44b7a5e612da1f0c68507c11a56104912a8baf033c2eb44fb8fea13ea289c4250a251a3e2148e1e8d0b439c05c444d8aea14cc304844d003e182c28b467980e601ac03b80b9005119d63f392c68ad700642b543f5914e0fd2337cfbf1f9a11447e940d981b208022afc55f20723a44234908288cf19bc233878c8cdf3f442288fd88cc740d481d852d1d45197e2ec818a8a4315042a285b30a3111e623c8ba10bc9114e14a90651d021174814429588a60a52283c5210a0e40ca32ec53f232d194e97f864a89331264100410d821a0802328c1430191084640593b70b0e1294108464f800637aa1b9c3731d1a41fc23490348ab30f242ac440fa07e103c8bd851c8c9b042c2c545f19182338214ac5f120420a52316c20f0fe218b231fc39103b118d613488190a250ca615e83288c5b0d445e98ba718022f7c07d8bf28c5703bc07382008037006c1f646279dae2fda30fc31d074e0c022c1c1430b060c82101c20323d5186e5a983a117e904c609381370051048e0988123005114f61e1853c8be340a48108e628b0704dc366457d8286073c0e8803b08fd159e0f980990799142623f857e89fb0e4c1ce835115fd12be28a8a74868f0ec41e68029040204341a344998276231a236c01f198511962288e7a88a711b422984651cb5120e292865c8583406c1609019082240da225c5c515a616fa200c1c10801104e222810b0a811006185862c878b0f2c014844502f10e962258e7c871f3c0461c428b851a0a2c304910286fb1c0c18c430f81de03ac0a1840d252d063e397815c80b703a40c740018002016c18782690c760df4327437f859a248a1bec05b0ca200021b3c33323c10c0e0a293192569062e0fc865281f3024c9ec40ad81ae1004271928080b70c0c07c800100b60c3c1be818b06ce09a49e380390159062e18180f900020df4343805b061e0ecc0c5437d8606016c041830f000209a417e430f80b6248a16ac58d1a5d0a6600583ec831f038c22283c6823f0e3c3bd837c81ff0234251405b80ea00040c7805b00ee09bc000826d061e18ec08f80f901fe1a8c972843d0f3a1d6a02dc18f000218ec27e8001031e18ec07c8bc704de01dc03680e901d61b1c468879d0be2016c07c879d0eb64bfc39883a707560b5430f405b80b6000407c839101063c9c344865b18ce0a647ac430f80020c2631d8634831f063c181d0bf04da00020c7c00101f209b4134826f00ca03a4071818f07664e845a083e91db9063e07580e900ee0004136818f282a3e0c02d84bb0c35063e03b8bc7000209bc1368f270aee1f341a8818e85bf1f347c942d59a2e4a2c1d6815d0e5e4b7a14cc05b282a131c14c42b3896a090c085429b8aae1cf2056caf50159062e01c930b2726062c54e429588a239e2000c2950eba000214cc4af05aa305a14ac3630001016e1708ac2809f02a42414001852a000402d804f05c23c7c16f86990566160a14ac05b009e189a02dc00100b6019e03a892280b70c0c69b829500b6019402780f905320984184823f0536000407c83a7260e0eac14a80eb0136020c3ca80670eea0c3c3318413284d0c3e1ae834100de1abc199430381f20c3c14cc29500b6013c14c829b81d603a491b4299852a03ac00080f9074e4c1c7c9857d08250a560008922831723ac292405b852a03e402d826b01d6019402783090532041c07580e900ca0eb41bf818a853308ac07180eb0072026c14d83b1000a0a6214dc62b00025054075866305c2012c20986df05363f6214cc0f9075a0ab4033429580b6019400080f901160a2c14a842e80b7013c14c80011a6e09c47ab82410e16038c0748039078a1f34045805a853303ac02780f906060a642be8f93074a0eb408384138c56000424c43a581d6047c074809b01f20e941568067083a0e3c1bfc7bf0be5019e0008066855b1e047994299800203e4117808b05160f1c14ac3a51a2d013e00089230c56387c3158001052a03e4363879d282a1e643cf8d37009e01d415682610c860c241d3920305320dfc33183330d42274a14cc08307da0d043318ccb053234fa156c06504e20904385808307da18ac00082710a120974474868e852b000407c86c704d6013c1d3920301fd019e07c839105c20b542b3404f81f2000414a86c70f3e03ac3ce87990c5650543c5806d00ca01d404183ab236205ec15686630762013c03342ad984a013c6af8d6d0826364a14ac0f90d8e1e7c075879d1daa1e64032862b00ea09ac0009415178e1e2c04d806d01060e441d583550622) (q (ReplayFast.packedGroup 6 0x7cc0fc8706814f0e4c5b4408185a219f40fa915e80d711fc0e7404980f201ac0888049061a0c4c04080a7223600040598c090d4202bc61e84ce814f04440358049010202cc321830d199e30243508313047a4d5c28086c701721d24094874d014e03640fe822101660b8c2d240d9a6ae02e4363874900d61404350811102521d3405380b3199e045c358919d098a04d43ee80d9066609e2110c1fd187a3f4a0fec567221a0cfc13184088103190c1868ccf18121a8411e86c70a0202e48e68139024e3b5c3a69161014e00040404049822200ec3638049022208840358ac905921fd42f981ed03d22f0c6d98d1104ca47e44914049844202cc03581110a021b1c05c81fd026a089c3208049223614dc3628ccf02521a843a68001014e092461e8279060e020213cce4d1f9611847ea4249816602e41aa8567276a248a113c1fd00d6102c11341fd844202cc03581110a02102c6f8800108f207f4813827905dd088603581110d8e102c8e6813922360884113c00108f21c0c3874221822204e488d813700d61b1c8e685010816089c00081fd88f210ac38740af8c8602bc49140d98ace0d0a052cb5705ca2a7a050c59316a901ae216811126ae140436380b900d61fd401384d1098a07f4321830d181208f41898ccf07a61d2448687a522c216ec2f48701059204f40528103020242b405083b1015e0362050c0b3153230f4050824883fb1b1c03580b926ae04443fa84c50a0207f401d8423044236cc5e1813d04ca040c8af825f93e619f44914221804e1fd458685b726f204a43e4853b03d6156c28c41fd8d8e46dc035c4df00d6190c66786da80d7137c08893570d8e140412f822103fa01ac14d875486ff1a8c49e9202853700ec120826504ba1c2c18c80d7088a46141f1425f89be04449ab8501024e07f403586790eaa09943a8831883fb02e41f389228223184c088864304be045c667837e82231b1c08887f50c260d549ab850101720c7c0fe86410d8a333c3a485db232e19741d78c2d0b1a07a40f9873d071a17ca0fec31f0d8e044401388af09f9044630985010222190466781fd04be0f820fec1110c821b143508ccf0c260d5418f81fd000211e43a2892283fb190436286a1199e045c9ab85010d8e18e40fe81f50f3630b414d41118c261404088864304be333c1f041118c260d5428086c7063e1d5c132806b00e6248c92e80a7022223845584111900604441f143019b8e02cc90b83008eaf184c26f82650eab4974491475393e60dfa36acab705ca2ffa309d35701721b1c190864307a60c6c11e86130fea2c34013919709fb1c1433040a581661d4c36a8dd5014a13f4727475399420b9457146138642190c66785010c260c843218ccf0db6137c0538b070c611b6e8cf89228c27098c1f0c3e1124516b616789228b4b3f2c7de845d1c991316320919d0b49084e107821289872f945d8887917d102be128833f03f202ba013c7f50b5a009a255c61309dd11e623c84c109862ae223ccab7098a2ffa219cc2d06010cce58083cf16422a6458284c30db6167c7408479086212aa0a7c14f066610ca3a8c3010bae09723a7c567067d1b6e54c809f16091976009804917450e3620d855685370c0498a80130cb907f634f841b0c7207d40fc81fd071a163498a829a893b435c24e86db080d18e631c84e28e9b035406090d68bcf1d2c29985e68e9715542ab87c127e91d263fa83d316191c6e95f871a8e8b0aec42444ab8172106c25584de8c73106c31c474380263bba1ddc00b021500be01783ba8aff002c2bf47398e420514408473782761252387c70f1e411cd621184e28e670354037849c8e5b02e46c7806e8e3f1fd48d5405da33e0172069c3e123ba1c7a02ec05d0cca181c069472980161632391c613268d1c7e12582ca8e3742c426284c11599142609b85088a43104c2904719a4ba0a9426e4633a33e309c3d545918d861e6c3194237846e13045ca44538952275a0d2c8df0b22069202ed19f0cca0f8402e82ca814f029c22941c983ea07b40e4471584960b3a255c0d50945114e2298ad709564eca06ac0d101a91c3e6e49026817f1f0c05f4573821215ca09ac7c1026914463a684dc88db14448ae846d1e711be689286f88e1306ec0d882008cb319642c4470781320f2222bd02308ae3992381d07f210a14a481345a587a61e920d2c8df034916462c885a517191c0600788ca85470c1c2ed82a28d571efc2f746338f921f443ea801a8bb7176c98a44998d42123c24c42958d02170414a4585816604dc0db86328a871aac1c285430ae5125624a85848dff1af438c45a386664752047c08f0b45064e15684ef03251bf60008c3c8df70d2c61d46f9891e080237bcafb0d4b0d2c5a4432386462c2a30fcfef1ffa116c802437d86fa16ca07fc08701fd052610781488bf3110404c456783f2159a2e1c6030b85084e10982091525175630f83208b670c649a8832088cf119c7e18eff1f7915862318fca814b02940508aa08a5b12b42f7451da35212b63fa86c688d70f2430143d187a2198a232c44513ad0ea638d85f90e290e2e1c4838b05061752087c855021e0ea2229c4c509590ea6235903d08de398a14ac29508a614741d441a5834a2e020b4c7ed02d10e862348464873f0e7c5f583a116a114762398c9a868f1cc41a34507827a) (ReplayFast.packedGroup 6 0x407480e3088a01d403283e90e7e08940ae856900b60054204811b1829080603b8236828300049b7411f81d2038c04d82430bfa0c7208dc637046a211c48c871725f21bcc7d5410f806209b413780a901d2038c04d806500da01d417180fd07fe06cc121831d040208c423540fd82860c8418c8105078d0096137803101fa00940368065021e050c014410fa7c2452a012c26d019a019407e80e9003e026c13c803100da1a0c012810f18ce1b04289410f8fa210dc35440fd806209bc9f0803101fa009400f80af18ce144c3a0810f0a1a1b02087c17b019a03c410c849b087e0a5207ec26f04da02bc018867f0d0609a492e80fd078e0bac24d8141050a0f1c175843d00ca01b403b80cd01e2086420a937700ea043c1d682fb0ef6047c18e80970c6a23e424e410f819a03c410c93770f0a046c1cc84410b8a043a142c3c705d618349f0864a82830bac69740fd8c3a1b1400a822f1c6603f208ec22d098a046422740b78ab647ec262403184d20d4c01880770aee34bc97d80af04d209b405b8107046e3d5c27785371cf9041e16f8c56816f01dc2bb826f25f634bc018855f08f603a4071807500ee02bc196826900ca01b4137855b098a30f440c840f084a1ccc142403180ea01dc057800113e609a426c925d01de03ac25285771a5e4bec196826f0cce156c26280b7041e05042c385e111ea22a40838c3d14360d742128419078e00c415b4107894a083c2c385e111ea208c48892ab027e1be2057c26904da01b41378077020e03ac97d80af0aee34bc000811d02830504948411d8aee34bc26a866900ea15dc697821f187a0d744ec84470b5616bc2e5813d0d6502de1d88d93187a1b7a057c0af020e1a0c66784d5122a4bec07589d8815f1a0c33f810709aa4ec497d80e701d609bc134806d00ee4e8400080b707260474057439389aa1fdc288821f13b2002c46886c70a0222049bc83b5097e42b417340b78fee213444880b70ac619a413dc07507260d2c13d43938f5a2eda140c65507e1041e44e81070d16031c97d842104de09a4032826d00da01dc2bb832d00520d7406393a100ea0fcc697828108cd041e03a826908424e84137821f00ee199c071810706e2022404680a925f613ac20b86a7113a469c36387bf0f8e00042338401040211cc50d87b1027e2064621844f0c3e459c1c98ecf0c3511ce03a847289d748e403a826f04da041c04680a925f61b1c359889d000211ce61e8466820f01b408380b4884309a421081ad835a0a92210c42100ee1f3444e8576884301dc44e832d0842007c2bb821f22860a3a210c06d01920f1c045868a828305048169038828311cc2388e90806321341e7808d012e006403e84ff0abe0684275803108ea4164000826d04d23cbc7b087650281068632d8421034113ae04b808d09fe3a4403e8e6d04d213ac32a8e3889ff3e7423a8e4089d7000423a869107e238e2126c5ab09fe13ac2f787c904990cce2c58332899b2f4455684cd179d0cce132875506c24e4c661871b06c60d542d2834900022bdc31883a10ce60cca2c5c36106c60d542d282650d8e162c3fa86c30bd5162e28093570e7a1d543e886c726ae4e4c3a18cc326fe2afc3fa8ac90b161d2a2d2c26504be164e3aa84dc8af702cc2b3c91d09c515963e0884e8987131c5b544c197ce19cc5f444bb8432073c09381370985068e000810c833f12ec260419d833e068c0ce419f9d3a39640cf9008802f27cc15280010ab6113c2cf8503002d14de066925d0a6d005e000855b098a083c2f2801711e915062a082e68a071fac3f68c04802f140c9f480170f590a8e1aa831f0a8a0a8c173455b800219ec5ff407fa6f2172c03f82e68ab32d342638b568a7716a41ec453781164902260cbd109822f3a22bce8308ae422225dc4bb097a2ffa290c01f05f2462a230d09d08c23a3a28cc0752539142e5d382db1809140e5db8c0502922ffa27ecba905b6301a219c72f1bdd0e4e219839d07262d9a050c59f0141133e2a281b507921482227c001089d1316000807504f50e5600082db168e0e545cb43f1857a01441f8422d800208b2173c00113e62f9c15282e6824304840bc44c38ca21c2225cc50126ae1b3a250c7f50f4511862319072852b170414a810e800f142c003445788c6419a227d39916ad08b61738be680c708b4031802888672d3c1ca8bbe870718ec26c884d022e128a148cbff0ce63002049c09302120e0c148442b926e18ca204ced9057a3b2a1fac0950af6113a092c3cb024a05e21f3c00b0c5502860508bf687c312c461a43af8d8e14046678432821b12840868bfe85df080408482ee87432ffc6028b15254a2eda12fc9f300e60994491825f05a212dc0fa82f9102d0e3600f85030ab1066e4f9819b12450e2e128925c870f130c58743678f3e012219fd3b717c90cce19986ca844308842d140af815e4042110c22106cd0cce1d08456865302bc2ab42c98592221c86f8680846f38dc11b4313a6521cb2177c0930d6d0b8e1ac83f485671fd458642af8d0a0f9a0aac1550de90aa61188620853708bc33842858bba18b213cc0250565005e1a78016832b03b40ca426380da0aba124c387260500161d88004844f0a141544221846219da109c001065107f617d838a82532af460341118ed6159455b84b917b5036610985e2815f))))) (q (q (q (ReplayFast.packedGroup 6 0x256211807f09a21b1c3fa863b0eba005c1b385ef03d22ebc48a81ef03da07ac02480610c86182c303809509e627cc14b92830e79025626886c7175e330c00f8011031a1e643fa916508da0b2493185d480ff01fc00b86c709be18ec3ae8049074e025439a87aa812b122c35a407f9246005e32084a500ee005c1c888d100fe0d2418882650a8a1b1c3ce83532356000424983d1067d01fe36386430c7609c4120870b0eba005c468806500da01dc07380ef0c1e182c3048607074e1e742b5851100fe097439e8b250d6a03e42a9862a80ff0904385833d093202ea00bc06500da039c07780eb00ea018432086430c76182c30380171b6609c407e831926b6104c3a88337067218ac04a86c713e6026a00bc6c704ca0d54032807701ce03bc075807500c21904321860b094a27cc1a98017261a0bb41bf84ef060e04242e182ef00fe136415b8553013716244e9407f81de01fa00bc00b000209941a9836306aa0d2400b809b0fba1fd4262855b12ce02ba04dc135004a0d4c4f9834900ea17bc1f682a307421dd4262855b022a02840b4401784ca27cc1b1835500da01d43cd87970dc615cc18f8445027a16dc00b40618d8e02c4307840d0136018405882190756073a04dc0eb0161018605880eb016201d436391b70b6a030c812800b0f2e1e6c46882190c86183c2528127026e27cc06486c3097604fc29283e500ee026c26c806100020adc319889701a60c641a48335016e0e843f6855a81a70cec2b940c38162183c20640b18162097c2b340bb8fa223a425140b18d8e18ec3ae91b709c60eac02440af83a2067401240a58c86029408b867c814b08f43218ccf01a5028e321868500861b1c051829d0d46022c3bb83a7014a0d4c05840a584a609540fe83b88147010c3218b251b8e045c38a409b8ac6063a04cc4dd0bd900c6120925c804b009457d8075014900be038824a804b0094052402d805e152a012c02516aa01dc2ac802c805f1dc43b9849b0aa100b60128b5516ae1fb44f9844f054a09445a486a51145009622780a5041a00945a9814702be27cc152825104822d2437b926f25a100960128b59005a2a7c22787f70e5e27cc1d983ed06a64b741338f94805b0b945ab4025804a2d345ab82e500ee2a7a012cb570ce62d5c3f389f3089e0b9454f82a5048209444898b48800f01dc03680310d060f6401280310d0619fc057826f00ee1364003848d005a4c4c35080990ca500b613480af004a01dc26c925d01d6001c136869b00ca068401780ef01ce00c4036826f04f60ec40628225068e0dec2218095005a126a028c11f05b634e2003c05104d202bc012807709b2497401780eb04da09bc33380071c6627cc2ad84c509260adc10783dd084a09f408f40078d8e001c057802500ee039c01887f31a5e0e0c464858c81331a0c05d400780621a0c05d86c7015e009403b84d90fb20adc28980e700a203ac0fb80991b2607ec01882630e82026c00385c1034a17c204dc031004a03ac0329025096a030a028c02501d600c4341867f04de08bc0288d932692026c14d86a30ffe1f64329409b91b221fc669405193e601b40328269006219fc3418025015e01dc26c811b045e03bc075826f0146144c46483df01362504028840d04921cdc225830f0b7d014657085c5027647a2017c02501d600c4341867f04d20194036826f005e0144087811b83423c6c051410f821e08bc488829b0e561ffc9f083de821f364c665934908ba3572028c02501d60194136826f021e1c2c6c98ccb1a3234fc15e845d053e357402881a11ab5043e012826f01d619a43638025005e09bc018867f0d06039c07580af00ee043c46483830cd1043e0878911091a1b82087c7f305a9028e11782b7012e1ab48b48723184e00a421e877b05fe143a04dc7ff053500be01280af101900b607780e700ea00c4341867f242a0bdc11c8482804b02bc134826d04de01dc01293b10136043c01682371fb63f1479d8ee71c9a18dc00082db0caa00ba016c10f00ea01dc13780af006200949d8809b082a00b40518a6b165a3f14808937081471fc4087807704de09b413480af0062009404d8415014618349bb86830cfe050408d815907220e745ea8b6d028603f44f9864b051245620acc7f1276e47c40a285ff18610506306937700ee086407880c70b060e449db82110282049c1f2411b8bee228c5af402d821e09bc01293b1015e01dc333802d18dd043e137826d04d202bc018802501361054051810f274201dc08d83b704f5047e03a84db176d046e03a8a6b0696046c2ff8c02823701d4535834b0235043e087803101361834341867f045e0a6c39586150ffd046e5fd83e1185d043e04d855e805b27ac016409b821e03a4071809b004a4ec401886830cfe02bc134826d04de046c121831d023e0424044808d0116056453a854082b30c7490a93e115c21abc363854b075d046e100811b00ea01b457080e301d2080497f84650a6a111403283e902b205740a1831900de0b146ab415d80ea03a4071844500ca0c2c112815d090615a41fa805b0c3a0c120accae110321cbc80892df03e60564200831882b30c2c9c7931482374bfc03b8159000201d407180e908ca146c03283e92742111408a8b0100da01dc08d8231055201bc04483f9092a1314227855b027e0594050866a8237) (ReplayFast.packedGroup 6 0x3e03c8361042e0e04033804f001e01c410b806b02f2052c03a80b90052006400a934f0f864f7a00ac01900ea137400c804f0b5e091403880750172085c007806b02f210d400a91b70d8e15ba00cc04f00ea16bc00f842b1245003e03a80b9001e00640a682ed0c2d013e03a80b9009e01a40078019053501a610b80750132013c03480b900d605e411d814b007200a4046c08b02f901ae03a80b9025605bc13c4069842e01d405c81f900a60344090404f842e01d40ba804f03ea014c0ae81ca809f05c401fc075017201c40348278802b01a410b92430b72013c01f8075002a02e40ae84f0809f04bc7d4401f825a172200ac0750172085c2dc928903a604bc2e383250f8605e401c814d024a151421480990a7603fa008c22d002a004400f807700ea00041738be717ca2f2c12884c7009e4eda00fc06b003e032c34581ad04ca098404689f3269d023603a821f08a6042c1e3406b80ea01ac0618011003e023413282e6811b01dc065807500020b9c5f38025161e081c1208251126602345d8888b028a21d419892dc8187004425280c300020cfa061c07500d70ef4000804f97620d2c587401f85ce007c10c80cb00ea0944129806b2286099413081bd0382013c061406b84a2090400f82190022032c0038265081a0984075806b078e06e4085c109063901ae10c80cb0dda129403a860500d6063c16787d105aa1b1a035c13f00ea0eac035831d022a042c5cd8b0f17d6083448f816280d701d4185931d0b0e01ac085c75d021501ae5cd8e6f17622c3c5f2817f0c8e2fa200fc2190022032c03a83bd05ce090412982fb030a1bb41328261027e0c64174800117ce2ec458787ef0696390c195401185ce0e44065807504820944129829504320bfc17d8011003e1b64054818500d6450c003826504c20b2425285b306fa182c18186d305de12840008386860700045e0839717d50bee20682fa85ff0904128829504a60e4406585d7030e0bee10c813109da098c0848028852b0e4403a839f014e1ddc14a839d17ce2ec45878b25031e19b42508be905622f9214ac0010049029e6ea839d014d05f64f985ac811b2ec414a817d17d1002e005808c82ef002c0bb40bb801602ea09ec00b027904060058100821b002c086408f8016023a17cc00b06650bde00584b88127002c04941fb801607ea177c00b0b210bb6005870883df002c0f7410980160422027c00b009d06f600581bc85d7002c37042e380161b0a170c00b06d90b7e005864c85ab002c2b5401b8016006a164c00b09050b1600583c4832b002c0ca42b7801615720dcc00b03710aa600583e48547002c4a3429f80160f5214ec00b0a090a6e096861684bb14ac12e4297962e19cc58a429589822f2a147c07520ba248a07ac20d01e90186005806085133c8c1748262850b0d44444427d8016023c1e242798016085c311402f85a20d7401742758016050c02d80e301d20f1c084826284cf063c059426384ea0c7a12ec5291d8509264f98af7237207a20dfc4cd0d7e2ae20d0c00b0341042e0858351069a2c7a085c6fb1671024633981e8811b06fc0468575264a042c0488619099d090e33183bf0a56426a111c44d07b5040e83984631d1e00ce839845b206e41cc22a8033210103de04587fa80c301844eb40338066010475f40338492000484f8033211a0136299928e8067040c83982430a4e10e437980f70066088c1e189210a7a210432488cd0ff213e4026854707de415c20d8406849341cc22f909680834a3c07580410491040e839845b020640da12cc5bd0b6a1c12081d07308aa420408d8f2c80c3040c0308d8e849310a409c8d9e848718bc379852707f6234c466884b124a1bfc49041a58a3201d458c405b8016016a062c0c50349034e0a180d2829f0d5c0a7423580161612009c013071907be3df81ee846301dc37441b58fea06d2057c03f015d0846068905283fb063c9cd41fb825a1422027c219009d01ae0a1806a83ef0d3c18141ef8f96150a0f4c001092506d63ba8ad8834b1cc41fe41a1811e0a3a0cec00704e1063e03b8e1f031a063c13284ab033a49fc595419d84ca0d4a0c7c0070eba333c117819d083a063a0cec643000e01d4351828d159e1bf4001418f999e190c28093570d8e001c138806d00ca3d1c1d3807f04b9063600b8cce818303040bd416983b22eda0aec3611539048e190812324d9056618e893f2629042e99285750c32024428b934d02150506075857a827b023405c8039062604041e581b4826709840528922823719146f5410f8072508a086c63b0dde1a2432c8e1282032a746cf805300aa06d2050c0a1004903f60e187a88083002c02040f9a36e189a072c2590b45035608680750f6e0d44170813281930e3c06440d38bea4562064cfd90ac23932061c603063902ee302808e816f1a7c36440b18a5e147a057c059083e01ea04dc65f05a1025600086eb17a1018608080e4802f005c2d28061002e190c31d860f0c16181c1388057012a234426e83190642041401d802901aa066c3a840958c76190c1388057012a018400b809b007601ec0b9852c8137018400b86430c76182c18e8923159e1b1c2ea84dd0a42467a04ac061002e138a03fc5b306320be41c283e280c3005c491807f0d8e18ec3ae801706ce134403080b3012a1904304844713a5)) (q (ReplayFast.packedGroup 6 0x1b1a035c18d00d501fe31d84ad2352333c03f84ad23521a1c034407f8bde01ae0f6817c80d30d9c363406780ea02e4303861101c9017e0c791b880a7014c251404f82e609f2021c1c70641010604592788017002c96a40318016493a00dc06b00360eac87980bf006208fc05190b700cd00c6018801b075602fc09a924b21e6060c02080b906420c6421d8127230a0b443668253026201249c9401ba36e01040278ee5075616f405c915300be08f48b180430d260b4412a825304a211fc113801b04c64c54330401b80820eac027915300be08fc05c91b71dca010c34982d104aa0f4c1288253059e16d40dd830d05da04c40fd828700360ee42b284df0a9e18ca02fd1b70082013c77283ab0b7a16d401880b9064215e402f843b037606c409687c124a242a426f84b30afd013e4f9804f00820eac01880b900d20c8402f81c3025a1fcc3cd9251000230f4064405f86420c6421d813705da0adc16882cf00be094403f4069809e01041d585bd22c6010c11f8e7d0d26019e66782ce8087010c6e380a3062a092c0b682ce809f16d48dd919f048900c61d58030808b06fc26684c909962ffa018c031008a013c0e881c90082019c0be91bb0a99019e8db8031009e0104022816d03a216f40e48ab102fa01a48dd8638808b00c402781d10b7a0d8c0208049021a473c17c4031809e0eac1318355008200c4022808500ce3e62018c041006202642de8ab0813300c40278041057100c602783ab04c60d54020851b010a00c4034c04f075601a41314085808a4e6c410830080d3096453a404f80d2013c02091b704ca0eac3d48f9902da16d4042919d251e18242a68923184e255a042c923059a497426f856e80d70104491406982ea0104035825f00d2015602a926c80d704e488d406986c6097c11a830905f1019e0fe85010601010602080eb075608640a1806b00ce01042de928e80cf019c03481c5028606c402084a5236e01941f3813f026202142c381150ab613141078b3a810b2c942eb818f22aa2762035c40d039d01a610c8065075615f2033c21900da01941d584888083019c10c804101e2031c06680690b6a112459540698432010403480f080cf086402080f100da01dc0338069875642da033c5bd07ad013e0e080fc8083038c02080a90432050c1e381091052016c9b5826504c20eac18b40418432019403b8041015202ac0a1829f0806103402d8007075620cc2de83d705820922020c04100ea46dc0668077000e019c02781bd0c3a183c11586851a6e04fc3628349020e263439289e2808308648db8035008201dc65b804f80ce06cc0e38065019a02a40558219078e0a7c1dd849d21be013a033c065019a02a405582190286016c206829f106612742da804fa19a082c3089322808346dc0d1403581e2033410040318cc6090c12e8ebc80572a54015882301e900ae47a835f0bba2ae4491811100620ac200bce830dce3a12005c02b19ba002c12780170a364a3a00bc24f00164a3c127800b002e00d42998e011bea117c6dc80eb021d00d601a853f1bc200d4127800b0852046c0758deb020218940af8d0d1eea34aa01ac24f0082002e0058d9500ce11c46fa400b9b2a013c127800b081600d400b8e0108b636e201ac0eb02020c4c09e800f091e1362005c0171c02093c02780eb017200e470384851a1a00d4631845b1bc236e40058312809f3374015c24f00ce11d4033802b00d637d423b806680573654042802b00ce013c70380691b6a34c4469884b08ee36fc0f8804b1a0233d469140699b2a00ac033804f1c0e07340349243013e02c423b8df50ba217342d880988163012c6f085570aaa02c40f987c90b0207c4686409f839a027c94d87c10499027e00b81b500ce174c2e8809f19061af45ec409f8ba2135405e809f15da1ae4574409f8ba2027c5c586b9171102f62d7821b0d564cfa034c5cf0ba201a465386bb17d901a60e680691bc2012c69888d31096155c2aa81eb0f8217bc0f880b1233233aa058cd3111a6212c67a8d2a80d3219402585cf0b9a30fc11c8cb514462cf46d38069114a228442590cf233234c46934069869e076c0f280690b1d026665586b91951021623180668057019c027802a80d7365411184631b7100ae015851b248501a62e985d10921013e00b804f1c01019e00b8e00809f10a4015c4751b29005e0278d950056005c22e8cdc802f005c6dc404f8d1e093a00bc24f0d42005c36240378fee13da015c0370b9a019c363802b266a4cbc8cf80eb09f6156a015c067006e1b1c0348075005600044f9804f00d646e420b811d19f101ae01185cf0ba217345f78cd517ed00ae0358067005603b470380370d8e1734042937909b2467c2ad40858ba6021404c84d500022f5a04cc5cd00022f92042c6c700ea17340428417236e2c942ad40858a5e3432035c0670056174c2e684d709a600045ed402b80ce01a413b802b064d01a603b878a8057019c03a8e0700d214a4291852f05a6096c69e802a80d300dc15a80851136224c45990cf123222dc4258e070d8e1e0c03380751a62096c22c82d311a234f405e802b006a02c41d488fb08161cfc149810d04d60b643a382c680cf00dc36380670db64cd2033c0010166013e2e785cd01f100de000818f0b9a1b5448e8266803f1b9c01b4019885a138a00ac1032111) (q (ReplayFast.packedGroup 6 0x1dc03a823709022dc444e92390bce2ca462c8c5b065e314203ec07d016601dc3c59074815f49e40578087011205da03ec66700fa034c93c80af010e02240bb8fcc81a7107c875860726fe033607580cb89ea05ea03ec039258200e405980b500ee03ac7c6883100fa0a8406586e518862f42065cfcb1f12410c132869105023d3a064c6a312920a32040c9f3007612dc0828080818f097c17c40c38bf6089205dc6ad1cf9029e00084fc813b0044491408f8eba0b74003939280ab05bc02a402b8002301431880a727d10046006801106c618c2008c001001a00441a4836106aa09ac01b805f005618fc00680010c520524120925d0221017e000809d155100de00093bf1629004600086d4801b00dc00689f3054a09fc02f801100ea0004003807704ca2c2c1918bd1179e42f43f788a2802300dc053801b13e60a9412991b9019609fc02f80750576000410f807700462c2c008806d0a0e023a01bc0a70036032c4f982a500ea102c05d821f0186008c03682652486141c01b40c393e601d413f8001187a0a9413280028177029c00d800d13e60a94120827f00be01d4003826516021d740008c3d017605140b5881f10e64ad46028c0b1801030661e80028177000458b8b15052e2c4c39090bd1581029e4f982a504ca029c00080bb04fe246c00140bb814e27cc152827f00be01d4000800700ee09945858297187a06947f440a793e60a9413280070eb9024e25483c6811f01d40008261000e01b403b826517a20c8c74c941d023203bc075864f004a12241558910806f0aec00887f7043e27cc0658037053a29d2006c9f304fe00040538bb9011e0ed403a8b09176e1fbc0658685000e01dc5d680bb176a131ca0088f3105a024c08a80f3027e4a9c3978def177600340128219081a1bb2006c5a10019024e00089f304fe01dc5d68bb701762ed42638007054a098404783b5069246e4139805f063a0ba404980ef043214e40128edd06ea2eaa049c2e9000227cc13f8077175a01d45848bb7014e2ee43f780bb176a131ca0088f110fa01b4003808f076a46e413980cb0212024c24382c905061cbc5d58def1f0e2eea05dc00113e609fc0038075054a09840538bb9011e0d248dc80cb0d0a087c15380bb078e0424254831c811f00044f9827f176e1fbc03a8b0923720a9402f8261000e099485e941d01d6023c5da84d5122a193c488408f81de47ec8bb93b7027e04541c883e7011e0fdc18b40a7800227cc13f8bb70fce01d458491b901960a9402f868506a20834003806d04ca029ca0e86e701d603bc8748e531766118c7e79155012e10741e486ec814f00045db800700ee09945d686731fd1028e4f982fd124502761728bb6810b27cc491869305a2090436e8ab10036021438880a305ca2a5404e8aa8814727cc491869305a2090436e8ab1003602143888b15176e027695a90e101390216000812880ff0d8c1aa873c80a70164029406180ee2c72024c35506c60124030807716162f3c5d68bd303c62f42030c04904be2bda024c40b04de01249c9938705f101261b183550d620d240c78049072209949d0850b00c219cc0b482968093063c1aa836304ca4e84032806d0002063c20586b10692142c030808500910186030807f16260b5c5da407f898e19d42ef406197fe2c542d38bb68093009414882971e9a142c3398c0707422edc069806103b1011e02380490c76333c13487528093000c024875d0df90126023879f00fe029c31d86431002012405140a7808e029c36240a3a726050c1388257024501fe03f8067008e028c0608d89159e248a060c79b0f2e4f842b140a380ce190c02381430f36028c11080a78d46492449140a38c861a740a7407f808e1e7c0248687100101865b684c316c9011e001879b0f2e011c9f0856300be000413d404780ea000c37e807700fe16dc8e792390f361e7c01380a30d421ca403a801b031e0d140238db300760c82023c18f00ea050c053831b00c2011c130874e814f1cec186833b05ea12bc0ca80a7110101fe05186a100ee15dc3cd87290d3a1864304861100061e7c0c7801f0e7601fc99182f080ff006c0a180c1046e01fc581834516dd028e001879f0d8a18ec32182e3003e0c6419c827080ff0354800401f80ea1bf2006c1dd02c2379a001c003018e37ac00682611dd2031c7df82691fc201fc7f1801f1f8e108c123911080ff000c0638fbf014601fc7ef84590185028e06381411c9e3efc00186c50d4244d2006c0c7019206747748271014600347df40c9819204cc06489f3000209b47f08077054a063c1f58b99174a19cc3ae8ba681933f8c063864f1f7e033401e80c701d6508c88840c78192031c7df40c980062c7400080c9012a11e47e940c980d63f8c04a8fd308aa03340878fcc818f0f3c04a8fd30cde11a40878e4e812b01dc0638fe11fa6000c0648094819b3f8c727800308de19a46f58fd28193032458e8fbe81933f4c88580c7818e4bec7df40c7800e09a41368ee9001b0034420886b12463cf415d925d19ee4ec47e340c388fa1b1205fc1d503ba077c070819902c902f643b8ba68163001c49140a3884e18f458e409f96e212f42538c7f19222ccc1978c9281332c74303932280ff01dc03580690b4a00643ae406b8a3a097c03f875d0a3a1b1c3fa80690bde01ac2f540858036) (ReplayFast.packedGroup 6 0x9a4003800f016600c497d80b10e320b3492e856e8063006413786c70fea00c49eb80470bd500c600c806b000e02e4137803106121b1c31d935705d62324426826d09ba014c25181ed01a23f244688122806318ec9f086568033006401c800704d21b5a00cc019005e001c05c826f00621a0c01a801925f62caa01ac6a103fe4c4a018c01925f6001c018837300d20432018d2fb0032157a017d2fb0abd00b600581028053020c1d2402180ee097a005c6e70015004600082db0179002e00080098016301400483550022023458a401186aa27cc03a819b1246033c128807106ba121a005c0090016021c5ff400980220d8c0058bff001246dc0128029040e1fd40088349176e3014010877706c22c540a282b317ce046410181f7103e09043d188731e460a24174808101920e22010c00b17fe00248db8b6d004100a61c8802180222edc1b18361180a076458a400980222edc1b18361180a2c5431f800900162ffc010821b00220d8458a8363180a00a45db802d013205fc12080a3010900b68ab805b074500260058bff0042086c0088361162a0d8c6028029176e00340ec83910132061c8ab92ad001100a60088361162a083460387e500162ffc01085b917ce0d245db8363180a1c4439c4021976e00441b08b1517aa0d8c0ec8c0480232edc4f98011162a00cc4918003069a0112008cbb70696000a005c9f3002202bc0148c0500162edc08f834b1246010458a400b805230140058025002227cc398924b1246008405580a901890086005802513e600440148c050e62492c49182190036301c010813907362f143b48ba5007e08542ee803503122fe40c092d911e221f401882bf23b500a6057801113e60d44065834d162a2edc128802e8017002c008c349015d002e0058ab9001a032c60282dd13d227cc0058ab9001a032c60280af00ea2c5400a802d180e1cc40ab87f1174a08240cb8bd10d2a23c443e88e3002244341a180c317e207e40a980fb17ba128c21884ef23862fe410882ad085e0eb40b3401185d20bcc96d8bc48017065c2ee89f301b6002c58a8923002200a4022cc0500831d74134809a805317744918011015e1cfc1a68bb700f200a415792490716362497d804109c215ba005c59f001600fe1da80ae8017036c0058145028e2edc5f8803f1e82248a01fc00b03ba3014281819101be3d62005c15f01b6065c0058c0501b223f444780508017036c10485dd013e0b7402285e111ea23cc47b8823105a204c05f816503520374005402197ce165c05d809f13e6023c03a8079051e2ae44918bd1176e4b5c47a88f111b6238c056815100421cbc89b805d0cbe026c1b284e5180e00fc01291e316c22f145fc828302aa01c403140ad97a217745f891e7015a2f72047c0af076a2f9c2cb80bb013e27cc4f48b1506962edc8c0873111ea23c4479924b1046236c42e887d11c620b4491802d180e0334386871301a62f142cd8769004a023c174837906ee077406a852717f903564f482f5043243d45fc80d502b6038206ac9f30e62492c5d282bd13d20bd410c851501aa038615183c681ab0cdc7ad408f8e620d0c0a9808f078d034e5d2873106d20dac61482f3027e2fc41a0824101a603542a487b90e4e03845fc8781055a20bc13980250586077c10240e18ae215b40ef81ab0585035627284e703262fe2069c7b30ece15245fc84e5032503364f489f3017602bc1a58bb7005a301c5f38597013e1cc49258923230223d446a83b524ca03343b1876909ca2f14298882f023903368c088f312524994114876917f22f14179819281772f9c2cb80bb013f0d2404f40bb980a02ec065c0af12460d4401940bb801a30140578351069a2c545db865f033502be04f80af0b3e0092057c01b0b3a301a04fd18111ea208c001836106aa2c5407a8bb681332db45e2801b072e301a046c3510005021e398835925b9016e0a180870152016a043c127028606bc0db82a9010e023204ac699000500de019803681071a8c05d407d80662a5a00cc007003100d6252803480cf107c04c4051841a0a12019c00d098900a61ad8066803b0bdc3634015801a0142009c039236202cc00e8039000e01dc03280eb00fa08c427480330f160f5c87580150c0e183c9bf8013005200041b8819e806700740758007012a00cc00080eb00ea1b1c91c804880fb03ac003801d00fa020c019818f011202561e08fc0811301dc13293a103d100ce00a803320f21144820408381d620c403b80070f16005411b91a70f8607a401982a504ca3fa203ec0eb106201dc0038075007201f43c583d7002a08dc91c889d0bce027a03ec0eb000e0b0200ec66700fa025404480eb0582022403e809501d6102c00e817b26fe4d5c0008c43155d007604482330cce01f404a80eb01d200741b18082803b01942058c2504e208c4332817b21b200740d34089812a102c01c8088812b02cc03b808b801a07a203ec0af00fa02cc03b80010dce2f4203ec039081601f4044d279265201ec043808902ee000a03ec0af00fa032c07580db00720254132845520963d4c373821308be3e3c83f808b01ee09d2065c0eb081643ac303866701964dfa057c66701a6107c875860726fe0334057800281a701f4059807701d620c43c5905900ee1e2c07580d30822420a069c03900ee0f5c3c580eb2106)))) (q (q (ReplayFast.packedGroup 5 0x54a0e4013800e019403689f30016009405a914b0026387c9ab84050581004e0008009004a12f4003814300ca345c037802d0026002c03a941d00231d74008401380160d2400c826b00263c92012c08b15ed008e8cc88ed2111008600680a6803f1914030892325f6098400080a50f2a0022005c0070b32002a00ec00111b9002e00f807700ea002c000800d0012008c01286c7008e0924019801d000619cc05e86d103ae00842ad40258016008c0038095003b000400e4023801a000400f8007069200641328355011200cc011801b004a081c00e800100121fac3398f9f1eca38ec79b402380020024003868d00550076004801f164a4fa2005c01d09aa1ac401181b50fea007c0008009164a006c00381430066002c013810305c20e5416d871d03ce2e9a00ec023003e0074000801b00120d2459284a50286009c1ca93b70ab500760008077003a1364004801f00462c9400d86b100da039c077800700ea4de42838028803b008c0038d37004e006c00f8b2501d612944a5801d0142002403a839505b6156c05e8e6e803b03ac0038d37003e019403680e702760f9c2fc80071a6e01b41e6801d0005009e00f841d1859008e358801f01d6039c25280770b2a125c0d28023079e046c719800900621f9c20c88ab1272239c01386b917764924053402784ca0d5416587ac804703ac00386b1000200bc004401f81d601dc0c78027003e012c4ec401f804e001c2cc801f031e03ac03b90bf00461182018c5950ce6125a013c22f01ce03bc04b84ab22aa024c1328261127d007e03b818f00da03ac07380ef000e27cc018800d09de009c178803507b2019c0268609086643e40d0801f000204fc004803303d2302c2ad403581d6063c00684ef13b1009e00d80750b6e0f5c28380268063063c0758077001a1ea41d3915505162502017c6e721b900a608e836e804f04740894023801a0024048802a80431c7c363401d80ea30f435d86008033006404e807700ea006470f80010091006600c86c7236e007405986410c76031a00ec6c70fea27cc01089e5003900868db849f2366252a00ec023003201b40c786c7004e00844f9835506c61fd4307860726fe353c38f802f0039008e01186c68033045c36286a10052127c03b801902864d5c05b86c70fea0a6466785010566009c036937f00fe00be91c821f01ce03ac16f832880531694667817d0d8e1fd491540198d8e1fd43cf85eb0d8e1e7c38f85a4801f001c00c800f085a00a4136826f01664cac0e180428053003c2168031005d003e4f9803125f6001c007826927264e1c01a84dd124600a41664035800e09a43aa400f8032) (ReplayFast.packedGroup 3 0x12010c0030139007e001805e803b000c3a9401b82860b1200bc0032735005600186308027000c26e4011807a000c005807b00b209b40128011003e0b02008c00304c2164a006c0031245002e135800304c200044f9800901362742003c00b09c5000e03b8002800b02e402a803b009d000e00680010012002c0028007004a0044001801904d6099400b93af06c6008c00988410ce6434c8448f5508ae07842778f90802700049f440118002002426384b10ab6252c00e4003800601d40008009000e0042002c14300ea01f40008009001600940368065000e038c009801b0d8e001401084bd0d724224339802b06c6)) (q (ReplayFast.packedGroup 2 0x1601b800386c201e400d800d0022002c00289f30136094c32f82cf000601c4157831d02b224fc0f792b1000e004c2e4842a80371d74008c011031617640064011801a27cc13482d0800b0094000800500ae01c4008819f1886087406b919f21b2025c00d4011800200243788014800b004413840038006) (q (ReplayFast.packedGroup 1 0x8400e84d1002e1a5a000c00300020d8c1aa8009004a001400a801f0ce60b5a003c0030002002400c800f0f29000e001800f00021d7400682af0181) (ReplayFast.packedGroup 0 0x1801904ca001c00080730852)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32610 : (runProg 6 (evenMask 217) (s32610,get4 s32610 0) p32610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h44 h68 h84 h86 h88 h90 h96 h102 h108 h120 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s32610 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3323,(R (R Z7713 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u79 Z757 79),(R Z4360 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1812,(R Z5413 u86 86),Z1812,Z1812⟩,⟨(R u49 Z2521 49),(R (R Z6683 u44 44) u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3595,(R (R Z7824 u44 44) u108 108),(R u1 Z201 1)⟩,⟨Z1048,(R Z4710 u120 120),Z1048,Z1048⟩,⟨Z1978,Z5826,Z1978,Z1978⟩,⟨(R u84 Z2683 84),Z7018,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3767,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1287,Z4917,Z1287,Z1287⟩,⟨Z2112,Z6139,Z2112,Z2112⟩,⟨(R u113 Z2955 113),Z7248,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z634 15),Z4036,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1482,Z5174,Z1482,Z1482⟩,⟨Z2344,(R Z6530 u122 122),Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z7451,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3433,Z7744,(R u65 Z29 65)⟩,⟨(R Z810 u96 96),Z4490,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1850,(R Z5503 u120 120),Z1850,Z1850⟩,⟨(R u113 Z2538 113),Z6899,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3647,(R (R (R Z7848 u44 44) u108 108) u122 122),(R u38 Z263 38)⟩,⟨Z1083,Z4761,Z1083,Z1083⟩,⟨Z2028,(R Z5850 u120 120),Z2028,Z2028⟩,⟨(R u113 Z2732 113),Z7131,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z486,Z3830,Z486,Z486⟩,⟨(R (R u90 Z1340 90) u122 122),Z4987,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2143,Z6199,Z2143,Z2143⟩,⟨(R u63 Z3025 63),(R (R Z7273 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z690,Z4108,Z690,Z690⟩,⟨(R u32 Z1516 32),(R Z5322 u86 86),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2364,Z6563,Z2364,Z2364⟩,⟨(R Z3224 u122 122),(R (R Z7573 u44 44) u108 108),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3488,Z7766,(R u65 Z66 65)⟩,⟨Z917,Z4624,Z917,Z917⟩,⟨Z1912,(R Z5647 u120 120),Z1912,Z1912⟩,⟨(R u113 Z2573 113),(R (R Z6941 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3684,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u24 Z1135 24),Z4809,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u38 Z2044 38),Z5947,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7165 u44 44) u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z513 15),Z3868,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1389,Z5052,Z1389,Z1389⟩,⟨(R (R Z2186 u108 108) u122 122),Z6306,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3073,Z7350,Z3073,Z3073⟩⟩,⟨⟨Z714,Z4174,Z714,Z714⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5356 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2396 u102 102),Z6619,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3249 127),Z7649,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3545,Z7797,(R u65 Z129 65)⟩,⟨(R u84 (R u68 Z999 68) 84),Z4668,(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨(R u38 Z1933 38),Z5774,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2634 113),(R (R Z6996 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z375 u4 4),Z3724,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z4886 u120 120),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R Z2081 u120 120),Z6086,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z2855 u120 120),Z7227,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z568,(R Z3962 u120 120),Z568,Z568⟩,⟨(R u90 (R u84 Z1434 84) 90),Z5125,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2300,Z6467,Z2300,Z2300⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R Z7390 u44 44) u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4296 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1771,(R Z5396 u86 86),Z1771,Z1771⟩,⟨(R Z2476 u44 44),(R (R Z6655 u44 44) u108 108),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3266 63),(R (R Z7679 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3327,(R (R Z7723 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u15 Z762 15),Z4438,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1817,(R Z5417 u86 86),Z1817,Z1817⟩,⟨(R u113 Z2526 113),(R (R (R Z6688 u44 44) u108 108) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3615,Z7830,(R u65 Z225 65)⟩,⟨Z1069,Z4720,Z1069,Z1069⟩,⟨Z2002,Z5831,Z2002,Z2002⟩,⟨(R Z2694 u120 120),(R (R Z7022 u44 44) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z3793,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1319 90),(R Z4939 u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2121,Z6147,Z2121,Z2121⟩,⟨Z2966,Z7253,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z648 79),Z4048,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1495,(R Z5180 u120 120),Z1495,Z1495⟩,⟨Z2349,Z6542,Z2349,Z2349⟩,⟨Z3188,Z7461,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3439,Z7750,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4504 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u68 Z1857 68),(R Z5595 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u49 Z2543 49),Z6908,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z275,Z3654,Z275,Z275⟩,⟨(R u24 Z1087 24),(R Z4786 u86 86),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u38 Z2032 38),(R Z5857 u120 120),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2743 113),(R Z7136 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u90 Z495 90),Z3847,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1356,Z5013,Z1356,Z1356⟩,⟨Z2153,(R (R Z6214 u44 44) u108 108),Z2153,Z2153⟩,⟨(R u63 Z3037 63),(R (R Z7278 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z695,Z4120,Z695,Z695⟩,⟨Z1536,(R Z5326 u86 86),Z1536,Z1536⟩,⟨(R u38 Z2368 38),(R (R Z6584 u44 44) u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3228 u122 122),Z7603,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3495,Z7772,(R u65 Z70 65)⟩,⟨(R Z938 u20 20),Z4634,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1919 u102 102),Z5652,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2594,Z6972,Z2594,Z2594⟩⟩,⟨⟨(R u79 Z331 79),Z3691,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1171,Z4836,Z1171,Z1171⟩,⟨Z2048,Z6050,Z2048,Z2048⟩,⟨(R (R Z2804 u86 86) u102 102),Z7170,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z531 15),Z3878,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1394,(R Z5075 u86 86),Z1394,Z1394⟩,⟨(R Z2212 u44 44),(R (R Z6330 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3092 u44 44),(R (R Z7357 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z718,Z4188,Z718,Z718⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5374 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2400 u102 102),Z6630,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3253 127),Z7657,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3555,Z7801,(R u84 (R u68 Z175 68) 84)⟩,⟨(R u84 (R u68 Z1006 68) 84),Z4680,(R u84 (R u68 Z1006 68) 84),(R u84 (R u68 Z1006 68) 84)⟩,⟨(R u38 Z1937 38),(R Z5780 u120 120),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2652,Z7001,Z2652,Z2652⟩⟩,⟨⟨(R u68 Z390 68),Z3738,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1235,(R Z4891 u120 120),Z1235,Z1235⟩,⟨Z2086,(R Z6098 u122 122),Z2086,Z2086⟩,⟨(R u24 Z2875 24),(R (R Z7233 u44 44) u108 108),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z3986 u86 86),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1447,Z5131,Z1447,Z1447⟩,⟨Z2313,(R (R Z6476 u44 44) u108 108),Z2313,Z2313⟩,⟨(R u63 Z3128 63),Z7424,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4302 u86 86) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1775,(R Z5401 u86 86),Z1775,Z1775⟩,⟨Z2495,Z6663,Z2495,Z2495⟩,⟨(R u63 Z3270 63),Z7685,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3394,Z7728,(R u65 Z20 65)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4452,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1824,(R Z5451 u120 120),Z1824,Z1824⟩,⟨(R u113 Z2530 113),(R Z6706 u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3620,(R (R (R Z7836 u44 44) u108 108) u122 122),(R u65 Z233 65)⟩,⟨(R Z1074 u86 86),Z4732,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2009,(R Z5835 u120 120),Z2009,Z2009⟩,⟨(R u49 Z2707 49),(R (R Z7029 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3800,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1326 90),(R Z4946 u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2130,Z6162,Z2130,Z2130⟩,⟨Z2977,(R (R Z7260 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z659 79),(R Z4060 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1500,(R Z5187 u120 120),Z1500,Z1500⟩,⟨(R u38 Z2353 38),Z6547,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3200,Z7471,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3456,Z7755,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4568,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,(R Z5614 u120 120),Z1871,Z1871⟩,⟨(R u49 Z2547 49),Z6914,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3665,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 Z1091 24),(R Z4792 u86 86),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2036,Z5862,Z2036,Z2036⟩,⟨Z2753,(R (R Z7153 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u90 Z499 90),Z3858,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1366 u31 31),Z5032,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2159 u44 44),Z6223,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3051 127),(R (R (R Z7286 u44 44) u108 108) u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z704,Z4144,Z704,Z704⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5345 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2380,Z6603,Z2380,Z2380⟩,⟨(R u63 Z3235 63),(R (R Z7624 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3501,(R (R Z7782 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R u84 Z948 84),Z4644,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u38 Z1925 38),Z5762,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2598 49),Z6978,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3703,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1180 u88 88),Z4876,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2061,Z6063,Z2061,Z2061⟩,⟨(R u63 Z2815 63),Z7190,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z545 79),Z3882,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u32 Z1413 32),(R Z5081 u86 86),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2231,(R Z6346 u122 122),Z2231,Z2231⟩,⟨(R Z3097 u44 44),Z7371,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z722,(R Z4273 u86 86),Z722,Z722⟩,⟨(R u38 Z1723 38),(R (R Z5379 u86 86) u120 120),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6636 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),Z7665,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z3561,(R (R Z7808 u44 44) u108 108),(R u84 (R u68 Z181 68) 84)⟩,⟨(R (R u84 Z1018 84) u88 88),(R Z4684 u120 120),(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨(R u38 Z1941 38),(R Z5786 u120 120),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2661,Z7007,Z2661,Z2661⟩⟩,⟨⟨(R Z403 u88 88),Z3758,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1260 u26 26),(R Z4895 u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2093,Z6118,Z2093,Z2093⟩,⟨(R u49 Z2917 49),Z7238,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u68 Z599 68),Z4012,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1465,Z5149,Z1465,Z1465⟩,⟨Z2318,(R Z6490 u122 122),Z2318,Z2318⟩,⟨(R u127 Z3151 127),Z7432,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4308 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1786,(R (R Z5405 u86 86) u120 120),Z1786,Z1786⟩,⟨Z2504,(R Z6670 u122 122),Z2504,Z2504⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z7692 u44 44) u108 108),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,(R (R Z7736 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u79 Z786 79),(R Z4460 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z5491 u120 120),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u113 Z2534 113),Z6889,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z244,Z3641,(R (R Z7844 u44 44) u108 108),Z244⟩,⟨(R u24 Z1079 24),Z4738,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2019,Z5842,Z2019,Z2019⟩,⟨(R u49 Z2718 49),(R (R Z7113 u44 44) u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z472,Z3823,Z472,Z472⟩,⟨(R (R u90 Z1336 90) u122 122),(R Z4951 u86 86),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2135,Z6186,Z2135,Z2135⟩,⟨(R Z2990 u26 26),Z7268,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z676,Z4084,Z676,Z676⟩,⟨Z1508,(R Z5317 u86 86),Z1508,Z1508⟩,⟨Z2360,Z6555,Z2360,Z2360⟩,⟨Z3212,(R (R Z7479 u44 44) u108 108),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3463,(R (R Z7761 u44 44) u108 108),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4578 u120 120),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u38 Z1880 38),(R Z5635 u120 120),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2551 49),(R (R Z6927 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z300,Z3672,Z300,Z300⟩,⟨Z1095,(R (R Z4796 u86 86) u120 120),Z1095,Z1095⟩,⟨Z2040,(R Z5870 u120 120),Z2040,Z2040⟩,⟨(R u38 Z2767 38),Z7159,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u90 Z504 90),Z3862,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1382,Z5040,Z1382,Z1382⟩,⟨Z2180,(R (R Z6274 u44 44) u108 108),Z2180,Z2180⟩,⟨(R u127 Z3062 127),Z7300,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z709,Z4164,Z709,Z709⟩,⟨(R u32 (R u24 Z1624 24) 32),(R Z5350 u86 86),(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨Z2387,(R (R Z6611 u44 44) u108 108),Z2387,Z2387⟩,⟨(R u63 Z3241 63),Z7643,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3521,(R (R Z7789 u44 44) u108 108),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u84 Z952 84),Z4660,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u38 Z1929 38),Z5766,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2622 113),(R (R Z6987 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z349,Z3718,Z349,Z349⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z4880 u120 120),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R (R Z2077 u102 102) u120 120),Z6079,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u127 Z2847 127),Z7195,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z556 79),Z3886,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1424 90),(R Z5086 u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2238 u108 108),Z6454,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3119 u122 122),(R Z7382 u122 122),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4284 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1761 u102 102),(R Z5391 u86 86),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6647,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3261 127),Z7671,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z3579,Z7815,(R u84 (R u68 Z187 68) 84)⟩,⟨Z1037,(R Z4698 u120 120),Z1037,Z1037⟩,⟨(R u38 Z1945 38),Z5819,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R Z2671 u20 20),Z7012,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u1 Z421 1),Z3762,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u90 Z1267 90),(R Z4902 u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2107,Z6131,Z2107,Z2107⟩,⟨(R u49 Z2930 49),(R (R Z7243 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z614 u108 108),Z4024,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1470 u31 31),Z5168,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2330,(R (R Z6514 u44 44) u108 108),Z2330,Z2330⟩,⟨(R u127 Z3162 127),Z7441,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4348,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1796,(R (R Z5409 u86 86) u120 120),Z1796,Z1796⟩,⟨(R u49 Z2511 49),(R (R Z6678 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,(R (R Z7700 u44 44) u108 108),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3324,Z7715,(R u1 Z4 1)⟩,⟨(R u15 Z759 15),Z4364,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1813,(R Z5414 u86 86),Z1813,Z1813⟩,⟨(R u49 Z2522 49),(R (R Z6684 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3596,(R (R Z7825 u44 44) u108 108),(R u1 Z206 1)⟩,⟨Z1063,(R Z4712 u120 120),Z1063,Z1063⟩,⟨Z1983,Z5827,Z1983,Z1983⟩,⟨(R u84 Z2688 84),Z7019,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u65 Z437 65),Z3771,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1315 90),(R Z4918 u120 120),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2113,Z6142,Z2113,Z2113⟩,⟨(R u113 Z2956 113),Z7249,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4038 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1490,Z5176,Z1490,Z1490⟩,⟨Z2345,Z6534,Z2345,Z2345⟩,⟨Z3177,Z7454,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3434,Z7745,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4498,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u68 Z1851 68),(R Z5506 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2540 113),Z6902,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u38 Z265 38),Z3649,(R Z7851 u122 122),(R u38 Z265 38)⟩,⟨Z1084,Z4762,Z1084,Z1084⟩,⟨Z2029,(R Z5851 u120 120),Z2029,Z2029⟩,⟨(R u113 Z2733 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3831,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1341,(R Z4988 u120 120),Z1341,Z1341⟩,⟨Z2144,Z6203,Z2144,Z2144⟩,⟨(R u63 Z3030 63),Z7275,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z691,(R Z4110 u120 120),Z691,Z691⟩,⟨Z1520,(R Z5323 u86 86),Z1520,Z1520⟩,⟨(R u38 Z2365 38),(R Z6566 u122 122),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R Z3225 u122 122),(R (R Z7583 u44 44) u108 108),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3489,Z7769,(R u65 Z67 65)⟩,⟨Z934,Z4626,Z934,Z934⟩,⟨Z1913,Z5648,Z1913,Z1913⟩,⟨(R u113 Z2574 113),Z6943,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3686,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1155 u31 31),(R Z4810 u120 120),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u38 Z2045 38),Z6030,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R (R Z7166 u44 44) u108 108) u122 122),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u15 Z517 15),Z3873,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1390,(R Z5054 u120 120),Z1390,Z1390⟩,⟨(R Z2187 u122 122),Z6310,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3075,Z7353,Z3075,Z3075⟩⟩,⟨⟨Z715,Z4176,Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5359 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2397,Z6622,Z2397,Z2397⟩,⟨(R u127 Z3250 127),Z7650,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3546,(R (R Z7798 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R u84 Z1000 84),Z4672,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u38 Z1934 38),Z5775,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2635 113),Z6997,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u68 Z380 68),Z3733,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u24 Z1198 24),Z4887,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R (R Z2082 u102 102) u120 120),Z6091,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u24 Z2866 24),Z7228,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R Z586 u4 4),Z3976,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5126,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2303,Z6470,Z2303,Z2303⟩,⟨Z3124,(R (R (R Z7391 u44 44) u108 108) u122 122),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z735 15),(R Z4298 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1772,(R Z5397 u86 86),Z1772,Z1772⟩,⟨(R Z2477 u44 44),(R (R Z6656 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3267 63),(R (R Z7680 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3331,(R (R Z7724 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u15 Z763 15),Z4440,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1818,Z5436,Z1818,Z1818⟩,⟨(R u113 Z2527 113),Z6691,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3616,(R (R Z7833 u44 44) u108 108),(R u65 Z226 65)⟩,⟨(R Z1070 u86 86),(R Z4722 u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2004,(R Z5832 u120 120),Z2004,Z2004⟩,⟨Z2700,Z7023,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z447 65),Z3794,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1320 90),(R Z4942 u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2122,(R (R Z6150 u44 44) u108 108),Z2122,Z2122⟩,⟨Z2968,Z7254,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z656 79),Z4052,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1496,Z5182,Z1496,Z1496⟩,⟨(R u38 Z2350 38),Z6543,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3194,Z7462,Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z35,Z3451,Z7751,Z35⟩,⟨(R u113 (R u65 Z847 65) 113),Z4508,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u68 Z1860 68),Z5597,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u49 Z2544 49),Z6909,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z284,Z3656,Z284,Z284⟩,⟨(R u24 Z1088 24),(R Z4787 u86 86),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u38 Z2033 38),Z5859,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2744 113),(R (R Z7140 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z496,Z3848,Z496,Z496⟩,⟨(R Z1362 u31 31),Z5017,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2154,(R (R Z6215 u44 44) u108 108),Z2154,Z2154⟩,⟨(R u127 Z3045 127),(R (R Z7283 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z696,(R Z4128 u86 86),Z696,Z696⟩,⟨(R u90 Z1545 90),(R Z5340 u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2375,Z6588,Z2375,Z2375⟩,⟨(R Z3229 u122 122),Z7612,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3496,(R (R Z7777 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R Z939 u20 20),Z4636,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z1920 u102 102),Z5691,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2595 49),Z6974,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3696,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1176 u88 88),Z4863,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2049,Z6054,Z2049,Z2049⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z7181,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z539 79),Z3879,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u32 Z1400 32),(R Z5076 u86 86),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2214 u44 44),(R (R Z6331 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3094 u44 44),Z7359,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z719,(R Z4254 u86 86),Z719,Z719⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5375 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2401,Z6631,Z2401,Z2401⟩,⟨(R u127 Z3254 127),Z7660,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3557,(R (R Z7803 u44 44) u108 108),(R u84 (R u68 Z177 68) 84)⟩,⟨(R u84 (R u68 Z1010 68) 84),(R Z4681 u120 120),(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,⟨(R u38 Z1938 38),Z5781,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2653,Z7002,Z2653,Z2653⟩⟩,⟨⟨(R u68 Z392 68),Z3739,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1247,Z4892,Z1247,Z1247⟩,⟨Z2087,Z6103,Z2087,Z2087⟩,⟨(R u24 Z2878 24),Z7235,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z3988 u86 86),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1452,Z5134,Z1452,Z1452⟩,⟨Z2315,Z6478,Z2315,Z2315⟩,⟨(R u63 Z3136 63),Z7427,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4303 u86 86) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1782,(R Z5402 u86 86),Z1782,Z1782⟩,⟨(R Z2501 u108 108),Z6666,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7687 u122 122),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,Z7730,(R u65 Z21 65)⟩,⟨(R u15 Z767 15),Z4454,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1830,Z5453,Z1830,Z1830⟩,⟨(R u113 Z2531 113),(R Z6710 u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3632,(R Z7839 u122 122),(R u65 Z237 65)⟩,⟨Z1075,Z4733,Z1075,Z1075⟩,⟨Z2013,(R Z5836 u120 120),Z2013,Z2013⟩,⟨(R u49 Z2712 49),(R (R (R Z7030 u44 44) u108 108) u122 122),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z455,Z3810,Z455,Z455⟩,⟨(R u90 Z1328 90),(R Z4948 u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2131,Z6163,Z2131,Z2131⟩,⟨Z2982,Z7263,Z2982,Z2982⟩⟩,⟨⟨(R u79 Z660 79),Z4064,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 Z1502 32),(R Z5190 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u38 Z2357 38),(R (R Z6550 u44 44) u108 108),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3201,Z7472,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3458,(R Z7758 u122 122),(R u1 Z43 1)⟩,⟨Z864,Z4570,Z864,Z864⟩,⟨(R u38 Z1873 38),Z5627,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2548 49),Z6915,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3666,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 Z1092 24),(R Z4793 u86 86),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2037,(R Z5863 u120 120),Z2037,Z2037⟩,⟨(R u38 Z2756 38),Z7155,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨Z500,Z3859,Z500,Z500⟩,⟨(R Z1367 u31 31),(R Z5033 u120 120),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2167,Z6226,Z2167,Z2167⟩,⟨(R u127 Z3056 127),Z7288,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z705,Z4158,Z705,Z705⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5346 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2381,Z6606,Z2381,Z2381⟩,⟨(R u63 Z3237 63),(R (R (R Z7626 u44 44) u108 108) u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3505,Z7785,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u84 Z949 84),Z4648,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u38 Z1926 38),Z5763,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2609 49),Z6979,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3706,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1181,Z4877,Z1181,Z1181⟩,⟨Z2063,Z6070,Z2063,Z2063⟩,⟨(R u63 Z2821 63),Z7191,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z550 79),Z3883,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5082 u86 86),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2235,(R (R Z6430 u44 44) u108 108),Z2235,Z2235⟩,⟨Z3106,(R (R Z7378 u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨Z723,(R Z4274 u86 86),Z723,Z723⟩,⟨Z1736,(R Z5380 u86 86),Z1736,Z1736⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6639,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3258 127),(R (R Z7668 u44 44) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3572,(R (R Z7809 u44 44) u108 108),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1023,Z4688,Z1023,Z1023⟩,⟨(R u38 Z1942 38),(R Z5787 u120 120),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2664,Z7009,Z2664,Z2664⟩⟩,⟨⟨Z406,Z3759,Z406,Z406⟩,⟨(R u90 Z1262 90),(R Z4898 u120 120),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2095,Z6122,Z2095,Z2095⟩,⟨(R u49 Z2920 49),Z7239,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u68 Z602 68),Z4018,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1466,Z5153,Z1466,Z1466⟩,⟨Z2319,Z6494,Z2319,Z2319⟩,⟨(R u127 Z3152 127),Z7434,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4312 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1787,(R Z5406 u86 86),Z1787,Z1787⟩,⟨(R Z2505 u108 108),(R (R Z6674 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3291 127),Z7694,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,Z7738,(R u65 Z25 65)⟩,⟨(R u79 Z788 79),Z4464,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1845,Z5495,Z1845,Z1845⟩,⟨(R u113 Z2535 113),Z6891,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z247,Z3642,(R (R (R Z7845 u44 44) u108 108) u122 122),Z247⟩,⟨(R u24 Z1080 24),(R Z4748 u120 120),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2024,Z5843,Z2024,Z2024⟩,⟨(R u49 Z2719 49),Z7116,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3826,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R u90 Z1337 90) u122 122),(R Z4963 u120 120),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2136,Z6187,Z2136,Z2136⟩,⟨(R Z2991 u26 26),Z7269,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z682,Z4092,Z682,Z682⟩,⟨Z1510,(R Z5319 u86 86),Z1510,Z1510⟩,⟨Z2361,Z6558,Z2361,Z2361⟩,⟨Z3217,(R (R Z7480 u44 44) u108 108),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3464,(R (R (R Z7762 u44 44) u108 108) u122 122),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z889 u26 26),(R Z4580 u120 120),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1891,Z5636,Z1891,Z1891⟩,⟨(R u113 Z2568 113),Z6929,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3680,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1129,(R Z4797 u86 86),Z1129,Z1129⟩,⟨(R u38 Z2041 38),(R Z5872 u120 120),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u38 Z2769 38),(R Z7162 u122 122),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u90 Z505 90),Z3863,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1383,(R Z5044 u120 120),Z1383,Z1383⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z6276 u44 44) u108 108),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 Z3063 127),Z7336,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z710,Z4166,Z710,Z710⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5351 u86 86),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2390,(R (R Z6612 u44 44) u108 108),Z2390,Z2390⟩,⟨(R u63 Z3242 63),Z7644,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3525,(R (R (R Z7790 u44 44) u108 108) u122 122),(R u65 Z126 65)⟩,⟨Z960,(R Z4661 u120 120),Z960,Z960⟩,⟨(R u38 Z1930 38),Z5767,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2623 113),Z6993,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z353,Z3719,Z353,Z353⟩,⟨(R u32 (R u24 Z1191 24) 32),Z4881,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R Z2078 u102 102),(R (R Z6082 u44 44) u108 108),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u127 Z2849 127),(R (R Z7197 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z557 79),Z3898,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u84 Z1428 84),(R Z5099 u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2240 u108 108),Z6458,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z7383 u44 44) u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4288 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1763 u102 102),(R Z5393 u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6648,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),(R Z7672 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u68 Z189 68),Z3585,(R (R Z7818 u44 44) u108 108),(R u68 Z189 68)⟩,⟨Z1044,(R Z4700 u120 120),Z1044,Z1044⟩,⟨(R u38 Z1946 38),(R Z5820 u120 120),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R Z2673 u20 20),Z7013,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u1 Z423 1),Z3763,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1268 90),(R Z4905 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2108,Z6134,Z2108,Z2108⟩,⟨(R u49 Z2932 49),Z7245,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z618,Z4028,Z618,Z618⟩,⟨(R Z1471 u31 31),(R Z5169 u120 120),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2339,(R (R Z6515 u44 44) u108 108),Z2339,Z2339⟩,⟨(R u127 Z3163 127),Z7442,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4352,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1797,(R Z5410 u86 86),Z1797,Z1797⟩,⟨(R u49 Z2514 49),(R (R Z6679 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,Z7702,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,Z7716,(R u1 Z5 1)⟩,⟨(R u15 Z760 15),Z4368,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1814,(R (R Z5415 u86 86) u120 120),Z1814,Z1814⟩,⟨(R u49 Z2524 49),(R (R (R Z6686 u44 44) u108 108) u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3613,(R (R (R Z7826 u44 44) u108 108) u122 122),(R u1 Z213 1)⟩,⟨Z1064,Z4714,Z1064,Z1064⟩,⟨Z1998,(R Z5829 u120 120),Z1998,Z1998⟩,⟨(R u84 Z2689 84),Z7020,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3773,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1316 90),Z4919,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2115,Z6143,Z2115,Z2115⟩,⟨(R u113 Z2958 113),Z7250,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4040 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1491,Z5177,Z1491,Z1491⟩,⟨Z2347,Z6538,Z2347,Z2347⟩,⟨Z3182,(R (R Z7456 u44 44) u108 108),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3436,Z7746,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4500,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u68 Z1854 68),(R Z5507 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2541,Z6905,Z2541,Z2541⟩⟩,⟨⟨(R u38 Z267 38),Z3651,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1085,(R Z4765 u120 120),Z1085,Z1085⟩,⟨Z2030,Z5853,Z2030,Z2030⟩,⟨(R u113 Z2738 113),Z7133,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z489,Z3842,Z489,Z489⟩,⟨Z1343,Z4990,Z1343,Z1343⟩,⟨Z2145,Z6207,Z2145,Z2145⟩,⟨(R u63 Z3031 63),Z7276,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z693,(R Z4112 u120 120),Z693,Z693⟩,⟨(R u90 Z1532 90),(R (R Z5324 u86 86) u120 120),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u38 Z2366 38),(R (R Z6582 u44 44) u108 108),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3226 u122 122),(R (R Z7592 u44 44) u108 108),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3491,Z7770,(R u65 Z68 65)⟩,⟨Z935,Z4628,Z935,Z935⟩,⟨Z1917,(R Z5650 u120 120),Z1917,Z1917⟩,⟨(R u113 Z2577 113),Z6944,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3688,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1167,Z4811,Z1167,Z1167⟩,⟨(R u38 Z2046 38),Z6031,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z7168,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z518 15),Z3874,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1392,(R Z5055 u120 120),Z1392,Z1392⟩,⟨(R (R Z2188 u108 108) u122 122),Z6323,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3082,Z7354,Z3082,Z3082⟩⟩,⟨⟨Z716,(R Z4180 u120 120),Z716,Z716⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5360 u86 86) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2398 u102 102),Z6623,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3251 127),Z7653,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z3547,Z7799,(R u84 (R u68 Z173 68) 84)⟩,⟨(R u84 (R u68 Z1004 68) 84),Z4676,(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,⟨(R u38 Z1935 38),(R Z5776 u120 120),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2636 113),Z6998,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z383,Z3735,Z383,Z383⟩,⟨(R u32 (R u24 Z1202 24) 32),Z4889,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2083,Z6094,Z2083,Z2083⟩,⟨Z2871,Z7230,Z2871,Z2871⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3980,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u90 Z1436 90),Z5128,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2304,(R (R Z6474 u44 44) u108 108),Z2304,Z2304⟩,⟨(R u63 Z3126 63),Z7395,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4300 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1773,(R Z5399 u86 86),Z1773,Z1773⟩,⟨Z2478,Z6658,Z2478,Z2478⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R (R Z7681 u44 44) u108 108) u122 122),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3378,(R (R Z7725 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4442,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1819,(R Z5440 u120 120),Z1819,Z1819⟩,⟨(R u113 Z2528 113),Z6695,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3618,(R (R Z7834 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R Z1071 u86 86),(R Z4724 u120 120),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2006,Z5833,Z2006,Z2006⟩,⟨(R u49 Z2705 49),(R (R Z7027 u44 44) u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3795,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1322 90),(R Z4944 u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2125,(R (R Z6151 u44 44) u108 108),Z2125,Z2125⟩,⟨Z2971,Z7255,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z657 79),(R Z4058 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1497,Z5183,Z1497,Z1497⟩,⟨Z2351,Z6544,Z2351,Z2351⟩,⟨Z3195,(R (R Z7463 u44 44) u108 108),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3452,Z7752,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4560,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u68 Z1863 68),Z5609,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u49 Z2545 49),Z6910,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3658,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u24 Z1089 24),(R Z4789 u86 86),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u38 Z2034 38),(R Z5860 u120 120),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2745 113),Z7143,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u90 Z497 90),Z3849,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R Z1363 u31 31),(R Z5018 u120 120),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2155,(R (R Z6216 u44 44) u108 108),Z2155,Z2155⟩,⟨(R u127 Z3049 127),(R (R Z7284 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z697,Z4132,Z697,Z697⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5342 u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2377,Z6595,Z2377,Z2377⟩,⟨(R u63 Z3233 63),(R (R Z7613 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z88,Z3498,Z7779,Z88⟩,⟨(R Z940 u20 20),(R Z4638 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1922 u102 102),Z5694,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2596 49),Z6975,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3697,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1177 u88 88),Z4864,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2050,Z6059,Z2050,Z2050⟩,⟨Z2806,(R (R Z7183 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z543 79),Z3880,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u32 Z1401 32),(R Z5078 u86 86),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2229,(R (R Z6332 u44 44) u108 108),Z2229,Z2229⟩,⟨(R Z3095 u44 44),Z7363,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z720,(R Z4256 u86 86),Z720,Z720⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5377 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6634 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),(R (R Z7662 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z3559,Z7804,(R u84 (R u68 Z179 68) 84)⟩,⟨(R u84 (R u68 Z1012 68) 84),(R Z4682 u120 120),(R u84 (R u68 Z1012 68) 84),(R u84 (R u68 Z1012 68) 84)⟩,⟨(R u38 Z1939 38),Z5782,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2655,(R (R Z7004 u44 44) u108 108),Z2655,Z2655⟩⟩,⟨⟨Z394,Z3741,Z394,Z394⟩,⟨(R Z1257 u26 26),Z4893,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2089,Z6108,Z2089,Z2089⟩,⟨Z2880,Z7236,Z2880,Z2880⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3992,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1454,(R Z5135 u120 120),Z1454,Z1454⟩,⟨Z2316,Z6482,Z2316,Z2316⟩,⟨(R u63 Z3138 63),(R (R Z7429 u44 44) u108 108),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4304 u86 86) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1783,(R Z5403 u86 86),Z1783,Z1783⟩,⟨(R Z2502 u108 108),Z6667,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u63 Z3272 63),Z7688,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3397,Z7733,(R u65 Z22 65)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4456,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R Z1840 u4 4) u44 44),(R Z5470 u120 120),(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R u113 Z2532 113),(R Z6711 u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3637,(R Z7842 u122 122),(R u65 Z238 65)⟩,⟨(R u24 Z1077 24),(R Z4735 u86 86),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2015,Z5839,Z2015,Z2015⟩,⟨(R u49 Z2713 49),Z7032,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z459,Z3811,Z459,Z459⟩,⟨(R u90 Z1331 90),(R (R Z4949 u86 86) u120 120),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2133,Z6164,Z2133,Z2133⟩,⟨(R Z2988 u26 26),Z7266,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z669,Z4072,Z669,Z669⟩,⟨(R u32 Z1503 32),(R Z5314 u86 86),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2358,(R (R Z6551 u44 44) u108 108),Z2358,Z2358⟩,⟨Z3203,(R Z7473 u122 122),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3460,(R (R Z7759 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R (R Z886 u20 20) u26 26),Z4574,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u38 Z1874 38),Z5628,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2549 49),(R Z6916 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3668,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1093,(R Z4794 u86 86),Z1093,Z1093⟩,⟨Z2038,Z5864,Z2038,Z2038⟩,⟨(R u38 Z2761 38),Z7156,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u90 Z501 90),Z3860,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1377,Z5036,Z1377,Z1377⟩,⟨Z2169,Z6227,Z2169,Z2169⟩,⟨(R u127 Z3057 127),Z7290,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z706,Z4160,Z706,Z706⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5348 u86 86),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨Z2384,Z6607,Z2384,Z2384⟩,⟨(R u63 Z3238 63),(R (R Z7638 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3517,(R (R Z7787 u44 44) u108 108),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u84 Z950 84),Z4656,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u38 Z1927 38),Z5764,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2610 49),Z6980,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3710,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u32 (R u24 Z1184 24) 32),Z4878,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2065,Z6071,Z2065,Z2065⟩,⟨(R u63 Z2826 63),Z7192,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z551 79),Z3884,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5084 u86 86),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R Z2236 u108 108),(R (R Z6432 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3115,Z7380,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z726 15),(R Z4276 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1759 u102 102),(R Z5381 u86 86),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6640,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3259 127),Z7669,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z3575,(R (R Z7810 u44 44) u108 108),(R u84 (R u68 Z184 68) 84)⟩,⟨Z1025,Z4692,Z1025,Z1025⟩,⟨(R u38 Z1943 38),Z5817,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2669 u20 20),Z7010,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u1 Z414 1),Z3760,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1264 90),Z4899,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2096,Z6126,Z2096,Z2096⟩,⟨(R u49 Z2921 49),Z7240,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u68 Z605 68),Z4020,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R Z1468 u31 31),(R Z5154 u120 120),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2326,Z6507,Z2326,Z2326⟩,⟨(R u127 Z3153 127),Z7437,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4320,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1789,(R Z5407 u86 86),Z1789,Z1789⟩,⟨(R u49 Z2509 49),(R (R Z6675 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3293 127),Z7695,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3420,Z7741,(R u65 Z27 65)⟩,⟨(R u79 Z791 79),Z4468,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1847,(R Z5496 u120 120),Z1847,Z1847⟩,⟨(R u113 Z2536 113),Z6893,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z261,Z3644,(R (R Z7846 u44 44) u108 108),Z261⟩,⟨Z1081,Z4749,Z1081,Z1081⟩,⟨Z2025,(R Z5844 u120 120),Z2025,Z2025⟩,⟨(R u113 Z2727 113),(R (R Z7123 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3828,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R u90 Z1338 90) u122 122),Z4964,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2141,Z6190,Z2141,Z2141⟩,⟨Z3018,Z7270,Z3018,Z3018⟩⟩,⟨⟨Z688,Z4096,Z688,Z688⟩,⟨(R u32 Z1514 32),(R Z5320 u86 86),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u38 Z2362 38),Z6559,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3218,(R (R Z7481 u44 44) u108 108),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3465,Z7764,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u90 (R u84 Z904 84) 90),Z4584,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1897,(R Z5640 u120 120),Z1897,Z1897⟩,⟨(R u113 Z2570 113),Z6930,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3682,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1130 24),(R Z4798 u86 86),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u38 Z2042 38),Z5887,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u38 Z2773 38),(R (R Z7163 u44 44) u108 108),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z507,Z3864,Z507,Z507⟩,⟨Z1387,Z5047,Z1387,Z1387⟩,⟨(R Z2184 u108 108),Z6298,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3068,(R (R Z7338 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨Z711,Z4168,Z711,Z711⟩,⟨Z1659,(R Z5353 u86 86),Z1659,Z1659⟩,⟨Z2393,Z6614,Z2393,Z2393⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7645,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3536,Z7794,(R u65 Z127 65)⟩,⟨Z969,(R Z4663 u120 120),Z969,Z969⟩,⟨(R u38 Z1931 38),Z5769,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2632 113),Z6994,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3721,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1192 24),Z4882,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z6083 u44 44) u108 108),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u127 Z2850 127),Z7199,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z562,Z3922,Z562,Z562⟩,⟨(R u84 Z1429 84),Z5115,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2241,Z6462,Z2241,Z2241⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z7388 u44 44) u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4292 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,(R (R Z5394 u86 86) u120 120),Z1765,Z1765⟩,⟨Z2454,(R Z6650 u122 122),Z2454,Z2454⟩,⟨Z3264,(R (R Z7673 u44 44) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z194,Z3589,(R Z7822 u122 122),Z194⟩,⟨Z1045,Z4704,Z1045,Z1045⟩,⟨(R u38 Z1948 38),Z5824,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2681,Z7014,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z424 1),Z3764,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1271 90),Z4908,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2109,Z6136,Z2109,Z2109⟩,⟨(R u113 Z2952 113),Z7246,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z621 15),Z4032,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1478,Z5172,Z1478,Z1478⟩,⟨Z2342,Z6522,Z2342,Z2342⟩,⟨(R u127 Z3164 127),(R (R Z7448 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4356,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1798,(R Z5411 u86 86),Z1798,Z1798⟩,⟨(R u49 Z2515 49),(R (R Z6680 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3320,Z7705,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3326,(R (R Z7718 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4432,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1815,(R (R Z5416 u86 86) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2525 113),(R (R (R Z6687 u44 44) u108 108) u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3614,Z7828,(R u65 Z221 65)⟩,⟨Z1065,Z4716,Z1065,Z1065⟩,⟨Z2001,Z5830,Z2001,Z2001⟩,⟨(R u84 Z2693 84),(R Z7021 u122 122),(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u65 Z441 65),Z3774,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1317 90),(R Z4937 u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2116,Z6144,Z2116,Z2116⟩,⟨(R Z2961 u122 122),(R (R Z7252 u44 44) u108 108),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z647 79),Z4044,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1494,Z5179,Z1494,Z1494⟩,⟨Z2348,Z6539,Z2348,Z2348⟩,⟨Z3184,Z7459,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3437,(R (R Z7749 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4502 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1856,Z5591,Z1856,Z1856⟩,⟨(R u49 Z2542 49),Z6906,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z268,Z3652,Z268,Z268⟩,⟨Z1086,(R Z4784 u86 86),Z1086,Z1086⟩,⟨(R u38 Z2031 38),(R Z5854 u120 120),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u113 Z2739 113),Z7135,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u90 Z491 90),Z3843,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1355,(R Z4999 u120 120),Z1355,Z1355⟩,⟨Z2146,Z6211,Z2146,Z2146⟩,⟨(R u63 Z3035 63),(R Z7277 u122 122),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z694,Z4116,Z694,Z694⟩,⟨(R u90 Z1533 90),(R Z5325 u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2367,(R (R Z6583 u44 44) u108 108),Z2367,Z2367⟩,⟨Z3227,(R (R Z7600 u44 44) u108 108),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3493,(R (R Z7771 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z937,Z4632,Z937,Z937⟩,⟨(R Z1918 u102 102),(R Z5651 u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2593 u122 122),Z6971,(R Z2593 u122 122),(R Z2593 u122 122)⟩⟩,⟨⟨(R u79 Z328 79),Z3690,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1168,(R Z4835 u120 120),Z1168,Z1168⟩,⟨Z2047,Z6043,Z2047,Z2047⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R Z7169 u122 122),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z519 15),Z3875,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1393,(R Z5073 u86 86),Z1393,Z1393⟩,⟨Z2189,Z6326,Z2189,Z2189⟩,⟨Z3086,Z7355,Z3086,Z3086⟩⟩,⟨⟨Z717,Z4184,Z717,Z717⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5361 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2399 u102 102),(R Z6626 u122 122),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3252 127),(R (R Z7655 u44 44) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3553,Z7800,(R u68 Z174 68)⟩,⟨(R u84 Z1005 84),Z4678,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u38 Z1936 38),Z5779,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2647,Z6999,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z386 68),Z3737,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u24 (R Z1205 u20 20) 24),Z4890,(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2084,Z6095,Z2084,Z2084⟩,⟨(R u24 Z2872 24),Z7231,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R Z588 u44 44),(R Z3985 u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u84 Z1440 84),Z5130,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2312,(R (R Z6475 u44 44) u108 108),Z2312,Z2312⟩,⟨(R u63 Z3127 63),Z7423,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z4301 u86 86) u120 120),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1774,(R (R Z5400 u86 86) u120 120),Z1774,Z1774⟩,⟨(R Z2479 u44 44),Z6660,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3269 63),Z7683,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3392,(R (R (R Z7726 u44 44) u108 108) u122 122),(R u65 Z19 65)⟩,⟨(R u15 Z765 15),Z4448,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1821,Z5441,Z1821,Z1821⟩,⟨(R u113 Z2529 113),Z6703,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3619,(R (R Z7835 u44 44) u108 108),(R u65 Z232 65)⟩,⟨(R Z1072 u86 86),(R Z4728 u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2007,Z5834,Z2007,Z2007⟩,⟨(R u49 Z2706 49),(R (R Z7028 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3797,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1325 90),(R Z4945 u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2128,(R (R Z6152 u44 44) u108 108),Z2128,Z2128⟩,⟨Z2976,Z7258,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z658 79),(R Z4059 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1499,(R Z5184 u120 120),Z1499,Z1499⟩,⟨Z2352,Z6546,Z2352,Z2352⟩,⟨Z3196,(R (R Z7469 u44 44) u108 108),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3454,(R (R Z7754 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4564,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1865 u108 108),Z5613,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2546 49),(R (R Z6912 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3661,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1090 24),(R Z4791 u86 86),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2035,(R Z5861 u120 120),Z2035,Z2035⟩,⟨Z2750,Z7150,Z2750,Z2750⟩⟩,⟨⟨Z498,Z3854,Z498,Z498⟩,⟨(R Z1364 u31 31),Z5031,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2156,Z6222,Z2156,Z2156⟩,⟨(R u127 Z3050 127),(R (R Z7285 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z702,Z4140,Z702,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5344 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2378,Z6596,Z2378,Z2378⟩,⟨(R u63 Z3234 63),(R (R Z7623 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3500,Z7780,(R u1 Z100 1)⟩,⟨(R Z941 u20 20),(R Z4640 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1923,Z5761,Z1923,Z1923⟩,⟨(R u49 Z2597 49),(R (R Z6977 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3699,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1179 u88 88),(R Z4865 u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2055,Z6062,Z2055,Z2055⟩,⟨(R u63 Z2814 63),Z7186,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z544 79),Z3881,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1404,(R Z5080 u86 86),Z1404,Z1404⟩,⟨Z2230,Z6338,Z2230,Z2230⟩,⟨(R Z3096 u44 44),Z7370,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z721,(R Z4264 u86 86),Z721,Z721⟩,⟨Z1712,(R Z5378 u86 86),Z1712,Z1712⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6635 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),Z7664,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3560,(R Z7807 u122 122),(R u68 Z180 68)⟩,⟨(R u84 (R u68 Z1016 68) 84),(R Z4683 u120 120),(R u84 (R u68 Z1016 68) 84),(R u84 (R u68 Z1016 68) 84)⟩,⟨(R u38 Z1940 38),(R Z5783 u120 120),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2658,Z7006,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z397 68),Z3756,(R u68 Z397 68),(R u68 Z397 68)⟩,⟨(R Z1259 u26 26),Z4894,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2090,Z6110,Z2090,Z2090⟩,⟨Z2912,(R Z7237 u122 122),Z2912,Z2912⟩⟩,⟨⟨(R u68 Z593 68),Z4000,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1464,Z5136,Z1464,Z1464⟩,⟨Z2317,Z6486,Z2317,Z2317⟩,⟨(R u63 Z3140 63),Z7431,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4306 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1785,(R Z5404 u86 86),Z1785,Z1785⟩,⟨(R Z2503 u108 108),Z6668,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7690,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,Z7734,(R u65 Z23 65)⟩,⟨(R u79 Z785 79),(R Z4458 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1843 u4 4) u44 44),(R Z5485 u120 120),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R u113 Z2533 113),(R Z6712 u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3639,(R (R Z7843 u44 44) u108 108),(R u65 Z239 65)⟩,⟨(R u24 Z1078 24),Z4736,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2016,(R Z5840 u120 120),Z2016,Z2016⟩,⟨(R u49 Z2717 49),Z7034,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z463,Z3813,Z463,Z463⟩,⟨(R u90 Z1335 90),(R Z4950 u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2134,(R Z6166 u122 122),Z2134,Z2134⟩,⟨(R Z2989 u26 26),(R (R Z7267 u44 44) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z671,Z4076,Z671,Z671⟩,⟨(R u32 Z1504 32),(R Z5315 u86 86),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u38 Z2359 38),(R (R Z6552 u44 44) u108 108),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3211,(R (R Z7474 u44 44) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3462,(R (R Z7760 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R Z887 u20 20),Z4576,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u38 Z1879 38),(R Z5629 u120 120),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2550 49),Z6925,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3670,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1094,(R Z4795 u86 86),Z1094,Z1094⟩,⟨Z2039,(R Z5869 u120 120),Z2039,Z2039⟩,⟨(R u38 Z2765 38),(R (R Z7158 u44 44) u108 108),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u90 Z502 90),Z3861,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1381,(R Z5039 u120 120),Z1381,Z1381⟩,⟨Z2171,(R Z6230 u122 122),Z2171,Z2171⟩,⟨(R u127 Z3061 127),(R Z7292 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z708,Z4162,Z708,Z708⟩,⟨(R u32 (R u24 Z1623 24) 32),(R (R Z5349 u86 86) u120 120),(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨Z2386,(R (R Z6610 u44 44) u108 108),Z2386,Z2386⟩,⟨(R u63 Z3239 63),Z7641,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3519,(R (R Z7788 u44 44) u108 108),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u84 Z951 84),Z4658,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u38 Z1928 38),(R Z5765 u120 120),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2621 113),(R Z6981 u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3716,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1185 24),Z4879,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2074,Z6078,Z2074,Z2074⟩,⟨(R u127 Z2846 127),Z7193,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z555 79),Z3885,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1423 90),(R (R Z5085 u86 86) u120 120),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2237 u108 108),Z6450,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3118 u108 108) u122 122),Z7381,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4282 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1760 u102 102),(R Z5390 u86 86),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6643,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),Z7670,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z3578,(R (R (R Z7811 u44 44) u108 108) u122 122),(R u84 (R u68 Z186 68) 84)⟩,⟨Z1027,Z4696,Z1027,Z1027⟩,⟨(R u38 Z1944 38),Z5818,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2670 u20 20),(R (R Z7011 u44 44) u108 108),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u1 Z415 1),Z3761,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1265 90),(R Z4901 u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2104,Z6130,Z2104,Z2104⟩,⟨(R u49 Z2926 49),Z7241,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u68 Z608 68),Z4022,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R Z1469 u31 31),Z5167,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2327,Z6510,Z2327,Z2327⟩,⟨(R u127 Z3154 127),(R (R Z7439 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4340,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1791,(R Z5408 u86 86),Z1791,Z1791⟩,⟨(R u49 Z2510 49),(R (R Z6676 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3296 127),Z7698,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3432,(R (R Z7743 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u79 Z793 79),Z4482,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u68 Z1848 68),(R Z5500 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2537 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3645,(R (R (R Z7847 u44 44) u108 108) u122 122),(R u38 Z262 38)⟩,⟨Z1082,(R Z4752 u86 86),Z1082,Z1082⟩,⟨Z2027,(R Z5847 u120 120),Z2027,Z2027⟩,⟨(R u113 Z2731 113),Z7129,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z485 u26 26),Z3829,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R u90 Z1339 90) u122 122),Z4984,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2142,Z6194,Z2142,Z2142⟩,⟨(R u63 Z3024 63),(R Z7271 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z689,Z4104,Z689,Z689⟩,⟨(R u32 Z1515 32),(R Z5321 u86 86),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u38 Z2363 38),Z6562,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3223,Z7486,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3467,(R Z7765 u122 122),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u90 (R u84 Z905 84) 90),Z4622,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z1911,Z5643,Z1911,Z1911⟩,⟨(R u113 Z2571 113),Z6939,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3683,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1132 24),Z4807,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u38 Z2043 38),(R (R Z5935 u44 44) u108 108),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2775,(R (R Z7164 u44 44) u108 108),Z2775,Z2775⟩⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,⟨Z1388,(R Z5051 u120 120),Z1388,Z1388⟩,⟨(R (R Z2185 u108 108) u122 122),Z6302,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3071,(R (R Z7348 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z712,Z4172,Z712,Z712⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5355 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2395 u102 102),Z6615,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3248 127),(R (R Z7647 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3540,(R Z7796 u122 122),(R u65 Z128 65)⟩,⟨(R u84 Z998 84),(R Z4664 u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u38 Z1932 38),(R Z5771 u120 120),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2633 113),Z6995,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3722,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z4883,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z6084 u44 44) u108 108),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u127 Z2852 127),Z7200,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z565,Z3958,Z565,Z565⟩,⟨Z1430,(R Z5124 u120 120),Z1430,Z1430⟩,⟨Z2295,Z6466,Z2295,Z2295⟩,⟨(R Z3122 u108 108),(R (R Z7389 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4294 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1770,(R Z5395 u86 86),Z1770,Z1770⟩,⟨(R Z2475 u44 44),(R (R Z6654 u44 44) u108 108),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3265 63),(R (R Z7678 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3593,(R (R Z7823 u44 44) u108 108),(R u1 Z200 1)⟩,⟨Z1046,Z4708,Z1046,Z1046⟩,⟨Z1977,(R Z5825 u120 120),Z1977,Z1977⟩,⟨(R u84 Z2682 84),(R (R Z7017 u44 44) u108 108),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u1 Z426 1),Z3765,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1280,Z4909,Z1280,Z1280⟩,⟨Z2110,Z6138,Z2110,Z2110⟩,⟨(R u113 Z2953 113),(R Z7247 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z622 15),Z4034,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1481,Z5173,Z1481,Z1481⟩,⟨Z2343,Z6526,Z2343,Z2343⟩,⟨(R u127 Z3165 127),Z7450,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4358 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1808,(R (R Z5412 u86 86) u120 120),Z1808,Z1808⟩,⟨(R u49 Z2518 49),(R (R Z6682 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3322,(R (R Z7707 u44 44) u108 108),Z3322,Z3322⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32610 ok32610)
