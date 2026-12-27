import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s36897 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162371) (lf 6936642379230459625480) (lf 57349)) (node (lf 1319063) (lf 12885450816) (lf 945863679390908484) (lf 1319063)) (node (lf 1630403) (lf 7084333436405832597532) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942040) (lf 1004384090159480844) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9739988966106397196292) (lf 3326257) (lf 882782499758440460) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 981901280086278228) (lf 127005875364007) (lf 127005875364007)) (node (lf 129757137682628) (lf 116559910174766) (lf 129757137682628) (lf 129757137682628)) (node (lf 7315742763) (lf 860290893927120932) (lf 7315742763) (lf 7315742763))) (node (node (lf 1812111379) (lf 3391835) (lf 972868789983297572) (lf 1812111379)) (node (lf 3154452497) (lf 16643981328) (lf 3154452497) (lf 3154452497)) (node (lf 46734814781461) (lf 8265006131814288850990) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023667) (lf 122606955855914) (lf 2023667) (lf 2023667))) (node (node (lf 119307280507017) (lf 107214866432016) (lf 93465468338218) (lf 119307280507017)) (node (lf 11511056563710617518104) (lf 123155503644696) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 67626206978075) (lf 9150593980134220103758) (lf 67626206978075) (lf 67626206978075)) (node (lf 9298289549712696230074) (lf 909835989198389318) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1597575) (lf 3326217) (lf 945830694041878536) (lf 1597575)) (node (lf 2214830097) (lf 16644333688) (lf 120960775323728) (lf 2214830097)) (node (lf 56630687883271) (lf 9298086840443081441308) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990885) (lf 1004413776973873164) (lf 1990885) (lf 1990885))) (node (node (lf 2885787659) (lf 3178813) (lf 738671709728833556) (lf 2885787659)) (node (lf 57728185999399) (lf 1080987066810892384) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644899552838074382) (lf 138550679928886) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1639378441600868458) (lf 122610043355172) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 46730922074117) (lf 3342691) (lf 972880884611383332) (lf 46730922074117)) (node (lf 11289920815357227327522) (lf 963883575726948368) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14832836821) (lf 8265006136212335362102) (lf 14832836821) (lf 14832836821)) (node (lf 2072825) (lf 105015306682418) (lf 2072825) (lf 2072825))) (node (node (lf 6107127819) (lf 13087473688) (lf 990895278289027128) (lf 6107127819)) (node (lf 7010609527555859234970) (lf 8265006119719660945432) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057755) (lf 8855419057754612645974) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980484285) (lf 118760813355082) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 4630814725) (lf 3424537) (lf 6051198665889813790732) (lf 4630814725)) (node (lf 303139) (lf 954870335600754742) (lf 303139) (lf 303139)) (node (lf 118760544960648) (lf 105564391079976) (lf 118760544960648) (lf 118760544960648)) (node (lf 7315693637) (lf 860280997248581652) (lf 7315693637) (lf 7315693637))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 990873288056438804) (lf 7453250302387237781643)) (node (lf 92919873962120) (lf 1008889885857349648) (lf 92919873962120) (lf 92919873962120)) (node (lf 1513271052884099088) (lf 116562057658446) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175194347) (lf 1004410480183771174) (lf 16175194347) (lf 16175194347))) (node (node (lf 14295441557) (lf 3449251) (lf 90166933454884) (lf 14295441557)) (node (lf 1548467) (lf 1080983764853276688) (lf 1548467) (lf 1548467)) (node (lf 119311441748167) (lf 9298239977124063477814) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880279) (lf 12818645048) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537050976269) (lf 13087506460) (lf 129749620490296) (lf 33537050976269)) (node (lf 12685107357) (lf 8043744270026546003992) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 14966128703) (lf 14832853205) (lf 14832853205)) (node (lf 2056439) (lf 12818645072) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764917767) (lf 3326245) (lf 765688909446594572) (lf 4764917767)) (node (lf 1026913085091496068) (lf 927847087293972544) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15772377291) (lf 8855301938875533361192) (lf 15772377291) (lf 15772377291)) (node (lf 16040911047) (lf 118760074805268) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301985295) (lf 3211601) (lf 891794095449096212) (lf 5301985295)) (node (lf 8633913991695749628042) (lf 783718697226534928) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605092925651) (lf 136354072559706) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584194665) (lf 122606687420454) (lf 7584194665) (lf 7584194665))) (node (node (lf 12282159239) (lf 3506559) (lf 972885282792177702) (lf 12282159239)) (node (lf 135801968418983) (lf 9297861658262689251352) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564384921) (lf 9150593972437638709312) (lf 14564384921) (lf 14564384921)) (node (lf 2056315) (lf 909834889686761540) (lf 2056315) (lf 2056315))) (node (node (lf 8117288054694580748428) (lf 1116999920441557020) (lf 8117477222917199183932) (lf 8117288054694580748428)) (node (lf 1564847) (lf 7822176177757792567324) (lf 1564847) (lf 1564847)) (node (lf 794719) (lf 1004410478170505224) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 129757339123820) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 548869) (lf 3252619) (lf 738665111048454152) (lf 548869)) (node (lf 1269911) (lf 14228414548) (lf 1062957271447371844) (lf 1269911)) (node (lf 1459221260487139394) (lf 8855256896282189807644) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1153045214564909216) (lf 1004393985764278284) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 9740061028098951421956) (lf 3277107) (lf 1062926485121794060) (lf 9740061028098951421956)) (node (lf 8486285992611741450374) (lf 1135023667417153620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062970471896088716) (lf 131953073193006) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040960235) (lf 891817740586237988) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 3277149) (lf 972875387053162532) (lf 10134659219)) (node (lf 7583686673) (lf 1080959575597105168) (lf 7583686673) (lf 7583686673)) (node (lf 1531270608053633044) (lf 8855401021365870575662) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577880275) (lf 1004406082942500914) (lf 16577880275) (lf 16577880275))) (node (node (lf 119307817394313) (lf 117660831105040) (lf 972880885550907442) (lf 119307817394313)) (node (lf 33539064487979) (lf 8855220865286147522584) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608357357961290) (lf 8043744303011894837332) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68726792364093) (lf 122608834707526) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1597587) (lf 3260685) (lf 1062924286098341896) (lf 1597587)) (node (lf 4362346521) (lf 878301994572759086) (lf 120960775422044) (lf 4362346521)) (node (lf 14430101703) (lf 8855392004271011168284) (lf 14430101703) (lf 14430101703)) (node (lf 1990887) (lf 1004418175020449804) (lf 1990887) (lf 1990887))) (node (node (lf 2885902347) (lf 3375425) (lf 765693304271880212) (lf 2885902347)) (node (lf 7046766629) (lf 1117024659922944112) (lf 7046766629) (lf 7046766629)) (node (lf 131405532684431) (lf 123157785346106) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177963) (lf 122606553202724) (lf 16175177963) (lf 16175177963))) (node (node (lf 10182981044251920580612) (lf 3309929) (lf 882795692287361060) (lf 10182981044251920580612)) (node (lf 12550856883) (lf 1117005965339246608) (lf 12550856883) (lf 12550856883)) (node (lf 14832804037) (lf 7896134305132256542774) (lf 14832804037) (lf 14832804037)) (node (lf 2072805) (lf 122608163455032) (lf 2072805) (lf 2072805))) (node (node (lf 10537361547) (lf 878307490654584856) (lf 118760409694264) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 7822347312344609701912) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605853) (lf 9150593984532266614870) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 122609103339594) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13221568645) (lf 3490077) (lf 666609716033650700) (lf 13221568645)) (node (lf 1351843) (lf 1116999922186387510) (lf 1351843) (lf 1351843)) (node (lf 14497120392) (lf 119858042454056) (lf 14497120392) (lf 14497120392)) (node (lf 15906676933) (lf 105013293023252) (lf 15906676933) (lf 15906676933))) (node (node (lf 1206980094371930122) (lf 3293511) (lf 7305757411287486660628) (lf 1206980094371930122)) (node (lf 32438747488267) (lf 756690501989793808) (lf 32438747488267) (lf 32438747488267)) (node (lf 63227757764691) (lf 136353267253326) (lf 63227757764691) (lf 63227757764691)) (node (lf 16040943823) (lf 1004413778718703654) (lf 16040943823) (lf 16040943823))) (node (node (lf 7822122132367603810436) (lf 3219847) (lf 990910676283916324) (lf 7822122132367603810436)) (node (lf 1548453) (lf 1117015860944044048) (lf 1548453) (lf 1548453)) (node (lf 118211661586583) (lf 9298167921729048674362) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 129757338239032) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127537679366701088780) (lf 837759151358033948) (lf 129756868476984) (lf 85837127537679366701088780)) (node (lf 16980123837) (lf 8265123213309972791320) (lf 16980123837) (lf 16980123837)) (node (lf 139103053766813) (lf 860277697908342792) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 129749620613200) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10134560903) (lf 3309863) (lf 891789696731381772) (lf 10134560903)) (node (lf 30239724199943) (lf 954876381639639118) (lf 30239724199943) (lf 30239724199943)) (node (lf 129206509461643) (lf 8043735271623384268840) (lf 129206509461643) (lf 129206509461643)) (node (lf 15503777959) (lf 105013293416468) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892706439) (lf 3227987) (lf 118757188567060) (lf 13892706439)) (node (lf 3154436111) (lf 1116985074618007568) (lf 3154436111) (lf 3154436111)) (node (lf 133604958691475) (lf 138553498501216) (lf 133604958691475) (lf 133604958691475)) (node (lf 140753663541484) (lf 105014769418282) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1253401) (lf 107214061027363) (lf 118758396723238) (lf 1253401)) (node (lf 1107989974220062870) (lf 7084306412609045069848) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711885013) (lf 8265096221399022469198) (lf 16711885013) (lf 16711885013)) (node (lf 8255332443) (lf 122608700489796) (lf 8255332443) (lf 8255332443))) (node (node (lf 8117414157133615890572) (lf 13087604776) (lf 103361072988220) (lf 8117414157133615890572)) (node (lf 96718788228421268288241696) (lf 100066027552796) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1843423) (lf 1004413776705437704) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 1062972122370768988) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326211) (lf 747672311913824264) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 14631067738) (lf 990910678431400004) (lf 1237135)) (node (lf 11953940565910645915652) (lf 7600923335263932383260) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 876647) (lf 105012756152332) (lf 876647) (lf 876647))) (node (node (lf 92919001325701) (lf 3424567) (lf 990868890815528972) (lf 92919001325701)) (node (lf 2751782949) (lf 1008923977362178134) (lf 2751782949) (lf 2751782949)) (node (lf 61028331806795) (lf 105565330604086) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040943787) (lf 105014366961700) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 3440993) (lf 909817289648832548) (lf 14161207443)) (node (lf 7583834129) (lf 1116992771199516688) (lf 7583834129) (lf 7583834129)) (node (lf 119311307530389) (lf 7084387493895012302902) (lf 119311307530389) (lf 119311307530389)) (node (lf 16309182643) (lf 1004411580500721714) (lf 16309182643) (lf 16309182643))) (node (node (lf 972861642219094152) (lf 131948911812624) (lf 7748524321546269409330) (lf 972861642219094152)) (node (lf 67624059232299) (lf 8043600154838469885976) (lf 67624059232299) (lf 67624059232299)) (node (lf 121510733439179) (lf 8265123246295321624660) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 108864469794886) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409359877) (lf 3178773) (lf 882780299124572168) (lf 1409359877)) (node (lf 6510092321) (lf 963877534318641198) (lf 6510092321) (lf 6510092321)) (node (lf 14430036103) (lf 8265105201110486532124) (lf 14430036103) (lf 14430036103)) (node (lf 1925315) (lf 105012756545548) (lf 1925315) (lf 1925315))) (node (node (lf 10403029131) (lf 3522881) (lf 972875385979420692) (lf 10403029131)) (node (lf 3825541129) (lf 702645106632753168) (lf 3825541129) (lf 3825541129)) (node (lf 1071978770998018190) (lf 113262583201856) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980517101) (lf 1004396186532397094) (lf 16980517101) (lf 16980517101))) (node (node (lf 10268876947) (lf 3244397) (lf 891802891542118436) (lf 10268876947)) (node (lf 16308986035) (lf 1008922871206674448) (lf 16308986035) (lf 16308986035)) (node (lf 8117540287063797563540) (lf 9150539923744552026166) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121147479) (lf 122609103093816) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111123) (lf 963877532842246168) (lf 108857020432440) (lf 14698111123)) (node (lf 68723570860061) (lf 8855364980474223640600) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556701) (lf 9150593986731289870426) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007711) (lf 115455096930384) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11074183301) (lf 3440927) (lf 7231862344203410636812) (lf 11074183301)) (node (lf 1351717) (lf 954870335869190202) (lf 1351717) (lf 1351717)) (node (lf 12175328519692063694914) (lf 138549740404776) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15369543845) (lf 882810540257738772) (lf 15369543845) (lf 15369543845))) (node (node (lf 10537246853) (lf 3244363) (lf 972880883537641492) (lf 10537246853)) (node (lf 102816082649227) (lf 954848888546885648) (lf 102816082649227) (lf 102816082649227)) (node (lf 63228026216531) (lf 131955623329876) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040714415) (lf 945860936248999974) (lf 16040714415) (lf 16040714415))) (node (node (lf 3691175955) (lf 3441021) (lf 972870989140803622) (lf 3691175955)) (node (lf 1499191) (lf 85772107743256) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 9150512907644345892928) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926621024313) (lf 103360469008444) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 85837127663781805736230924) (lf 954852741669879836) (lf 7748515319844572790844) (lf 85837127663781805736230924)) (node (lf 1564735) (lf 8855446045267516456984) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 860280996443275272) (lf 16980386013) (lf 16980386013)) (node (lf 1958079) (lf 1004423677276291154) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355835527) (lf 3260715) (lf 76972793724940) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 1008919577168183374) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624713357) (lf 8043744278822639026216) (lf 13624713357) (lf 13624713357)) (node (lf 66528037642281) (lf 860278799299035172) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5435957263) (lf 3391829) (lf 972892978165727252) (lf 5435957263)) (node (lf 131403384971431) (lf 12482723856) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056162730178) (lf 6863008546213539004462) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 17181843694) (lf 891817740988891178) (lf 17181843694) (lf 17181843694))) (node (node (lf 31337759285257) (lf 117660831105059) (lf 118758664765482) (lf 31337759285257)) (node (lf 66524816023607) (lf 95667712540696) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101272217) (lf 8265105228598277226574) (lf 15101272217) (lf 15101272217)) (node (lf 16980599019) (lf 122610043617348) (lf 16980599019) (lf 16980599019))) (node (node (lf 221207) (lf 1008913530189774888) (lf 990910677894529084) (lf 221207)) (node (lf 1153027620231151776) (lf 116558702215196) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1843297) (lf 1004418174752014344) (lf 1843297) (lf 1843297)) (node (lf 17249050817) (lf 5460866824533992112136) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 882780298319167496) (lf 1335429)) (node (lf 1826959) (lf 16107044899) (lf 8117513257211776352326) (lf 1826959)) (node (lf 14295801989) (lf 8043708243428550230044) (lf 14295801989) (lf 14295801989)) (node (lf 876579) (lf 1004410478438940684) (lf 876579) (lf 876579))) (node (node (lf 756688309476966532) (lf 3326265) (lf 7453223277486374420500) (lf 756688309476966532)) (node (lf 3825541159) (lf 1008926176385433690) (lf 3825541159) (lf 3825541159)) (node (lf 61028197556295) (lf 119858981978166) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941613) (lf 1004418176631062564) (lf 1941613) (lf 1941613))) (node (node (lf 15944596496403) (lf 3539297) (lf 990882084149461028) (lf 15944596496403)) (node (lf 1369155863667081232) (lf 1008911876090232848) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 14295916741) (lf 9297996782744185028662) (lf 14295916741) (lf 14295916741)) (node (lf 16980533461) (lf 118760075051058) (lf 16980533461) (lf 16980533461))) (node (node (lf 1946378259) (lf 138549404860432) (lf 882808885621522488) (lf 1946378259)) (node (lf 94905178124558541550600218) (lf 8043618169236979400728) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029609626) (lf 8855446078252865290324) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050861) (lf 111063492853834) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 2483134469) (lf 3293461) (lf 1062924286098538504) (lf 2483134469)) (node (lf 12953329817) (lf 837769597188259894) (lf 12953329817) (lf 12953329817)) (node (lf 13356277897) (lf 9298167905236374257692) (lf 13356277897) (lf 13356277897)) (node (lf 1876069) (lf 860277698713649172) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3227973) (lf 891794094777892884) (lf 13624270987)) (node (lf 92919941079177) (lf 864774695634010128) (lf 92919941079177) (lf 92919941079177)) (node (lf 62127843434513) (lf 123158187999296) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211023) (lf 122606687027238) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537345173) (lf 3482023) (lf 909817291662245924) (lf 10537345173)) (node (lf 133603213598867) (lf 1008923970718318608) (lf 133603213598867) (lf 133603213598867)) (node (lf 12618104422856248672326) (lf 8855401025763917086774) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130803) (lf 14497079352) (lf 16712130803) (lf 16712130803))) (node (node (lf 8043618171440365453450) (lf 1080971123154092056) (lf 990902974870536248) (lf 8043618171440365453450)) (node (lf 1423205656265465884) (lf 8265096191712208519192) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 123709890978005) (lf 9298240000213807661152) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105591) (lf 14967046224) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4764803079) (lf 3195173) (lf 738667311682322444) (lf 4764803079)) (node (lf 10773348921001831055364) (lf 1008913531397734458) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291233317385788735498) (lf 9150404808059149271080) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047274535) (lf 105013293219860) (lf 7047274535) (lf 7047274535))) (node (node (lf 5301739535) (lf 3440975) (lf 882786896194338836) (lf 5301739535)) (node (lf 837765199679471754) (lf 1080949679992307728) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102158438002440724053245970) (lf 131955757547606) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856946257) (lf 122610043371558) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282175639) (lf 3383707) (lf 91266444886054) (lf 12282175639)) (node (lf 65424767508519) (lf 7822122132363240767512) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564384981) (lf 8043744292016778559552) (lf 14564384981) (lf 14564384981)) (node (lf 1693423836756508728) (lf 122610043551804) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 121506572181645) (lf 981891931620196380) (lf 891816085681651772) (lf 121506572181645)) (node (lf 516143) (lf 9298275989428408090648) (lf 516143) (lf 516143)) (node (lf 14832803997) (lf 122604673761288) (lf 14832803997) (lf 14832803997)) (node (lf 8658067569) (lf 120960776134748) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1122313) (lf 3178801) (lf 846753702739410956) (lf 1122313)) (node (lf 127005338443943) (lf 1135020366734786638) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906611397) (lf 100067235512366) (lf 15906611397) (lf 15906611397)) (node (lf 13282196226605860028456) (lf 860285396368900132) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5435957257) (lf 3424599) (lf 1062968269248233492) (lf 5435957257)) (node (lf 1071961176664260750) (lf 14362001424) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206034056095482002) (lf 9297978763947629002798) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896947) (lf 118760074985514) (lf 7986896947) (lf 7986896947))) (node (node (lf 10330428900450345598984) (lf 1335312) (lf 882798990822244394) (lf 10330428900450345598984)) (node (lf 35737953443865) (lf 113259898847256) (lf 35737953443865) (lf 35737953443865)) (node (lf 1794139) (lf 8265123242996786741326) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 107759119622212) (lf 16846315707) (lf 16846315707))) (node (node (lf 188431) (lf 13087719478) (lf 1062952873401057340) (lf 188431)) (node (lf 581699) (lf 131951865233436) (lf 581699) (lf 581699)) (node (lf 12986944728738600452128) (lf 122604674154504) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17248952545) (lf 972854494452875272) (lf 17248952545) (lf 17248952545)))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 6125057697579801018376) (lf 90117)) (node (lf 1319055) (lf 13087801408) (lf 118760409792580) (lf 1319055)) (node (lf 1663171) (lf 9297942725255005323292) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764448) (lf 860277698176778252) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 9740061023700435124228) (lf 3162419) (lf 118756651696140) (lf 9740061023700435124228)) (node (lf 127005338427527) (lf 1008922871206674467) (lf 127005338427527) (lf 127005338427527)) (node (lf 120959836651660) (lf 117659421818926) (lf 120959836651660) (lf 120959836651660)) (node (lf 7449960491) (lf 1004406082002976804) (lf 7449960491) (lf 7449960491))) (node (node (lf 3422724115) (lf 3490139) (lf 747687705076613156) (lf 3422724115)) (node (lf 7583686697) (lf 16912449552) (lf 7583686697) (lf 7583686697)) (node (lf 51132995510293) (lf 9150449847353957941294) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056435) (lf 1062954526829281322) (lf 2056435) (lf 2056435))) (node (node (lf 88520954912905) (lf 113260637044752) (lf 8117513241818613563434) (lf 88520954912905)) (node (lf 11511308769138242404392) (lf 131951596797976) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 67626072694859) (lf 9298167932724164952142) (lf 67626072694859) (lf 67626072694859)) (node (lf 2072701) (lf 1004413780866187334) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1204363) (lf 3178765) (lf 118756383064072) (lf 1204363)) (node (lf 4362346525) (lf 16644595832) (lf 14496366672) (lf 4362346525)) (node (lf 12027736550504854511682) (lf 7896161312436369653788) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1876163) (lf 105012756348940) (lf 1876163) (lf 1876163))) (node (node (lf 5033271307) (lf 3244349) (lf 747678905762365460) (lf 5033271307)) (node (lf 57727112241161) (lf 1080987068958376032) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717255) (lf 105565599039546) (lf 131405532717255) (lf 131405532717255)) (node (lf 1639378441399517284) (lf 990896932388569124) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10182728842672787832836) (lf 3178857) (lf 8117414159328276348964) (lf 10182728842672787832836)) (node (lf 11289920813158002606098) (lf 981897974504865808) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510599237781) (lf 8855301946572114755638) (lf 121510599237781) (lf 121510599237781)) (node (lf 2040037) (lf 122607492726834) (lf 2040037) (lf 2040037))) (node (node (lf 6107389979) (lf 878297595049787416) (lf 103361072824376) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 8855301930079440338968) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555816989) (lf 9150566962934502342742) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980353213) (lf 122610043666506) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 9463472261) (lf 3490073) (lf 666609714423037964) (lf 9463472261)) (node (lf 319523) (lf 963877534855512118) (lf 319523) (lf 319523)) (node (lf 13289160840) (lf 113260972589096) (lf 13289160840) (lf 13289160840)) (node (lf 7315693605) (lf 1004396185324437524) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 3211591) (lf 81370840236052) (lf 1155085)) (node (lf 11342758024) (lf 1080947480969019408) (lf 11342758024) (lf 11342758024)) (node (lf 1513271053890756624) (lf 119860592590926) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175194343) (lf 891817740720455718) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537312389) (lf 3506553) (lf 1062939679261327396) (lf 10537312389)) (node (lf 1466533) (lf 1117012562409111568) (lf 1466533) (lf 1466533)) (node (lf 119311441748119) (lf 8855301948771138011194) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880247) (lf 14966128696) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129237020685) (lf 878297595318222876) (lf 115455700910136) (lf 51129237020685)) (node (lf 16980091067) (lf 8265105198911463276568) (lf 16980091067) (lf 16980091067)) (node (lf 121510733455517) (lf 860264503768612872) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056431) (lf 6980100176) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4765048839) (lf 3162407) (lf 972875385442549772) (lf 4765048839)) (node (lf 1368103) (lf 1008913531800387648) (lf 1368103) (lf 1368103)) (node (lf 14698504331) (lf 9150449844055423057960) (lf 14698504331) (lf 14698504331)) (node (lf 16040911015) (lf 122610043224084) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745222795) (lf 3244369) (lf 8117459186528457113620) (lf 11745222795)) (node (lf 1433647) (lf 837761893560287248) (lf 1433647) (lf 1433647)) (node (lf 118211795902611) (lf 138553095848026) (lf 118211795902611) (lf 118211795902611)) (node (lf 70926084186193) (lf 1062954526560845862) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14429642887) (lf 3539327) (lf 882796793409601574) (lf 14429642887)) (node (lf 855784546461073558) (lf 92369177608216) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136903762043033) (lf 9150666030031676768320) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389615731) (lf 1004413780731969604) (lf 8389615731) (lf 8389615731))) (node (node (lf 8117414157133615939732) (lf 1134996726765027356) (lf 909830485801779260) (lf 8117414157133615939732)) (node (lf 1581121) (lf 8855193845887406506012) (lf 1581121) (lf 1581121)) (node (lf 778331) (lf 891817738707189768) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 120959097700444) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 90119) (lf 3285391) (lf 972867688592605192) (lf 90119)) (node (lf 1269903) (lf 14228676692) (lf 972892981386952772) (lf 1269903)) (node (lf 1459212463387459588) (lf 9150404801462079504412) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 843877) (lf 860280996711710732) (lf 843877) (lf 843877))) (node (node (lf 92919001325703) (lf 3309875) (lf 990910674673303564) (lf 92919001325703)) (node (lf 8486322021408760414342) (lf 981902377450422358) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129757137633420) (lf 136351119769646) (lf 129757137633420) (lf 129757137633420)) (node (lf 16846266603) (lf 1004411579561197604) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403094675) (lf 3318163) (lf 846766893926121508) (lf 10403094675)) (node (lf 4362412049) (lf 1116988373152940048) (lf 4362412049) (lf 4362412049)) (node (lf 1531274456545656852) (lf 8265123225404600696878) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 16577880243) (lf 882810542271004722) (lf 16577880243) (lf 16577880243))) (node (node (lf 720660063086346376) (lf 119859854393360) (lf 882803388868755506) (lf 720660063086346376)) (node (lf 33539064487963) (lf 7084369463003828371480) (lf 33539064487963) (lf 33539064487963)) (node (lf 104575551798932480008470554) (lf 8265105231896812109908) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 14020102025499227553884) (lf 1004418178912763974) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 7158066364012550996100) (lf 3293453) (lf 846751502105542664) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 878304193596047406) (lf 129756868477032) (lf 6509830169)) (node (lf 15503843527) (lf 9150539909450900865052) (lf 15503843527) (lf 15503843527)) (node (lf 1892547) (lf 118760074739724) (lf 1892547) (lf 1892547))) (node (node (lf 5033385995) (lf 3408193) (lf 6936741465019331723284) (lf 5033385995)) (node (lf 31338833158153) (lf 1117024662070427760) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071978770998051014) (lf 131953878499386) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980484331) (lf 1062954526426628132) (lf 16980484331) (lf 16980484331))) (node (node (lf 10182981046450943836164) (lf 3342697) (lf 972885282657959972) (lf 10182981046450943836164)) (node (lf 12282388627) (lf 1135020364117164048) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 8043708257722201391158) (lf 121510330671253) (lf 121510330671253)) (node (lf 2072789) (lf 107764957872184) (lf 2072789) (lf 2072789))) (node (node (lf 12550643867) (lf 927831143637172248) (lf 990899676335603768) (lf 12550643867)) (node (lf 1548349) (lf 7896134288639582126104) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 9298167937122211463254) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056863) (lf 1062960575552520266) (lf 1056863) (lf 1056863)))) (node (node (node (lf 10000375941) (lf 3522845) (lf 972858892767887372) (lf 10000375941)) (node (lf 1368227) (lf 1135014320695902262) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 123156577386536) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 122605479067668) (lf 15906676901) (lf 15906676901))) (node (node (lf 1206980094170578948) (lf 3342663) (lf 7453331363877431509012) (lf 1206980094170578948)) (node (lf 10994736881380318601250) (lf 10469212176) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 47834460741651) (lf 138552290541646) (lf 47834460741651) (lf 47834460741651)) (node (lf 16040943791) (lf 105014501179430) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237015) (lf 3375485) (lf 118758262505508) (lf 1237015)) (node (lf 1548437) (lf 1135030259721961488) (lf 1548437) (lf 1548437)) (node (lf 135804116066455) (lf 7896134310629814681664) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150697582724241866934) (lf 882810542942093372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736280084) (lf 878304192388087836) (lf 120953259130936) (lf 85837127663781805736280084)) (node (lf 139101174472861) (lf 8855419023669752184856) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101305045) (lf 1004392885984198664) (lf 15101305045) (lf 15101305045)) (node (lf 2023647) (lf 129757338239056) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11208302727) (lf 3162411) (lf 76971183112204) (lf 11208302727)) (node (lf 56628003266567) (lf 954876383787122766) (lf 56628003266567) (lf 56628003266567)) (node (lf 8634058124478159274122) (lf 8265096200508301541416) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1108016365720617126) (lf 122605479460884) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13892968591) (lf 3277139) (lf 990873288056635412) (lf 13892968591)) (node (lf 7449468967) (lf 1134999473395925008) (lf 7449468967) (lf 7449468967)) (node (lf 133605361377491) (lf 136355548954736) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753663541484) (lf 1004406082405629994) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 31337759301653) (lf 107214597963811) (lf 1062968270456193062) (lf 31337759301653)) (node (lf 9076653868811560468630) (lf 8043537104443686584344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368537) (lf 8855392031758801862734) (lf 14564368537) (lf 14564368537)) (node (lf 8255266907) (lf 1004418178778546244) (lf 8255266907) (lf 8255266907))) (node (node (lf 270363) (lf 783718705078321192) (lf 1062952873400860732) (lf 270363)) (node (lf 106115624304800) (lf 102265050841116) (lf 106115624304800) (lf 106115624304800)) (node (lf 1827035) (lf 105012487913480) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 129755190755432) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 765686707202113544) (lf 1106053)) (node (lf 1564823) (lf 14631329882) (lf 118760409989188) (lf 1564823)) (node (lf 1745093) (lf 7822284264148849655836) (lf 1745093) (lf 1745093)) (node (lf 942183) (lf 122604942196748) (lf 942183) (lf 942183))) (node (node (lf 10268778629) (lf 3522871) (lf 738671706507608084) (lf 10268778629)) (node (lf 31338833174565) (lf 1080981571400237142) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535523139599) (lf 113261912113206) (lf 44535523139599) (lf 44535523139599)) (node (lf 16846250155) (lf 90166329475108) (lf 16846250155) (lf 16846250155))) (node (node (lf 14161436819) (lf 3473761) (lf 90165322645540) (lf 14161436819)) (node (lf 1369129474180055056) (lf 954868679756480528) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 121510330785989) (lf 7822257256844736544822) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980582643) (lf 105015306485810) (lf 16980582643) (lf 16980582643))) (node (node (lf 972865490711134344) (lf 131952334995472) (lf 118759201833010) (lf 972865490711134344)) (node (lf 67623924949019) (lf 8264961083723387158552) (lf 67623924949019) (lf 67623924949019)) (node (lf 9224371956933029675210) (lf 8855419056655101018196) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020088513050138345532) (lf 122608834904134) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2483101701) (lf 3195157) (lf 118756383260680) (lf 2483101701)) (node (lf 10805813401) (lf 1008913530592428078) (lf 10805813401) (lf 10805813401)) (node (lf 127008023109831) (lf 8265123215508996046876) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990851) (lf 122604942589964) (lf 1990851) (lf 1990851))) (node (node (lf 11476770955) (lf 3547567) (lf 8117369114535909539860) (lf 11476770955)) (node (lf 7046897705) (lf 756688302966505488) (lf 7046897705) (lf 7046897705)) (node (lf 8781650092016033906830) (lf 116561118134336) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484325) (lf 860285396503117862) (lf 16980484325) (lf 16980484325))) (node (node (lf 117108257235091) (lf 3309933) (lf 8117459195324550135844) (lf 117108257235091)) (node (lf 16308920467) (lf 1080980466318344208) (lf 16308920467) (lf 16308920467)) (node (lf 1761367) (lf 9298113876334496874550) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 6375997496) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627467) (lf 981891931351760920) (lf 118760543928376) (lf 12550627467)) (node (lf 68723839311901) (lf 9150512885654113337368) (lf 68723839311901) (lf 68723839311901)) (node (lf 12839492374438441861204) (lf 9298167939321234718810) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 974943) (lf 122609640030288) (lf 974943) (lf 974943)))) (node (node (node (lf 13221798021) (lf 3490079) (lf 7305649320498383061004) (lf 13221798021)) (node (lf 1315073083908046852) (lf 963877535123947578) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 12175256455500754599946) (lf 6715398561528040243240) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1892455) (lf 1004410478975811604) (lf 1892455) (lf 1892455))) (node (node (lf 85771370446980) (lf 3293515) (lf 8117414150532183326740) (lf 85771370446980)) (node (lf 129205167055019) (lf 963856087935844368) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033618214931) (lf 136353669906516) (lf 50033618214931) (lf 50033618214931)) (node (lf 8855513644349823500462) (lf 1004418176765280294) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5838921751) (lf 3506557) (lf 972875387187380262) (lf 5838921751)) (node (lf 31339772796967) (lf 6715317487938654404632) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061472918) (lf 8043735284817523802176) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693423836756623464) (lf 122608163618876) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 86322065875085) (lf 954870333855924252) (lf 972885284268572732) (lf 86322065875085)) (node (lf 532543) (lf 9150593950447406153752) (lf 532543) (lf 532543)) (node (lf 15101304989) (lf 860285394489851912) (lf 15101304989) (lf 15101304989)) (node (lf 9445859000902036996286) (lf 115461539561554) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11208417415) (lf 3309867) (lf 1062926485121597452) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 1008919579315667022) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906611403) (lf 8265123222106065813544) (lf 15906611403) (lf 15906611403)) (node (lf 13282160193960349040680) (lf 1004393987374891044) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1140957193) (lf 3424597) (lf 8117513229723985657876) (lf 1140957193)) (node (lf 131403384971407) (lf 12885426192) (lf 131403384971407) (lf 131403384971407)) (node (lf 8043744303020015894674) (lf 7084369475098456277038) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17181843692) (lf 909832139498405930) (lf 17181843692) (lf 17181843692))) (node (node (lf 10330320810210796666888) (lf 123158389325859) (lf 93465468141610) (lf 10330320810210796666888)) (node (lf 31339772715033) (lf 100065759117336) (lf 31339772715033) (lf 31339772715033)) (node (lf 136904298930329) (lf 8855401038958056620110) (lf 136904298930329) (lf 136904298930329)) (node (lf 16980599003) (lf 1004423676336767044) (lf 16980599003) (lf 16980599003))) (node (node (lf 221199) (lf 11678277678) (lf 118759873118268) (lf 221199)) (node (lf 140750441922720) (lf 117658213859356) (lf 140750441922720) (lf 140750441922720)) (node (lf 70925010313297) (lf 122610043125768) (lf 70925010313297) (lf 70925010313297)) (node (lf 17249018097) (lf 6051162634893771505672) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1597573) (lf 3227913) (lf 891787497708126216) (lf 1597573)) (node (lf 8191210140627507527822) (lf 16107462768) (lf 990902974870585418) (lf 8191210140627507527822)) (node (lf 1630279) (lf 8265069172313467502620) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 891817738975625228) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1138699) (lf 3359035) (lf 738671708118220820) (lf 1138699)) (node (lf 2751782921) (lf 1080983770423492698) (lf 2751782921) (lf 2751782921)) (node (lf 43435743043599) (lf 123157516910646) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788193594314408036) (lf 118758262169636) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 46730922074131) (lf 3162467) (lf 90166933258276) (lf 46730922074131)) (node (lf 1466419) (lf 1080969471201902608) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 7600923349557583544374) (lf 117112149942421) (lf 117112149942421)) (node (lf 2072819) (lf 122610043469874) (lf 2072819) (lf 2072819))) (node (node (lf 1946378251) (lf 138551552344080) (lf 891816085010481208) (lf 1946378251)) (node (lf 138001394393267) (lf 7600923333064909127704) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956382669815962) (lf 9150593983432754987092) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050845) (lf 111057050402890) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 4630618117) (lf 3326229) (lf 118756383457288) (lf 4630618117)) (node (lf 15100813465) (lf 878304194132918326) (lf 15100813465) (lf 15100813465)) (node (lf 14564253833) (lf 95668786282536) (lf 14564253833) (lf 14564253833)) (node (lf 7315726437) (lf 1004392886789505044) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476885643) (lf 3260741) (lf 909808493555810324) (lf 11476885643)) (node (lf 92919873962120) (lf 927825091356721168) (lf 92919873962120) (lf 92919873962120)) (node (lf 62128917192721) (lf 131954281152576) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584210991) (lf 860290894061338662) (lf 7584210991) (lf 7584210991))) (node (node (lf 117108525703317) (lf 3252619) (lf 945846087204864036) (lf 117108525703317)) (node (lf 8929061901273685835922) (lf 1080981565829988368) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12617996332616565440534) (lf 8265123229802647207990) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130791) (lf 14967046200) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 1116999920173121560) (lf 14496170040) (lf 1286173)) (node (lf 12953559227) (lf 8855392002071987912728) (lf 12953559227) (lf 12953559227)) (node (lf 15101305051) (lf 122605479125012) (lf 15101305051) (lf 15101305051)) (node (lf 2105583) (lf 120959097602128) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2617368583) (lf 3227941) (lf 972868788372684812) (lf 2617368583)) (node (lf 1315106069256880132) (lf 1080966176089964602) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14698537163) (lf 7822284270745919422504) (lf 14698537163) (lf 14698537163)) (node (lf 7449927751) (lf 81370236452884) (lf 7449927751) (lf 7449927751))) (node (node (lf 3154239499) (lf 3457359) (lf 972885281584218132) (lf 3154239499)) (node (lf 1053944579064422562) (lf 1116978477548142608) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102158438020455122562727954) (lf 136353804124246) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7584211053) (lf 990896932522786854) (lf 7584211053) (lf 7584211053))) (node (node (lf 14429659287) (lf 3408255) (lf 972880884745601062) (lf 14429659287)) (node (lf 93696104730989123407855638) (lf 8043483061248158040088) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441764505) (lf 8265105220901695832128) (lf 119311441764505) (lf 119311441764505)) (node (lf 16712130777) (lf 122608163815484) (lf 16712130777) (lf 16712130777))) (node (node (lf 121508719730837) (lf 1008895937198424092) (lf 972886383780216892) (lf 121508719730837)) (node (lf 1581247) (lf 92369446043676) (lf 1581247) (lf 1581247)) (node (lf 16980353181) (lf 860290892048072712) (lf 16980353181) (lf 16980353181)) (node (lf 8658067553) (lf 122610312216668) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13745036271623) (lf 3211569) (lf 7305793435686459179020) (lf 13745036271623)) (node (lf 100616656707719) (lf 1135020368882270286) (lf 100616656707719) (lf 100616656707719)) (node (lf 14832672909) (lf 102266258800686) (lf 14832672909) (lf 14832672909)) (node (lf 1925227) (lf 1004400584444756004) (lf 1925227) (lf 1925227))) (node (node (lf 5436088337) (lf 3490135) (lf 1062930883168501780) (lf 5436088337)) (node (lf 1071961176664227982) (lf 14630469648) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 7084387489496965791790) (lf 1744981) (lf 1744981)) (node (lf 8255332435) (lf 990896932791222314) (lf 8255332435) (lf 8255332435))) (node (node (lf 10330428900450345582600) (lf 1597456) (lf 972885283060613162) (lf 10330428900450345582600)) (node (lf 66524816023593) (lf 116558433779736) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398278219) (lf 8855419053356566134862) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 122608700686404) (lf 16846250203) (lf 16846250203))) (node (node (lf 778263) (lf 13087752250) (lf 891820483728162884) (lf 778263)) (node (lf 614467) (lf 136349911810076) (lf 614467) (lf 614467)) (node (lf 12987084341976450695200) (lf 1062954524547579912) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248952513) (lf 8117197971152999383048) (lf 17248952513) (lf 17248952513)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 738665109437841416) (lf 155653)) (node (lf 1564833) (lf 13825761358) (lf 990899676335702084) (lf 1564833)) (node (lf 1728707) (lf 6863008536317934354460) (lf 1728707) (lf 1728707)) (node (lf 9445746397716005191840) (lf 1004392886252634124) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 9740061028098481635332) (lf 3195187) (lf 990868890010124300) (lf 9740061028098481635332)) (node (lf 6715398561535624495238) (lf 1008922875703066708) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129755929673868) (lf 119858445107246) (lf 129755929673868) (lf 129755929673868)) (node (lf 8255266891) (lf 882810541331480612) (lf 8255266891) (lf 8255266891))) (node (node (lf 5570207763) (lf 3539291) (lf 972870989006585892) (lf 5570207763)) (node (lf 4362461201) (lf 963865983540641808) (lf 4362461201) (lf 4362461201)) (node (lf 1531274456545771588) (lf 9298023799943902789678) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 1990867) (lf 1062972119015325738) (lf 1990867) (lf 1990867))) (node (node (lf 119307817394325) (lf 113262784528400) (lf 118758665158698) (lf 119307817394325)) (node (lf 11511308769138242289688) (lf 136349643374616) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 50033349713947) (lf 9150666037728258162766) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732019261) (lf 108864469598278) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1597579) (lf 3195149) (lf 990866690986672136) (lf 1597579)) (node (lf 6509830173) (lf 16912769148) (lf 129756868477008) (lf 6509830173)) (node (lf 12027736546106338197510) (lf 8043735265026314502172) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876131) (lf 76972189941772) (lf 1876131) (lf 1876131))) (node (node (lf 2885804043) (lf 3277117) (lf 6936723450620822208532) (lf 2885804043)) (node (lf 3825541157) (lf 1117015865977405536) (lf 3825541157) (lf 3825541157)) (node (lf 113813078204559) (lf 113262180548666) (lf 113813078204559) (lf 113813078204559)) (node (lf 1639378441600868452) (lf 1004423674189283364) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 83418980732527781374738436) (lf 3211625) (lf 846766896878944292) (lf 83418980732527781374738436)) (node (lf 11289920815357025861650) (lf 1008919572671741968) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14564368581) (lf 9150449851752004452406) (lf 14564368581) (lf 14564368581)) (node (lf 2040021) (lf 1062954527366152242) (lf 2040021) (lf 2040021))) (node (node (lf 85232590957988797898440714) (lf 878301993096364056) (lf 891820483057057848) (lf 85232590957988797898440714)) (node (lf 9224227824150620029082) (lf 9150449835259330035736) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605909) (lf 9298140915524447191126) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104127525053) (lf 1004423676739420234) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 10000343173) (lf 3244315) (lf 6936642381429482881036) (lf 10000343173)) (node (lf 352291) (lf 1008913531129298998) (lf 352291) (lf 352291)) (node (lf 118760544960648) (lf 116559507521576) (lf 118760544960648) (lf 118760544960648)) (node (lf 6778560549) (lf 860285395295158292) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887580933094851559428) (lf 3227975) (lf 1062930883168108564) (lf 9887580933094851559428)) (node (lf 11342741640) (lf 1116976278524854288) (lf 11342741640) (lf 11342741640)) (node (lf 1728595) (lf 123159127523406) (lf 1728595) (lf 1728595)) (node (lf 16175194319) (lf 1004411579695415334) (lf 16175194319) (lf 16175194319))) (node (node (lf 117108525670533) (lf 3539321) (lf 972892979239469092) (lf 117108525670533)) (node (lf 1466517) (lf 1135026961187029008) (lf 1466517) (lf 1466517)) (node (lf 119311441649815) (lf 8043744288718243676218) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 129755190755384) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569877) (lf 819744752848519196) (lf 120960775323704) (lf 51131384569877)) (node (lf 139100906021021) (lf 8855401009271242670104) (lf 139100906021021) (lf 139100906021021)) (node (lf 16980353243) (lf 1004379691844468744) (lf 16980353243) (lf 16980353243)) (node (lf 2056415) (lf 14966128720) (lf 2056415) (lf 2056415)))) (node (node (node (lf 79187223900077411688054791) (lf 3211559) (lf 846753699786588172) (lf 79187223900077411688054791)) (node (lf 30239724216359) (lf 1116999922857476160) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772246155) (lf 8043708250025619996712) (lf 15772246155) (lf 15772246155)) (node (lf 16577781959) (lf 990873288056496148) (lf 16577781959) (lf 16577781959))) (node (node (lf 13892706443) (lf 3293521) (lf 972888580119150612) (lf 13892706443)) (node (lf 3154468903) (lf 864783491727163408) (lf 3154468903) (lf 3154468903)) (node (lf 133605361361107) (lf 131956428636256) (lf 133605361361107) (lf 133605361361107)) (node (lf 7584194641) (lf 1062972118746890278) (lf 7584194641) (lf 7584194641))) (node (node (lf 14429905047) (lf 13086515216) (lf 91266445082662) (lf 14429905047)) (node (lf 1107989974220161190) (lf 6420223625954293252120) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272277) (lf 7896161339924160348238) (lf 15101272277) (lf 15101272277)) (node (lf 8389615707) (lf 107764957970500) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117414157133615939724) (lf 1135014318951071772) (lf 118759872921660) (lf 8117414157133615939724)) (node (lf 4362575929) (lf 9150341751067296202780) (lf 4362575929) (lf 4362575929)) (node (lf 778327) (lf 1004411577682149384) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 122610311299164) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 155655) (lf 3293443) (lf 738665112659066888) (lf 155655)) (node (lf 1564827) (lf 14362632278) (lf 8117513256112264724548) (lf 1564827)) (node (lf 1459221259480481796) (lf 9297978754052024352796) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 876645) (lf 860285394758287372) (lf 876645) (lf 876645))) (node (node (lf 10268778631) (lf 3326259) (lf 118756651892748) (lf 10268778631)) (node (lf 8486322024707295297670) (lf 981902379597906006) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 138550143057966) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 909832139095752740) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 3375457) (lf 882795691481956388) (lf 12013707411)) (node (lf 7583834153) (lf 864791188308672528) (lf 7583834153) (lf 7583834153)) (node (lf 121510599237843) (lf 8855446057362144362542) (lf 121510599237843) (lf 121510599237843)) (node (lf 16846315731) (lf 1004410480989077554) (lf 16846315731) (lf 16846315731))) (node (node (lf 7969714099905612644488) (lf 123156241842192) (lf 972885283597484082) (lf 7969714099905612644488)) (node (lf 67624059232307) (lf 7600878297068635340824) (lf 67624059232307) (lf 67624059232307)) (node (lf 104576584825608357357961242) (lf 8855401042256591503444) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227553852) (lf 122610043633734) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 1089541) (lf 3326221) (lf 846751503716155400) (lf 1089541)) (node (lf 4362346513) (lf 927848737299611694) (lf 4362346513) (lf 4362346513)) (node (lf 13893165191) (lf 9298113862040845713436) (lf 13893165191) (lf 13893165191)) (node (lf 1892515) (lf 122610043158540) (lf 1892515) (lf 1892515))) (node (node (lf 5033517067) (lf 3440961) (lf 972870987932844052) (lf 5033517067)) (node (lf 57728185999397) (lf 1135039058432458864) (lf 57728185999397) (lf 57728185999397)) (node (lf 999912930287337614) (lf 136351925076026) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104396091621) (lf 1062972118612672548) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10182981046451145187332) (lf 3178861) (lf 882795693897973796) (lf 10182981046451145187332)) (node (lf 16308953267) (lf 963886874261880848) (lf 16308953267) (lf 16308953267)) (node (lf 14832803989) (lf 9150512902146787754038) (lf 14832803989) (lf 14832803989)) (node (lf 1135043461781422292) (lf 122608700391480) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 14698127515) (lf 954870333587488792) (lf 107759119401016) (lf 14698127515)) (node (lf 35738222026781) (lf 8043708241229526974488) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555767837) (lf 9150666042126304673878) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007735) (lf 1062972121162809418) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11074117765) (lf 3359007) (lf 738667308461096972) (lf 11074117765)) (node (lf 1400995) (lf 927848738104918074) (lf 1400995) (lf 1400995)) (node (lf 50033081278475) (lf 131952670539816) (lf 50033081278475) (lf 50033081278475)) (node (lf 1876165) (lf 846758098034458644) (lf 1876165) (lf 1876165))) (node (node (lf 1206980094371930116) (lf 3162443) (lf 846758099175309332) (lf 1206980094371930116)) (node (lf 10994736874783047434250) (lf 864776894657298448) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 63228026200147) (lf 119860995244116) (lf 63228026200147) (lf 63228026200147)) (node (lf 16040911055) (lf 91265841102886) (lf 16040911055) (lf 16040911055))) (node (node (lf 3691192343) (lf 3391869) (lf 1062968270321975332) (lf 3691192343)) (node (lf 1351829) (lf 1117024657037197328) (lf 1351829) (lf 1351829)) (node (lf 9076798002144061571270) (lf 8043708263219759530048) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 1004410481660166204) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280076) (lf 927831143905607708) (lf 129749620686904) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 9150566928849641881624) (lf 16980091037) (lf 16980091037)) (node (lf 139103322218709) (lf 860278797419986952) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023615) (lf 118761350226002) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355786375) (lf 3195179) (lf 118756651499532) (lf 13355786375)) (node (lf 56628540137479) (lf 963883580894396494) (lf 56628540137479) (lf 56628540137479)) (node (lf 14832722117) (lf 8855392010868080934952) (lf 14832722117) (lf 14832722117)) (node (lf 66528037642343) (lf 1062954525352886292) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 927837190347636870) (lf 3293523) (lf 81370840432660) (lf 927837190347636870)) (node (lf 91277957943849737030778894) (lf 11677319184) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 120410953375891) (lf 138554572243056) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175186156) (lf 882810541734133802) (lf 16175186156) (lf 16175186156))) (node (node (lf 18143619751945) (lf 107214866432035) (lf 846770192461004842) (lf 18143619751945)) (node (lf 35737953558569) (lf 8855193843688383250456) (lf 35737953558569) (lf 35737953558569)) (node (lf 136903762026649) (lf 9298113889528636407886) (lf 136903762026649) (lf 136903762026649)) (node (lf 8255135803) (lf 118760409694271) (lf 8255135803) (lf 8255135803))) (node (node (lf 270359) (lf 927848736896958504) (lf 972892980850081852) (lf 270359)) (node (lf 140750441922748) (lf 105563585773596) (lf 140750441922748) (lf 140750441922748)) (node (lf 1827031) (lf 74773166686216) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 129749620686943) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1138821) (lf 3424519) (lf 801715504221143048) (lf 1138821)) (node (lf 1826967) (lf 15033720928) (lf 1062968272469459012) (lf 1826967)) (node (lf 1876165) (lf 7822347314543632957468) (lf 1876165) (lf 1876165)) (node (lf 843843) (lf 1004406080392364044) (lf 843843) (lf 843843))) (node (node (lf 11342520453) (lf 3211577) (lf 6936714443421567451156) (lf 11342520453)) (node (lf 22542605918217) (lf 1135024766928781398) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028331806791) (lf 116560447045686) (lf 61028331806791) (lf 61028331806791)) (node (lf 15772246187) (lf 122606553006116) (lf 15772246187) (lf 15772246187))) (node (node (lf 7748434236364146507923) (lf 3490145) (lf 945846087204667428) (lf 7748434236364146507923)) (node (lf 1369155863667130408) (lf 963875879145439248) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 14832804051) (lf 8855274924974350483510) (lf 14832804051) (lf 14832804051)) (node (lf 16712098005) (lf 97862910869554) (lf 16712098005) (lf 16712098005))) (node (node (lf 972865490711117960) (lf 131948912074768) (lf 118759202029618) (lf 972865490711117960)) (node (lf 94902964506261946789871642) (lf 9150404799263056248856) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8191345281055680184474) (lf 9150566961834990714964) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025498287898684) (lf 1062958376529264710) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 4630585349) (lf 3227925) (lf 990866690986868744) (lf 4630585349)) (node (lf 12953329821) (lf 1080971124630487086) (lf 12953329821) (lf 12953329821)) (node (lf 8486466157489704943750) (lf 9298140883638609985564) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990819) (lf 1062954524816015372) (lf 1990819) (lf 1990819))) (node (node (lf 13624254603) (lf 3178821) (lf 846758097833099284) (lf 13624254603)) (node (lf 7046766601) (lf 10200743952) (lf 7046766601) (lf 7046766601)) (node (lf 62128917192783) (lf 117660629778496) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135039063399416036) (lf 1004400584578973734) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10537312403) (lf 3342701) (lf 891802893152731172) (lf 10537312403)) (node (lf 133603213631667) (lf 1135023662652096528) (lf 133603213631667) (lf 133603213631667)) (node (lf 65426781003847) (lf 8043744286519220420662) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986798679) (lf 14965932088) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698111115) (lf 1008913529116033048) (lf 990900775847247928) (lf 14698111115)) (node (lf 1423172670715281436) (lf 9298086838244058185752) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 12839366271999406669852) (lf 9150666044325327929434) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 115457138689183988937637950) (lf 14497079376) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1105927) (lf 3522847) (lf 738667310071709708) (lf 1105927)) (node (lf 1315106069458231330) (lf 981886984287633466) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 12175328513094792527882) (lf 7084369471799921393704) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449944167) (lf 1004411578487455764) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 3342667) (lf 846758100785922068) (lf 1171471)) (node (lf 129204361715851) (lf 981870486713761808) (lf 129204361715851) (lf 129204361715851)) (node (lf 63228026183699) (lf 138552693194836) (lf 63228026183699) (lf 63228026183699)) (node (lf 1974385) (lf 118760074952742) (lf 1974385) (lf 1974385))) (node (node (lf 10268893331) (lf 3539325) (lf 91264834273318) (lf 10268893331)) (node (lf 31339772796951) (lf 7084252369413516525592) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798001593970114710) (lf 8265096213702441074752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693423836756623416) (lf 1004418178241675324) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 88521223348365) (lf 963877533110681628) (lf 8117450201319434911804) (lf 88521223348365)) (node (lf 516155) (lf 9298167903037351002136) (lf 516155) (lf 516155)) (node (lf 139103322218653) (lf 1004400582565707784) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105473) (lf 122609640210514) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13356032135) (lf 3326251) (lf 846753701128798220) (lf 13356032135)) (node (lf 100617059377319) (lf 1080977167783411747) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832722061) (lf 8855419032465845207080) (lf 14832722061) (lf 14832722061)) (node (lf 13282196222757368004648) (lf 860280998322323492) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 44531361882121) (lf 3359063) (lf 990910675210174484) (lf 44531361882121)) (node (lf 855780147877691534) (lf 13825064976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929188018558074372242) (lf 7822239238048180518958) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990771) (lf 105014769614890) (lf 1990771) (lf 1990771))) (node (node (lf 10330428900450345598996) (lf 107212852920336) (lf 972880885014036522) (lf 10330428900450345598996)) (node (lf 66524279136297) (lf 102264782405656) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711884953) (lf 9150548944137946316878) (lf 16711884953) (lf 16711884953)) (node (lf 16980598971) (lf 107759119401023) (lf 16980598971) (lf 16980598971))) (node (node (lf 516123) (lf 13087653934) (lf 1062968271932588092) (lf 516123)) (node (lf 1597507) (lf 119857237147676) (lf 1597507) (lf 1597507)) (node (lf 53332555735073) (lf 1004423672310235144) (lf 53332555735073) (lf 53332555735073)) (node (lf 17249018081) (lf 630578718380752904) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1138823) (lf 3260681) (lf 909801896486043656) (lf 1138823)) (node (lf 1318945) (lf 16107044931) (lf 8117513259410799607882) (lf 1318945)) (node (lf 56630687948871) (lf 8855364982673246896156) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892581) (lf 1004411577950584844) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 3506491) (lf 972867689397911572) (lf 1006739467)) (node (lf 7046766631) (lf 1117012567442522202) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929465358) (lf 131953610063926) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788193594314408036) (lf 118760074936356) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 46731190509587) (lf 3195235) (lf 1062939679261130788) (lf 46731190509587)) (node (lf 32439284424723) (lf 1116998268757737488) (lf 32439284424723) (lf 32439284424723)) (node (lf 14295916693) (lf 7822284278442500816950) (lf 14295916693) (lf 14295916693)) (node (lf 1990869) (lf 990896933328093234) (lf 1990869) (lf 1990869))) (node (node (lf 3959660571) (lf 878287699444989976) (lf 909830483788398648) (lf 3959660571)) (node (lf 103916399583387) (lf 7822284261949826400280) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810525) (lf 9298167936022699835476) (lf 1810525) (lf 1810525)) (node (lf 141304224653501) (lf 122609103142986) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2483200005) (lf 3375385) (lf 1062968268442927112) (lf 2483200005)) (node (lf 15101075617) (lf 878307492667850806) (lf 15101075617) (lf 15101075617)) (node (lf 14564237449) (lf 100066832859176) (lf 14564237449) (lf 14564237449)) (node (lf 7047258181) (lf 860278798225293332) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624369291) (lf 3293509) (lf 81369229623316) (lf 13624369291)) (node (lf 11342758052) (lf 954846689523597328) (lf 11342758052) (lf 11342758052)) (node (lf 1513271053890756686) (lf 136352327729216) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7449960495) (lf 1004406082137194534) (lf 7449960495) (lf 7449960495))) (node (node (lf 10268876933) (lf 3375481) (lf 118758262308900) (lf 10268876933)) (node (lf 12685041829) (lf 1117010363385823248) (lf 12685041829) (lf 12685041829)) (node (lf 12618104422856248672278) (lf 9150593966940080570422) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130775) (lf 120959097602104) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537051025429) (lf 1135014318682636312) (lf 120952453726264) (lf 33537051025429)) (node (lf 106115557187741) (lf 9150539907251877609496) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103322218715) (lf 122609103093823) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105567) (lf 120952655151184) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4764852231) (lf 3260709) (lf 747674510937079820) (lf 4764852231)) (node (lf 11342749829) (lf 1135009371618508858) (lf 11342749829) (lf 11342749829)) (node (lf 15772278987) (lf 7896071247040891846696) (lf 15772278987) (lf 15772278987)) (node (lf 7986798663) (lf 122605479264276) (lf 7986798663) (lf 7986798663))) (node (node (lf 5301723147) (lf 3490127) (lf 8117450179329202356244) (lf 5301723147)) (node (lf 1053937981793255562) (lf 1134992876326060048) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438020456222074355730) (lf 123159932829786) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7584211025) (lf 1004423674323501094) (lf 7584211025) (lf 7584211025))) (node (node (lf 12282159251) (lf 3441023) (lf 846767996390572070) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 8264843990133075312664) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272279) (lf 8855401031261475225664) (lf 15101272279) (lf 15101272279)) (node (lf 17249018073) (lf 891820491177246788) (lf 17249018073) (lf 17249018073))) (node (node (lf 121508719730829) (lf 1008913529384468508) (lf 891816087292264508) (lf 121508719730829)) (node (lf 1564859) (lf 6420223628153316507676) (lf 1564859) (lf 1564859)) (node (lf 9298167940976811344028) (lf 1004406080123928584) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658067521) (lf 14967046248) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13745036271621) (lf 3244337) (lf 882782498147827724) (lf 13745036271621)) (node (lf 127005875314855) (lf 963886881576763476) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906414733) (lf 105564793733166) (lf 15906414733) (lf 15906414733)) (node (lf 8255283307) (lf 105014366765092) (lf 8255283307) (lf 8255283307))) (node (node (lf 82209907356971112272592904) (lf 3539287) (lf 747687701855387684) (lf 82209907356971112272592904)) (node (lf 8781505959233624260750) (lf 15033171984) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995625029) (lf 7822284274044454305838) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255332403) (lf 1004423674591936554) (lf 8255332403) (lf 8255332403))) (node (node (lf 84122774184073) (lf 107214061027344) (lf 882798992432857130) (lf 84122774184073)) (node (lf 66524816023577) (lf 117657945423896) (lf 66524816023577) (lf 66524816023577)) (node (lf 67626206978131) (lf 9150566958536455831630) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846250171) (lf 1062957277017636932) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572614215221262) (lf 12885426211) (lf 909834882237677636) (lf 86441664369572614215221262)) (node (lf 680003) (lf 138548935098396) (lf 680003) (lf 680003)) (node (lf 106390194929471084095471648) (lf 1062972116733624328) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17248821441) (lf 6051198663690790535176) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 286725) (lf 3227907) (lf 6936714436824497684488) (lf 286725)) (node (lf 1826977) (lf 13826023502) (lf 107759119499332) (lf 1826977)) (node (lf 1613893) (lf 7822239228152575868956) (lf 1613893) (lf 1613893)) (node (lf 1153045214564941984) (lf 860278797688422412) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 9740061028098951421958) (lf 3227955) (lf 76972793921548) (lf 9740061028098951421958)) (node (lf 8486322024707362447522) (lf 1008922877850550356) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129757137682572) (lf 123156980039726) (lf 129757137682572) (lf 129757137682572)) (node (lf 7181262891) (lf 1004410480049553444) (lf 7181262891) (lf 7181262891))) (node (node (lf 5570453523) (lf 3244381) (lf 801730898994544676) (lf 5570453523)) (node (lf 7583834159) (lf 1008901980485435408) (lf 7583834159) (lf 7583834159)) (node (lf 1531274456545771540) (lf 8855364992568851546158) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 1990835) (lf 122607492333618) (lf 1990835) (lf 1990835))) (node (node (lf 119307280490633) (lf 116561319460880) (lf 1062968270724628522) (lf 119307280490633)) (node (lf 1531963) (lf 138548666662936) (lf 1531963) (lf 1531963)) (node (lf 67626072629275) (lf 9298239990318203011150) (lf 67626072629275) (lf 67626072629275)) (node (lf 70926889492573) (lf 108858027147334) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1335443) (lf 3244301) (lf 74773770469384) (lf 1335443)) (node (lf 2214797329) (lf 16913031292) (lf 990910679370924114) (lf 2214797329)) (node (lf 12027736550504384708614) (lf 8265096193911231774748) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925351) (lf 122604942393356) (lf 1925351) (lf 1925351))) (node (node (lf 5033287691) (lf 3350935) (lf 972868788909555732) (lf 5033287691)) (node (lf 2751766537) (lf 1135030264486920288) (lf 2751766537) (lf 2751766537)) (node (lf 131405532717199) (lf 116560715481146) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091627) (lf 105014367158308) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10182981046451145187346) (lf 3228009) (lf 8707709969688055742500) (lf 10182981046451145187346)) (node (lf 92487031319406406267060242) (lf 1080977167783411728) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 14564368533) (lf 7822347328837284118582) (lf 14564368533) (lf 14564368533)) (node (lf 16980418773) (lf 1062972119552196658) (lf 16980418773) (lf 16980418773))) (node (node (lf 10537361555) (lf 878304192119652376) (lf 107757508788280) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 9298023787849274884120) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398294557) (lf 8855446079352376918102) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513899808129212) (lf 111063493050442) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074084997) (lf 3391773) (lf 7231790286609372577804) (lf 11074084997)) (node (lf 417827) (lf 1080971125167358006) (lf 417827) (lf 417827)) (node (lf 14497136776) (lf 117659019165736) (lf 14497136776) (lf 14497136776)) (node (lf 1941733) (lf 1004400583371014164) (lf 1941733) (lf 1941733))) (node (node (lf 1206973497100812292) (lf 3260743) (lf 7231970434992514236436) (lf 1206973497100812292)) (node (lf 1400875) (lf 1134990677302771728) (lf 1400875) (lf 1400875)) (node (lf 50033618231379) (lf 131955220676686) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194287) (lf 909832139229970470) (lf 16175194287) (lf 16175194287))) (node (node (lf 14295474325) (lf 3187075) (lf 945846088681275428) (lf 14295474325)) (node (lf 12684927125) (lf 1080987063388209168) (lf 12684927125) (lf 12684927125)) (node (lf 135804116164807) (lf 9298140900131284402234) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 129749620613176) (lf 16577781943) (lf 16577781943))) (node (node (lf 51131384569869) (lf 878301993364799516) (lf 14496366648) (lf 51131384569869)) (node (lf 12953559197) (lf 9298122867041077215256) (lf 12953559197) (lf 12953559197)) (node (lf 14832853149) (lf 1004384089891045384) (lf 14832853149) (lf 14832853149)) (node (lf 2056383) (lf 129755190755408) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9597689991) (lf 3260711) (lf 882782497342423052) (lf 9597689991)) (node (lf 25841275035655) (lf 954876376337989667) (lf 25841275035655) (lf 25841275035655)) (node (lf 129207314800843) (lf 8855364989270316662824) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781927) (lf 1004423673115541524) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222791) (lf 3162451) (lf 8117477200926966628372) (lf 11745222791)) (node (lf 3154468879) (lf 1080956277062172688) (lf 3154468879) (lf 3154468879)) (node (lf 120410819158163) (lf 136354475212896) (lf 120410819158163) (lf 120410819158163)) (node (lf 7584161873) (lf 860285396771553322) (lf 7584161873) (lf 7584161873))) (node (node (lf 7896026202252887867526) (lf 107213658325027) (lf 972892979373686822) (lf 7896026202252887867526)) (node (lf 1107989974220161174) (lf 6715371531134182948888) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709622493337) (lf 8043735292514105196622) (lf 123709622493337) (lf 123709622493337)) (node (lf 8389615675) (lf 107758515519556) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414155484147122316) (lf 11275624488) (lf 990895278289190972) (lf 8117414155484147122316)) (node (lf 8657575993) (lf 95667980976156) (lf 8657575993) (lf 8657575993)) (node (lf 778319) (lf 909832137216704520) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 1062970471157170268) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 747672308692598792) (lf 155659)) (node (lf 1826971) (lf 14362894422) (lf 8707809066472044118084) (lf 1826971)) (node (lf 11953940565910645915652) (lf 9297996768450533867548) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 942181) (lf 1004400582834143244) (lf 942181) (lf 942181))) (node (node (lf 11342520455) (lf 3359031) (lf 1062968268711362572) (lf 11342520455)) (node (lf 1384489) (lf 1008923975214694486) (lf 1384489) (lf 1384489)) (node (lf 44535523139655) (lf 102266795671606) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726059) (lf 1004413778584485924) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161191059) (lf 3408225) (lf 891802890870915108) (lf 14161191059)) (node (lf 7583637521) (lf 1080963973643681808) (lf 7583637521) (lf 7583637521)) (node (lf 14564368595) (lf 9150666020136072118318) (lf 14564368595) (lf 14564368595)) (node (lf 16846315699) (lf 891817741525762098) (lf 16846315699) (lf 16846315699))) (node (node (lf 972865490711134356) (lf 123158389325840) (lf 8707746006181656166450) (lf 972865490711134356)) (node (lf 33539064422427) (lf 7822239225953552613400) (lf 33539064422427) (lf 33539064422427)) (node (lf 104576584825608357357895706) (lf 9298122900026426048596) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227422780) (lf 1004423676470984774) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 872488965) (lf 3457297) (lf 8707709954294892953608) (lf 872488965)) (node (lf 6509830161) (lf 954870335063883822) (lf 6509830161) (lf 6509830161)) (node (lf 15503909063) (lf 8043744272225569259548) (lf 15503909063) (lf 15503909063)) (node (lf 1990891) (lf 1004423672578670604) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 3506497) (lf 8117333085738890510356) (lf 9597722763)) (node (lf 57727112224777) (lf 1135043458626453624) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978770998050958) (lf 138550948364346) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175177957) (lf 860280998456541222) (lf 16175177957) (lf 16175177957))) (node (node (lf 86321931657363) (lf 3195245) (lf 8707745998485074772004) (lf 86321931657363)) (node (lf 12550824083) (lf 981901273039798288) (lf 12550824083) (lf 12550824083)) (node (lf 14295802005) (lf 8855392018564662329398) (lf 14295802005) (lf 14295802005)) (node (lf 2023543) (lf 122608834625592) (lf 2023543) (lf 2023543))) (node (node (lf 12550627475) (lf 963859940656201752) (lf 1062957271447273528) (lf 12550627475)) (node (lf 68723839311931) (lf 8265069170114444247064) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057693) (lf 8855446081551400173658) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007727) (lf 115461539381328) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13221601413) (lf 3408159) (lf 6936714439023520940044) (lf 13221601413)) (node (lf 1466531) (lf 954865386523361338) (lf 1466531) (lf 1466531)) (node (lf 58829979607051) (lf 136350717116456) (lf 58829979607051) (lf 58829979607051)) (node (lf 1876133) (lf 1004406080929234964) (lf 1876133) (lf 1876133))) (node (node (lf 10537246859) (lf 3195211) (lf 7748479269057321205780) (lf 10537246859)) (node (lf 10994736881380117200906) (lf 927827290380009488) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 63227623530515) (lf 123159530176596) (lf 63227623530515) (lf 63227623530515)) (node (lf 16040911023) (lf 122606687223846) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838675991) (lf 3416479) (lf 1062939679261524004) (lf 5838675991)) (node (lf 103366039732372) (lf 1135039055815114768) (lf 103366039732372) (lf 103366039732372)) (node (lf 8191327264458147414166) (lf 8855365002464456196160) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440295481) (lf 1004411581171810364) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 85837127663780156267462668) (lf 927848736091652124) (lf 882808886426894396) (lf 85837127663780156267462668)) (node (lf 1135012671898730652) (lf 9298140881439586730008) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 123709890928797) (lf 1004393985495842824) (lf 123709890928797) (lf 123709890928797)) (node (lf 1958111) (lf 122610043732050) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208351879) (lf 3244331) (lf 990868890009927692) (lf 11208351879)) (node (lf 88859811120685952419553314) (lf 963883583041880142) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15906463941) (lf 9150539916047970631720) (lf 15906463941) (lf 15906463941)) (node (lf 66528037642341) (lf 1062972117538930708) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1140973581) (lf 3375445) (lf 1062930883168305172) (lf 1140973581)) (node (lf 96218744414351) (lf 12214255632) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092909203) (lf 138555109113976) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663541484) (lf 1004410480452206634) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 31338296188949) (lf 116561319460899) (lf 882798990016839722) (lf 31338296188949)) (node (lf 35737953558553) (lf 9150341748868272947224) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711950553) (lf 8043744299713359953998) (lf 16711950553) (lf 16711950553)) (node (lf 16980599027) (lf 118760409915460) (lf 16980599027) (lf 16980599027))) (node (node (lf 778273) (lf 954870334661230632) (lf 8117513251714218213436) (lf 778273)) (node (lf 1153027620231151776) (lf 113260167282716) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1827023) (lf 122604673957896) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 129757338239080) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 846751500763332616) (lf 1204357)) (node (lf 1564815) (lf 15033983072) (lf 1062957271447568452) (lf 1564815)) (node (lf 1613957) (lf 7896134290838605381660) (lf 1613957) (lf 1613957)) (node (lf 942187) (lf 882810539720867852) (lf 942187) (lf 942187))) (node (node (lf 11342651529) (lf 3277113) (lf 7231862348601457147924) (lf 11342651529)) (node (lf 57727112241189) (lf 1008926174237950042) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523106831) (lf 117659958689846) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224444023324234301610) (lf 945860936114782244) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 3514795) (lf 118758262112292) (lf 1220629)) (node (lf 1369155862459121680) (lf 981890277923356688) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 121510330785941) (lf 9150422830154240180278) (lf 121510330785941) (lf 121510330785941)) (node (lf 2040051) (lf 1004418177570586674) (lf 2040051) (lf 2040051))) (node (node (lf 1269787) (lf 131954482479120) (lf 1062947375842918450) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 9297978751853001097240) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 9298140914424935563348) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599021) (lf 1062972120894373958) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1409392645) (lf 3277077) (lf 74773770665992) (lf 1409392645)) (node (lf 15100813469) (lf 1135014320159031342) (lf 15100813469) (lf 15100813469)) (node (lf 14564253893) (lf 8855446047466539712540) (lf 14564253893) (lf 14564253893)) (node (lf 8929278100447367282850) (lf 1062972117002059788) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3195205) (lf 882786895388934164) (lf 11476787339)) (node (lf 57728185999369) (lf 819738698689216528) (lf 57728185999369) (lf 57728185999369)) (node (lf 53331750412305) (lf 119859653066816) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 105014500982822) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 3285391) (lf 972888581192892452) (lf 14295408787)) (node (lf 133602945163411) (lf 981902372551442448) (lf 133602945163411) (lf 133602945163411)) (node (lf 47834326425623) (lf 8265105215404137693238) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 122609640030264) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698373275) (lf 1080953530968047640) (lf 118760812396600) (lf 14698373275)) (node (lf 1423205656265465914) (lf 8043735262827291246616) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 12839492374438441861148) (lf 9150666047623862812768) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105595) (lf 14496292944) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2617319431) (lf 3178789) (lf 972867688861040652) (lf 2617319431)) (node (lf 10773348921001831055364) (lf 981891933633462330) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12175328519691862294538) (lf 8855256902879259574312) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7047274567) (lf 1004413777510744084) (lf 7047274567) (lf 7047274567))) (node (node (lf 3154255887) (lf 3359055) (lf 8707709960891962720276) (lf 3154255887)) (node (lf 129205167022219) (lf 1008892084880637968) (lf 129205167022219) (lf 129205167022219)) (node (lf 102157552558725185994768402) (lf 123159664394326) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129856946281) (lf 118758396649510) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893319) (lf 3359103) (lf 118758396330022) (lf 10268893319)) (node (lf 31339772698647) (lf 7600761203478323494936) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509781) (lf 9150539929242110165056) (lf 123709622509781) (lf 123709622509781)) (node (lf 13872528070710259417144) (lf 118760075132988) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 103914386137229) (lf 981874339434151964) (lf 882808888037507132) (lf 103914386137229)) (node (lf 516151) (lf 9150666008041444212760) (lf 516151) (lf 516151)) (node (lf 16980353237) (lf 105012487716872) (lf 16980353237) (lf 16980353237)) (node (lf 8658067577) (lf 1062972121699680338) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7305658333200028598407) (lf 3359023) (lf 972880883000770572) (lf 7305658333200028598407)) (node (lf 96218610196615) (lf 1080977171206242382) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906463885) (lf 9150666016837537234984) (lf 15906463885) (lf 15906463885)) (node (lf 13282196226605860044840) (lf 1004396186398179364) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 5435957261) (lf 3408215) (lf 118757188763668) (lf 5435957261)) (node (lf 1071961176664260774) (lf 14227767312) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206032956583854226) (lf 8264961095818015064110) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986896979) (lf 93464864358442) (lf 7986896979) (lf 7986896979))) (node (node (lf 10330428896601853558792) (lf 107213658325008) (lf 846770195413827626) (lf 10330428896601853558792)) (node (lf 66524279136281) (lf 105563317338136) (lf 66524279136281) (lf 66524279136281)) (node (lf 9150593986187843240088) (lf 9298122896727891165262) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 16846315739) (lf 107764958167108) (lf 16846315739) (lf 16846315739))) (node (node (lf 778267) (lf 12215148598) (lf 990895279094595644) (lf 778267)) (node (lf 565315) (lf 123155772080156) (lf 565315) (lf 565315)) (node (lf 12987084341976450695248) (lf 105012488110088) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249018049) (lf 6936606350433440595976) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 74772159856648) (lf 1204359)) (node (lf 2214830105) (lf 16107724912) (lf 990910678834053194) (lf 2214830105)) (node (lf 47834057990151) (lf 9150512887853136592924) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925349) (lf 909832137485139980) (lf 1925349) (lf 1925349))) (node (node (lf 1812045835) (lf 3522875) (lf 8117306064141126238228) (lf 1812045835)) (node (lf 31338833174537) (lf 1135026965952036954) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929432590) (lf 136351656640566) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1639371844329750628) (lf 118758262431780) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 46731190542357) (lf 3309923) (lf 846766895268331556) (lf 46731190542357)) (node (lf 11289668611578869858322) (lf 954876376337989648) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 121510599237829) (lf 8043645207327418089526) (lf 121510599237829) (lf 121510599237829)) (node (lf 16980582629) (lf 1004423675128807474) (lf 16980582629) (lf 16980582629))) (node (node (lf 6107144219) (lf 10939990040) (lf 103359462211640) (lf 6107144219)) (node (lf 138001394393259) (lf 8043645190834743672856) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555817045) (lf 8265123247394833252438) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980484317) (lf 1004418179181199434) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 4630683653) (lf 3408153) (lf 1062924286098735112) (lf 4630683653)) (node (lf 1008911880453062808) (lf 927848737836482614) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 14497136836) (lf 102265856147496) (lf 14497136836) (lf 14497136836)) (node (lf 7047258149) (lf 1004393986301149204) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624500363) (lf 3342661) (lf 118757188370452) (lf 13624500363)) (node (lf 92919873962120) (lf 981868287690473488) (lf 92919873962120) (lf 92919873962120)) (node (lf 1513262256791076880) (lf 138551351017536) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7449731119) (lf 882810541465698342) (lf 7449731119) (lf 7449731119))) (node (node (lf 117108257235077) (lf 3424633) (lf 990882084149657636) (lf 117108257235077)) (node (lf 12685041813) (lf 1008926169741606928) (lf 12685041813) (lf 12685041813)) (node (lf 12618104422856248573974) (lf 9150666024534118629430) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130743) (lf 122610311200824) (lf 16712130743) (lf 16712130743))) (node (node (lf 51129237069845) (lf 10940022812) (lf 6979977272) (lf 51129237069845)) (node (lf 139101174472891) (lf 9298113859841822457880) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709890977949) (lf 14497079391) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105535) (lf 122610311200848) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2617434119) (lf 3309861) (lf 972870987395973132) (lf 2617434119)) (node (lf 15369314469) (lf 1135014320964337722) (lf 15369314469) (lf 15369314469)) (node (lf 13893197963) (lf 8043645199630836695080) (lf 13893197963) (lf 13893197963)) (node (lf 6912794663) (lf 1004418175557320724) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301723143) (lf 3539279) (lf 882786897804951572) (lf 5301723143)) (node (lf 1053944578863022218) (lf 11274616848) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120410953392339) (lf 131956025983066) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129722695761) (lf 105014501376038) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14429642899) (lf 3473791) (lf 882796791798988838) (lf 14429642899)) (node (lf 93696104730988573316399126) (lf 9150287705672744402968) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711885015) (lf 8855446067257749012544) (lf 16711885015) (lf 16711885015)) (node (lf 140754200477912) (lf 1004411581708681284) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 6936696433977169445004) (lf 1080971123422527516) (lf 972888582803505212) (lf 6936696433977169445004)) (node (lf 1564855) (lf 7084306414808068325404) (lf 1564855) (lf 1564855)) (node (lf 1826911) (lf 882810539452432392) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 129756869156972) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 22541666230281) (lf 3309873) (lf 972885281047347212) (lf 22541666230281)) (node (lf 100617059360903) (lf 981901273039798307) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906611341) (lf 113261375242286) (lf 15906611341) (lf 15906611341)) (node (lf 7315742795) (lf 122606552809508) (lf 7315742795) (lf 7315742795))) (node (node (lf 1204243) (lf 3359067) (lf 747687703466000420) (lf 1204243)) (node (lf 4362461225) (lf 16107044880) (lf 4362461225) (lf 4362461225)) (node (lf 51132995624981) (lf 7896071250339426730030) (lf 51132995624981) (lf 51132995624981)) (node (lf 7718199347) (lf 105014769811498) (lf 7718199347) (lf 7718199347))) (node (node (lf 119307280507029) (lf 107214597963792) (lf 118758664962090) (lf 119307280507029)) (node (lf 66524279021593) (lf 119856968712216) (lf 66524279021593) (lf 66524279021593)) (node (lf 51133398278171) (lf 9298140911126400680014) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846119099) (lf 1062972120760156228) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319067) (lf 12886237248) (lf 972888583340376132) (lf 1319067)) (node (lf 1614019) (lf 6862972507520915324956) (lf 1614019) (lf 1614019)) (node (lf 12987084341976450596896) (lf 860268902083624972) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9482761497348356702400) (lf 666607515399782408) (lf 9482761497348356702400) (lf 9482761497348356702400)))))))
set_option maxRecDepth 524288 in
private def p36897 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeb49abc19d03954d563f085e5269e131c47f890112b2253c48688f70bf607b429e53538fc216b45b4822526a324640e5884b9166212a9a7c1a30eda131c2c6534d8eea0e8a9a5c2d3074517fe2f085fea693429c8ad81c120b54d1e90990f70a0648a29a2c6c30d8218da62fc3df02b20d8a5c5c911127f250449f4b698bc208942d685fa96cf2e2c62f8b6906e22d9a62fc37d06ee31525c5c37f06ea0dec5c54c5d98b631742638c5ea68701ac0228098a5e319449785341910622d25d2c3f7007e04a4979840e89eb1c4427a4b6f974a2dba99bd33717f54cfe2f68745085e154a99ec23b0ae2063a27ac11309e94cee0cf84c70b154ce620186950c6d4cde65e83ad19594cd62f4857104761fbc30243a587ba0e92999c1ff0412062a998c04700d6026262cc5710476181243ac8a710e92e965d2837906de31625d2cc6306e634925cac207042a062a5b7cb9516de0db45d2532fa63608cc10481e2a65b043c27b532b8036008404c53298cce4c7a993c04502924c9600f8098a647451427e912aa64317b42f48576a63f01ac145531d8bd617b427846678cce198c3e94323848e0c8a98dc2330315340e1848d02a62f101408784f4a3a34744281850123dd47468e89316a6331dd41d25317a3aa10f48f851d189fe07148e8843d23d94c5620284f4a627195c02c8675010a24a440fc90b103d0fbe1ed823907920fba1d3c3dd074d4c461ee8775074d4c3e34a80bf05bd0bee1f082faa61b0f6c11a83eaa61718f433a4ae195c22b941838ae6a6130bdc983c6cf0d9618da205c3f708154c1612280a1059d18263fc860887e71ff41f953038c7a103a980c0f701f23fd297fc7c10f6e1d7a97ec7d90f1d4bee0ad855090e70fec343887325ed4be601d8410a5ef091405682ce88231904208486b8c821a041fb8245014200ec167886b082122f648588bca5eb07fc10481929073242c41c52f3917e20ee453883aa5e3014c13052398cd248e2977c7c30f8a10a425552ed8ffa181a975c7fd047a0fc21e5c3cb0fe20fc2974c7dd07d14b9e2f087e5097617f2972c3f70c821032971c0a125494b863218681048a028493e82cd25bf494c42b52dd910620c296dc76f0fd61f4a96cc4010bde17b421a41958ffa065296bc0ad0599220e4a38882832b17a411e8608832306441008194a5ab044c27c435b87ae0d6a040c035081a0204969c819116d4b4601a840c80e3100403880eb08690cde015923d066e0d9a967c04d04c121de4ac8876a59b17842fe81c92597243c423c94f108d4b260ad81928edf1dc43b7863684c30924130428984960a2291cc24b24714b1e1ed87f707e54b161ed83f2a4bf17bc075925e895f100417d84af00ea10d2961c77709ca165a960c8af122b245c48a52bf8096498401541e98bd2173c30241e783ce07fc0f4529f8c364a7c35152bd820604aa12cc63f04b14aee32f8063084d4ae612b92b781064ad642c881992922062959c6c70ddd203e40791c68d3b1b8434e52b18482215c12c52af80ea1112956c7750fa54aae498885aa55323d44ac883ca54f0abc12b52a5805e03d406352a3900622d2950c68103054a7e496894712354a76404885aa53703dc8dd42558482095294cc2a9222d49f6120927ca52f1b7c94ac67f0d3d096e120825aa5271a0434f52918466063a947c0d303a6075410d528d881a1a8c945c8b9126324ec498528985ca45c2943c65724ff1b84339480f8c72193c326911723520fdc020927f10be203c45e840ca4ff193c88b864d2352010431c928490d749fc43552858552095a941c74902ca0d9a940c0f3018d2336466927f928e22d2404c8091262060a93ec03904b5060e370869e82fb060c0be821aa4f7041409552798e9205942a85277844a07f42fd884d12b2243293ac85d106f24dc41b484f8b1e07f4480894f109d49ce4218917128549c636286eea4df080c10082fb0f920da2936c6c705f549ae1eb814d0e660d743ab888f12b224f2934c7730b2d1bce05980d28d4b17a430446a18d4a183435046ed8dda1eec37952678cfe1a8a932c6130ce9498e3be83a2a4c3042c084821aa4bf1b4425742f987c20be292ec5ef0da212ca926c0090006493292dc159031549662f784ae9193242c46448c1928e2332401c8031181495e00380010cb209c292ac8c1128e248a929c94710d5494646188ce91d7001c0018681059922660ad821a9027204c44c480b901623aa927c0090002249632b8424900b2014492488990162222461c8051185493633f8454a497234449d88e890cb21944a4888490e711544698872a4931a8c923c8cd128e24b2922c94910c90bd61f082f491a7203c469486d90ca252443652438fbe1d52431c94710c521be443893b10dd49063ed87e50d3548fe32c8674905f244c49c882e82c7057c0b1802aa47b05840ae802aa477055c0aa802a87e30f6c1f8523980ea0a2a91bc5eb08b612ba1dec3bd046a0fc28e6c6e70dca473291ac20104120792919c7bd0f76100420184b2a463092c010862b05193ff6101820b03c9095e1208256946b1efc3db81ab0749265e7fe8a35060a265a917c6e50dce47e28cbc6e50dce465a7fec307062225f27f9c06f00e6086a585c30706222c2a7f8cff31fe200bc01990409fe33fcc7fe80391fe13fce0188037007a3fca916c23107d1) (ReplayFast.packedGroup 6 0x9d41b4821124d94f9e2098448a7cb48dc22d80e901ca1654273802aa7671fbc9d953e38ffa4ba29f0c5d3046e25020f9c0d503e64e7a9efc1ad27554f762ff937902f10516068814503c14dde3f2937725cd4f6e402892ea7b30bd417d86cb05bd4f5e35886eca74f17443f793a6a7ab19149e9c04127a3102412b93cf90c222fa9e6c21103154e561f4939502f14f2e91e8368a7931dfc2cd53c78e6e4f160a9853ea7871d9c2d787db2783243c49b878ea77f05641b343398ef206bc19c83a892ab1e44425c84b12a94ef60d1876d07314eee101821103194ee60ac8368a76f0b741d453b5a6ee17f29d9c2370baa181a9d8c5d10c0d4e5e0e8939702e54ebe0d68598a75b067c2d487650b1d4eae22d8598a7534e0c95586a2a73b08949ce53a7847a181a9d2c45b24bd4ca611b9328a74706dc3bf8598a743047c0e5539f87320b1c17c539da5ce4e6e96581cca733200445a5397908e20fa9cac843115d4e4e0cf8765098e16329c8c6c705f14e3e36882f8a71b202c45d538b8eca16329c4c21103254e1e9c293778f224d5649b890e87e70f6c1f9534f8ae24d2e11d86a4a677159435253298ba6181a984c40d117a2132099c133031d4c0e408890ca5db08d4962406980ce01a410d52e984724b1296bc1fd12394b4636284b0a59b007404c528f8852154a946c6c50de149de3ed926f8b5e4e12935c6c705ed227e44f8918a45b0f849bb44af87c212ba5b7c04b251d0cde1ef833696cf178493b496387ee4a324b0c73126a9257e1f0930892bb092c994495b844a4b32040c3f7010125662f1933a8bf71f842fd495786ee49aa4a7c5e3269d25361f0934a929300d49814873815a21ca4a3cb6716dd25062f492ec92770f4c974441187ee104249cc3f725a1249634392d6922f0814937490b87f2249212cc24104b1240e31f9284863f091c18f42538482094a165c24505950b3e12282ce859b0914166445987f611622fec5e10bf9108e1fc8422884f0fe4213435d87ae0d72139c24304e509be121826e84e3090c138445587f611521afc3d706bd0bb61ec82ec864f091c1934325848e0c92190c247064122ce1e9922c87d30f4c1f4440d87ee1032204c3f7081113661fe84d8884b0fe421244dd87fa137226bc3fd09ad162e2f1858a8b1f178c2c7449d8bce12722c4c5e30b1121164598844916322cc458489f9166227a449c8b3112507f648b81fc9093245c42448dd922e2372453c9171205210e48b88428023229c0084881914e2202430c8a710c120b6453882c9043229c410488d914e2232406c90b1019239648588e49057242c41548ed921623b246dc93911b501964a0806491e7250447948f9928223e249bc94f129924064a7890091e3253c478485592b22152408c959102123fe4ac88fe91eb256447a48d792b2235a44dc9591135223e4ac888e921324dc48448a5926e229244bc937112d069649d81a4920f24ec48348e39276238a468c93b11a1228e49d88a290fb24ec43e48279276209a470c94911c122564a4889490f7252443d4853928e214a400c9471001239e4a388e68f6b257c3da492192c61ed248fc95b0f6924764b087b4923725743da485592ae1ed230dc91d0c35214e48d861a90a3248430d484d923e186a0fec85303f9211642a81fc902b21440fe4811909a07f20d2c8450349019640a806480232044008480d901a0042403c807002120064008010872b0f541ca439787aa0e5a1ccc3d5073116362f1858c8a73179429c453d8bca14f229dc5e50a7514fe2f2853e8943179c250449f8bce127a229c3fb08a5115e1fd845688a30fec22844db87fa136a9c2c5e10bf517de2f085f68bf317842fc535f84624d7a9a6c3dd269949a62f592688c1317a4304533185724cc21f9c23d07e531662f48c58a63f092c98f52fb8bda4bea99cc24d26714c661ee9318a65b101499652e7845e4b9a97bc68725ed4b5638892d4a707190c93e41e9846e07a295dc3f925754b0e2f592c2a4db0f84936526387ba498a17bc3e105ed0bf61f082fc896717bc25942d9849a0b6216ec24d05b90b6e12682da8b2717ac2c9446b880611aa256c5ef095912ae2f784aa896317bc258436587be0d921b4c3df06d10dae1ef836a89e3101427843a987ba0ea21d1c3dd07450e861ee83a08517092c145428784960a1a146c24b05190b7e12682de89f3101427c44f3880a13ca142c24b050915562f685548aa717b42a945518bda15421b1c3df06c50d9e1ef8366877b0f741de433b849e0cea170c24d05c110d6200843489ef101427b454d8bda15322a7c5ed0a9d0fb61ed83ec87d70f6c1f546058bd2181291bc6c5246d166e2f5859a8b2f17ac2cb45958bd616522ccc5eb0b31180e2f486028c0317a430046078bd2181a9b2c40126c94d762b0935ca703192c967531d880a4c72987c24d261d0f2e11a83caa4f317b493c528387be4a0a9bfc6c70de14df619192dd02554dee0ba9379922221064a08840a6ef043c93092fb00e14dd601f840ea6e704ac9b8d2f3081d4dbe0828ba491f7245c47d4891928222429b6c10317494dae11a83f0a6d308e41f853678d4e1ab431b52af80d64aba9b2c0750cd210d29b1c0e701c600aa207c3f7081d4d861ef873f02b20d9a9afc5e10fd217ea27ac40509e94d760ad933ea6b7187413053598446)) (q (ReplayFast.packedGroup 6 0x381c238818b0b32181c5e44b6596ca18e43268ebf2a62217c45e93371ce200f42064b659d6e3b54a988859100a3acca9f84fb022e4cdc73895451d7e140476887052a520d3c3d1872d1dbe1d3415694fb266e39c475b8edf055a00f408b9533042608141f08dcd03160b04a7c8b64aa8b3b54a98885f105611ec21e8e071b9a11b47638ecb01464a92932c0a301953acea9f8117266e3adc0b88dcd1daa10f475f85030a023b6c7688eb32a520d3a759d53306fa0de4a9593371ce254c442b88591106201476f8eb30c7e4992759d53306823adc759836f064554c699b8e71007a54c412d554383ba0f3aa9fd52b266e39c401e953f1b9a550442f8839025205c475b55419b9a4cdc73882a70e4d54fe99b8e71007a54fc75f86452a82217c12d5541a66e39c4322803d117a103aa9fc43d1da954f60ee83dd07b654ee3d183ceaa73542c12d55378762328aa9ac85f1056032aa99ceb7266e39c476f82ad07b6310499b82bcaa63191475f864308f23b8aa97c3cd17d954b6382872caa5704140818ed11d6654a61ee83df2a27044c388833a9d5f1a04a898eaeaa4f4cdc7388253054a3adaa92d511018d348e6b183771a45548e1c48ca2a66f3adc99b834907ca3aeaa8cc64f04c14cde99b951f1d5e0f741ed8ca306860d24a8c8eb2aa4305c45bb551f87ba0f84a8453378692381c75b83dd040a08341ef83db1d760d3471e81df03822fa45f58bed06e20ebc99b872117f9547665e836f193d546e1ee83e127e154661c48ebaaa2f18ec0c155158142032aa89c3dd07c219ec33f82e1017e3b1a982c3890d024c12a88c82710b5543ea858256aa1b0964a85c85f117a1032a84c0b305b1541e0e1812aaa0b04a493a8258aa07195c02c8426aa0300f4094927504ad53fe32b930aa9fb150498b54fb88764c2c32b8ec2a9f3217c40f830501114cb6382932ca9ef0f7c1f0806b050953d61ea876710a953ce44788a8a9e322c449054ef849a092c17b54ed89de1552a75c7fb25d11c3e3f986ea8e171c3c38554e98ece1e42393c03d04a51c6638c8727260d539e1019258831b056c0c654e58f721f2437554e3808e00aaa70c0b9015e1212a3dc22f01b251ec2ff54df84720faaa6ec08529b74ad412b54d980ae00d404292d30815535e209856b0891535620d8442a9a706dc3bf8596a7831f6c9e053b18fde4ec21cbc19d0ece0e5a4a0c23d1281534611b8604a99f1cdc0a9835c877b0bec9ec87bb077953361d88caaa99716bc0e654c9829e1cc429e495587622552a63d4c7056a0a9c88d54c7a04e0aa480254c58bfe52e4449c8931231530e91e802b06560d9aa60c50f0aa94afe059824d257d52fe2d485a71b3952f6112819f0b464e6e9cd9384a9430ddca5054bb993a52e61bb814d296f1ccc1ae4399833a0ec43b38398a96b07140e3904aa96718a498f54b1a95e338c2d18bfca95f16842d78bf4a95b0f543b386b910a952ae15282b3229552a60b2855496c316845b054a7845605e2a52c7310ea9528e0a6814f192d52860a6949aa93f053ca4d549da77e056419f818ea9371f849eec22b27b952660d583c103bd525e3b285a525f9525611b85650b9e180aa49c3dd0356086aa15c0e90d8a50aa6dbc1ab074d36160d68d8188c216625ecc7b70de12d265ec85a117992ca65948db7169a12dc6c24b29965212ec25c8d8096532d2425a8b28a9231b4407584b0a91b5234675546582a65192a47c0b32915523667384bb160150eea1d840ca9171a3c16e5417878a505a1ccc89b073152262ed87a6a90f06ac98c5485830e0b0213fc0e704fe0beaa41c04301a5520626f8550a8ff015c13954698da251a2a3ec2f504220daa44ec89d039551ee24e891391b6244aa3cc5ab04564f02a3bc1650aa551d60ad8552a8e70c3c62753c1a7824e12a38c35b112624829dac7db276951be9b182faa8db10142018594a8d715ac0c7546981d60beaa33c1ab03c5519639b835aa8c7497c987938e827f118c0da8598826704cc0c98191027e48ea099c08b012248ec099802aa8c3172c2b28602a8bb116ca2e545f82a61cdc96b545d8f6e1eeca2dc59928b3082c92c5457a58a1ee43dd9442913b212444e54558ffa4cea4aac19d0ece25540e654538c7a1032a28c84b0f1d513e02580d2a89b056c947544b87aa226c408839702960c6c1b35449833e1632a23c20b0b315116402861aa88309d417b82f50f925102a21c27505f651061088368a71f03ac9c7543f818e20b445f5399a7321032a1ec8bf081950ee33a9439900a22daa1bc079283550d611b93f2a8170f74a055433808a01a40155431885212aa9aad35527094eae3b993aaa85f10b42565413844a047ca098b68a85b23e4488542b885a12c2a14c429087d509e9878480a84b24044874589898e1622a11d3cf081d508603c8442a83f23d448685fea7eb06749fa541d834e06a4015541b84c60b0a9fac3b127e950660a68178a82f06ac98854158bfe504e9bc817aa8231ee43e087a6a81f1fbc3ba87a6a81b1d043e9540b8ef20e94385c70b0fa5502611a87fb07e1501e33a9405900a2162a01c7bb05f5500645789150bfd4ffe3be83a6a7fb0ec49e153fb8b5e4fe63ed85fca7ef1f0c1d353f58ece0e629f9c7f90c0d4fc634782da913317b444c53ef8ff24ca29f6c7fb0de14fae49b88aaa7d3) (q (ReplayFast.packedGroup 6 0x3a12757cb652ac23abc78195212aa200d40178e16aaa3377c01d8dc2aa432d94ab08e710fa21efc23786f12a4237dcac38dc2aa432d94738802f2b213c0e71a802f1bf53abe0018b651ce23abc238847d1f8e3eac7f58f95091e493c46288d108aa1a1c6e68f029d5f2d94ab0957e850b2d94aa88eaf050a5674a908b652ac21f443df847d0dd23f1c7f58dfb2b4b1b9cad1c0f915fd5676742847d1d550a1675782852aa224bc7578285051e55445b28e711d4e3a2474284711d223a34ac9c67f2b1924be3e887bf0d321bac5b295611e8a1b844978aff0d0219fcab684711f3203e46f34f459eee3d142388fa6925f2d94ab087d10f7e1a64375828f1ce218ec3708aff0d3e24bc402959d1f0a03e46f14f458fa22d947388217089612cc3df86990dd63e446fb8fc10dca123c07c8b269d5f0a145b287d10f7e3abcac995610dd63d146fb8feb1c6203cc57f92878dca3f02412c8251032020a7a2c7d10f7e2d943759561051e3d1494386810cfe5684acfc6e12b3d568670595051c3d567e5b2956115fe03cc07b8dea9e8b1f443df86eb16ca39c47ca8dfb1e8a38d432b805901e6020c410892b161e1b9c7e34b0f87be0f6c33b8b1b06e22c3a943d2872a2d567632b95978c7649fa943cb652ac20a3c7388933125e20ac40292872b2e18ec37095992b372d947388de31de203cca8280c701463e02943c63b250e386aaccc6570ce5565e499882b125a494c05082cd018e0f6c37083051975564e75787d10f7e0f841ed8ea71c063aac31d95951cea1a0437586e1191232ec34f83052b2624caacacdcd16c9563631d86570dbe19ccab5d3db0d3d3abeaa88b652ad63abc779cdcd1ce93abe5b28e710fa2085c3df95612a363bb477f8dd11de2382c079846f09623bd43788eaf1de555ae142955116ca39c4ab595612b1a3ddc7c88df71c6211bc07980a11f823e9ca98848f0d0e563e41188c108a95636aca846f16ca5584147958d2b1d5656a908b64ab2720aca98558f96ca39c4ac78dc32b23388c07c8ebeab1f1f443df86f116ca39c4ac380f30106206c4139530ab1b2d94ab08e712b1e11bcac68dc300b2386aac7cddf00b23d72ac6c7d10f7e2d9437895611ce2561c02c80f31f0a562e3738afeab0f085c3e884b11bc637ac6f386e701ee123c593556baaa22d9473887d1042e1efc7538e891d0a380c6edc46f09623a44746848f15c31bc437380f7164d0a16aa88b651ce20f741ef83e1050a0a1c02a801d0c4e0b846ed8ea71d1239d474295891c060284570846f1d223a3424786872b0d2b861ee83e116ca0f7c1438627050a007417095511bb639d402a8ea71ce23a2474294f72b12372475387d10f7e55ac3758ae0ab1311c423e8e911d1a3aac33f848f015a561e4859585a4a21152ac1c0f915c1560641595149bb7376c5b24ae187c20f6c15a8ae0aaa3101c5b295812ac2557c753840d116e2014ab09550ab032d94203957f9ce2110aabec705262955ee0828128aaf30dbc577557790c2095aabace752a0a3a32ab9c041006a3722ab8c3dd07be1c1c19d556fa5a6103aab6ceed2a0a3d82ab5c0f31c0555a601a840f25a6020aab3c68f05c15596464884caac70adc01a88bf116e2084402808506ee4c2aa91c37726b70df46484ddb87be0f84142801326b5375e6e695611ba20f741ed8dd70686374c1a48ddb07ca548a9adc3df07c24d6c1434dcd87ba0f7c1f082db1b9a0b62a90d5611bbe084c10283db1e560d241a69520aac30ae4a7b55219e9639440c583e52a41557eaaf863f0c7a3a12aafcf770c8a3a9aaaec391071e4b5aaadcc3b060a3102aacc1c50255555e1ee83df021a0ceaaaac14f294a554e9398174aaa339c4744865729ee0a3c33986e71d21553e28085031d2e3a8c382954d8c8e1e7c396554b8b2213c2aa0c0412a82095aaa4c0590109537601e817105565372aa3c7052a8b043c28e9314aa832164a9fc80529fd54e602c8171010954ce05982e0aa630284063552b9ce20f7c1f086530cae0a340358de2aa4f217c45e8938aa0b0f741f094f98d2a02fc17054078066096299bd4050ce54ac63408852a4931a1c22a4fbb90024ac2771c48f1f7615ec7d74e599f76070c72c4edb851a18a419d4ecb8c7e501c12c4ec78bce03840fe4ab7956e0dc455c4ec38dfe214a75fc7d10f7e1bc410b84b11c62386c70f8eaf891e1b9c5934e7187be0f8471ec66900ea0a32703c03d02e254126e6c627003a0a325b2d4f91d7e4cdc7388e3d0072381c23e8ee30c863abc5b2924929f23afc99b8e711c7a00e4703847d1dc63abc2388ec7006637340018ecb08aa123c21c8ec29c7b3b2ca7c8ebf1c7a3b8c23e846f1c0e3b1c051952710be20ac75dc0f7018d38f6a7c8ebf266e39c4a988e0708e23b1c5b2864304b64aac9334b65aa563b6c5b28ebb1c7954c675793371ce2190ca958edb16ca38f49c1885b12621a8c75dc7891d753b4602086451da13aee1a58ebaaa573b2c99b8e7129f23afc23c846d08f63b8c7638e070c863abc01c9383014653ee42b885f10b62304415893108aa031c25c869ea9f34cdc7388edf8c8a0104a9c4ed5814654d2768d42304b53ade32b84229d671b7c34f4b65aa7e54ac99b8e71007a045c10987c70f7e08141068eb316ca3b6c2818ebf1daa10f4aa0885f1072048c0e185ad0b4e) (ReplayFast.packedGroup 6 0x2d941ee83df07c2374c6f18ef31e2637ac6a78ef49bc7374c37a8b651ce20f741ef83e11e1e378c6a78ef09ba71bd45b283dd07be0f84313862f051a007c035833b1ba53bce14282870c7e095476dc859100a341a70fc0230675353e170806b00463b6a587c285050e18fc5b28e711c62353ca828b0f1de61a0470f8ef09de70a1c36f82850c7e3b8a587ce311a9e541477a8681161d353e14282870c7e2d947388d4f1f0a3e0436f867f1dc7095475fd2ab0d3d353e14282870c7e353c70fcdf71bbf24ac6ebc86104a924be02c892e9a9f3e6433f8b0f850e0a1431f929d04a91bd614282870c7e09045b28e7104261f1c10687cd1bae377c587847108f6166470f83f90cae38c412b885710b6216449888051a9e37dc7cc867f24ce214c3c186f50dfe3ebc326851909e21cb42af85529a9f0a146eb82870c7e38c412b8859100a387c6ef8b0f08fa353a70fcddf161e11c423e8dd7050a0a1c31f8b651ce23e547c28f810dbe19fc34f893510c2095c14782af29ee378a587cdd7050a0a1c31f8b651ce22c3c71882571c3e216c49895170d0219fc77895051f0138c614382a90509387e1438657161e375c142863f04ae2164705c80524fd37de32b8dd18dbe19ca587cb0f16ca39c47ca8dd7050a0a1c31f82a904ae21644028d4f9f8e341e32b8e34961f377c1438b651ce21f4410b87bf07c20f6c23784b10de22c3c70d8e231c3e3afc373848f1a9e0c146834b0f842e377c23784791bae0a14143863f16ca39c41ef83e12462092c1068dd100f253dc03580492a560a3c12b885710be2164460882b100a5654060802b161e0284a98951501ee3e147cc8e590d0e043c22b8ee308a92c3e3e887bf0de20a1c77a8ee901ee1b9c5874dd18fa21efc6ef86f108de375c14282870c7e2d9473883dd07c2561c15780f304ae217c4159531018e374404d95669ba3375c14282870c7e2d947388e0b1de2374477a8059055e03d495c4ddf9bae0a14143863f16ca39c46fb8f5d0cae38c46ef94f7051e095c42c88051d5f3d9471ac6e70ce538c61438b651ce23d7432b82850c7e0abc02c825710ae217c42c8803103e201421280830ce612e47b24df79bae0a14143863f250a0a14143863f2a15379e15782589baf0a14019803900820a1c31f8b651bae376c465886104aa0a3c15694f71c2211f46ef4ddb96ca0a1c14280332a5600e402080011ce2376c7ae8e1708ee3d844978f649bb72d941438285006654ac01c80011ce211f42378e1b1c4624bc70f4dd796ca0a1c142863f1bb653dc1478dd704a9376e1428033007201041438b651ce2377c6e18de31bf611c46f58f031bcd375e142803900820a1c42d89311bb6375c7578e349bb70a14143863f1efa060c340867f2ad9375e42c880510ae200c143828505522d94019952b0c7e11c493f8b65050e0a14019952b000239c47ca8fc71f5624be2478424850f0a145b2828729ee0a3c6eb8feb0c8624bc12a885b12624a1c34f4dd79bae0a1402080391eee11f47184dd796ca0a1ca7b828f050a094c42f8dd7117a38c47a2847d1de5375eaca8eff01420a1401c885f1056031c07b8fc0850f2d947388dd7050e3fac23e8442850f37dc6eb8f45050e3ddc74488bf10c20a140198dda850f24bc6eb8f4516ca39c47c88df700b20a1401984711f823e9c24795951dfe02b422a828516ca0f7c1f088d5119e21844618257084a0a3c32982869e8b0a14128955f0c8611f47f54dd79bee38c46eb8feb1e8a18349264f459c62375c7f582851bee00cc7a2867b249e3bfc3438fa708de3ddc12d93cf1d11493e142803307ba0f84170809b054e03cca928256a49b2d947388f9100b20a14128860b2abe11bc7e08fa7091e028cac284249e8b375c7f58e31050a37dc019825b16ca39c47c8885710be230445e8e891eee11bc7e08fa7091e028c22a4e89850a00cc2064dd79c6237dc6eb8fa701463a2442f882b254a3f02779c40d1eed3a269c182849baf0a1471886431bee00cca828eff1bae376e15382569baf028442f882b250124be340867f1dfe54147d3428596ca0a144978dd71d4e38c4ab0802f1bed375e6ed8b651bae558474486810cfe55d2744cb651bae55846ed94f71ce23a24147958d1d21375e49782851bae37240178e029baf0a144978ddb16ca39c46eb802f1c36195c70882b72b2e249c4988eafaa2e1a0433f95a09baf24bc6e18ddb0d321f443df86eb2b3d24be1428ef3125e00d46eb8b64925f3abc6ed8b651ce23d144978471088524be7798eaf1bb61a645b28e710fa21efc926924f125e378a926c6990fa21efc6f3892f8dd249344979582a49f376c77982851e0649367b28651125e4b3a781c48f249a49449274ef39d5e0a140008b651ce23a9c74495731d0a56247794eaf9bb60a140018b651ce20f7c1f094f700d65584147828d1d4e3a243298eaf1d0a11c47488e8d0cfe123cacb845511a2249a757cb652ac253dc6ed8ea70dc218ec1ef83e100d60a3432986291ce23a24147828500120004003803f1c7219cc4918929100a200c45e8427081214ccaa28e97099213f430d8ea30cfe11d47464ddb850a2d947388eaf1d4e3a2475586571bb6567423b95730c7a3a3474894f7091e0a3c92786e71006248c3394ddb850a3abc7558b651ce23a2475387d1042e1efc701803b1bb6)))) (q (q (ReplayFast.packedGroup 6 0x221c172860e99eb0c8c629c88310ad221e14282971eed183e443885704ae183c305832310ca09ba443c863110633d234ec6f51e160a141a98f2a863b221c77641dd98a6075c37a8285008219140ee8e0d1bfe040c70883530526095c42b886311060c8c309827300ae018c6e18e1b087638aa164c811115107761ee83db059207747228503063a3c720eec2c91a4a077434e85031cd11a761648d2503ba54f47f141dd83ba0a1432c82970c8a0104724835304ae215c4318d2e83bb0a1414b86450082140c12b885710c61a740ee82850cb234c479e469d850a0a5c322804104ae216c49883dd07b60f3c3c187a30f423f9c340869c9a630d4c697c2e504dd3496a8f83dd07b639042818efb063b0774a9d42c98592547c7738ee9050a0f7c1a98c9485930b2479086451a9d0b26692828507ba0f846538c81063a0b24322804107ee090c13282691f7534961ef8c949a27041c6894d178c8a010412d4d138dfe136a67dc2e512493156763891c98a71bd41a742cb85ca0b2a607c64500821032602c8b1128930066a38d490b46303a5ffc325111a21425c7c2e517fd221e172828490630ecc65741d78dea3a140eb8e7c850f090c052805b0021075e7018831110e0a1c1ee83db03ae38e42818e8883af0f741ed81d7079d221e44384fb1cf20a141a983dd07be0f6c740834f18023a5c202810f0e0a13dc6028b8f1ce93016025828504c61f1c10683df07b60934a8280b30b3200ac0ec829907ca052462a808b0575300614283530dfe041c1918885112a0a641f28382850f221c73c828506a60f741ef83db18023a041a782870e423a5c68b8d2509fa0eb475181d918150a1e7408e7907ba0f7c1a787211a2e33ec1c482871ce930061a5872118a5221e3a68c53180239e414283531d5613ec67d8e970dfe041c27e83231d46221c0ec89311a260d2c7408c05071239d46eb8d198c3e3446317872c980b0f741ef83db1a2234641d98c049a2719043c1951f1cea33f634086a299f73aac27d87c70f7e0834087870509ee33ec75185992a0a39d467e8d0586961e9a67ec3dd07be0d2c74087890712346267dc705021e13dc75583dd0fa21efc1ef834b1d021714748872d0c3e375c75386e91cea1b7c1c48d1498a713ec71c85010a063a5c7518c530f460d3a629c7051cf20a141a9826307be0f84396861f1d4e375c1508e75057a0b946294c018e9a13ec600954f1c71300673c82871cea0a141a983dd07be0f6c1a58e81171f0e241f28d10906339e414283531c0620c430786411d560a1c73a8b8f180233f471c8cfb1d2e041c7464cfd820600fc09492dd06453006142835307be0f6c9ad4b8f850e39d41ee83db171e0e2474087a1079e0d2c0dd8e39020600fc9be4b8f87ba0f7c68b87251a2520c673c828506a60f741ef83db106238e45c78c011a3a344c1be8d3106961c8474083af1a65300673c88311c720a141a9851d1d2e041c67e4b8f9c720a141a98c01000a00340838e97050a34145c78dc9053e103c96980849a0b144474e4c019c720a141a98c0119fb147474b86ff06464d042044b8f87be2e3c0c38e9c98030f741ef83db180133ee1ee83df07b61474600cd1d171e344c1a581391d020eb460348319c0639e401f8103050a0d4c14c8c01037604aca8f88311cea218c44182e519eb09bc309832298033a4473c8117050a0d4c1ee87d10f7e0f7c1ed8cf51d561bbc3728c011a5d33d673c8117050a0d4c1ee83df07c20f6c1438e7505ca33d4600c34f0e560f3a37ad5290dea374c1a18e851c063a5c1a283411c7239f47408deb0a02547c73a8eaf050a0f741f083db05ca0f9467d8cfd18020ec43958d049d5f38e401f81bb26e53a3623f84771d463a3405686870af6136c92584569d13550c7514e6d82e22e926f1cddb1e55374e37a8dd30c7a0d0c7534dd386863a1237ac2512abe378c1a286f51cd254a47e9850100820a146e98f409cb3103c45f88610082095c14882849c63103c711d28b0d3d37ee020950e9bd703fcab84de38dea3dda6edc28507c20f6c17283e518f9375e1ee83e12a65374e14993d09a9f010414282972846096237ac6f500820a1414b950c96cb140420746f5850a0a5c12a8859100a1bd2587c3e518c11bd61428659052e3aba143c3dd07c21a3ca9942859c622c3c37a8285050e18fc5b283df07c2353c6e98fc71e26095442b885f100620ac45e8ddb1bae37ac035828d0c52555c6f1840d1ec9378e23e84791c463964a8a4dd7961e374c7e38285050e18fc5b2825510ae200c6ed8859100a217c45e881f24a639c47c286571a9e090402c8e890ce6020c7b2846f061224947cc4dd39a9e2c3c14282870c7e374c6eb803304ae215c42f88591006207c4028de29baf2c3c14282870c7e3b6c01e8dfb1bb6375c4654dfb8dea2d941ef83e11e4a37ec736806b2aae18a41464edb850e2c3c6a78dd3050a18fc76d82569ba70a14143863f16ca39c47ca825510ae217c42c8803105622f44028ddb1ba654ac71a4dd3850a0a1c31f8b651ce23a247ae847d1c3603d4a984d4f961e0a14143863f16ca39c46a780790066095c42b885f10b2200c40f882b117a20147448dd31bc63e547ae847d2b36386a6f1c65700b219cc04184b90849374e1428033161e2d947388f851f8e3d9402c847d010603cc7114d4f8dea) (ReplayFast.packedGroup 6 0x3f5496a8f23020636747bd846d1fca070c0658829106e0494748c4fb1d0936766828e33006e17b42f5840309363f5496a8f23020617bc1fb8e9108d6008c6ce84f29d230fdc6828e33006e17b42f5840309363f5496a8f23020618bc98e8d9d89f6301497c4d058bda17ac201849b1faa4b54791810308ee3fbc23a84711fca3dec28186411749126e24d8e3308ee3fbc23a84711fca3dec32084fd1a0a4dbc7354d05893638cc2388fdd08ea3f947bd84fd08ee1ef406f87c50ad634147f78139185a1e241a58f5a985b17a42f58c2d1b2e168c6ce449b893639ac1a68e909dd314b47744e919d223aa2774c5e90bd63ba2748c0391d223fbc3218efb1e0202843408ef3104620b44159253126a217c166869f0606095a77dc5eb0bde3bd605f869508d53bce01c849b1cd654c47798df901ea3f12779c0df030e3f72757c7a30bb93a462f585ef0d1a11bc2398fc508d63dec7f2809b007613f420588bf105a3aea24dc105006e126c7f7846f08e63dec7f2850117ab070c0928bcf906e2e5e45d840a8937126c7ee8b971ef6045c0618207041e149421e8df908da3f940f08fc509fe2f2e07a8ad0972f00dc08283fd0a023b6c97c449b822e037c10a85e9040e17ac0dd81c303823f947ad87a30bba14840c740df972e3f7429080de893314dc29a849b09324b5a55fc01d01a5037e7ee8bc70bd63a147ea80df1c662f3c7d48bcb1f2610ec7e28df901ea2afc2638abc979f2f1c7428fd517522e5c3e787bd0bd217ac2398fc50dd22ee42638ac7958e2f225e5cbc71d0a3f545d48bbf891e3f125d4c5eb0bde2eb42638ba8973303d42478aba81bf3a147ea85e90bd62e5c06f87830bba11ec0ec8b991ef614047354b99972e1f3c3de847f1f8a1ba45dc4ac7896a2f2a06fcac71fde2e5c3e787bd0bde2e6473580df1f8a1ba45dc8ea71ef611b47d48bbf0dca2ec25dfc48f1f2610dc7ee4bb98bd217bc5dc8ba9096a2eea06fce97172d037606e80df10012e665cb8b99176b148c7ee4b99978e17ac7248fd517322f3c2638bbe97331c842f485ed17312b1e5cb879f1f8a17a42f78bb517aa12dc563478da7d61e325acc5e90bd62d6272cc5ed0bd639d25e6c29529b12ede1b38369065a2e9e13e8636972f3f942f485eb172e2e9c5adcb5b176e2f242d78bce976f168c2d48bd4974f17a42f6872b174d2d665db8bb90b462d625cbcf431fca1f1410a87bd0bd217b4103820f0f962e5c7ad83f103c6051c1a28367074a2d245d3c721173315dc7ee4b498bd62d245cf8b99075e2f3a5cbc2150bd21f2c2f583cd06820f1c1b38b4917922e445cf8bcf06e216ac5e68725176d2d262f485eb16922f545d08b930b4a0dc45dc872517a52d262d0859f174e2e5c5df83710e4a2d225e3c5e90bda17ac72c8e9117822f0c7578fe50b421cac5e34eaf9cb23a5e2908fdc980b301445f4e919cb2050410a820728d531c604b8c709cb31f3c3de85e90bda17ac7578e591fca3a5c7798d9f1dea39247ea857b09fa3ea47bd846f0dd23a4277ac215040e39ac0c78b950a0610f47bd4ef39fca17b42f585ef0b3e35bc59b84b71f893a5e2f485ed0bd62f042cf8bc29cb33a5c72c4ef1869a3aa274bceaf1d2e3dec7538e6b0f9e1ef42f485eb1d221ba43588ee982721772748cfc50bda17bc7484e978f9e1ef42f685ef08f23f143748e919d223a5a5e2c5e90bda17bc5d58bc3096a2f12757c5ed0bd2362c7578fc49dcf1ac43754edba5e60492757c5ed0bde359425b8b2c9d571f3c3de86ea9d4f1404751ce851fa9209e413881a9d2f17a42f685ef1ae2369c25c8b389d233a4425a84bb16413a462f685ef1ae612dc59d408180ae0202744c5e90bda17ac2f78d9f1b4212d46b74e698f9e1ef43784e598f9e1ef437885ef0bda2eac2f48bc3178a12d47e24e159c2a38b2724c5ed0bd63a0270ace15008200fc7028e45869a380270ace331cd2392470a863d1cb2103c45f88b71076218440282571c8a38143a6834d068638047078103174a04ac0b481c5264214847174e599c6618f427d8e891c023964990874d1c8a0d3449595771c0939667448e011cb23a361a68e049d1313ec2808e291d0b1c1498e4e5989f617b4128825710be207c72c8e01069e140427a8e289d03043c2794e7d917e071473cc83b025539d620292d49c933924734c2b31c253926724863d081a22fc430834904ae3812728ce511c3939662f685ef02d2061c6e29549010a387402b8e51a6ca3822724c041007e38141a38e009c8b18f42f685ef29fe38749b2923f1c1139063ed87948bab1fbc2ea94d09c7330b4718c5a11849386e3bf81b7074d385e3208e308dfb1bf43b383249c23092c12482bc9c1b17842d585fb16c32e2c3aa4b5d87864c625adcb5b16c22d72701c7f30ebd37fe3f692ac9bd710246ebd4390ce5374e15a927e9b93018c13846bd84e209cc35e873328e1370e051867f29f523b668988ed1115353e3b985929a9318ec6fb8d47a80a095a699c0a3018d34960518d249a5f195c02c84249a4b19fc22a492f8cae24ba629c65928fd301641d8128910f1d24a54460f886a01b422441dd820e0c94629825a83af183c0ee81d70c8a010427d8e588deb1f8c34ec3e9180a1d52307c1d70dea183c14241dd83ae1bd414281dd0c1f3c2c70b8e512a3e00f40818eed0d3a)) (q (ReplayFast.packedGroup 6 0x369c3718753127e246a53fc22b108a1a0a482c4d31ef6029c7ee85271cd600fc2908fe50a1e3f5408284fb0af6135c4058b9689a7104c053cfdd014e3dec7428fd50bde10f421b8df91f8a3e4c2698fe508f611b47198fa9109f03d42478b21163d134e0538f7b086e3e4c7e284d31eb63a147ea87c50f7a1674427847d08e23fbc3d38fa90f12123c774484f8b3a029c7bd8fc5087a37e42698f5b1d0a3f542f68207041e17ac71981e501ea071c5698ad5098e2b42269c4d3069639aa269cfdd014e3dec007843d034337e40b88f42814f029c76f8ea8814f029c7538f1c814f0684053803f00823bc473541a18c8a3aa400782150f7a081c3e58f4306863c8c1b3834d069239ac7ad83f102e237e40d0837306f234720d0c3e51a3a316c1a982b91dc1029e7428fd5014e04140838e6b068a3c8a053cfdd081e22d42698a831f2617b44738e851faa0ff42f585ef014e359c53f8d8909b6037420f86fb1002068442780a901562e2a427ce851faa17ac2f68d890a6a003c0a785ef1ace08ac6e085df108a3f14341c4950be624820d0c00f0bd617b46c4814f045637043de82070bbe3f940d0884512324d7c9628d528343027c0558e3308ea3ea2053cfdd081e22d42698a831f263a147ea80a7178e003c26985e90bda05a42bb8bbf001e08ac47388031d0a3f541fe8dc10bbe3ea477d8f01048a03740d084d90c26109c34186fb00c2213a341c5ed0b421c846c741a187fa134477f40a79fba103c45a84d315063e4c007822b0bda22e449888c1100622fc7428fd507fa37043e787bd0bbe17ac2f78d6514ce053c29a8fc50d062004212809b0342184432d80a71f523bec2358f010d1a02840528fef0dd238cc0fe8d6b08ea1b8c7f2857d1239029e0d0800f04563a147ea83fd1b82177c2c1857b0146029c7f28e33108a11fc49092411fdd1a0e7428fd50bde17b46b2853509a2003c0a78a6704560ff46e085df00ba10844298bc7108a07f448c89050d0615ec33f8fe5270a3fbc3ed879f1ad91a0e3b58dc10bbe3ea42c78efb0be63c04341891c978f15fc5e38fe497172e2c7d44d2780c6197c2124a838bda003c7a182150f9617bc9b2843b1dc20da46fc8fc5053e05c402b95691cd612dc1a28f0f1a4d134e2f485ed001e3d0c7428fd507fa17ac2f78d911b1635a454184d309a23bfc7c9936508763b846fc829f18d605c41608f1d869a39aa77fc5eb0bde107c20e880110a6026c226867b08d63ea2774c5eb0bde35fc2bd84711f51364e2f585ef091e15ec60c45138bda17ac2898c0589e64c7400f862925b12f3e4688d24964317b42f585ef1642131c5914bc78b0a068c7d48efb08e611d47808fef10d638ca5c5cefb1e0118663f0938517161d5a053c0a700ba115430c8010976b23e440a41258a22392206fc5232641003e06f8fd5176a3f940928fa90af63bfc7bd84fd179e146c6898f23001e0d14735451b8cfe23a440588d11176115c001841081bf2ed47f28bcf1dfe3dec2f685eb080a4b5479180df1cd600fc2818103180a104206fc51b01bd2ed66c9800f176a39aa007cbc7001e000c77488bf1076364c27d81289de7187c16f4bc79dd222d44608d9309f62f3c0928fa90cfe115c7798e6b1e3a2f1c7ea4f1d9dfe3dec01f8ee9117e20ec6c984fb0bda17ac20292d51d463c8a5e3cbc71f893bce7798d929dd3364c27d8bcf1dfe3dec32084089b272f3c77f8f7b0c821a643e787bd0bda17ac7e286e91dd2364c78e8bc71faa39242798e6b01fe2e925e3cbcf1dfe3dec3208bc709a613447908df91e4a3cf645a84089e4b2f3c77f8f7b0c8204947d4867f07f617b42f788c108aa123c7c9936500da3b8496c82430ca6214a790cbcf1dfe3dec32081251f5219fc1fd85ed0bde00d449c88b5118211542478f9326ca3b84121805710013c767748bcf024a3ea42f7844d0dca35aa774cbcf1dfe3dec32081251f5219fc06f8bc71d4e3d0c7358e491faa131c7ee81871bf200d449c8ee9116a22fc460882108ae002c0424d938bde17ac6b385e91b221f3c3de8fc50dd2364a789c5191d093bfe06f8fdd087a2e5421e8df9179e3d0c21b8f931dd23bc4321803329b65522774c2ab1de12f3e5e780df0ad63f72751c10302512f3e5e78ea29b2712d46c94bcf979e38cc7f7847f1fca3fbc5e78e33024a3ea42bd8ee909fa11f47bd4ee98bd217ac2f78d911ace3f145eac4b7165d2f3e7f781251f522f3c7f28ee91ef600ec5ea8e851faa15ec61284fd1dfe39aa787c3531e453bfe7428fd5081622d447383451a263c8a5eacee91ef600ec5e78fe50bda17ac27d8eff1faa101496a851d1e4639ac0818bd49dff037c5e78ee90282131406f856b0a613ba677485251fb93ba65e78fe5024a3ea406f85eb0bde3f147428fd50af630947358fdd030e10dc6fc8f931b3b03d42478b22984b030c103820f0bd6045c0e181e10af613fc6124bcf9b3a3ba473580370f3e3bfc27d85151faa04145e781289dff00dc2f485eb0bba3a9c0dd8bcf02593ba63cf8ee901bd3bce0a080de9b3b11e47bd451b8282392224dc0c3090504962f685eb0bde126c7ea81251cd6392428d810f0a2213e4314862f08d6007496c843e824b17b42f5849b1faa17bc0928fef0d1a11ac0118d058e0a13e2092cd051c6600dc77d8f01014217b42f584030936) (q (ReplayFast.packedGroup 6 0x3a62427c5ed0bd6334466c8787898e337a39ac5ed0bd63e7407b86828db317a42f588bf117220b436c46fb87fa1b8471192f88def4a5c247892d11823492371c5e90bd6217c42d882b0db324c406586a303761e0c2ee46bd8cb2015c15182708d072ccc5a084c7167517d631d85e90bda37a46f88def014619fc36f9297125a24cc460882b1a4a115c69984b71b32131c6d3457f9f2e4d9477241db83b617a42f5852d1d5d15f634782de815317a42f5879f0a5a17740dd80cb014602a2289c5171c91135632c865702a339cc9b28e8a8103395c0408e5d091e397400787cf0f7a17bc57040819cae01740078e5502a2020472984d508f239ba26ac5ef0bda4d9471f84391b8e015c151802f0a26397c12180a307f617cc31d867f09aa248c6e88e5c89ab200426a885281033954007857d0c7a00ec20688b7100a17cc2f785ed26ca38fc14e86750e9a398c21d93211cba371c0b480f5010115f601d800f0c7a13ec2078e550bde17b49b28e3f116e20142f98e5d053a38d20a8c57d0bb239542bf8e53001e05446e3843b1cc5054601d863d0bde17b472a93651c7e090c05183fb0be636ec2ef82a300ae103445a88b71d0a218c4608801100a397c139845702a2041c33a86732ac61a143ef86bc8aff10e46e3800f0f9e1ef42f584791cba39bc37480f50dbe2d022bec00f1cc6395405185e90bd610ec6e3802f0afa394c31e840d116a148446085dd08ae1e7c2bf45f38bda17bc32c86571c7e4d9472a45b39b2a366c2d18c2a8aff19fc737457d9cba17ac2f78437087a39546ce8dc68a6f123c07a8b208a6b37c421c8f8a89a7123c6b344bf8bda17bc32c86571d924d947c144bd8bda17bc32c865709373b049b28f5e892f4d9422244958bda17bc76c93651f1910762f685ef0cb2195c0dfcedd26ca3e3a02ec05d083a06fc24d44918196108e416943c88431a3c35a41bf8186121c0df8fa31fb63a147e785e90bd617bc2bd84231f72108407a8df308723e342478d790b5612ec6bf86b11af5108606185e90bd610842d68b3e884715ec2f485eb0bde359c6c88bd51f7106fe74285e90bda177c2f7843d086e108c6de8f9f1f4a3e746f48f83037e03d42bf857d09222cc458f8b2d0be617d424a84970a6a14dc96b44918bd217b4263859f1671108e21e84371d0a17bc2118fd11f7e37d44278f8e884710f421b8e850bd217bc0df857b1f6637c47c580f5091e2c7c2cf8b24837f030c103820f0bd606fc1a581e517e906fe2f58ccd0bd217ac0df44218bd2081c10785eb15aa2cfc0f285ab0f422d1220ece850186081c1078e671cae078472f857b0bd217ac6668bf5037f16b466e405d801e01747338e57014613ec0df88e7083a38ec31f80390342217c41588bd0196103c0e38e531c9e14641a08e5f02da391a20ec1bf11ce13ec1a18e4702da397c143c50f1cc506fe051882310ae068471d83491c9e071c065803b1ca6149473141a18c7e49f20b6c57b1a2503761c492f681530d3474740a78af622d44738d13014b0d1473d405d8a5e126a007c0a71d2e134c7bd800f1c6600ec05384fb0816029c0528fdd0a1e3f547f28e6b117e20ec02e40a5814e149c7ee40619cf222fa02ec00f1c66134c7bd803b014e13ec0e1927a801f3f142698f7b014e3f742938e6b007e14847f284fb081622d447388c10a1e3f5408280a9001e3ea42bd848f09b6185c228400f89a63dec0538fdd0a4e39ac01f85211fca13ec20580a9116e238445a88e7117e003c02e814f0a1e3f5408283f71b82177c77d8f01048a05b403086130842107426d80110afe0294422822b044e12fa030c16d09a63dec2f584771fde190477d8f010d0209143e787bd0dd2029c7ee850f1faa01742938e6b007e14847f284fb081602a429a88bb121222d4007814f020a0fdc6e085e90bbe17bc03088530df6068414385b51af2087c0df80dd10890a1e2ef85eb0bde17cc42a893d0ea60a1c25a85691af90a1e2b48db4834317ac2f78495050d05b62698f7b0bd611dc7f786411df63c0434082450f9e1ef437480a71fba143c7ea805d0a4e39ac01f85211fca13ec20580a90a6a22dc47088bb121222d4473810507ee37042ef85ef02da018442986fb034217cc3418921050f1b646bd41a18bd2177c2f585b31b5e1e1c36c892082db14d4309865b083a136c2be89210be61b8c25e40a9917e22d4007805d029e029c7ee85211fca143c7ea85ed0bde3e4c9b28ee1048605b42bd80611f521cd405488fd0a7d05b62f785ed1f264d9477082431176242445a88e7118222fc007805d029e134c7bd80a71fba149c735803f0a423f942878fd5020a0fdc27d8dc10bbe136c30b86fb0dee14fc47e88fb01523ea4228845701ba1244055891d108a17cc10f85b4815317bc2f693651dc2090c007805d029e134c7bd80a71fba149c735803f0a1e3f5408283f71b82177c77d8f0108760a1c6fc816d00ae2114054801080c301740538fdd0a423f942878fd509a63dec1fb857b09a23ea477d84771e023fbc340864110a501762698f7b014e3f742938e6b007e14847f2850f1faa041427d800f1b821f3c3de85eb0bde24147d48477016a3fbc2358fc50dd210443138e89116a15fc2be880311ce136430986f700ba3e4c96c806d034101762f485ed0bbe109c211806100ba12542b48a7f1b52) (ReplayFast.packedGroup 6 0x10dc21e8de4978f195c305825710be216445e88050cf21b7c5e384bd086e3e225e3c60b08192efe2f685ef1e5e4d9475c4b97855e501a5c5c5ed0bde394226ac5ed0bde1352596c24519f5029e0c18009000e003c59681e51d32381423b847d08fe3a3c7438ea50c7a13f4053840894ff02cc16e49639042232a0f2c183165a001c00781e516722e5c4b18e191c5238bc2378e271c4215ec5c5848f14fe38725cbc74d165a11dc23e847f1ec63dac7b9857b171611dc7b184bd0c7e17b42f78f69091e3d7c9b28ec1052e19d4495886104ae00cc6f0843b1ee12e2e2f485eb0bde35e43928721164b359c2d58d7e83cb2ce40f28b210306001c0078b25171611f453f4b8b8c7e2cb425e8f6b1d823cb41a28f0d0dfe041c1a98323110a2224922885d04e6000412b4b2583ca2c840c18b2d000e2e5c5928b8b1ed52e5e0c18b2d000e08543e585eb0bde11e4237847d1c5e389c1a28e211c123874714848f1c1e0dac2bd8e1306a634aa0f2c183165a001c59c81e51c5211f47b541e58bde17b49b28b391642060c00385e9040e083c2f58b8b12c6387470c8e2f0a5e11bc7138e210696123c2bd81e51af2359c2d68d92971717ac2f7847708fa3d8c7af847f1ee63da42bd848f18ca10fc22180970a4e4c8259ccb21001e18fc6fd4b2d8a3a3922592ce151c312c86154800e83070024003800f1c0217cc71d863f030639bc23e8e530082103445b88051cba223631f82a91c69060e446818295a717ac2f780b508d5223633f86811cae3bec7214183801e002471d888d1cbe3a1428c84fb1ca618fc0c18408911b1a640048e3b000e380400787cf0f7a17ac2f788511ca611ec73384711cae15ec3748e5d0dbe35ec2478e55086e398a428c63f0082103445f886125090026007800915a60d342f9880908f6397c729863d08fe39bc23a8e570cfe0ff432783431c8e392c12386ff020e2144426888d117a0c8c49c92cf06a6371c15c8e3e8c1f183c21f4ae1856e24e4a1c8dd095a7001c7224a7f886e38b206fc18701bd258e70a84791c312486122863b25611a8e32c8d3080130d3400442879f5a15ec7eb4009801e0024737863b1cce17cc3e287bd0bd2081c10785eb06860d2472383a503c6393c3d382470f120a1c6008e5f07120ff437f8e431df6395c33f929e80130d340038e0108ee395c0048e430d0e09141fd800f0be60d0c1a48e471c9e0e241438e5f08fa14ac31e8e52850f0a1c742452b820e1bfc5ff40098c961f14107868f01660b7c004808186860e92004c68f01660b7c3e787bd07861bc435a4007801e17ac2f780071df6002404084730d1a11bc235809b0d46258c2958e771dfa3bbc1a3945312423baa4b1c0c3001e1f3c3de85e9040e083c2f5803b1d0e3dcc7b486f1068e03dc3738b41168e07942d18ad88a5717ac2f7868d08d6026c2378473001e14ac74a8fbf1ed20d1ca298f53124322fc41686d88a5711bc239800f124214aca294933896e332a490c0c3040e083c7438f73068e3d340f281c70df703dc56546d9838e032a351ce431cba394c31e803b081a14ae45f882d01ee54c2040c007001e02043518e630db2148477d8e430c7611b4729803b0a551b6600780810d46001c77d8e43001238ec73186fb1cce1f3c3de8e851cbe1b64729843d0dd239746e389058dbe03d434146d98d0218ec01d86d88df71a0431d84fb0a1e149472f86fb1ca5202628a8e848db3258c3c483491c9d1a8e0408009000e0d34750800f1df639dc36c8ea50d463a1c340863b1d2a3acc499882b25c62a0a351c681014218ec1fb803b1d42049474c84fd25f222d445f88b911ce20b4498834501961a8c73d85a91a251b6677d8e770d0218ec2368e870076103445c89311d663a52295c40d0d02028401d86d8897f50e49854183901222e2040ce6f0012241202ec5ed0bde196432b857e801300e4007863f000e17ac2f781a110be20ac45e80090d1a11bc235840d01363aec7b44009801e068442d89310c7e001c77d80091c864a8473740099df61f3c3de86eb001e068442d893110be20ac01c863f001201747828a7f2a6101762f485eb0dc2060c3508ce519be1a042d08efc80131f3c3de86eb001e068442f88bd007218fc289800909f614ac291840f1ee1002623681a110be22f401c863f0011001e007805d0102001c01c89210342217c41584bf1f5a028c0638a7f81ee3f2a25fc00f0c7e00e40d08859100a0aa43708a7f097e19ca53fc67f014614b43714921924211e401c800f0c7e144c0d0885f117a39a4004c40d00123daa490c00f09f6148c23c80390c7e3dc4054c40f117e21840d0400780ba0204054803b000e39a4296851308f23dac00780099ed21b9c4904007805e00ec00787cf0f7a1bac00480071efe10f46fe40078a2600ec017800f0f9e1ef437580090a46133453f8006950710f46e54a7f805e10f453f8dee899b3dac21e8df0801300bc01d85131fc200247cf8f6b1be210e47c58f031f650026003852b14fe3ee2003c63b0076002400180070bda3d8c25e867f0dc2060c49688c110a6115c26884cd0a5a363253fc6df124303dc341c5ed0bd61a0a427c48f1a4d02a602e8081109e24140548479069a3a1a054c00f0c7a108c0544905869a3ab2427c08100ba003c3e787bd0d321bac2968513120a1b844274905869a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bdc3a685f506ce19cc7b487070dbe14da37bc859100a18fc02a86748beb01ac02a85e90bda15dc04b86731ed20a2c36f86290a6f55347bf44cd8a6e054427d805d1d0a3dac74c8ed30c7a00fc3278fcf17fe3cdc08b8df1172a133229bc15100ba14047438ec1097a5352266d321056e05c43a69312897b193c5ff415180ba054421e84cd08f211ec23684bd1d4218fc7d18e2d1f721bdc7f044bd82a210f408b82150f7a081c3e58ed905720d241a1818f0ebe3cec1b383f1128d107615c92f082a313ec02e8151083a11ec74281171fe213ec23687cf0f7a12f46e284790dd217d46fe44bd822e3fc423684bd1c0a3a3c74c85371d2912f602c83f90c7e0abc25e95491032216495344bd855e18fc12084fb00aa05a408d825710ae216440088050cea1d349908fa3014638b220ece91083a13fc74c8df11f6618fc157803300b212f45638084897b205c4108803125634bc6fb848f1fae11bc7cf441d9d4a37d47df863f055e12f4410892b1bee1072266c4fb1d0a13320a8c05d0836054422344cd9fb6126e27f8fce82a3017427d8e8502a2101c08b85e90bda081c1078b950aee0d24390857f03c6126c2668f3f056e37d2266c5e90bd613fc5ad84cd158f05c479b449b8bd217b427d8117172a15dc3a680550cea24a440f849b09fe12f22bfc5e9040e083c2f5847b03be177225ecf3f092a37d224dc4cd1e6e1256018953882a318ec27d8e8502a2107423d846d08f238dc6fe8fd71f5a14dc7e5441d9bea3f447f4847d08de38bc7d285371f7d054627d8e85080e045c103820f0bde167427f8fcf099a3f5c23e846f1f6638a40f08f9f091e03d40e18ace80bb12f40a8805d0c7a126c31d857f0012125423e8c2b08f22e2c2378f8f1f063a14612841c892b017431e849b0a4a125202ec05d08262b1a02ec49b158e13ec5878bc7097a05440048c0500ba2e92563c4bd02a22c3c5ea8c5b0012045c5e385e90bd63e247348bbf172a05c45e28e85083a131c5638ba898b72f5425e815100122c3c5e381171cd22e547c48bb9180b05c45df4bd5897a05440048bd5180a10741fe8b0f178e045c615849b129222dc402844918b62e549904c5b961e2f1c02a874d26160adc5df4bd5980a10742808bd5092930162f685eb18092f5621b849a82a317b42f7815095c31d3499046e3806618fc6e98c5b125515fe2f685ef0afd12f65ea841d07fa2c3c5e380330dc6060c57084bd0a5e126c4a48c6d917e316e4308de6897b1b8c5878bc7055e060c57084bd014e09442f685ef18b64d942234c5b8f9e1ef437582bf1dca1b8463644bd84a21ef41038527177e4b141628c5b06960f9425e46e397aa10745878bc700660abc31f8cfb09f6140427f8495093610dc3714cfb961e2f1c157805d1c0e2efa632c67b0cfe2b4c764449b8bda17bc24d4ae18c7e2c3c5e380550bda17bc632936519f63d7c0538f97177e2b847c44cfb800e2e2c0c184fb1c9210742f785ed0c7e31949b283fd161e2f1c01982af04820154203847d08e21b8c7cb8f831d5615ec7c4867f1d123744264944498cb2c3c5e3805518ca3b040538ee5177e2b847674c659d8a30ae21b84948dc73d7c7c7847b08da11e45c58f831f2e095c051867f0dc530062878e8480bb04140818c2b083a1c4402e44bd8bda17bc25e400d855e18fc703800d29b92c3e6008f8918023b143e787bd040e1bc43738c651e9e0fc467d8e8b05722efc1598b0e99f71b9c02a863f05524cdc12a4c6598020d2474580550696060c01e85f2985717b42f580ff020a13e420e4c01887612525ffc2b9008e09825eace850a1e12522f9c63f0552351c446405d8bda17bc02e44d5807a04a225ecf4f26ca3af21c2c8b912621a6a0f2c7210bb9015632b865900aa125202ecf1126ca3ad202ac6590cae2efc30580551cb207945e382b7070a10740828bff0be612f402e8e070686135202ec43700b917ce08285011cd910762f685ef1da64d947c5438580aa0d140c141e580aa396432b843b1f1607942f98385083a19645df860b087a12f4a11841d0c160d0c26a82ad04ad0e16280838483cb061c0f2441d807e0e1621e84bc80ab196432b8bbf0ca608543e5836700aa17cc5ea8ec5070a00f401884d5180237921c2c6590cae2efc02a85f317aa3b1410a87cb06ce194c1c284d5083a300615c931e883b01542f986570cb22efc5ea8f1102062f1c20e8bff8c1613ec73685250979107632c8657177e01542f98bc702e22ffc5ea8b7b00bb195c7428f8b0cb22f1c3e787bd0a0213fc25e841d08f611e47c48e1d00ba1ba44824bd58cb2182c32985ed0bd617bc9b292d908763ad46e78437003e040c0b884bd174a140427d84f31da50e1602a85f30cb2195c5df860b0ca617b42f782ad04ae217c40f838526ca10ec6e7817117a90e1632c8657177e0ab4305825710b2201442e889710be22f440f805517fe17cc788810318022f1c703817109f64c843a68679070a0c440444c018c1610f420684bc97ff08543e583670cae19643298b9508763b1404b931e80ab08543e583670cb2195c5df860b0ca60d3426a82ad03ca05a40c38bc70066095c42f881f17aa3b140428055058a0a2a5ead2d900aa02125e3c5ed0bde37949b28dce83cb196432b8bbf022e0d3426a82ad0a4e4c843a681e500ba2f1c0208033097a) (ReplayFast.packedGroup 6 0x3609480a900ba1f3c3de85e90bde14940f28059089e0544018800d0d3218ec37482871bee1b7c4948d6b1b32207c25b8082850f0154266400d8a4a113c0f28151025202a460082871d2a003479a428782a2045c02e8207041e0a1c269848f0a6e11b40f0846f1c6e13447f445378f9e1ef42f48e211f3e03d459884b50de21cd2269c0550bd217bc6978d69163e200c07a84bb1246381431f8672850f17ac2f7847b08e211f47f48fad050e134a227c05d03ca016409480a9180217a42f585ef000e029c755844f1d5a3f2c71b803308f611c47f48fad050e123c6978d791af6232c25d88210105113e00381e5025202a402a844f099b1b8c74a444f8c7601746fb89231256200c4308d2f091e113c702803304ad113e02a84710dc63a3a0f2c43d180201742f585ef1be207940038dc508fa11ec2388eab1bfa37d46f48def0dbe123c2bd8d7a83cb300421e8df10a4a05446f7844f1bfa3aac36f81e4889f11f423c846f1b8a37d46128de883cb37bc2f485ef099104a660085e90bde002408b8151025210f42928b951cd24c840f2844f1be237bc37386831ad612dc6cc444f801205c479b8f350dce03e434141e5840e2eec9638b9d06222af2094c00902a202a40528c01089e01747b58105097a37840188f2d02e254e440e8837025102a6052844f015200240a881e5097a0ad46f041e5869a00243e282150f7a17a42f68207041e1f2c21e852506860d241f88b9506ce0e942bb87210afe078c0f282b71bba37d45a481c506e6301a0f2c5e90bd63ca479f81c5024b38e461340a9814a02a41548e7e81530ab415b8a831d0d029631e80a5024a02a429b84cd055a07947418e05000e00dc0e08151020a4dca0f2c63d0012054401f8105081e22d445f8883107617d41a18f0903ca383a266c53701520494052863d089e1334004864f02a200fc08286f7081e22fc41d8bff1bba07946e244cd8a6e0494052805d0c2e18f40a8803f020a103c45f883b10c2095c2664617800e029c7028e37008235247134537814a20641a48617024a029431e8151007e041420788bf1076218412b85369033101c0c180a703b6122a37bc03500ba18f40a8956f2a71185e1a480a9055a0494052863d1c0a001c01b8151020a103c45f883b0a6f04ac2f485eb037614dc2908eae8beb041437f8ba506e60c8a29bce0503863a92266ce0503ca3a0a054c0a50c7a13340208e13000e054405444cd814a384c092863d000e00dc0a88105081e22fc41d8e7f06923ca40f2c1c1025504960528c011c52049479b416d91ea24f2092c007006e18f40a8840f117e218441d816d055a04920b6c03704ae049674c834906863d5478b81c12579029602e8c01014a04940a8803f02da18f420788b7100a0acc6838fb282db02946008f36824b18f42f485ed0012060c09285271d323cdc02082ad04ae5504a93874d1be2061c2bb40a5899a029402e863d03ca0a3c29b8151007e041420788b5117e239c41d88610256095c756847708fe05b229bc63d0bd217b40c180a70a4e3ab402082572a82217c3a6881f0aee05a40c395491bf9079626680a500ba18f43de85ed040e17ac0f28183014e149c1a583451d5a3d241f88f2700820ab462e86ff020e095caa0837119e9079626680a50c7a054401f8105081e22d445f88e710762184095853708ee11fc2fa825702db3a3c75281e502da0d0473d45f585520acc73f4537a50a3ab2266c64f259e0174227840708360ae422141e59d4a071474140a5814a0acc14782a903ca39fa264cd6b1b3212dc59941e58c9e4b3a052c63d00aa02940048151007e103c70588b6814b0174052863d27a618f420488b7100a37dc74a40a580ba13ec0a884fd030602942f485eb006a01046e58ea501be07640f240a589fa18f41fc8055099a14dc40184c910a6090412380a4899313f431e805509921bfc2138059068a375473d8f1f01be1d34aa04537916a1032266c63d0cf619fc5698e8f1f4a550412b874d2a4e037c6f4444f80ba0fe402a8ed9089e001c00481831c1239cc09282410c7e3b4c75c82ad068a3ad437f84cd1d8214dc05382571dca215c6328852899b113c0048e731db2060c0038e09024a3b4c75c82ad0f9e1ef42f5847108f611f421e8ec91d9e1ba476e8ee5058215ec36f8c74889f185c0a8844f1d8214dc31e840f117e20ec2fa8ed90bd217ac5d2812b02d206ec266932103ca3b7230dc16915c1185e76c84cd0a423b72266c15100ba113c76085370c7a103c45a88e711821bdc76985f50c363b242bd84db0c2e1334228461b82a21bdc769844f1d8214dc02e863d081e22d445f883b0c3622e449883f900aa3bec23b8ad31d623b3c772867b12421b7c34d86ff0f123ad41a08ebc8c3717d4a838e08889f104c37b8ed30bea054476c805d0bd617bc21e8dcf1d9e00c430d8ec9091e113c6b3863b0af63b9423c8edc8c373b3c6e78117040e083c23684711dba078470484d183862f2a227c05907f201542f685eb0bde123c5338d651ace34bc26888cb11860044227861a8def300476c45f58bda17ac08281031da639d475a4537807e01040048e72899b123c767415182a20174a6a84fb1d0a133401e863f0a6e140479b82ad2a1d14de27d8e85099a00f431f815100aa08543e58ec11ed613fc7b98f711e5a0ab412b8859100a)) (q (ReplayFast.packedGroup 6 0xc0c1718e4307760f246268e4f15be3c146258c3f1bfe16bc615819d0ece24349ce937711364b849fa4f0595be12e46214e4f9c9e2f6a181c303189a2bfc1808c889c87390c7824f418002103279fc0bf09093c963f18f1c9e470cf41b34f2184be0b12630d1cd23821b848df4c5798ae409c14e900e98af0ad414d915896db2db4630836f18ad3c7611493949e2701d41444f11a0060a748064f0fa5a60222784d14b0dc2453276cc7e304523b62403c7331b8106960d288069da7205c0414ec78dc248226eec19f26a52a0e6ee8a829d5f488c37092249bbb1b9c37290fa950743bc37090ec92bb25741d587bb0c9e3b1c5418ddd012e0af457f8b83044e3abc65d83f3258a339411a8bf90e4633ac3f08ec587760f246558ec519d93abe1138305191209d464e836f0e4633ac3f18ed31d65377654180790f76313457f872319d63abc6ee4f05989a32ec1858afe95070b146268a8317953c063f08eff845617fa55fc013157d3bc657e830f18953bae622830f15ed0c0e7758303061e2bb2464c86911924aea775cadf061230ea748c2311d213ba655a830916e13b9663c830915dd3b8e1a083669dc32ddc1838b709db352e4769d4f307d13b3e669837d19653b261b88b729d8f193c711ce231c8e453a1cec39d05bd388e3708e229d8b4f0c9374ec184523a4275ecab5061e2d8a75dc37706fe30f275ccb7706222ad275ad47316013ace1318275297537763dd83010616322465d86d107e64b146638ce5047208d43f084b717062fe46ee949b023e203c0a78cd11d63156466c4eaf86f60dfc65d92e917053aa661e8c4f06ee2d8a753caf7062232ca74bd35f258222ca748c7e9280222ca744ccbd1d070c445804e7987560eec1e48c3f29d2314273bcb011ceb0c246454e73991a0c245814e6f8046034a736ce671cd70c241838af29ccf31f4731c31115d9395e1888b029bef0c3c3388b0092bb1eec4ae8df707da193c7238cbb224a0f9488d4e5582ca09d41b44e5184ea4ee2727c30f1595033639987568193033400180c89c8f1b948a04e3f806a38fa722c4b7198d390e7218af3061a2b7a721c30f0622310271fc08325a624e2713c1ab074937fe628830f160537de4ae864f229d36de58183af15e1257671386e10f760fb465d864f1c72442c4ae82c5057a01ac30e87c30f761ca46ff8ced1bee0a341d982f11b6e2fe24aec64f0f760fb465d8e3922161f0c3e78c4d053a531c87e895d1bff187c3dd87291bee0ca46ff4e398c9e0acc62682bd0e4633ac1b88c9d04ea38de57f8e33860a3222713c7bb07da193c893911d07ca32ec711c6e7228538860a793dc9c3b1844a8b4e158cb219cc491892910c622f492b840c9c1f03dc57f4e0d8076375e6eb840c9c1719643394e0990aa381e49e87549bef33b46558df7075e4dac65d4dff8f860e8c1d282f11bf302ec16e4df797f2533467644af80e212ba295c3fd0a55379e31e943a9bcb190c77141dd8dfe07726eec22b28292f663e18bd8866f18cc19b44cd8b3e1332351c29d0d45374e01c8d4896cb00fc5b24dd18c7a4f4a6e7c63b1ba1371e01d840c9b831f5c7064dbd8c763aca6ddc63b1ba536d625b947a9b5318f4aa04da7844a532a6cec7db28f12576a7b895c9b372f544bc48cb844a232a6cac03904ad364e01e82569b1f18f49ba4d8d87ba37fa6c2c03b081d34c632092669a5f18ec94b4d2b879254ba693c3d91d8d34762d194be9a2708e40c541458bb2051267dc5a7272525662d389588bf717842fd4cf58fc2255a63ac7fb25892af60b08abc98a70a8c6294c658e8253b21cbc3b1072d317628894fc98b7171c6c2423d847a5152615c22527f530a62e293aa984b171c9ef494d8efa2532603c3f725f125261fb8948924b091449248b38fd222ca602c51d26590fbe3f883ee98034604172916497ab0c044f34bd38c7a24e25e5d4c7054a0acc8064bc781421a041664bc588be03942564bbb8e9251da5a4c5c316910d6e399835a975316fca1a4b9d816602bc17c4b8b8bfa244c24f4b4989be2c3a599c7eb0ebd2c3e0d6859695c308dc3014ac7841208040f04abd84f60da2541c0790c9e299e15894c68943038435f84a0935f26bc4d8c0f901ee3fe24d7d03301e6420a138c65904e1248611481749197168c9c248c3935e26c431b48198b5a43d239ac4c70b4e43ca37bc6c90c6d1b8e2dd845b28ba181c0ff82030b321f0c92c468381b212e435c849e8c2f1c1c39645f581660b7a2bfc7f725d114de3ba832907860e94104836289a748ec0c544d1832e082c9cf44cd929e50942fc44bf844a072a227c31115f90a1e1b8836f17a505463f094a4814b1f84115941f2991003602e8207041e00340528f13050e38b47e78007022e054422781e10826001c7ed81c30f9e1ef42f485ef184a309c60a8fa308de3ee437484b51851113e3e787bd0bde14a423684791f463f843748fb9091e1b7c6b54287814a11ec2388f13001a01742f585ef1f463f6c7e7857b08fa3aac7f08fb90dbe123c6bd41e5897e103a094c10502063c5a054c5ed0bd63412052c00d00ba106c21f400d814a00340548f7f014e0294094800d1d0e00f402a85f31ed102a6052800d1ed20294094800d1d0e02a402e81e5000e38646a48f031ec62b4c33d958c83cb0294094800d1d0e0174054803d1a91) (q (ReplayFast.packedGroup 6 0x1f94989931d096a4bcc1159003247e243446b86831d794c764cf89a10c6d4c4e5108a230c6d28165028a070c6d4be650a8a170c6d4bce979930713ee3eec4cf52f393423eec4fc52e39412282c31b52e1865a0d9a38cc6c70e32390a96ec32d277d4b5691f891125a724fca5252c18456047c9bd8b68a57b1c5c9835299a532471a87dc7330ea940360b185529f5b3ebc7d68b69045616ac5a883cb170d1c6638c8f058f764ba2775c4e125f53ad62b781948e330fcc38c4df78aba06523acc3bb187d1c666fb87590e2a1d6436387191d6937de36386cb0d9e05ec6fb8ebd061e286c50f93069d7b25ec4bc86369bef279c4f493068e331b1c75e86cb0d9e1b440bd8df713ce27a438c8eea9bef08ac7828bcb247e244449f87e106fe4034960830f1bee2be43988756a01b2f2c1158f05247e24443f0837f223a1564806830f21f540364bd8979201a2bba775c6c71d7a08ac3688f05179648fc48688d70fc2178436586cf02f61eec35b87c913ce31346218adf13d2314434186370836369c623873129ea30fc73cc3bb07d9369e2ac84e10a991d6695e86c71d6a3bac3dd87c91b4e1d7c3638ebd04561b4478287bb17961f8491f8911121e24fc49b92d31cf20dfc3ac94a519b139e65e587e1189a311c62887310b561d4c3708e7907d94b4e11586d10d8e3c145e5923f122224fc3f086cb0d9e0b8c0bd86b725a60dfc88e8759193a2bfc6638ced177603642d5841b1715369e3638eb50da21eec96a92dd1b4e1b2c367817b061e25ec4bc87170c6d4b763638ebd1d6a3bac11586d11e0a1b2c367817b0f861eec35b89e7189a310c56f89e918a21f947d78db50c6e243c22589370e0a0fb496283ab03fe525c2cd8c48a5ab1b1c75e8eb51dd608ac3688f050d961b3c171817b0f7615dc5e587e1247e244449f92d306fe1d6457f8ced00fe49cca0983ab26d62fe23accdf70eb14b4e1158f05247e243446b87e10a66279c6268c4315be27a434186370836400ca628c3d110e1c4494152c195fe336403f949ea1f7286c50f90fb201b18dc27092789e0b403c782830f20193af675e8b82a57b1eec778c3c907d93ad67788ce497973ad46754a6794ce2f2a775ceeb19a14a9611d92a4a5732c041828c8aa497492c57e52b78aea1d7a958c7670f1d4ab604b82c4a55717142cc52a78c921122952c5710c114a8605b82dca53b166c1048554a52f1d940cf92878f1e212e42581ca9e3b053c78e5285a6aa53a293ec2a90522404293dc7db27b9459693d91410522459293dc2a9053a43fa14dc2b505360a9c8815273845637043d68d9ca4cf047c0e74ec198fa0df476083ab075e0ecc63d8be703560e9418d83291fa631e292bc1ad0b8e16622e4c5c9275d49466588c7f860a31fa927cc8d060a32fa926cb71060a2dda925ccb9060a321a922d5530ea9490691f8cef18562fea91fc7e10bfd48be6698cad0b5a06749a885f8a3d74b2c2fc51c1a6f617e217fd1c123d62bcc17f8aeca3d72b7c8e0d55b06160c0463e51af86524a0a0bdc17b0dda1abc0bd5181878e50228b7c21f0fae16bc720d3551c81449e0a9853ca23b0534420893f02f20ad406650fb95fe32748078ceb189a43be03f94a09b4f0fb41e3900f1b4d40f6673837719350afe03c82bea06712ec806500f9c8a2bfa806c4b515e9258e02c950312c6020a489c9130d05402657e8309190d400e4648dc8908705343ef94a1294e1b9c421894301993fe63ed85ab27093fc62dd86009fdf07fc2cb4feb898e14f27f3c37d06de34fa7f2d2a902f13f8e2d783b31d2d3f762e586009fab09d415e417b8c8e05ea7e3cfc7056a0aa48044fd3829a0d6a7e5c5990b2606c498a4fc7a2820a9c81b4fc58fc23eea7e0c7310a7d3eee11594c49f5f1f942ff4fad8fca17da7d5c5bd0b313ea62b385cd0c093e9e7368f9d95fe38ce7198cba9f33192c1624f978cae3b2a7c9d03b0dc240f27c8d27302f1134e312862309a53e1663e837d16e121b61728dc910da2492771c033172e016495b4e3982f22576939875491d705941b4463999620c4457a417b82f6257471c8f8511d618e430e87bb011e09443e482bd07da4b14146887b84023b8a31cc3e3051e18e4171831510f6216412a4f8582f63e444ae4e3982f625747c28f9119762bfc1828f931c713e5633f8de49f27322404b8b83051e094431c84151bf620bc15e82f104ea45bc1b78c9c9c730a3c31c84151bf6485c71c91ae9f233e4437286e1051e18e420a8dfb240d3e461478639082a37ec90486e7242d3e160bd895d11d70944162482f8d021a7c496893524a62184475825681fb20bc07e4dc98cbe37227c1c2010aa53e06648831115dd3df643d885904ad3dee1118f65876624ea7b0c90111553d76a098cb29eb712d46254f5380723d0ca984f45807203247a1d51104ad07ae01980572571073e0e781eb03a137fe6ff922f23d137fe37086e723d505ee4ae817b06061b4472187bb15fe331c1f683f3258a339411a84b71b4f2fe41d583bb079232ac67681eda78630aa0bdcf4306061b441718e430f760c3c57a8f451c9e0fb41f992c515fa087425a83ab07760f245788dff033a1d9c2d78c2b276a2434487889b108e4fd49708da682ef05ec0f681769e9f07c40e54f459c861eec9764f4386061b4472187bb07da0fcc96282350756) (ReplayFast.packedGroup 6 0xe4c36380ab02f62572055c1210d8e0e4c3dd80ab26962e0a080c331074902ae363839319d604843688cc701b2179c0bd8a1b143e4c1c38c87bb0f92089c08081a519b2053c055844f19da32742ea83f307ae2fe465d87e325a620540cf86010b76337a0d2c6c70726040411381210da2331c06c817b1436287c9838719051e0b8c3dd86b70f9214cc6ee8c9d029a069407c81950d4a180465d82370ba23c9420fcbf9076633b20d2c14d0e66107c24e8ced0baa2fe408f8175107a223c46b81a4893b1f5c3aa441f928624f446e888f034b127c801835c82431b1c1c98571170615bc363839319d605ec50d8a1f260e157466c810101561c6c67640ab829e089c0bd86c70726286c50f93070e321f5c05594a501f23e42080c37d07e632ea055c7d70e62053c11386d10d8e331c06c85e7143a286435b8ce1193a0f5c1bb92d32aaa236440a891b0202047c090849f093a02ac3b28767083e0692670c7c9089d24860bd871907262484363895d9436287c95e45f98b5a047c2fc937902e524863638aff19ca08bc368900f198e036450d8a1f260e1eec35b87c919d61f842ff8911121a235c24f841b124225745c192e91ca251d465d8c9d19b20dc4969495d8da21b1c663900f15fe036435b8ceb045e1f842ff890d11ae127c488893f0f92257466c94a506ee113c64e495d99d61f84807828f05c614cc6ee8c9d20063eea490c6d10d8e331c672900f15fe036435b8ceb045e1f842ff890d11ae127c48888911436287c98387bb0f9224845c192e91ca232ec64e837125a6158466c4921883633ac14782e302d23acc2bb8533200652e464e816519c2221a2c3d0f90dc243da1c9c3930b0e3ad49a0458787261eec2c383f3269e3ae22c3c3930f76161c1f18e891d4e0f8c3e4871902f61b3c365932d089e3e0418883930f764ca45658733029a0df43f3811f12ba24822c3c3930f763f7475385871fba1f2438c817b0d9e1b2c9968e89196a113c7d68af307261eec9aa811f26522fb29aac2270fbe5552753c6391d4d3f761f983928c7315947ee45878726157438c86cb0d9e1b440bd87c90b0e18e49968e8915e637747d68f810e661f7c38287550a9a250c20d88dd0d05377613a816524f23386388836a8b0f37dc1c9444f84ea37721c9c5870726113c65c4cdb80960522432c8650649161e0bd8cdb0b0e338495bc7bb0f924ada670c6cb0d9e33822c3ccdb07264d542c3536b8e660dc43aa4ddd865a0d922c3c7190da21f2474486391d7239447c08733096a1f942c3823106e237722c3c3d7096a1f942f087c30d6e2bcc65a822f01b236d40a98faf0896244448688f910aa204429e81970b0e13149adc59b196d4d5666d83930d961b3c0bd87c91d724cb42b093518e0a4bea66dc39319b64d0636586cf02f61c5c996cebd06224bce4ff8a030c6d40ce20284010a99395603c82c299b71b441c98cdb1ca93eb6a91951c9cab3a247c0837704561f9474486391f021ccc25a8ddd96c23eba66dc71904ea05ec3e4944106ca0934179832d06524c1c01293d88b07047c66043938d961b3c368817b11be0e4c2c18cdb0e2e4be266dc7bb25d21b2c367817b0fca336c670c7172639336e38c92c7043a05ec2ff89111082245ca5192c7046a087436586cf16fa384464c871700f24c1c9718173023e270264cc7bb07da2dfe1a482c496fb1eec3e485690ebd160e1c986d10e32245c3dd92e90b062e046628c9b19ce528c57e87df0e660f5c2f387bb25d22e0435b80d9044e0fb41e383c907762fdc6748ca90ece067496b458387261b4438c88df122e1eec97486b70bc21f942c18cdb170a332464f814f04560f5c39b85ff1222243447c88550a7a131458085e10f861adc06c8db51022112c2c381970b3633822c1c7e507261b4438c88df122e1eec97485830bc21f0c35b8b7916e62ad45be83d702a61ccc11780d90bfe36d4488890d089623e442a88110a7a161c0cb84c50b362dfa2c1c7e507261b4438c88df122e1eec1f692c503fe4cdc11585ff122a17843e186b71926325c57780a50e6236d4262844b0b3632642c1891d07aa0eec6474917a8ae09d448b43938726244e3dd87c909c3157c3af439387261f2438c86d111be1eec974817b25e62e14673891309c215642a88b8b84024b12489c22b19a60fb496283ab046a0eec5fd811f245d0e4e36888df0e9a0e4a46fd033198a12e457e43938e321f2472a87bb25d21b446ee89131702331464d903d15fa1ccc0a683d70bce1f7c3e186b701b2089c34188d911be236c44888450f6a0d6c0cb8393063632a41dd83a4922737740bd871925e61f2472a86d10bc21f7c3dd92e90d6e1f2448984e10ab215440a58209265a2de45b98ab507ae1ccc11780d90d062e2c46f88db0b3a21143da92c30b022dfa489c7df265a2de45bd8ab512263eb2996c7df045617fc48688d7265a4cde7dd943729414cb65778683192537763ef87190f92395429987bb25d20a3c17190031bba2e0464d903d0e6652e4703c88f1c0d377629982e30e320a3c801841b02f64bcc3e48da708361f7c3e487191caa1eec97483ed258a0eac10e8201046a17fc2aa890d098a13ac47f8ddd16f62d445bf85ad033e16343b283c9170d37767dd8c9517d2326408f8ddca5e71f2472a85330f764ba414786cb0d9e1b4417192f9140a)))) (q (q (ReplayFast.packedGroup 6 0xe8c6fc83a490f706ac1e0887a9927324c6e0873319223f8c5f44c93996622ce7f18bf08b0b21ec1d181ed83660b72052c121015605ec0f6924b19c233ec11580a515fe25ec4bc8af3268a0df42c28aef0e664f5c5818dc10e3a2bda2c2c37d12f225ec9a28aed07b21f842f087c30d6e1f249eb8b031fc62b2c970884302ca2bc46db8af90ece22cc39894f0814b02ac0f68ce119f6492c11582ff051e048435b8e330d8a494406c84b7247e243446b849f014a3eb46498ddd060a3242052c0ab19f6492c11581211c661b1492884b7247e24343f086b71b6a112c06c85e102f61f0c3e487151a560df463e8a0307b24d14970814b041205944088cb5014a13142c2935a9a571f2438a80ab19f6492c11581211c661b1492884b7247e2444448817b0f8634ac18289f51d8232346cec71b268934ae3e48715045648fc488893f14064d14970816502a232d267dd24d1569338695c8cbc995f3f8c5814c93845648fc48887e118f23eec969900297ab27fc5018ce0942f2fb41cbc30517cd07b609080ab02f61eec0f68ceb1602339c362822f199212dc96283ed046a0eac5fd8bd5079232b467793c3248107b609080ab02f61eec35b87c903da339457e8c87142a285c5c086c5044e0f649a28cc50bce4b141f68201046a2fdc5ea83c9195233a40ce87d70ece4b8464d814d0e6631520f6c121015605ec3dd87e1258a0fb410e8235075607b45c18ab516a21b145ea83c916f22dd45c384b7278617fa0f6c7bb07da0eac9628235043a1f842f08121015605ec3e481ed15fe2bb456586c507b22f541e48af515e22c0c070819d0ece16bc9c28b67121a0534a258aee83db07b43dd83ed07564b1411a8201043a1f8409080ab02f634ac362839706ee33ec5f48c9317aa0f2425b8c8f195e328267dc7e11a561b0c36286c107561f2438a83671b3a0eec1968a05268a12dc4e089fb195f4f0c91f439782421f843dd83ed258a087411a8d2b0d8a08040bd87c919f60e5c4e089bf17de4d1425b8ddd25c22fa21cbc1210fc21eec1f692c5043a08d469586c504021784055817b072e36741dd83c9195e32346658ca107aa067406b84b7029a4c0c91f4d9d8f921c541b383c9065a289c9a2439782421f843dd83ed258a087411a8d2b07560804055817b0b5e4e14488890d1082226c1cb8bd51b3a05346ee80f9294d37763f093369b3b4f0c64743978f921c541b3831b072e0eec4fd832d268934ae1d58ec517f133ee0bd80ab0606286450d8ce18e3a4d125eac7bb077621ec50ec1ff07e1286e4fa830113d128665ea89f290f71b043e183a5074e093c19882dd004a4d120f6c7bb25da04843dd92c507da08741d581ed19d62c045c28cd319ce2fec362811f199212dc1dd922e83db1eec1f683ab258a08740f68b81199e2fdc08f83bb079232a4674819d0ece1f5c369c5b1250d07b63dd83ed07561f840f68b7b16a22da41dd83c916ea4f0c5c341ed8f760fb41d583e303da2fc469583bb17fa21ec5f541ed8fc21eec1f683ab258a080410e81210f9207b42d6811f16d24d4c3698911121e07c40ce83771082211c0b981cf01e62bbc578832906cd07b61d58cd115ee1b141dd83c91982329c66a84b703d925763e187bb2911255e9bc938489cb139422d8592924308ac6e0491f823e491246cc6890d6921ee3b38d9c908706ac1e08329074920562ec81e68e2b092c12783648da7087c9c28911121e210442385d59e9e05d22c0d4c90a0e23c447b44458836101c222455ba9ea1d9c1d8839392961e3a174c5e519f61d94480891e824304845be812101561eec73692e91dd21adc73b87df102a40242ad85e104561b4c38a8731029e0e4c77283d706ee1754969891b0dce12ec4888957019a2bb49c2894305d216740fe81970b024b0c57d439381561eec73688150ab61f241c946d3815620542ad86290daa18bc36981210f9210a46d3481581561bda38acc8306122be237bc3f31cd9156e0558e770fbe1eec73692e91dd205ec3e490090456156c2ff890d1136175477292c507da080411a8367102a0c6c73683c9077639cc1cb81e88bab08ac3ef86d506060ddc4218079283653122adc4b50976156c57a42c98d9a1bda0e8c30918f504860558e6d05924b1c11a88151d6a402409085ad0f760fb41d592e91dd2047c3f28b69121e211c25f819d043a074448888410baa1c54a518173077603cc578481597ce1c661848aca8e2b02ac73682c9258e08043e483670f760d041f645d592260b222adc6cd0d923af2164c0ab1cda0fcc1644393a58a080497042c981561eec73692e91dd2402411581211cee0b2405587bb1cda1f24962887b07d90b2677283770e6637047788e7283d331ec0d2c30915e10486640830915ed02ae36886c70726331c2f3817b1436287c98387190f761f2457f80d9015604845c192e91ca232ec64e83d3045a069466c81530e2a33ac1b8855b19ca08ec2b386051f5207a42dc8ced17f2337c1d9893b033e0b222adcaff045a403c3f4837125a906962ad8eea82431b1c0908ce50f7618e2090c6c71436287c98387150d8e1b448078aff044e286c50f93070f9233ac3f0923f1222048466c844f193a0ddc96941218da21b1c663900f15fe036435b822719d648fc48688d7093e106c50d8a1f260e1f246d340ab8d8e0e4c57f8cd11242) (ReplayFast.packedGroup 6 0x29245af4b5398162fe2524c37d16a50a1e1438d3d06fa2e4a4d4c9a9149112fe0cf85a3097d29963988d36935329941be89a89033047c40c4bb7976e2fda605c3ad19552ede1d68ca8974f1c545db41658e2a059447592e1174d07b69a681ed2631110620083ff0881212e3b3819d10961e425afcc0b06de2d7a44fcc2b113e4fd269ec2871a79292652489baa47f025c16150ad8b564f02835d06b01e6407a7c1c06304e520560a388149dc316c49d04d5f8fae49ba687d33f0c6d343685382e52159298e4c78a33060a298a684c55d0c01340e114821f159917f611885fe81fb03f42fe4d018ab249e267fc561289913de08984f6993304e498d4ba3865232641d24b119f061a92586c6451bf52ade5888ab706fa0ddc5864b11963a2b141b78b10968f07fc3034b3b846e1a92582cb4716762c12583cba3160d2d1e5a38309060a35725d1cd0106222e8a5a3ccff06223422583cb07168d2cee58a8307167534066af83051a192c2e6808b0b1ac60c146874b0b9616340a680d23f16992e267708b8897470c246804b8997462b0c1828b88960f2c1c1838b18a47f2c2c58e523180ea111a917c42d00ed417e82d82e520bd33d63738cf4a4571f0c3e4929c96a72d541b88b5294cb26a41b889a4949329941b78a48a30f0e3442a50f98b5e4a1281fc7e707d140e615c8368a06f010401e90daa01b1f8c1f45003821e05227f3c54108853f7633084349f773eec37386e120713eee81b86e5207d348e7f38d229d5f3abc37386e5245534e639887331a713e46118822504562d527c0cabd29853d3e8b582e5230d3c16819900c9a6f1ccc69b4e778fa21f0c3e787bb1ced3bae3e887cf1dcb02c4057821a9d8b013c0694ebd8d220b7273bc6670519395628089488b9348ec2e4802a9c670cf41d44e278ac24b22704c23302724cbc0f180910116069c0d4802b0492093c1a74e0782a6286a6dac32916ba3266104836699270a3415e4b7d8046052251ec37d0ba9285e0db8a169437168c0cf8b6694331014a698a9e942f17049614395844a06747d7889f0729281602686f293e70f041988e26935326a41bb8a3c922710041ff88ada656110a43dc24d0496093ca3e435b9c0e0d6a055ce4f17f1029605592b70149161623e8448824311e430740ab82f602ac05281210b0a21ec38b81210d861b040bd89f325e521ee36186c50d821eec3e4875f0ad24b1c10087c90f760fb41a08367046a087475a89130e2e4b8c97c8e11263a3af45028637294612dc4e092311caa17e22c2c12114321c5c0524121814a4adc090455b91ba22ba090c12116fa0292090c12119a22e0c05280ab0f760c0c57f82271c664b1c75a823519ca0fb45fc83ab023e16b44898cd9029e156c07b80f9272d156e75a8ce5258e08d45fc85f900f23262052c5850ab6029441ec09729ad161641e80ab05fd16060a081908ab7156c05287bb269d156e41e855b015633822adc83d0156492c0528581107a285c055817b0ab616141b880ab0f9227cc96e8df88b9304c40c5458582f602ac0528581107a285c2ad82310b0a17246fc87331b821c6c50d45c993e616022c2c7c925ba27ca2adc7e10bc21b0c36286c10f861adc3e48c7d13fe280c65883d90c6e4b746488733115a156c5f6887b19462bcc6da8bd50896243442a94f50eda32fc2e48cb68ab71f244ff86c30d82280c31b92dd19221ccc63e86c5196203841ec87e10bc21adc2d68b69121a21542ad8cbf0b0a328c0ce876d16ce32dc0a98e091969156e39987e10d6e178463e83d916d2243442a8877122223e42d687c30ab61d946518cb7066206dc1d482c705ba02fc176859b06ae1314275853d196922b63e489ff0d861b04501863725ba178435b8c9310f622b438d8cbe99271f244ff86c30d82280c31b92dd19221ccc63e83d90fc2178435b8bed044a2da46498911121a32fc96988550b0a32d4651876d196e3826275856125f537e663c830515dd2f5611784b70bfd285e0558eb2907b3c140524581814a048405587bb25d23e72052c0a5015639dc67d40a58156029473b8ce0814b02942c093ef107922b63eb8c7d194632441ec87670e66382241ec12101564f847ce45819cee1604456817b17aa1c744f945819cee05ec3e488ad0b0220f41be95230e2a37e241ec5811cee20f22c2c3c30b0920f645686c501563acc50b811f1dca20f438d89f38d861b04055817b1d7a3b1418289f2907b087c63e8cb119220f6407085e7029a05d441e888f10220d6c0cb819d06362d746514ee58f921c540bd8df90e363b1636186c1015605ec75e934513eb0c144fa4db78402181a2c0c0a51cee22b4055817b0f861adc3e48db706fa548c63e89ff14062fb46598cbf07b24d1408f85b10fae4b841048165196a1cc41748581196e1314760c5bb0b2d36de0558e771b6e285e50b8aca9b6f02ac73b88ad1b6e286c759811f1d8136de3e480ab0e2a087c0bd8a1b1d661f5c08f85d52aaa280c65a8db726893b063eb821f0baa3a9c6484eb3996632041828af69437493c58145858d821f0c1988584915b04840558f9c8bab047c11483b30b6224ec45688af108221242ea4a1982f61b043618ebd0156286c50c4ea7829a3a26399924494331b0c36080ab02f63af450c93449cef0fcc0524e73840215426fcca031b3936de0b292e09a57)) (q (ReplayFast.packedGroup 6 0x34ec303894103fe08ec770946d0b2e1c1498a80270e520b22770c7b30bc607bc0fd87ab0bca3b5c48f8bc09daf178c2f28d5906fa2f02582cb050e522eea582cbbb0a9a4e9c0c6854d0bbe179469d86070406081492c84b108561bc4582940126724e3a69dcbbb0ba215325ddc54d265215340c68bbb1259342e3738fec9777153437184a70a9a06343d885e303ee07bc3d585e51b4a2eec6ac934f178231ce77083ab25d52eee51e934f178124b62f185e50dc630ba3c8c1b70efe0e922a6c18d0a99129e0c684a70a9b17942f08cd6894f06342f185e5094e180437187910ba23692253c5e30bca15bc3718da284cb0ecc770418da97e080c10884a7031a24b42f185e11b621cf42af928e831b17842f194bf094e30a421480eb1a162cfc10b82030416177ca7d856126ba15345dd8ff31a76301476b818d04ca025c63954fb89f61ecc2f181ef03f61eac2f08bc9286234ec1bb80f91c7150c644384f7250530a6a5f8203125b157435245478f82151c25244a7894e116ca1844a9925a4a4a253d4bf04221f2425485530abe1f24a5f8211095215542768705080a129ca2380e901ca082c27d954d18525144396802b0c9a12140218442a8a3189431a872c9dc316c4a288ee0a97f10a4a5f5497885215329e7c4030c8e525a316c7bb0f724f3a219c6290c5a10cc73954f3836200aa739c2c9095612c42338211283618da252c20b094a166a2a6c54f0a9a08443e484b096772f7c39e8e72966f172c6b34791832a17942f18d590f621eac3008b3b0b3a2cdc61783b329e621244a9879106221a643768da0a9e7178c2f2934f178207dc0f78ee10c723622a78c7ef0ba218022e6c7ef0b9935ee1888d7aa9db179c2f185e50402080c99f8d6f08561b3425854e988ba18daa6ec4ab095a1f24a6dc2110aa9511e25584ad0f86511aa68c5930b2a1f0ca2c54cd9b864e0a9e4c1b72791532e2e28592950b17045424fab87920fc25a3c7ef0b7a2d1c7d5522ba45612aaa63c7770ef618daa62c6c524b152fe05284b0a9770ddc9418d3a80330064013814896fb00545be54b98fda1bbaa3ec5e30bca1784a3e8d88a953013406954a5921216d26b8c5e70bca17846ba8d71293f1fd4300549b8d161a342c954978d1a18da466c03b08a6233420644598bce178c056868708b152262f385e30bca17846cf84291af1521e1718e3c91c321845cb48cf91c2233aa3fc01f029151f62b28d9e88a7179c2f18452a8f702d40155479816600aaa3bc2b1010d51d605780b524b111462f385e30cfe114275bc5e70bca3adaa39c2ad1b25114e0518452a71b4e3426b5471838616d226bc5e30bca041426b546b821e00aa687c3ff082a343aa2bc55d1add51563fc8600a89b1bfc19154458fe20fb2a1ec67f08ad50ee32c8057116a558c431947e8ac7158c044542d9f5e50b429f4c598fea3162a1cc3df0e7e1f4aa1bc6c702595096a738602a84708ec3014ff39fe60a32a0fc7fb26fd506e3a2855289c710142719362a80f1b1c93693f5a80e0bda44ec19d113a4fd2386c01d01c60a2c93647098e1a1c243e9541581c60be2a04c1a10552216c43e8314a80f038c16f4f7d9efa0c52471c8e31171500638187010fa513963bb84e4a7f71d942d2878aa7cb04d40a193629e770e9408a877f0ef213c279ccf3b1e72086a9efc11f02ea4aa429e53d98e761ce431b52ed8fee4bb22e6c5cd0c014f4639e93cf88524a3c10884b0a7871b149d5c7f90de13f060a78fc0a73f1f949cf53a1885252429cfc22f097617fa044c73d0aa5021e0448001010d4e763fa856f0c014e5e346846aa72b19943e953938fea15cc3024c77a9de00ac9b1806b05f5318e6318ae9062231da8acc291054a45629bec24b05f934166828530a4eb49d40914d118c8e344435a537b88060ffc31886230d6a12029bcc70509e14dde35d8854a6eb2bdc659831119a14dbe2e98ae0a6b7174c11b85710c054d5630e86270d694d3634586b4a6971f0c3db86eea68300340074be3847615cc5efc7f50d4904b63f986f0824f04b40028126899f0ff422a88d511a60044267884c97bb2f745f1830717bd4cde1788288a5c318f46e349618b3e2582927c645249d145e0ec85169a07089c6814fab8ee63eaa778c7f11de13f4e3a192e0889f1d0c2274da786ee3f4a3a0c7411b4d3ea611d8fa8a65f190c6ca52dd8e864b724f9c77913e523ae3a488ea9e2719a47894c6582be319262dc77b18b54cb61e294868933179c24c5303a8da4f92979c7a1069d355602392bc9aa70a5c6e84c139aaa304c2d18d52a5c74c3c241428980d60a22969c90711713d6e7ad8c4ca59300fc020909aa57b192c13052b7a38e0ad4811529d910e15da943cc41189e0dc461e528598822d8c1be8c4e9eb73d6c62151c1845647025dbcbb7197149f66208e9118954926056924896a72d4c65d526fa472110a928c37b06ea3242788c1050a022e9214dc29b24fa3c42927c6410c7a453a926c63f0c86191490b42898cc60a22920c29700823b2a787c2971d953b26288900283d70a540f545178096145c8014d9d8e5236725c6c37117193a9e91d81929ba724e401a8f0e89ef1c4427b4c6d806a31b45e94d3d9f5a2dda69bc24904ba00aa68dc3771a35302e7d68ec917092e4e8ed91e523e647d483b8dd322412d7e1bb8ea69493) (q (ReplayFast.packedGroup 6 0x3dcc2378fe8837f17b42f7805700b206fa2efc48f15e9171623e8fe88b7f04140818f1f1cb23f422dec7db1c8116e63fd86ea8aaf16bc11293c08aa716944a745478b4e512228cc90111ed13961f086cf0fa5129e9a286f088cf0d2c0c741fb844a4e6a0c6c5e703f606342f184a708ce1794a2b41fb894e119c0c687b30bce07bc0fd87ab0bca16ec4a084e50aba15bc2b88d651a9635d45d5837d123e49143aa8c17022e251411b8ba9035a078c4588d73075640fa272c4a70aca119a132c55d0ae235dc60b8d65175631cc1328d4a894f119c25384e50b7616f432686030c0207fc3fa85c50e0a146439644e5894e1934233818d0f62179c2f181f703de1eac2f28d6f0a8e14a46b381951a9a17442e98d7f1832154c13286a517be2eb43dc93510e59129e2338195031a1ec42f385e303ee07bc3d585e509ca35bc6a685470aae35fc2a986a517be1ee46be84a71ace174c60c83b304ca1b4c5d6811702b64cf2253c59d032a3534a4a85151a02306497d85df094d155e2e884668aa708ec5d682371832099459b45478bce06342f18467032a353430087f91af62c8a272c4670a8e188c31286470aae16e40ff8201047616fc30085c50f721edc2cc84e509da154c24584490862134a2dfc5bb08cd16e62dc84668aaf119c2ab85b98b76180a2abc18d0bce119c2df844900f2065460885e5182e1ecc0f781fb0f5607fc11d8b570aae49e459d8a491c72307a2abc5e508ce16fc0c685e7182e13b42dd854708ce10fc224806d0c8e189431186010f6e1664269848a8a8f119c2df818d0bce17942a386290aae080411d85b9267e305a2dcd33f09cb119c2de8195031a1ec42f381f703de1eac2f28d4b1aee2eac1d982651aca16e43008d710ff20df42728d728a8f119c2df85bd032a06343d885e703ee07bc3d585e50dc61c0c38287411a96305c2a385b91fde180a2dfc5bf15c1151e6bb8d650b6209941d98bab17c635d496e854706e234a23a0c7010e0a1c0c233855104123b02371c4670b7a06540c687b10bce07dc0f787ab0bca155c11d82370dc61d045368a79139a26ac53084df04ca29a23a0c5e50f5607bc0fb85e70f62063423386e3080a155c0ff85bd298e18dc3a085b91b0116f63f785bd0c011d06233872d0fea3fc2371c557046e08ec0ff81950b6a17142dc872d167635946a58d771756099460b45c58b2e1edc30045b58b7a49a22abc6a50c062f7c3cd85b90e5915362e2813e836b06d4a7944d3808651ea252c3c103cd119e0c685e70bc23312219d2d30b6902061a48080831b134c0c6862d09a6153421984a5031a1eec3db87b103ee07bc3d585e50bc2155ca2e845b184a1e6c2e0925908ce30c43968dab1b16080c10895470fee063c6ad826517851a763f987ed0e59155e2698433031a193432384490f761edc22d8c2524b21214072948289a7153421984a5031a1eec3db875d28ba116c3cd852109564964233872d040603942a08c5d0aee4c5421d801709a51536371843289cb1b943c6900c894f0ecc2a34433831a139425384330ffa15342ab862d0aae3b5c2e594228aaf155c2b38ed68a9b063421987fd0fde129c272874d094a1cb42a6855d0ae23b5a2a6c64d031a10cc3fe84a709ca178c2f2862d1ab23b5c1bd8c71089110ce0c684e5094e178c2f085e51b3e1eec3dc84290c5a156467f8433179213dca5d44a789ca06343dc87b30bc607bc0fd87ab0bca17842538d9f19fe2f2471c80f9167d129e27285e5031a1fe42f184a71b421b943f7874d094a15342b2872d0c8e3d1a2a6c5e5031a1fe42f184a71b421b942a686471a1515362f285e315162a340c687ef09ca1d3425287bb0e5a51842e594ed29d25092272c18d09ca178c2f285e11b3e1fd46d144e5894e06343dd85e30bc236c43ae93d0894f06342ae862c894b06343dd87b90e0e1c1425284e50fea1fbc3fe84a70a99177e2ef837d06e22e422efcb9f06ee347a2a6c7b90f66178c0f787ab0bca36946ac8da30a9a1a742f285e31ab23b5c1b893bf1a6915362f185e507560ecc1d78c2f146a35122a3c78f27d64032272c4a50e0a06343dd87b90bc617942f08d9f094f10a421944a58e0a06343dd87b708b6119e25584a524b110cea6d84b0831b13942198705031a10a4a6e418d8866129c0c685e30bc2116c38e8d908867129c0c68741086614842f08cce88671394219864d285110ce272854d08ce1d04253818d0bbe1784542843288cf10142018401245510ce16484331ce6531c31b846724b2085c2a387d28a9b1d0427284a7031a178c2f0854d1b211d0627284290bc606342f084a7177636442728741094e13945dd85e3031a17846c88c29160a2a5c54c82c90962084422e86370e8a5304a0d4c298c9a156421f4b05894e17842f18bbb152e2a642728b05185253742558705059130a621484e4960b19345824bbb89ca116c2149446960b191c240492d88b6516a272c92d031a129c2f085e51b162a3c54885e31b3e2eec272845b29a214642408647059251645824bbb8bc617842f28d9f08b6178c2f085e51b3e10aca234b05a98e18dc2338598925b129c2f285e1031a362c2f185c11b3d129e25385cb185206342f185e50dc636222a6c5150a42525a253cd090c020634371947c831b06342a68bbb276624b40c684a70a9a2eec27d8b050f86) (ReplayFast.packedGroup 6 0xd0c87b9347232a00fc0e2840b02060182248c43b01ee4af404b834923e60f9455a8af306ee0fb41f58aef0f72080481c444d8912011c1f3c44d054a0f9a244d1bb0dce471a226d13d0dce452a1f3c3d10dce2c3490943d1961a480a18ecf13283e0b8c1f182eb29560c7489e90832812488a18ecae701ee41fc586905685d741b48e39409222d0b2e25b8bb0852708e4a4e94de8523053c7f28fc084db2f8c04c426b8d8a3f72134c68f0be9099e3f692b2842f4dc4093409f814a1baa04ed32f10b621f442f882b10ae218c321803901ee1b947a280c7062e0c64226800b013a027c175822307ce184433e827306ae0d6496b42138f664d92106c27505f508162ba86ce839b06741d881cc83bb1fdc9b441d786de50620b7c2af1dc5017e321829105ca1b94417405b82de3c6402d83451cc1016e0b78f1900b60d0c74e405b82de3c64a948fcd00b63f6427f805f1eae071408282850426085c102820d007a04ac41b885d1e720a4c393405b82de3c6402d831d08f60d0c7158e9d08f211b47ef81d71f4105be0b78e9d069a017c7ab828504861f1c1ee87bf040a08341ef83e11cc2040c1338fd903c607141358ef929f2546ca8f8fa11fbe1e9c71583fb01461e2401b81dd181a300c134882284d70a141ee83e104d5099e02d831d08f6099a135c389171d099e730805f1eae38ac0e08205041a077c1428213042e0f7c79c835317d1077605186d882df0f741f0816f1df2546ca7c951f1fbe3e8471581d7923e3ed20b7c05f1eae0a141ee83e107120b9463d405f8696084c10b87bf040a08341ef87cd07b63ce40c7875f07f1016e02d8fdf2a363be402f8f570426085c102820d1bb63ce202fc3491dbe3a7202dc05b1e320d0ca9483451d3a3f3473085011da1016e02d8ef900be21c4444816f1d3a0d247ab8389050a084c10b8205041a0d347308f3902060d4c18f416f80be494c42b8d1680bf016c77c805f1d3a05bc1a48f5682df1a0414283890595017e02d8ef90c82010412d885b1262017c061840704a2075c67e834b1eae0e243c481dd25ee3f647e68fa10b22301202fce2b00be3a7401d86412a164e0a065d30524a6215c9c1405f9c5600ec02d8ef900be0d247ab81c1069a398202fc2852a2a208c92982e5178d016e02d803b2a3e38aa02dc05b1eae0f841ee94f91f42190402f951f1c56032c1a68e9c8197028c33f93832752215c42f88c11056115c0658579076230140ee8fcc80bf016c7ab83e107ba53e47d08e612a3e190471580a30382124202dc3e107ba53e434c84072a3e016c59387a30911016e1f083dd29f23e84142951f1c560d2c730826b075636fc109821707a2081410681bb03c21e8c79c8353166e0d4c08180a3007619fc32083f70486032c4118829105a220c4608853100220dc44b8935063e115c69287690df2017c02d8267024634c40d186bf02de189496b426b87c20f74a7c834b1cc2040ca8f8e2b07561a64203828509121e8c5938b3b04da09ac59b4b3b87c20f74a7c8fa1014600ec32083f7050a090c9cc4b378b3a0f741ef83e107b633c467c8cf30ba61d9c67b823127812c9e1ee83db079d2c8e2f6940c96431fb435892b2960f1fb4773454b8a9610d2582cd2317ad2bd6022946a95c308241d248f199462a2c655450ba70a142c478890e95a71f847034757853e0a8c3ab4a8b8ff60fb2080c77902012a161df83f094f30eec1f54a6d8ff629a605286f094c30f1c9864a498e7e1d7a48fc643123d273627b88869357131ca644995820e51324c8c63f04a9253e241939709150fe61fc8d3c8847108c0644939977a31bc1bc8d56923f00e4a664825a3b6479424791de8ffb09349be47b3a4f248e23cdc3e10ff21b1c3e947418e7e0d9a381c32b06c51b8e2b886cf812e0642312c7dd0fae0e0a134c2691001171601b81c1019511363218ebf265d0c762268f2b063a1f441f083db1cda17143878e36863b0a141ee83df07c20f6c63e8c91063a0d4c16d82d91e1618bc70f45c587be0f8495c83711bf11136226951b1bc63bb2226cf4b2a360c7414283df07c231e42e28f2b067a11322e2c5c5050a098c15e45c5850a3ddc14e951b063a0f8461d444d86a63c2a1fcc3e3181506fe114822d1581020e0418df5001e3efc1fc8ea50f9e08643de85e9040e17bc37886e7037e0ae417d92c5201e2c1a0dfc44d037e0fe475292f1259e187c5698480889b3efc00786e70f9e1ef437883f91d4a020c6fa804704324af415c8edd05f61134a478efd0b7f0b94644444d8f7a1f3c7df800f0dce1bc47078e2e837f020c6fa848b087a3f6a041c3f91d4a002401881bf0b7e003c02a8fbf0f9e1ef42f585ef0de21b9c15a80f9164e26444ca80831682205c4108801117e24ac2268bd31b7618947d243f99f7e003c76f8f730d9e3e3c21c8df5172e216c49883f908e23e9469785c48d9f2c8400783f91dbe3dcc2388fa508fa3fa47df8f031a910fe65908e2f0dc63dcc1fc8fa508de3fa4997885b12623bec77e86810c861a7c3728fbe87f30fe431f800e87f338bc05186cf1bea1b8c7b980390482095c42f84391f1e0fe400385bf101a018c9a046e39c5e00e4322825710be22f420784fb1d0a3f4428080068da750fc49c46cf9c5e00e415380f30d9e3e9405180c7037e2092367cefb1dfa3d4c32286430c4b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c3488b426f81f643f414e911a81f70aa48ac40f18ff229a2002c065089a001202dc705279d0016002831f0876152c1c886592202092c30980fb213a0d1488480451d363a7c89e826f07ca0eac159806100da106c200831505c6029471e83512506551c8a281070646221444a838100b600aca61810b026a1ee43e086f107da0e946ae8b1b1a86340c7e080f1071623f40a7884480b70c7c21d854b01f642741a29109072219648808061056609bc1f28005062a0b8c71e83510c264a0caa39145020e0c8c44588bd26ca029412580650c7a01b4200802301ca103492c803b09a6415a002c31f0876152c1c8865922021954309861101f642741a2910904de1d443a780650c7a21e443f8883117a0014191835506a2016c71e40058a96019431e80050819016e43c88e71106092c21d8e9b1d3e44f421c806d08361004192838d07160e2448d891d220a23e445382ef278a016c89b80bf15ea451426c84dd2646163a02dc87f117a21e44608e9b1d423a7c02d840d000600ec22a905709264afc10e81fc8723152c21d831f01f642741a2826f07ca0acc032863d00c219cc491892b110622041c883b906a20ed21dcc43b22120f9418a82e31c7a4a0caa3899522890e462a582b300c2019431e8673125222f44918863063e10ec07d909d068a442488083531e8209ca18fc43b01f609bc1f283ab00c201b41248047069a193c1a18bff064242c428490a6859f22dc45c880512623874339426f84de0d341a490d084df44841a5909c81f7152c3a8874f0566019431e8061087600fc07d826f1d3e44841a0910902060b3c8a692e5116a22dc45c8883100a24c433986110c26195434d8323064a1d9ca7a837712962e94281878e859f040c01f82b30c7a1d343d0840d116a22fc45b888310762014339861306460c941bb8387174a048c27d81bb014a34449f683ce84df0d0c0328061007e0acc31e843b0692193c8c48bff0206456c32c83530ce6248c4948863110622f4351826f063e4b948ba82e3070e4fc48fa40fb8a960acc0328061075603ec1c882cf068610040368249008e00ac07f803f0c7a10ec3278bff01a606ec20688b5117e22dc441883b100a048c33983770c2619641919152872301b403080650a960acc07d82cf0492011c1f281170876193c1a18bff06420e440e093490a12418a1c8c06d00c201942a582b301f60b3c21d83430492011c3278bff0642100401580ff07ca0d0c327803f0c7a1d342348377174a048c27d8501106a20cc4518805077219cc3c186590e5a1c148b3438f8c7a03dc21142cf807e045c31e843b227a0d3c167905701ee070421142cf849e00fc31e843b00da1004021802b01fe044c19591450a02103c45a88bf116e239c41d8805025619cc0e286130cb2452426c91010a6638f49b2847524bd03ee1f28065007e152c3a8874f056618f4030843b0136103445a88bf116e494c409882d110220142e286730c22196432a87b3016602c437c818d0f8e3a6c8829101059e185418c838f070203ec0b583908f8f0d0c3278bff22a645441c482ce8f67415c25e905a8df30f94030843b227a45fc1a183a123260e24478454b8876152c1a1914a8a9710ec8ca843b0a96452c1a491f28db303dc846454b8a9610ec1a6914a8c4b1ee43e486f08a970eac030843b00da0d3c12480470c9e2ffc19083e5075645a4284c35308d1019621c843b00ca484a248ce1113cd019621c843b00ca46a21c8c391059a0b9c96b44898afa0b6c05b82fa80cb018421c843b00da01948958249008e0d0c1a4864f231a474c1f28bff22c20d4c1908469992251141f683eb261a1edc3fd81ff18120e9468a83b11a810c86200836306ca084491e87c90cca1c042a5863704b311a492c4065887210ec7b78f6d24061d443a782b300c201b4200863f00ca0c848c6824f06820d148e9903721b60f9412c85f31efa215c42e885b0cb219541719253112e21f48b08f131c7a0c6430a8095065603ec07b80f1070200ac83f816b09a602cc8ff917b2aba4bda190c63f24060acc18d82550912215c42d88592416220c43e8805111a184c32c91610c2a0c8c08190db0a3a551c9418c9480cb10e421d92030ea21d3c2488065231a18fc7b78f6d0ea21d3c15982550912215c42d8859110621f4402888d0c26196432a91610c2a0c84191810321b614241a588ef230e474a30ac35106e20ed671e82e30629019631f8241087210ec7b78f6d24060acc036841b080201e41278341068a474c81b90db07ca09642f98f7d09fe071442b885d10b6185432c865505c6482c44b88a510fa45847898e3d02260ed41dc8319012a0d44015876701e20e0404d891b02d6046c0328800892313ec31f84390876480c15992110922485412a885b10b224c4402888d0c2236f2248c74d0c8e1e7caa686170e0a46349058489820e095442b885b110621f4a26835106e20d4c18a948722c111361528b0c881703dc01d80a1018e208c4169253117e0b34306840c87cf3c4c91c938f25064d92030c439087612240308eaf07ce1b543a69223240619bc1a68343069243a48c991e50206102c84181c1089a48843cf803f081a22fc41d812b09f63442226c03f0a064dca205c03f08fe488420685031cf9018621d843909120f9c2268eaf0dce1244846847f069247cc9149213069a) (ReplayFast.packedGroup 6 0xee2149c29304721ee496243b9a60e18dc34782f88647016c2398530863b3c4c18e941f0796344218ec0a51e2648e472186f10f6e0c749b2884328c50c760528e430de2108c93c42eb9e2601e421d9343063a1b1c37887d5283e1fb40028b8516020ee417594ab1272047c5f242eb859e0bac18583228847191c382869c863b390c21c843b06390ee687480f720950c8e5f68f5d16ed0c862c885dc85d72fdc65c8b8119d2175466742cf989631045ed8fe318a1044657f8e4519c9009e25b94a080071bb4175800302220b3c14780970642009c15e426d8c0618040afc2030f760be2013c27500060bac19086ed087210ec7578026822300145854027800a2c1429d4003887610e419082cf051e14ec175843b03620b3c04b84390642025402f8111080201b4013802b02be000c3768f9d04ea09b20afc6ed1712108ca0a4111887610e419082cf051e025c04a805f00060bac01386ed02be044c08887410a762e0c136cc9d06de32ea0afc0230802057c71e873f1f01057e0af8263268219a40d88071095e1c5c0d885be80bf388c76f854a8007009c190843b00da100402f82bd002e008c1368003064648ec119812f031d0c8e21d843906420bac15e826f0802009c02f8023002e0c8a013c24b004e017a191c4a10dda3abc5b6853a82bf057c191400380060b3e17582598dda390a001c725000506c63e487bb0ebd02760728258800710ec19082bd04c64d043348e7105d6025c11f8e1125fe10e4200800307721fac231875f08ca1f2439f873d095e38f2001c3211c22025404b828f08764bfc21c806d080200ac30a867b0e9a184c39082cf161a388c8a58679124624a446088bd08121034001803f013a17742bc81b108c2166c22b84850a2e4262167c6130a960b3c32a8de5242d19566ef8678859f184c89782cf2259185619082bd0cd2384420087170e4618da309d24d249e44bc31d912c88c71c4c38f86368773008c1dc80b51dca02c424085dd0b361524abe43b98916121423185dc85d70c8421d806d05d60af433492d907724b1c3fb820314921d7c71e87c90e7a1ce425785bf85f21c8c99c458f9c46156e9268dfb0a97152c3738ec6877310ec37680050771152e90386e5242d14ee8d49117249e37ea175c43b00da1004175805f002e008c0138099047248ec26ec131031d0bae21d923905d613663fb8a4885d73c4c171843b07c60c84376806d09ba1ee496282390132010c26c82ea89bb01b491c843b09ba0054149809885d70bac284d4ab1899137621d86ed06420f8c78982e309ba024c02184d919d631345c1837f05d51376036866925b248e4789824b08020264015923d047248b40c744d988763aba269c45d0869128639f93ca8913318c244830f061a2c72244cb4d0616358a190c6ed0912390c2448005008e0924376843b00da01e404b82b904be124c390834306423abc5c180a5197633b457f8c9d0fba0c140a6836f191251a417d8cc704062f7c67284b727b9124e65e8e8319d51226002843b0dda0d241f687f707733abc6754179829e05e4954853a8633469c07b906685b30b7416c869307490b3eab58678813b42748a4810f2645019645f88611205017e21d8eaf059e017c032863d04de02748a6916b008219646a38672813b18f4137843b1bf6124c88090571c2a0b9404e9104859f122404b8319080201b412480470056019402f826f087210ec1dc84930dc218f416792e5081200fc27d84a11c2a416c85380cf0291128682f80cf02923432167c6e1059d124e370863d059e371a244c439080201b4124804700561bb4a70842305ea0c0a234c6650e7a10d2211c4390773027479f43198876489421d916b00be1b9c200806d0492011c01580650c7a09bc21d86590ce624a445e8dc7211e02cc7a78e1483432234a0281a080cb019421c843b24290276126806d0802010ca3c406580ca10e421d912b0632093402f826f0dc218ec04e86590ce6249c4988439087601b420080470056480c05f8d2f23fd0c66137805f0dc2027431d86590ce6248c9298863062e10e421d917a862f0b94340827100160b3204ec43908764582032c05f0dc218ec137825510b22014032867880bf09bc21c841b0772493402f8dfb240e458c7ba8f79242e420407b86e5013a00e49978f4510be216c6e188e510fa24c4260831706321a84250855b1ef5017e21c83b904de01b42008043084600ac126805e884702cc02fc423240e458c90b805f22f9108e9268dfa877310e421d842308d20ee475786ed016645a42df918488d301b420084690492538a1dcceaf0dda121405f848907722c22244cc011c1e417417290608847100421184690492011c9b144698876452a211c0a505f50ee636c922284df10ec13743238e7a1542137c26f22d20acc8ab426f85320a748e340fb864609bc07d910284df0a64137417b85f649b40bd88d886470acc13740618d1e1222002c065000a0c8c03043b58c2e0d3a191c093012e10ec8e38323101e0a74154915717fe445a1c8c03f08190c8e21d880f04c20c7a030c00500ca018421d806d0646011c9988099051e471c8ab863d0cb219cc49488bd0c7a103401f834d217d0e36944915686ab18f470a432386460014032843b06aa0a3c18f435580da02621a8c63d0cb2375a191c00500ca10ec0239299063f)) (q (ReplayFast.packedGroup 6 0x24fc3dc816b02a21d54399852b0ab2290a295c401080a221c5d18a528a3710042028a29110e28c20b5c7b906ee05ac28d8a2b174628a228dc7b907b22d9c06a80e1246629345d18a3e89b727844e189d913be0e1c1ec876526ed12664e081190756009431883b107e20b744fd81ff074d0c962f8832528da1c7c4d0876105c20eac3db87db0bc208ac9c28911121a243c49f89370f161a6424c83b307da280a24cc7c30ec227844e183d9070e1d5442a837d0d76280c2dc89de870f100420287310e661d02192c7c30ec21f043ed85e10802100c20281970412082c2aa84b3070e16bc4ce89e1138627544e7822b07b2053c3988324870f10043e08405041215540ff87b70ec20b841c38a0326be0ecc488899d13c2275449f838986fa05421c3c3ab07e10c9635f8c5482330ffc201840505c21d843b387650ec6164c52b8a9d13b226cc1dd916f023247548f091ef0a36136a123c5d9070e184c3ed86330c4618c4315931d142608ac3b29385121e24dc3c5869910b5041e27d81c9020e184c0a38325070e434c1a48246870f184c2d08a12864b0e1c30986330c460094318862b0806101498e8a231426168487990e72166430437f832506fa190c85743878c260d0c123c3ff1426168449c90dc8393148441a41078be213ec20288350a4e07241d58341048e1c7c87990b3020e0b843b288ed0df90b862ab93c104562672123c7db0802100c202946d0b2608243e087610aaa0d9c2ab89d5138e26744f0814f0e620ddc115924483931f6c2f88401080610140e490cb2192393486790d30b5e1be44ce946d0b2608ac0cb820904161f043b087c30aaa12cc4ea8499139d07263ed85f10bc20ffc2008403080a24d438f90f321ba439c87181c9070e0b844ce89d904561d949c2890d121e24dc123878a85c31004871840321ce0ffc86e840521e61f6c2f08225270a24344878937048e1e2c3b28a12848f39943c2867f0c823b4484f83432166091c295865b0cba21520e4c3ff0be21c7c86e87db004a18c41c489a71396295c115819f0766232c409890f05c2211c49b90af039221ac47343898be21c7c1ff90dd004a18c41d7881305c242bc1c490b3068624e6768909e926b100c20293c928da164c0ff87b712720ebc49a493993960ecc49ac3f11405240e1e58a0291fb168c11287db252d23c63f487dd154d23be104818e8883025c22048e78f161d9c3b28a5691c70f4c1ec8813146522e6539869b1465228e1888309114522960a0834e9147204c51848958d3628ba449ca5327922a32446c223033e072a32ac7650fba1e3a27ec3ff080a13f432a84ff0a06482a302c2a927a913f61ff8403080a436c29890e521e243d42bd84fd0c0921be39f83648e27218c44246d9902628ba192c10707120c9443792f687030f5c1e983808c0b100c2028a810e2651b43098593151207fc3db86050db1190e40982dc84af00cc3218ebf04ad222e3fb83ec91130ca41b283630f822b82442c65f1f0522061a4834d03cd21fe5258887152921c61ff840310e2289c35885db090121c601283ff0036100c06984850d62289a42ec8331de2266c25b8a7a90b70ffc2018480906b0ffc200843e9067100420186148e3f1be438f89e49027280c409882994c22702409ca031026507c414482f93664f244d348298376009400d80d30c4618c435a83ff08061212409cef114051fae522888715211f1e1d583ec8f6725fc44389888bef1f842fb474f8e9e2a943f28aaa8e9f1f7c3f08aa28e3f1c7c5534741938e221c4ea471f8b462a7a389c403080a353a37cc6f90b5216bc54c46f993ba16844ec46d98db216c42d78a868db3274c2d589dc8d47157c39e90328a9f1004202815b0ac2153a34ec403080a1dcca65469b8da2100420180eb09651a2e104820103c51a2620084030d8a12ca32ac3ff080a489c908850121e9185636284aa8c2706b4a36460393ea25ea257c4010806035c06c84ae8b7f0d145ae453b81d6497228bc2330272078a268c3290e8112be535925d145d128639f836704024b1a0d3c1a7026a078a0b6c73106fa53240b68754878f08d41e381e2891308ac6af88931b4d119694282ce88c748e4a344461875e1d9c26843238466524a149c293228e0acc88a429385520a948e1417b875e42b2038c8e3098100162d782252769000e002843b00061fcc0d886f08007000c39080048007390c002829300060f6c3fb832306064d540bd80710e7a0c741f3c6470d690c8e0028207258d0c76344868b0fa509be0a68377294d0016149826f000a313a175c5dd129d0a4e2309239049601b420082eb01260a4c1b094c285d70c8c23092391e2619a4001840126624d0c175831d0afa0d041f3431d84960fac1a7864704060cb41dc42eb887648e423192790a9210a47218f130d8e1bc43fc87b90fe61b54036809900864cc42308439063a0baca408515129d0c7621d8e431e2601b404c832308c2000c18e857d2722082c1018144863b3c4c36386f10fe60c72231cf130646518c9b2432380da48e419482930132010c9a193311e2619a41258003087210ec8d783e7069e4d9499b83bb0782497c72183230daa1bc43f987f905d50a4e2309239049610ec036840101260a4c9b0800529861894244446180da19a491c8f130496000c200801501c6026496e84578c8e) (q (ReplayFast.packedGroup 6 0x7e40a8817502d617dc3ba884313f105d63f08733029a0d6a0b5c2e1023a07e411581510fc205a40de85f702d6041c52889cb05da1a742ed8a570b3e17ec4888841127e0c940ba811709fa15dc29990fb0aa50c9608e85f702a20df448142e182a207e43f0811d0bee05ac08382e114a22da434e891114ae23e417692c106ee26ac2a942ed823a05ac0a6814f0aa50b860a8811d048a0df4266815103f21f8408e83ff08025084a0942458bee0bb450141f9837a184a08ec5f70d3a06f40b58151004a18c42008403080a04742ed84cd05c225b452c8a571302269c12282df0fc2167c117854f243a48648c185fb14a61a1c488890d0e6223e447f853d03e216343b481f885c317dc08e85db13420f142fb411d8bee1a740de8107023a091c54089d30b462a1a123c2470b3e16b44ec424793ba169c54c411d8bee1a740de8151023a0b841df88e30a5626d44c789dd15320c94123819f0442178c1fa8a450346054c5da43f58bee05ac0de8a59064e280c4c783f5061627c21fac1bd0bee05ac52c8537064e09d453143bf8fc217ec5b4822f12e90b860de8151020e2a044e98643150d04762fb869d037a0544083811d048a0b841df865b1502261c4e989ad150e0fd45698a41064e280c18589ef0a6e09d41828a2e864f08e419343f581aa12ba1dfc2e1023a17dc34e84c714250c9e3f88a8485c304741228911127e0c9c0a881bd048e1f842fb86330c4618c43158401080a0b82193c54f141d09162fb869d02d6041c5288a57134e131c2a78a52823b05ac08e89fa83f324fc479815107ea091208ec911127e06f42fb81510c66188c318862b080210140fc82470fc20474170c8c305c2221c3aa89a905db0efca22411d82a206f40fc82470fc2243447f891102d6041c2a78a7d0ec627542a387ad0ed21dac4b8810714fa24fc47985f702d605441fa8401080a1d4c3aa85070a0a18f408e803f081a0fbc45a8a031106214c1b883270cae290c1949190848f1d3c4da41f9921a23fc488893f11e623e42fb869d037a054408383f50e6214e40fc8a8712e6277454c89590a8e1a143d48769048b1d4c28385050cae18f401f930883f317dc34e878302d607e43b6824707de280c4388311153507e648688ff122223e40a887310a7a07c42c687690b161a143f08539127e041c1fa87530cae07e44b782450c7a1b62122c5f70f06041c31983f507fe1014906954d0cba483a0fcc1510e62244449f87e111f214e43a98657121a23fc29e81f10b1a1da43d7858b0d0a054c0fc887711e617dc1fa85070a0a00fc31e840d116a214c121824512d625941768969102614dc185827512cd06f60de85f68edb100c202898b279226023b1c403080a224a3a7c54f15211d061e082dd07411be6263853d03e24e2a36cc8531e79196e1e983d90db117de3198623020e1cb228dc7330a350f160d583c50a2d154e200840514a6221c51d451b86ee24820bdc767046205ea28cc1a30a32154a266c107141505ae3198623020e1cb434e816b037b0ffc20185d10cb6120a0b5c16b08060ffc35884810bb61214012801b01a505ae50f8a1302d6184a0d1c4c7224d05ae3a781a30eda178c1ea8151020e10042018405130e25842cf898902d61ccc0de8855121a17dc25a94dd130906f635c86bb130a1a6c4be41a383461db42f183d502a2041c11784bb273e24340de8731099a146a0dec1bd02a1146e42a86b90d76225453541bd8bc6228c9cf8919121a08bc20084050df2146c42a872f0aaa052c42280d701b206f228dc6b90d7606f60de869b0a351be69cf890d0e66215435c86bb0df20c4440946f98802100c20294dd1459197631d929e8cb7009400d93b301a519563f78fa88c871f8446545cd8aca1732083c72b020d0b8631986230c6218ac20084050e621ccc46188871349041e41a856b020e0b84309c6330c4618c431592f88a57100420287310e661faa26dc3c128cd12662f285e315190c9606c80d711710b862b28834848f100c202882e83930ec49ab41bd8802101451f888714dd05ae20084050f65054631986230c6218ac989411995260c2428d4107820e26f455787e1023217640a8937b133620cc5ea8a7a82a3244449f815106fa29845014119820e2abc4de89e503921f8411585e10802101408c8813140628dc1ec816b128605441bb8a4b110e2a540a781bd121a091c50d80d71335091e1ec8a9f28da065c4cd80d7102106f6780885d26f505ae3f0822b0802100c202891511962a7ca368593288e065c10487c114f6349c2aa814f152905463f08401080a054208cc7e104561004202837d023205463aa81510e6621fa08cc943128a245445888cb07d228641d68a5e820f091c0e48107102604644e08403080a0ecc7f185af05c20df43b087650b2626ca08cc403080a27841d985af05c21d843b285931539041e083824703921f6c2f88403080a0c942c9871f0232280c7c8935f1222243c48c893f126e22c40b589e1153a0ecc32a416b82d626741c3837d0ea905ae1d98f650caa0df44d94119880a100c2c984fb0fb6178408c83ab09321ee43fd816b137626cc4ce89a313721d9446583b107b21aec48688550e621ccc29589a482d71fec1d584050806164c08b83ff0a621f6c2f086330c4618c4315822b270a243426d83b1037a4c4c11593851222) (ReplayFast.packedGroup 6 0xf742f487ef0eea1982259c73728ca106429f86ff10ca372215fc491029a098c15f84b2889f3f5413a844f04ba097c31586d10f2513364a988a712a223e437c44198e6e449a200c3af1d2d0ee60d684cd08320ee20bac17517460d9c3db8400905f1aa43578636905312dc25c8d988e471c8c38b8636902704b438b86a28ffb04e40c8419f8b52067a1face1107e91fae0db877f29a613d41d247b38d9207823d7c0bf0d2a0b723d4c0e900551e6e11790ac833f067c9c58f611ef51e56ab284248cf31d942d08855121a05aa33bc8c91109182e33c860b0ced19863309394877317640d684cd08b60344241401b80360ee222bc01b08ad1e4e00d946e8f0b006c57a476f8036531a0dac01b0369129e00d84a68edb006c63b476b803650723b4c01b27b11d8e00d93e48ebb006c753475b803636723a7c01b174d059600d81648e83006c69b473580363e022e4c01b0b911c7e00d8e088593006c16447038036530a36cc01b257d1b4600d93068d93006ca194133803604ca35bc01b26cd1a8e00d93448d3b006c4af469b80364b6a344c01b0edd1a1600d923c8cbb006c91d41638036058a015c01b005518de00d86368c6b165c4a744fd844a13f214fc29f28750cde31a83368bfb1fa42fe465b8d8e0832321c773255518ce31f9472837f08c40df46318bd21e6a315c15d0e050276364809c831b063472d4623831a3d9a309c18d1bd9180e0c68fc28bf306347de45f7831a3b322c6c18d1e29162e0c68f328ac7063477b4553831a3a4a2a7c18d1c49151e0c68fc88a7b06347cd4539831a3ec229bc18d1f0d14ae0c68fb68a33006c17182e926c5141e1b9911c8a0b0ec442540fd845e03f227ec7db21f1134610f85f8899b170498144b386fa3c9219bc743066d12be10f8d5e893303a4917449186de3b620eec1dd1de21016174840513fd07760ee82e9080b0c144bc41dd83ba27fa1ffc18d1ea10e4e4689248870f093c125886e83bb077420289f683bb0ffc1278249151607741c3834f022e0e4c4c989b71552089c220c14d06ee1f5c74443938492093c1a781dd28a2051c08b838725d60ffc51089bf133e28541c985af029a0ddc8e043ff93322a2c1ff8aac880b093c125840386ca0d8c3dc840184020fc21ffc30905d10fd66cd82e8878b093c1258c5e877f16ec4a041dda5da07721c3c24f04920fbc452945083bb093c12481dd069e1c9400c42ed82b6158a174c49105da092c126926b05d10e16209848485d30bb41c282e9077e0e1c4c984b714ed0efe125824922c90ba61748aa1061e26321c3c2e905da0e141df838713190efe17482ed070a12ec25c8a70872725e425d8a14870f12d44c1438581d61b443fe42e985da53bc3dd932905da53bc125824d05ea080c3dd860705da53bc125824d24d60bd410187c910f60e14127820b0f860ea43dd86b70d4a4ec42dd855d141a0ba44e289c913ae27441c389e285d30e4c52a8a39149e296c52e83d70e6e1f641744393942228944fb8a09070f1cdc28c43858f764cea1adc11f0e690bb6124824b05da0af44f5432586ca0d8c3dc8b8a85db092412580fa85c31e543d4879283f308946af41758f821ee41dd8a1d074903363f080cc823b1d6c3ae87d2823319cc20486110709041e32c863f052e19d206bc73b0cd500a601f81051db6103a012c5a70b6216b46d94021a0ea479c0e190cc8037006c5018021062225ea00dc835020e15bc31986230c6218ac97c8835020e15a45058835020e15d44d0801b106a041c14785751225006e01087e507c6204c41a81070ad215d406b86d5004a00a41ff801b08024bb40a48829023e504c96090b9216e430c0a6814f006a04644b14021943e05d43018107143e1fcc0fc811d004218ac4098a03051a0fb41a482bc848f15d421f411d83f2287c08e81070e7e4fa4301411d820e280c25083410239068e39b81a2848b08ec2e89392804b07e408380250aea1102012c025134107e608383ff080220d42ba88ac82a3123c89c40d78d46041a012c0d702d2009431882df03f24cac122881328820dbc0a84245820e07e403c84010806180c50187f7258a0fcc10e8203046a20d42af8569095a18cc31186310c5625ec50792f914162704503814f096e17e20fcc3ff0802110a0a8c97f02a20c145144151820e0544a1b8a4682a30c444bf40d782a20dbc4fc810702a20de406b81f913d21cfc070840508064f244c581070e7e36d4478832910de09d426882090296101420193c90802221c24c822907a609145538765048e277438f819f076620441c94247804a18c43a04245820e1cfc6da88f109a2052c1e98a1b020e0ca4437827509a20824012863105ba0e841e089c083f3041c0a8837903f20ca4437827513d107e64fa8150837b1cfc070c7f50ade1d7a06bc15106f20dbc08380d70d36038406c8a3f13da09d4194886e81c305441b780e112fd05d6a1b810681c305441b7837901ae041c194886f04ea25da06bc17501c2035408380250c62100420180d701b228b426883290379038606a89970d1225f40708984837b082425987c3276d05d651480d712fd05ae3ed938482a3280c1dd811d9116041e0a8811d02d6041c1be8244820f1014201816b27920b8408e81f9045605443f081bd020e05d44e98387048e2d842fd417582d617dc996831b023a)))) (q (q (ReplayFast.packedGroup 6 0x854103820f09f614846f98949053e3ce20f2c1010c6d04ae35486ee80af4ad402b41298c8e16fa08cc74d03c903fe01480830a4214a47b840578066015c14a808480bb18f45b2402980ba00a42979341069a003c27d80ff1cfe354c79640ffa68201740148527069a003c150885280bb01740c1811902e2003c02a802926820a8407f852502560ddc094821708760a6c743803d1d950a6e007802909f618f46c793d3116e54fc7454217801e00a427d8de11ba2372a095c02901fe149408c800f26820a8402e818302e204a40958e871bc218fc6c9843b10ae1c4c7af412b825203fc08c800f26820a8402e818302e200a427d863d1b1e4f4c45a8dcb10c610ec4428e8a825300a41a4864f2682098c38e87bd040e0fc412487cf0432129c17d8fa681ff003c0c1802909f616742f685eb02523a8414d8f711a0a363c01f80ff117e20ec09581c506923d62094c1192682003c150802909f618fc9e984131ee104660c1800f005213ec2ce85ed0bd60a6c796863d023234149a080ff0252126c73f4119805213ec0c1800f05363cb431e8119042e4f4c73f42178052143c79b810502530d2401484fb001e0a6c7968d8f117e20ec01f95591e51046600780a9853a4d0202ec05d030600a42f485eb0e5605040a38b5a80bb4d04007805d052e18fc01484fb1b26540442f80ff107202a4094883280bb01740148119042e104c6f0440f86a60d0c78642178052104c9a08263042e00241a68119001e16743e782190f7a081c1078f2d05420d241f881e31e9a39a417d81c517ba0f9404b8b54842f046414d8e868233085c01f80090231085e007863d005213ec203840f069a002424a883509aa085a41ac0290b3a14c472c8f1a89ab06ec01485e90bd615ac3958b5a892b0024007863d005213ec9b6440f8232045c007863d005213ec20788bf10763a84287885c823300a40c185271d410176014805d0012104c08c84951d0d04660078119056e00a402e81830a4e20d224ac871023300a4209805d0012003c27d8f2d1cfe252401a82af179a22fc5df88212a91017626a886b1cb2003c01484fb082601747968f070c7a4db202ec029082613544358e59006201e400784fb00ba20744108837117e3a8c08c405d856e00c4042849500b921ae0148f3710e2104c7b544d5801e4d04151802909f6104c26a94d91e59135600780792682015c01882a3010a205c43186bd0052104c26a857b10d63bec43882e51ddd21ae0148f3110e2104c7b144d5842a4d041318207022e062c2f582c316d504a626a8341025120ce01484fb09aa049c082883290bb3a64abd8e3a90a73a8441ac0290a5e00a427d93d51ee120a602a88528f9700fc10b45bf8d1e1e8435a45b39ec63bec777449b852e4f4a14dc413005104666ea8bd31e1900a62d9934104c6003c01482a10f96046414d834d29090a6e9a08119001e00a415087cb012e2e5208cc5b310ba17a42f68118805316cc42e85e90bda00a408cc7210aed00a614d8f2d2682003c24d81690052376415194d8805305a4007829b1e5a18f47428f370b664d04131849b10ba1e0c0c381831b1e00a445b81c5100a3ca43d083491e9203ec37081188b670a6c43d9341042a003c10c8207041e3ce415087cb0b66025c41445b38b7e16cc24d885d106a1ef42f482070bd621aa43dc219042a081c1078f711e7221c46f945b3893620d42f485eb0b6521de007934105420a8c6ec4829893620d45ac47cb893620d42f485eb10ed1f164148d6885371f3c42e8b070f8a0a6c24d8835043208543de85e9040e083c3e585eb0bde063c3af8f391f722ee4594886b86fa3eac60947c5822e21742ce87c50f7a0d2c05387a68537126c41a85e90bd610f49a0826310d60d34160829b10ef2f8463585a318d121ae21e8207042a16fc0c593208b7f1c8442e449b893613fc3e2885d0f7a16742df87a70696060a24dc7c510ba1ef42ce85bf0f4e3a1424d8f6b0a0621aa438c00f26820a7c5e9449b9d0a217424d87c50f7a16742df87a710d70d2c72f449b906a21ac742849b087a37c47d988711c5211c47cf848f086e3e2a438c5e90bd6070c07a8ad70b3e2b522dfc83510d63a1443885bf1ed611f42378e291f3e3ecc2478f8b000e10dc24d45bf90ba1e8474288711eaa20d43de8207041e140c72f83f10b7e17a42f58bb70b3e16b45fa487189fe029a42ec83510e2217461648718bd217ac01288710b3e169461c48718bd617a40128c350b5630ca435c86b0b4e17a42f585ef183216b46bc486b8bd217ac2f78c1b0b3e306242ec8350bd217ac42e8e31184d21762f485eb0b5e16a46c84853807a3c3a41ac8350bd2214c435885d0b4a0f34674485d90ba21ae42988350bd60f3442d48538bd633344298cd5079a20d2429c5e90b42333a41ac5eb106a214c42d886599aa1684666485b8b56167c671485390a617a42f685eb19ae33742638cce90a7214c2ce8207041e078c7248fb290a720d42ce8207041e078c08b85e910a6217442d8cce90bb17a42f58cdc90b717a42f785a51b062d2c25c8db9014e3aaa429c5ef10a6167c2d08d6d096e2cd2429c5eb0bde212c25b8b2490972cbc2d58b44906b1674103820f03c61f143de88350f4d0f1e0a383c680bb015c02e4845822e001a41ac117014d20ce0e28f548df3015c02c805c87bb) (ReplayFast.packedGroup 6 0xaa2f5c5750e9501ce0598073289d032e01f85b2810b080c0d3407180e22f4a039c0b3010a075403980ca82cf059c019405d8ed20172103c65d040d17a632b85b28b7f238449545b38c7a375a29ac63d1c1914be70186470ed114963b58032821b043401545238416084408a451f8cba4a42289caf315de0dc458044e5836a165a270c0c1005513563b7859284a754d412944cf9aa20dbc696449581ee00e47a1849489371b947ca4495807234ca095c6c102551156961846a881f1dbc2cc4409a09a44640e1909287fb06cc1fbc1af00550fc601792808703080c9e64357826204f428c417586520eec0ba432385a206cc9fb82f8863b16c417042a380e601bc019429f896a2b0214dc0472a310a56362925924be4a82121c71d08ad086e07592d084331d9c1d88556842f1cf42704007800e198210ac0070f650476003811c841f001c18e4207800e0c8a0edc00709c907660038ee4830f001c3844183800e50020bec0071fe504660039438820f001c0be40ff800e363206fc0070e15032e00386d88153001c36440a7800e502a034c00700d102160038b6e8107001c333405d800e1a6a02bc00724c1015600387d28067001c10d40298fae1e3a007c11f16bd0026003824b0f2e1e6435586670c6d001e05380070011003630884548013029c019800d0052020c05480571c0238b406f874d001e00249a080552482381202bc21709f6029c02e803307ee00340148083001e060c004863d03b211fc0658cdb021a03fc74780851d5a39ec75086ff0876015c74540ff967200ca065c0a7030600cc0078009001a086410a8207041e061c7508b0d055a3ce2054c0cb001e02a4019805d008201542f940a9806602a431e800e81534d04019805d014e002420488b51006085c747800d109e02a2065c0a71c023a34768803281533a2c21d8ea0814f003c0548033007e029ca29800e814f22dc402805d0066003c02a863d1c6901767dc802901060a54053874d001a003c02a843b1f1200cc9a08f35054236a49858e951252002445e805c814f00cc006800f0c7a00a404185e90bda037c72e829b02d214842bb40578cfe123c3e787bd0bde003c37480550dbe29d4426879511a6002c22a4033806600340538f2d001e4d041508f7108763d7c02b8e190052020c23f8f7f042e3d8c3e787bd0bde025c7b486e9091e1b7c63340a78066015c70c82171ec6003401480831e5a03fc7b8847f264210ec7bf874d1ebe003c9a0863b00aa0a847b4867524aa213a02bc05700663dc202bc033014e001c01b8056814f028c05085b280af00a4041880900663dac082800d08763d7c9a080631e5a003c150824307fa2004406885710d218cc442840f1d0d00ce0148083101200342f7843d087211ec294847908da003c9a08eab00aa090c7168007006e00cc7c68fe11f463ee4031867f0c761b7c051848f099e35aa019c00d00f214d47cf8fb31fae00c6427848f179e2312006c0331be6003401882a50066015c6f08b0d0019015e02b80330052020c28f847b264237144228b9480af00343a6800f268221dc31f8ddf020d00ce14f8117014e003401882ab053e00cc02b800f10e204647b44057801a00c4155829f006600a404181db068a121477d8b0d1dde3d347bf8e1901963c32019c029010614b4019847908da11ec1ab800f00ae015430d8eca853f00340148083053e11ec23c846d0a520a8c1abcfe11f4638b448f8fb88547081c10a818b001a4c84007934103061d34414429f806200341558b0d001a00c4729817100ad00360068ea1001a372c01880290106085410385ef0546045c0b8818b053e10dc23d846d1d1638147478b991d290a7e14f800e8547003471d800d1b9600c40148083022e001c702847b10e23a1a14fc02901063a1c31e8f1110123a6214dc02901063c4414ac8091f65085e01484750105046602a8029010637841578b9710b220146e7847f1efd036e42c88052b31021601480831d32144c71d4031840e08540188dd9001a39fc10c820f1e72021479681170232003a042c029010610dc23d800f1e5e3cd470980f502dd00c60068e7f1bb200a40418219042a17a42f68207041e392c79c8523006215dc0b48057801e4d0402b8b9680631d34019800f00aa0abc765400d801e00241a6811901fe00241a681190052020c40487cf0f7a085c0068f371e5a11ec23c8e131e6a1ba44828f48801b081c10a834d03160024006821705461be40188029010620240b88085102e218c629835301b60d0c78b40db801a0a8c00481710df200c4042881710c6314c1a9881d106e00a404185e90bd6041409180db037618ec2ee879f06863c9a06dc10507fa05c400682a30df200c412180550052020c3de85e9040e17ac0428817103a20844318801106e225c4958c530d7a036c09183810cea0d5c1b881bb03361d442ee8b670f460fc45d0421780120d3408c800d048601540148083101237646f08df1054211b41fe84791bd237bc6fe863b0dbe19fc339834312463b0c6ea4119840e08540c5800d00aa00a404188090bd217b401f863d042e0a546ec8df11be60a8428081190aed0a5601f8207042a062c02a85e90bda1be415182950aee1d349858929103e22f4042894902e2140479b429584320854103820f1e723f3c14f8e54842f003401480830432)) (q (ReplayFast.packedGroup 6 0x23c42c88cd128264d0c15282b30c620a4a284d38f261e14ea1b6c73f08110a161b682848343238421c82a9004e3abc0d092f10a11256648182151295068697881a0929702943b6830289a71d1c3a484d30dfd0db61b68c9106e62dda434c03b10d122ce01c803d208d00b632b802c90f7333c4598cd49097333c25d8cd08c634284280912c89d7188435a42a9855213aa234d25908d10aa631880a5004e0c0c72182a905ed18c639094f70496009c9aa931f10f61fdc72145438a862f6a275c2131de2009c2758d108c3b444c76f91a68553240c1ed884b291615f43338175055113ae01382131de2000c209935507ea13ac21f45439896314427e8c3e89d7148438e84a5a79e120a22acc1d15b212dc61b4423859212c21b5c6d105f50bbe10f811f0b621412167c7e3129506868e391b30cae0682154c027263e1874313862900121ad210ac0172649084e0138e42805b0aa4765402792060fd437686af0d621aa46aa8bd90c4a00b401384730426522ca82857d0d8e141c318926d0bde4fb41058203042202641b58017128e085407d82ce8513333c57b84b71981009e016862517b21bb46aa86a90d5e240c03c8213291615f414a85070c6249b4108836b01f6313c5b18adf1896310c0138c3c842700b40dbd26b00d302949f682fe805b1bb4481802d29160bbc034800325a101a6376842308e601ac04c8049002e2f64a7b8625051201543f98903005a522c177857d27da4eac9a19397036e084ca69843f08aa0a04252823f0a8601a222ad39708e61aa435783f5105e115427549518402077a039cdcd00e5003e10f800e80131acc004494b86fa3c72266c5a50999006e1fa801a88af0fd422b4703843e1c0a0bec2ef02f925163f1936a82db1f8c0b6438f80760e3a3c9d4ef0f2505963a481648d3b0fd434e48e78ef2239a414c7df105124ee11292768647038c191493982b2326249ac7e116d120be1fa882e9257025404783f50055020e131808284cb1594132489d8bca517a369c0350da51c560d78f3a8e07053c9ef4179845605e2205c3b11139102638a8702805b1bb4211847300d6026420b802d05121bc43f993ed27564d0c3588d5505fe228c17193910416080c0f082cf08120aa48df91ad22e6102c8384409a2364434889904d08120e3a275c4eb0aed084e1fa866926ca084c275882e9243497c789442380d6026420b848305121bc43f993ab0dda248421d84230a4252ccaa6492180d6026420b88e0923f32cc622830b15ed244e196834e920b0dfc58e4903802a4b32479d1171dbe46a2451c8a3250923c62e0848a91971c1c46548ed86ce1c543424845908a092c1b142138876084a360c2a9237d06868dd91c720da068488b4287850e1b02473c3310745238e81282b523952386001843e91a70cbc1d0478d8fba1e3449d46b78d5a1fb435b868916450c7e18f91a88e8b1d1402a48cf919e2e0227ec3b109f9233e5bb8b871fc62d42465c7050229115622a8636912b224c74b889488471484211929c86db0de41b68b72919302940964831875a20c2461c77300a922f63f68b070d6222e63e187a6916f04d40a1802a856f22dc15b9125055640b215bc2ad056e401a45bd1a322160abc80b48ad827a04c401548a7a4a232f41b68c9e914b445c8e382af2045228e4518cbd06f22e12451c37b06fe2dda142cc4116c60dbc61e4083850a020a44acce91702339c6678a3d17ed224e65c8cbd16ee32fc9398cb28863169466e442f885e10c437c4887836a165243fc20901821a12396c6470e5921ee39f820f0e4521de3ed938682cf15a49f3406980d2059a438c3cf06524efa435c01d086921a601f904090bb03043b581b3079d0a2636382888b67167c61a42978082196414b85b290af1874314872c817b02f40da846a8983123c26088cf2491214e32e802b00ae063a427c69300a921368a582b720150dae194836a85bb02ec16f82dd035e1b1c3b6484b877615f2422c6ff06cd20de37f93be906b38cc1e7439d81760e72419c0bb05bd20a63f087d71b71172609e85c890431d2439a43a98ef20ea240fc7a10c8e207610786b48197195c065481788be4962406c443088e104c2bb417d9b9a080c0be48099f9613c20bed2a10c4e05f23e9c20306ae496a3e7c6ff00a901be037828a8bdf00742f745078d8e0b8c17483e10fe61da402a426f81f209ba0fcc1f90a0e24423dec2e305d20a0496e882e8f67444c887848f22211e8e04b86bc8bdf004c2f7474596461d1431b479595a22c4c5988fe316691b0669086c11ac113be27484ef0aed150e2a180328f1f212c2cf85a116691df61158ab88ea31564224474b963e12d4598408781e6021a389cfe70aed1c2ea488ef48e134c3c24346ff8e8e1d0c31b46f98ede1bbe0da8598840f0b8c17482ef05a2081a36cc06105ed0bc6347863680bb0b8c17483e10d1e0bc402e435b959a2c5c1ad8b148d9733d47e246c9856a16ca360c37717411af6101821106ae062a34dc6cb0da227cc16f467f82fe0614019466787d60fb410194028cc3110c2a2844883cb0e9c3be81e48c6718cc83a40b18162034a319c0f701e640aa30dc64b084108161a6820480bb017435a45f384c60a1406f8361041e18da169c2d303cb077412f81e48bdf007c3b645ed88e2497a0f1c20b0406078a141c82f0506) (q (ReplayFast.packedGroup 6 0x25fe10584b1017925f632b8de692f71ea4258409f836a027a40bc02b0f52205a4bac2030d490ce634e833912e9252e5a18b3d15b6252c56249798a2a54b24bbc1c5038e41224bac51905e925ce5988b4b0b4a2cfa4b8d08501e640d23aac7e10ea925664ac84428da7002c369496f91ae1a0a4b6d3171d0218a4207496b8a824d924b4c20b0406077a4a3d2af051924d628c82f8853f0a7c5d784b917a11ea607287a88cd71eec33544b5896a2b3a482cd391a7e1cdc6d648fd8d3e15420b1c0c102c5229e0e090908e8b1ee43a24595835a165243fcc390b4a30ca1d0c1dd11ce0e84368896c90fb004ca3f47458f821f243a244a38906128c4a7486b807641523e6c45515ae12e460d469f8f821f243e687448b7f448c84a81c3209d14166658cb1075e32921c0c5bf0d3d005e00b80231de6098204fc76f0b3501a6161809f026215d4034409f813e01a409c8380813f01a41fa86ed0d5e1aa43c0809f0a0a0b0c03494eb032505fe26693fa813f0b0c03481310702513c0c2817f1dd6027c3dfc7bf0de10e061618380909f32e46738371193518ce31980f701f23fda3fecc7d06e231e23c0c6ff27710e06034838129d621f22c0c65d26350de600b8e6e82df122c0b7848486d30344067865c855305fc04fc1d9289d01a6034809f0ade112204fc2c3013e0da403483f50d5e1ff44a3858106f20aa21b9c3731d510f7e04e886a86d3141403487f9013e11fc30093ef157e1574221826b27550aa64a383df0ff20fd435886a90b020aa437f80df06521e041b485bb1b6d07260e48970813f027c03447fd87e601a646480688fd32d441b78be8852b0a5455a466f8cde2e023a9caeb15ca0ebc571466f99720dbc64d4295aaf22bca0dbcbf7159612dc5f74069836e01a416188a280d30b0c3fd92c5040649b403441b78586141414a81b68a0b315c16188a515bd0a5662b82c30dda1aa49c08477052a141430e466d956a2c0457e8ddd15dd182ea8f884f0be917b601d8e168b7f4a2c206458187ea251c354896e8a7f084443f450b95e62c041be8ab48a0b312c56f8445896e310a1bcc32d0d450bf67678b7a8557139c587428584422b02141c22f044a2ac212cc93d0ea509568d58b0d223107260e483791209072655c837b158905be22d85dc82af4664586910a82631124098816f02ae04c41f98e428327229c943416f82620fcc721809f8ff2027a053d339014e4c3a0abc47928a904c60b78191022e182c0e4869902ae04c41a58c4b18821fa4118872118a204e45ed83b30b5e23f42828c49068a1e4461f413d8d5214ba098c60b189e312c0e4869902de064408b813d17b604c41d58193188a24d49a9890f033a24dc61f831d0786314209ec7fd02dd04c63058c4f02ae310462589e7039205bc12a8191022e4bd45ed8141188a16b449a890f108e04f40989359187e040472182ff10fa0c8c14141938b0205ba0abc97507ea05bc11c819302ae072412a819125ea0fbc2e4825908921924237896884b316140e4c16f032204e412c816f03220a14376860b022e312c6268bdb15be4e7c487884703920fbc62841c9844a16bc0e48758850b05bca6f825884ab080c9c441eb85aa0bf20b7c28502de182c6258b63189a1f947218725188a08ac3908c511ff2244447c85ab09b24bb43fb8c3d17b61d7c10b814d023e1cbc623850b088a14fa0b7c96b050a07ac45192b7189e408c6268c410622471c337866d222e09540b78859100a25cc8dd8f5b1b9e497c23791c883d7182c6278b6305563aec6258175187e29847788bdb043231420b7c1eb02de455c78991b28557312c1428c4d15be12ec8dd42858bda1d343f981b125fe0464155897505090aae36a896b055616fa2f6c9751146408c8e382ff056a312c2f68ade92eb29845458ef10776182c6258bdb18a2086461f473b99ce1cec58048a5a60241aa1b9c373170a0dd45b9484d8dfe0da2155c8a5109a0ab41554973a22e46a44528b0c92e32acc574837d15c925be37f836492db082c17e496ba5e21122305c60b0891248649093648b8317044964969884203022f6d023089246ec07a84b720da17b4621473b896e3322305d2f114cd0aae155903a8baf104c2eb45bfa38e408c88b85bf0c151ce639d8739105d259e16484aa87ef0e8c1d282d107ed16ce01285ab0b6513ae31784ea8baf175c2454965a3ea47cc36f91e491e323c44b28b4b0972360a4b2c4b509762caa4b1cbf7033a32a2374c26b0dd1258638e863692bf12dc6584951841225424acd25f26c9255e0da859a85970a7c25d82ca9297131c3814903939a15da478cb4f1b7212dc6c343739d760dcc64f48c3807e4dca1dec1630aa210ec2aa42158aee183a013c8c3004e010c04c806700d6085448180432906252c1de80689187009c021809900ce01ac43e48b3905e1b0c335487d9c8649b417f431390fa0c4a425c647041e1e5c35a43d187a244f23e7c7a128891b063f888c28c63070c1c7459185660a948a0417782ee08ac4ab453b8d82444a14fcac3053e2aea270c84b15ed118e02088b285530f7c3e742938ed61382109d1e7210a070487541a188c6524202fd08b038243d2013c1a1087a017c023802712b1017e1098a6107e63bc4154802700f2017c6268b8319ca33b45fc80fb0fb624ec2458485121a112c47f93ad19be) (ReplayFast.packedGroup 6 0x245c0ba820317ce2faca7a86bf09622fba0c5c7db04564b5203fc07f06fe49ea072cbf7014a26fc0c581b7082e0394a15881706f2175a06fc21b17fa112c5fb80df0e922fa428d8bf103e2104c0c541f181be1d245f48acb08962fdc8778ddd17b5037e06f844b17ee0294133818b036e105c0728429178a07c2133cbed08962fdc565821b17fa1f6c11585ff061624445ed8305127e2f9c227826681bf112c5fb80a507b61fec02a80df031606dc20b80e525de117c0f8c0d30bad037e05283db0ff601543b0844b17ee2b2c0f88bdb1bba2fa494188eb01be09f441785b883e3112c5fb821b17fa1f6c11585ff121a23fc03f837f21de49ec5f481f10b12340426f84c50711162610d8bfd08962fdc1158bf10f8e42b21c4cbf529624e2a133c94517d1086e5658ef117da0c2c5ed898d04361c845fd421b8b12112c5fb8ef117da17f4488893f159602944df8389060a2fcc5f383e104ce1a9c35686b70e8a09e410d45899596112c5fb80a509762c1c5fc44c7860a2fb2225c0a507e64eac4c6442b8aba10a4316897509610a464c58bec843703fca0341f58e621d9426394c911ee23e4480891b03ea4e2a0bdc4290f761f242ae8b1081cb2fdc072817b03162fe425d8aca82f7116c5fa845d137e104c20b846d08e211bc5f8869d003e086c21b84b1292225fc9508acb09762fe4583927117fa1fec3b28bed0f3605ec1d588d317d5086e37d908a81cb2fdc92c84ab1596039425d8bf90316105c21b843901a626c20c5cbf7036e1b1410d8b51052215ac5f8818b0b3a167c4e68bf50d624d2c496418b8aea2fec2b08bf317ee15ac5f8942b0d8a2b2c11789bf0bf6243447f8b0717fa10ac92c861504060844072843b0b92062a215c44b08b62fd43b2858885230a44a1586c5137e112421f8097085210ac5ed859117f604f4387459197e6106c565822f137e17ec48888f9278e0c2c5f48bed0ff61ba435486af0b210a4636285d728ea520c224421b836e086c214829117e5086e36293ed17da2b2c10d8396852306dc36293ed17da2fdc565822f083604b45fd837d01f20a422ebc59d0d8a26fc2eb841588b6120ca2d86cd082a1dba2ebcbf52962167c35885d717e11aee35d8be690d3118c4344895a07a2e02076c7bb1171019e03380ec850b082c142489399ca3a4465d405f912652d402f4893a1a241dc0e191f087bb0f744e9487b912a224c4e6887a82a3054489a49d38aba10d24e8ccb51d2e335a321c023065e15f220fc41f197513763219355081d0ba6a9b8cbe84e7196413941eb82aa137206bc2e305d2035c0f587228fd73bd43f594f88e2b0cbc38a49cf814650f24e6c9cd0b5a16ac5fe49cd99d216c45fb48e799622fbc1d68ca48efb498c3be477b8f821edc4254593a9a64c3c16f877b0b251df647386368e9752c43a541bf837e1df24e5c1bf1396089c58c47a998a216bc6254285842204543d4421f843e0a124e5c1bf0efa2e8230cc7db0bfd067e0cf8cdc85070a0c30c49c9996e0c14642493399d224cc581420d814a08347d349c784ea51a24e2cb011cea33aa2e5c42912cd09b62e5856504da3e9a3bec22f0ef9270617d80e71381270e5778b01156a3f1457e406fa72201bc17b49c187ee1b624decc21187212dc56e495f92be32e24ddcaf115fa2bcc0bd8b0293732bec57e85a1160526de6468be718f613f4643442d8026007c21649b5971a2e6a41bc21112e5164641b87808a77164429d408982c602224d5c083051914fe39f853e8aab26542aa498f84f20af2335c7b90cd525c64bc8114913b263c4b848378be620da43fd3ab0aba09aa157d00121aa0abc84a485d840608441ab818e8d83110c7898068835325a40d446758c7e377c33a429383ce3ff409a82928d37093434d44cf9356133a18bc29d062d0dae1fa836a87730fd41dc444f87ea113a074c0e9285d0aae2e182aa85e70f6c36041eb81c607aa0bec20b02f9093e34882f2821b093c08642f1849a0bc2259c1530965007600e885c8cf3178c33c469b8d363af2169c2d303c917ce12785f284870fd412146c987ae22722d9c0350d91049609285b310fd26ce19883f68f8b009c098474b99d233742d48bf6892f125c16144c989921f143a5469d885a205a310c69d0c424c5a4d6ccbf1cae33b24d5c37d1a3510b6216897a82bf0fb40af83ea9353259c2568c650f51269e1f683eb0f76539a088c8df0221269614185fa9347120c21b84aa93433234581830919d91f369028b0d227d058e104821102c512d617c8fa688ab11543e684bb0969267e4c981c7038a410a25ac455096a1f324cec2fb0db2082c98c499b993a0c446484999902e10d23e2c4bb0f89094e01c8252932f4d54275801a932b10ec162471997ce1c645fc421397ce0c245fc40218042084a4c9d0b52342070c832498f81f203dc7fd41098212155229fc53f06cd26365f68bf913170c4456541ed8d1e07b49f84989814a0bdc7d3498795fa33941888cb8850708ac14142f385e64a824c2c27511d5260e28c86d105f11a7e3dc869e9303009c5334499811e09ec0b0849892ef10f4162415982b225ce37f874e8d9b10ac36684aa835306a406044958c7e12524b6c2c924b11e3e3c78037007a41523c7d09b00724122010c97700411a7674081ad12d90ea63c7897285eb1a7417a820b0751))))) (q (q (q (ReplayFast.packedGroup 6 0x212a03bd3b1040207fc10e85d112821fbc9a785cd0be615742b786b30d1e093403b84dd26ea04a42be802309e64ecc5be930f0d1e0b6c92f826912821fbc0e48b5311ce029c25c80210155029e9d9857d0046005434782db049a029c186871b073e1b4428841c985b609340ed863307f225cc0e441db8c660934053871b0c6e076c39786f51295029e1ad8ab880ef4ec40ff87ef0d66546c03b846f0886001c17880a70e222d72053c6b32a361fbc03b846f0886001c23b80bf276207fc2e885b509460f0c05340778ba225047d385f30ba20f742418437082e4ec410182011282093416885ff005601dc13b8e428bff4ec40ff85fe87bb4ecca4780b31d8a2afc92f83dd088517cea7885f28bff008c3218b5d0af917ce95384208baf09a497145c9933e264c83781c1218116f603f89cd19aa16bc66745b98b72450431e91288b7318fc32292068b23078c23f89688b1351a4334949089bb17d498784dd090d15b626488f10b5616941d48d79097236ba017c63d0ad90036051802f01ea0034769456d8da638fa28dc2b90c36007c28bcef11f4d14464c1879304f20bc209dc13b0d9d1436010807e8a133bd4059848289df1d942d0887689d3082c10181e089cf4a0c2f988ea884b079c03f400d9182200c02c848f001a1092271d36506c90f86161813082c305841b14389806a0e221edc4e307c20f6c7d344e38fa21efa218c85b086233a226fc7f926fd077e2fa883303bd131e11985750272063c263949885d711b417544c787ea0da2225c3f501521d72127c4ab049e12b2215c1ab04660f0428b847529310b06160813087a70f5c1e98c90875b0ff498843a1844a16bc2de439f95c62b943a983ad27662b221cec2030422063a154c511262d06160c282a881b718fc06d8d92825f04bc1bc43978ffa33821c0c64107010e26370863b0b6618441c0433d8c7619cc9ed929286731fc43f68e42866704447e342f589d64d5432382f0800b1d9c1d8800485d712ac92c8439086e4eea148c845051601a20f8c5f5073a07820f5c0391daa36520dbc2c50261069e0f3805f00fd05ee0bd842a833f033c3424179814a1c3c7d3401f803e029436c401f8c96007c023805302f20cf41e180690c360bd20bcc01f00a6011c32583f500d20d0c1d084210e361b444ce401f8c960fd400f86d10e3607c200fc64b06721a3c95e83f507c21e4c17d81af0c8608445ae89730c36007c1d5834707820e7c1dd81150a0e05e4417818709d21fe40d382c282f31e4c32583390c8606bc17d8211257a007c1a38115098a2d7430d868f073e141c1dd83c107560fd44b9820305a251a404293ab058601e4378866b083610e40db894f05d6167428684e303d601fc1fc819f119e05e44e841b78756139c0d3c09707f221ea0cfcce91972213c0cf401f8c960ce43c981af16ba186c00f83f517b20fda042c64b07ea4e0402681a7036e09a434780b30eea0f0c13394a908fe1a6c042426784ee09e44d98636834f01349c0864b07ea07c45ce81a708fa52a423f9435286e021415c827704f21dac015882f026a0ccc4f9826905f2084435e811509de1122042c6d90f260bec1e08084834f192c0f88b9d009a265c23f82030a3252a41a481a683e31b1c46c41b788fe02940268b9d05f224d4a548203079a069a072c29b0261037e131946880ff01fc055c0ab17ee0fcc4c6407f80fe2d4405592a517ed02ae56585f10156039425d8bf8815701fc5a88acb01562fe406f8be729d6131a06fc0ab17f201fc5a880df29d62fb206fc1f1159608bc06f8bfd0c32243c49b8911127e02ac5fc83e117d206dc4a28bfa836f2ff43ed85f1014a1c3c34c873900fe2d443f98bfd014a01543af87610ada06dc3c541f183e22fb403f8b51159602ac5fc830b17b60e5c13a865b0c561f4c10dc0910a3107c603f8b51015653ac5fc40df81be07c207fc6a70d5a25ca06fc07f16a202ac5fc94eb17da17f448c88b1122222443f68acb045e02944df830517ce1c845fd86eb0d4e1ab406f900d075603fc34f86ff17e62fa4a3294cf0636098c4ce40ff87c21fb402a80ff0d1209e4a0340df86e2113c5f440ab80fe2d4456580ab0622037a0f8c07f16a22b2c5ed830b01bf0fbc5f640ab83e22fa403f8b5115961b540558bf30e92393c72882128157037c5fd87310daa02ac0f88be917fa2b2c1178faf121a1f942f0829102ea245c1c48bea83e32ff406f8bfb00fe2d44565822f1f5e244449f826706ea2f6c41e8bf1043607c21c4c6bb29e9099e03f8b51159608bc06688070ce22fc441e8bda84370eac565822f215a25143b38bed07762faa0f8c07f16a22514a6f8bec81bf01fc5a8857f052101fe05281f104ce2fec03f873f28860e2203fc07f17f22b2c5f480df06222fb206fc14d03e2099c5fd844b17ee01fc5fc8acb0976086c5fe87db045617840b480a50fee085c5f987371f5e50b4488890d083622441c492c704060bec13194cf1cf2037c5f594ad17dd0e2603f871884cf112c5fb807f17f22b2c25d81f104ce37745f4426783e201fc5fc8acb06222fb448b821283e302ac03fc0a500fe04b45fd41b7939a2fc206fc9c70a121fa473c8bec80ff112c0728acb17ee086c5fe87db0456178405280df17e6053c39885ff1222243447c8fc1083601fc5ed818b06fa0ddc5f68be918ea) (ReplayFast.packedGroup 6 0x17fa0bdc0110c063adc23e8471118a151c228853c800f191c3cc86ab000e18da008c01102f63b7c2a9417b8be6153c008803b0bc617840e0854702f617e42818459082105ee29581c10a8e180c0e3853702f614e428a80110e0a101c2a0954b0909071e2a7801100760b320e0c6030022153c2f185e10c7a07042fc8503038610cc6c241c1802218f42a78473119a14f20bdc54f0022140426b88e91016234448388bb180e151c2f185e108a614f423994710bf1056e26e88d9023a344204fc79f0a4204743964011838e153c311818d0022027c2fc81c30c9a179c2f185e50bc2105c0ad8c1b13b630cc618845b085e511a0adc4130bf219342f385e5273a169ca96853909fe30540bd8c22813f11b429e845311aa218423c8547031a179c2f0815b013e306c0e0938307fe0d242a9409f88da193404f8429095653741fa87050591027e23680e90d9a105c294864d031a178c2f285e11b16367c6188a8f013e047c3828bc305920baa0adc5290bc617942d385bb02b605ec6c48c2f023e2f042b8852a82b71ec42f385e303ee07bc3d585e51832359c1328d6f023e07045d683ff02b608ec2334011802219342f385e30bca178423685c70ba6105c54b8d791b3e52244d440118376153c0c6803703ce0d241a083c10aa6163412081030c0e145c23788d50a7a0fec05180110c2610f429546078a9e151c2439383261e217cac08562838f153c0e385b78c4610dc29541c78a6e188c3018eb7118e231448488d10a2e114c2a3853d08da17e40e3834b07fd071e2f185e1038e1e242db445191a21142166c2cd25c9145e23784530a79116645d81c329490b369518eb6815b11dc2b1853d08b202b434388d510ea0b3417185168bff154c2f9c34d03190f1622892470789177e31d805324fd096e5638f2303cd086e01e927504b5022e1fa80910116086a276c02b09da13922e6c95f15e5169e1fa85a70eb62c1a2d3d3a70b9a169c9d845cd8b9a1e849d985d107864c3c20b86f3090d17362e887ef0b9a177c3d387710eea17d438445df8ba21fbc03b843d0c0117362e893a70fde181c2d3c203096b029425a4567a17242f400690ba85d309e4174452580fe088c1108af287b71b14496424d87b60932225c3db089514461ed881c89bb0f6c3bd44a387b6207a24dc3db0cfd0a8e1ed82a2800f0f6c003411d87b60472107c3db041d07661ed81d8830f0f6c0c3418387b6060a226c3db1131041e1ed810681530f6c054405787b6015a02ac3db00a900ce1ed8032883b077406780d11c861abc3548069088601d43349239066e18da0d5c1ab0101049688b91c92376126c8db4025824a34740128d970b5e364218bc5af044a30ac96581cc85d34fd41b5400987b60022157c2b9003d0a761858b0283af08a40eb429b80fe20c417442998636369a12bc37d2019093e38d87290c6d086e1ed82330a4904ee2b5813a83230f6c0c8809110a504ce11d813283130bec315821a8303020c1614123a67216243d740fb8dda1152029c28f00a60a6c07d405380a6048c808829918ad048e1598c5680a70ac462b4017a9221ebc1274001a1aa433400b9095000240045cb801700020abc22690d72002425436f8859100a373c308825680030004863843d21a1005e86a90cd0246005c852829d089a435c370863b0002431c0298e0b1246249c929886312620c5c69790ab2196029498787af0f2610e419784a28247113437690d70dc2048a00bc44d0dda435c37080170247568c8004017800210748634001889a435c26e90010002435486686df002e41140c082b901ee048c15990b48303060486a4017a1aa005c0c0c8512129005e1ed84dd2002000403581dd00864cc485a8511030206240ec802b087643242b0856b0572113486b90cd21aa1c5400b90ab0d020accac6451189ba400400082b9080e238214bc6df052d000622690d721aa1b84852829d0c8200048558e0b124609c69298863062d000686a90a50cb2113486b86e1053a1904705853506a2248c49390450002218c49882712a2e0b8c279c67b14fd137622690d707124352226d0cd089a11fc2398479208a432c863803b01ee028c063882d117e4b8486a444d889a434c86684dd200210e486480a508fa11bc82290cb095603dc2ef44dd81f211f4209846f03ce01fc57b85a70b5a16c457d8afd168e2c0a226d0cd218e42d4226909509ba40046aa90d5051e0ae400f86e7214a19641aa82e50a6a42aca47904489bb433407c90b50562029486390d50c7a1b9c6e98aff02d24fb4096850a899f133c4da8bb287031a041c043f1981e103431e911a810f021c41383f082471bb457340c5886e14da008c83b105a048c008807b018912ce25981c5038641e2259c8a723ed10ae340842a89474c3c3d787910e1510ae372838087ef1a542fa842b14090f7642e82fa80b318a496e828a801b0164006438782e251da0b5c38702d50eb60ee83ac830b0f6c0c243c58c824a520acc3c502b102ae2d580aa87b3101c43441af835e234a0dfc9cb0be206fa10fc225043d0e7e25994ce803b005400e435b83ba26ca186c7db0cf10b9e0ee83f6849b1b143f9818283b741345869066839306743ec83d909fa2d9c37282e7113d05ae39f873481fb030c07e41338ace04ca055c22b02d5029e1bc894e80ef1fbca8d80770f82)) (q (ReplayFast.packedGroup 6 0x51619693bf250604d4013880c800720bc35786a9014a52440d09463271e03ac92f9237274250ac001833505a211bc239847708920a449df88ed26020824100820515be2c0c57e8145295e238a14eca691c850a6645192dd03250a0e0f78fe318a20a0c14e42939192390a116ce4305fe029426f812d16421bb411688a3004e46fc80f82b524fa2b7c23283ab114a11f420e422d9c861bb417f8293045a3554978926f003d08b672180a5025a064c17f8b2109be187429d841318822b7c6288c4f187a312c48f822d100d0a4e72186ed0d5e1aa417f84050f7a1e02141cfe303dd089e15382b1212507d60d9828f0afe26020d9c7f706920fb20d4c29b0366040431b82d727fd05866648b7906fa32c20aec22d044e2dda0a1c113125504d694184350cca138a00ec01d119246041fc4121896e133a00ec0a5119207d41fa8033003a051c09a814306960d1442b8d192506058410288b70dda191c42280cf102e048491a401d8dda06a41e081f5089e4fc4323829306820a0c162918107ea00cc3548845042205745638473003a24aa149c1f505060b141fa8043019e189439a41a983ea0a0c15e82c507ea0d3c1b081a90086033c39a41a9850607d415e891304fa0fd40d493cf0dd906a60fa8283069e0ca422788c9006606a416d88151a3106a6141834f065607d416281a912550a0e14194e50e8e1d0c417428383ea0d0c12e834906ce23b4067895084f71d8c00d41f5919207d2102d3ab0aed07d68c088a283db053c7f5416184f605820f5c097040a0b120f1c1ff11dd07562098d10835b4d9403a84ec833f037c577410587ea205a057cb0115de037c57e40a98a4e0de466d408b814607ac932860d2b1d01569088b0d2291013e0458c98806700cc0d6404b820a086a019c3cb009e1e7c3d08033069a079c042879914d23e9a019c1ed009e1e843cf80330d16191c1fa82990d5625ca019c055009e02a40f683f503aa074c0258033033e0a62054c055009e1e843cf83f50416080c0f180af026a02a416241ed809e1e843cf83f503da038c07388b703c507b602a81f5009e191c1fa828305f1015602787a10f3e3ff40f680550f920be41fa804f0f3e1e8432381e7246a07b41a28143053221141b1868d04f60a4a14cc7970f3209a615e82c500d626aa02ac71b009e1e5c3cc8055041e191c1fa86370cc60af20f6c04f0f421e7c0f38345009e191c3d087970f320fd499681ed04d20154141c71b0da109a634786470f921c0417482f083eb013c323948f04d24cb4383898f05e1013e395804e802300440fa427180224b5a132c01129e90906008944a83fb00440fe41ab802220420c6c0110f690496008891c81a3004442a404f84ca52e42ed83f5079a5044138804f157a06342ed83cd282236d413294432a121ca41fa868b0e9e1dc434b80b501a21cd2027c7210796090409293b3009e09c42ed83cd282209940d5834d03c63e9ca1382f883570fe41fa81ab03aa074c09a80cf116e02a415182ba83571a2c1a7951311e615542bb412584e21dd49969417065e06ac059892b0589013e138804f07ea176c1e69411019e1cd4238872104ca09041e593b307f204941a681e324b204442498c61193a2e0c6ee8ce4824b1c84138804f07ea176c1e69411019e1cd41e5824107f211c41478977024909c62ed83cd28221c84132824107ea0f2c9d9888103ce48d41a2813502860d9c1fc848b12ee1a7408891ba84cb0f344ae4241879a176c38f410d821a23b20f0c23303c22b1c105808b266507de2cf8afa83df2bf41858c4a835b0f2c7218b2105fd063606788b682db0abc6aa40df8fc22ad4115814d06ee037c0b68911031a2c0c1e5807f25821cac57b418d8bf616743998dc11276168457b807f15f606b41e3416d8e660ddc0a687e11082224449f94a706ba1d5c03c826305862b7a06fcaf3031a2bcc0b68b03122217f49eb80de82db05b457d85a1038f4d7c488818d927e25120b6c37704561ccc6e08af702da1ccc1bb822b0efe2bc41d786f482db3f8c03f85c3035a165c5a484c502da2be20bdcaef0e662ad41bb874d045602942f8866d031a2bcc06f817b0de201fc3db87ed1606370457b81c70b3a168457d81ad0b2e0ee41558b49027e24ac2098497058625ac40641c786ee3a5c9af8401075624445788a3511220a620c6c733156a0ddc11583d7014a17c47788b031b822bdc0c687b70ff62bfc08886dd0b820c3457d418da58a29a411a8aff00fe1b9c2d7828282f70ddc0528af31fc62c0c58380df8be22bfc7d3811101be1b2a062d0870dc24222056c50f2af900460bd85370b6e02b4008855318da180a056c6130a5605ec21d85368023004429580c50c45004629580ad02f60044301834d03de148429b818d038e14e438285412a9614f40fb847f0a8d07be056834d0c060d242c583ff0bf2063431e81710a0607143e540ad8c06184c056817b0bee0ae40018536815b07bc0088477010a11fc1a485e70bc202b47d38941134e3312056c6a900220294042948f0c9e0d242f080ad15164eac92540ad802202b435a41ef84c600441a481ef01660d0c2a381f70a7a4c3c3d786950f2251a423541f78dc20f120f7c5630a8e18f413886e10951071e280938d129103160bd80c483831474801417b82f6188c301863d1d6e200c45a8c0f0722) (q (ReplayFast.packedGroup 6 0x47c0f9808d05da1bbc9bc41fb83621c3ca4f874d03ba079c24381fb040a12c4216897b082a11741058211073a02643b488cb051e2ccc31b80250ca647dc33a9122840b079c00084550992047c4c985bf096607cc15680971eb507ee8f4911f23b207d43c78f9683f310e421e81b108da12ac23c870f1bfe209466341f788aa474426441f5a3d2447c156919e830747948ed91f32b1a47d2092c8dd024903fe3d0944503ed01960c1800880a7034444e81fa8087110c4ac8e3c802f46ec8e380172352010c8e486df00ca455c14b911700a60d341a8803f005d019600181f500ca408a021c1f52046010c0018065857203fa021c003057a010c8e391bb03ea408c15781f9291e1b9c1c68c888087005c8d491c703ea408c40786d500ca41b40218205222e098415c82af051e455ca47838d06a90816128800301ff005c147831e80cb4a6c0324017802e01948dd86ed01ee081200bd1bb01fe005c088420588fa41b200bc1f5204610e400b9171292246cc10482052391082603291c723761b7c3408c890602563207fc1f5204610e40ca80ff03ef52447d340ffa376471c08c91c90dbe07d481184392366331c20994f126de123c6688ced00fe46dc2d881f680cb082403291a9238e46ec05286e715fe4fb43788bd90ff21fb457e846f01fe2c0c03f8479238a4ebc2d08afa80cb0194104d1bb238e472436f86ed15fd01968e391bb03ea408c03291171aaa05b415c828f22ae1b9c32c8aff15da14d4354838d14fe41b2032c04104a2471c03283f0840b11f40fcd06d237603dcac591c683ef11b48e241f5a37607d48e486ed00e107d60fa915700f246ec0fc906d01ea11240fb844683f726ec57b41f788de01d433481190496203c57e8417082611e457b91c50df207da0fcc0790b0907d6131807907c107ce165829e83df0294a3a811083570a6c0d4877d129a0ff416c41459f0a322a003c4dd0f32060c003412b812e000a08cc64707ea53c408c86252756515430487f9278604ac3af86c308f225e410088fd0c1d0466a78811907e6191c2108988823353c40a280e50572111c2248075023211e49ce81d4828b191c1f981b700d6046421084eb028a1fd4136872c828b0f9c346864711b2180435285110c7211e41018d1108d210fa08cc64707ea18949d586090ff2137c10786a31cee0804383884481ff32bc57940d18862219466740cd8d7a0bea038c6e52b4500d62bf8026805f42f4066802f0dce430a017c0351ffe00bc862840700060a3c5869093057205148614035805e43141c490c2805f00d4854802f20860344a478fff010a089c08c4035806a424c03890c501a23ffc1138b0c80e300d48498041070100d601a8fff218603448628407097a051201ac03500e210ac8624071805e410c07c84772176130485c90c3005e410c23f90c10c9602149c0847701f201e40268249080e16cc03882c30ca6123403a8e3d0df24d94224855d0ab2198457f80ff075106861478002805f430c01780d103424312017cfff01ea0ad401741a18d321bb47074145a16e1b7c8518659028a410c0298534828b428c32c90b70dbe014c2ef8355124e0b8c1728931215213cca8b40d181a2033606690b681a3000c14780d102332c3484940df8ac217aa068c28f218618f40b682b92146196485e86e70a6a19cc821892308ee523c92990bb165a42a2066c0cd1ffe10f485f406f851e01ba066c0cd0dda430cad290bc819b430c15a847d08de410c2b38437217d016e497848f07262312001c00300b607d40668eb518950336001805b03ea1fdc0a286d5014a033461e92c70942222c08c830315be080c11a831b07560e6c17c84bb00fe30fc1638394819b000c02d81f50afe2d8c0a6800300b607d4778888b0eb20f54001805b03ea31442bf8b63045605143f285f125da01fc49d819d0f520ec456f890d03f603bc0d5405b819a2b7c02d8c4b045e051436a8bcb0fbe0c0c00180a5273e243444d80df1de205d45308c51187e150c03f83d50ece0ec40f986db033a090439780d081bf05140668adf00b6312c9cf8911127e1b545e58c3d0e66037c1b9924281bf05140668adf00b6312c9cf890d0daa2f2c3ef800307de537c5308c51077630fc2a186db04c903360a286d51796016c001830f15fa19c4187819315de0dd406f80cd07de250c5308b03122a24ec03f41939de205d45308b0315e2086403f414580de000c5368c4c80df000c03783bb000607d40a28ceb25d6064c64e94df288a4c34676807f19ca08943f081f91705064e001817500df01bc03f8a61000501be05281bb00de05141818b9d2952520c02d830328c60cca037c06f028b29b4001406f995601bc5c1814527c6000a0a2c003047233949628339043233b2037caff000607d45e5816906fe009c452405b87e6000e72186ed1c860bfc59080030c520a4c037805b08261cb2037c0f11c85016e17f8589052608b42e681ef0462016c56f8b031602014c1bd828124722bbc21f80df100e15ac48f405b86161112001c0a51c86016c17f827f05260a7400187b90ff220bc92f814480b7390c11682ff09be068441780a500de1a3c38682df0b9a0a4c0c98b2113e60a0c03f40039c860a743fc822d05fe0a4c3dc8339105e0a640018405014a11dc2378473040a1c34037894f00b6164a102c0a504fe) (ReplayFast.packedGroup 6 0x5ce392802999a205f401481af0fee222c963857f25da0eac57f821d170601fc10b8cd9029e03e60b980f301f247ac9334173823e13440b980f7107e211c93341af805206ac5c180a5000600a465d813b06de327439f81a9a8863e9a014c029031632ec0d48aff19a233ac0be8b83045617ec4888841000606bc0a9c153193906be6688ceb02fa2e0c11585fb0052062c65d8a6102ea3bc403f8cab27fa33b20d4ccd129be4ba457f83ab0fe208bc67690ad0ece06a2014cceb19a2000c01483e302760df41b88b83193a025c35e820c805305f457f822f0bf6243c49b8911112223e442082e300de000c65d8315122e21e464e8863110600a45c1815384de3772014c73300de000c04b94df04724ba471383ab0fe23364676841902a64f1c01484cb1b921bf41af41a9877632aa09dc5f103520f8c09d807f0b46337c0c581af02fa33442ce8893002e069c0e2855929a6285c154802e83170f8c7d3413b82fa33440198ced0b42337c0198ced0be2000c7d3813b035e062c6758569002d062e5c1818b1d62005a0d7d3a5022105f62d685ab02fa01fa0d5c1eb000506a61f18e9700060eac0d381a9193a222413a8fa683533a5c9af8911127e069c1f181a9170606ac4a28cea8357131c390841e83534d7c4888841002e224400181d7038e01e467582c304c6533c2af8cd8834f0f8c5a98cab00660ebc676417d806633b20abc83d0005041697886c081fb40e401340ed81aa03f44b440d38c4e0f7a058c3f512e60594100815927e615da039c365065a22ca033c6210b29016e22f8484809f467c80b919d22da468c02d919a809b029402680c30dda4fb45ec86f1010a1f543fc87ed291e013c1bc8abf01a602c441a847f020a0e9c09f829b249601fc3a591e702ee52f457d404f8dda4e041fa8625009a0d340528085019e1cd423f847701da0da42c08073009e019c21d861481db1bc43fc93ed249604b46708bd9275e1fb400e8cfb02f6005c4e4815702ee185471e80ec82ef492c25b8c7f0b99055e8de8ddd0b42328202fc0c300bd01963cc8064820b1b14082403787b200da0a0c22904ad04de1258266825f18f46f540118b4a0042090c1f103bd043e3bc835a820f2adc090828680af0d2c02b40e78e9604443e64057869a039c08380030572149c02b87cf11163442083c0031516041c15c8056820f000c1a682bc81cf0af400140d189d64d54252409f8f3e13ac26e809e816715bc08c40ab8aba046204dc0b31d8901ce067851f0466074c097844a80af01cc0018009058a01e415e806b00ae1f543dc87b70fda1fcc3fc80ab012e492c6708eb3022e077467d809b00fe007445b81770b3a04fc068409b8136504a055d24b19c2014408b81dd0282051c67d807f0136005c0bb85211d9213943a5409b87f20df45d18ca3043232fa039ca690011015e0018009014a01440ee844f069a015c28c80eb06ae038c3b18137021e0b149d582bd0d62263c0be81af053600c437887b90fe60ef410a4057869a000c16281dd000600241a680a505f20bec13b8107275601cc49588b7047e015a039c6470646029417c80bf000600241a682fb03ba09dc08386b104f21a3c039844f0e460fe40ee80030046026c052828f00a204140558147082606a40ab40ab80060a3c02881490376005c21e899502ae076c28282530f650026004935509d63e9c0ee80ab0c8e09ea055c00926aa13ac4d68fa700060294028869903ba01fc29283450c8e137422b82f10c6e0e8c06a851901ce0d5ca2081ab026e02341e980c926ea1cb40a685b1023a0b844a9891503fa0464055896280133e9c052805103ba0d1438d879700122702083c8ad0176041c1624051808a0144162800280831f0419f83668073069c020803920f9069e435912883071c14404403788c6414401b9096827b4014095cedf203103ee2af843481db10ec16140c993362bba046ceb91705022e3f187df1975017e08b859d0386109202cc1e70a1900c62098031069a00c402c846f08f211f421c843d009204640ee805f0256400c43e91f123be20948f688870b7a15ec35880ff1985017e0dd801723e641dc8ef8825224200e4156808a80b310e421e91f3002e0acc8f991f523ca476c31d8d07124e24c469791df12522394415896508e241dc0c186a101ee19f40648557098500c621c843d006211f4238801723ca476c8f991f523be0accac94031887a00c423c81a6806302343288439087a47948ed91f520ee016423691df00622ffc8ad4059a3e647d44b291db23ca005c0ee81e7090e017c076915b00d60ae49989423073a016421180fa81db18ec32b82a100c6382c19e892322ea200c431842712163724299848d05c61faa04cc09725e1023621c843d011a11e423d801723e644841568b92811b10f421c8049011a19341da81dd027a07cc237847101da12c4216839d01320a3c5c941f392ce12b43828707050904f6024808d087a04f421c800123ca19341da85a7040a11f4a0881f3006607da0f9c64d076a07741a784f709ea1dcc09f8f04827b193445e83b4811b000421c843d03ba1d340d881f9293e07cc046847d08de12ac09e8204811b10e4000874d03e610f40fc949f0092193497f81b10e1e07ec23884ab011a00cc9d7856d23e107ce8f4911f23b207d401e8f96811b07740fb84550992)))) (q (q (ReplayFast.packedGroup 6 0x2984019935509d605549049207000a092c001828f1f4e0b8c09493cf069245e48fe9129124a4b7c4c84005a2be01848bc82e5014a0bdc001815524120af412f91a7051e2bb404080151f4e0fcc7788a612012268435a807f045e16bc9fc868d000a24348fe88d710da1a0c4394081814a4fb4312812d028a4ee41cb40618006055490482bd04ba0b0c05280610d1e146c5ec82dd0101055e06191a7002a0d347d380d107e63bc45308b712012268403f94df062e0eec63d41558d32481c376802a828f0a144b64099813202943288bff25e210e421e814702aa33ec7d386ed025a1894670801700e6548a0aac65117fe10f400f81538dda3abc00a4147814a4fb400a81b3028e007c7574147814a4fb41f9813b06860c920a0c13903c104ee00a9009138a05ec25d830916e2377463c4133841a0fe207ec7730a99039e317845d0b95034e05a94a881a340c40b890d88183030475a8cce81832bdc00a84bb25da01fc44583c90776329c66a93fd1855024e39983770ea901169f6937f1ced01060cf8b00803301041f5834b003100d6a468cad19de0014673401994c23bc402092c50ff61fdc1fa803507ce34440ea80190a6210fc068948303b215240694041808201141a5888a808b3bc41008203047201041a5834d0f8a0fb454587b926aa13ac0ea8457068a0af41b38946808308e43e28035046a080c0ff821d1de20fd40ca86990082104c00c85310c8e1c14022935511b210844cb93cf081e039c1a482b90686079444583ed08061f5404987c5012a0fd4495869d0182030c0888015134201fc3a5866d12aa0742073c3f5008208e43e280350826006429887051de2191c0229355279e07fc2078203132e236404a808f051e08d40ca82bd128e03f43dc840900461a7407340fd87ea010411c87c5006a104c00c86470a621c140228ef1057a080c4cb9355128e4f3c0ff840f11b208d427384f901270de424140458ff6129a020c2390f8a080c1008ef107ea191c0208a8b0ff6129c5ec937f06923f4c13440418c8e344426e899711161fdc26c834904d100d62248ef10082104c6888035151501064458035869206da00cc79f003200d401381e3073a53ac11c818f0126113496281550f76010201ac035258a080c02240358f3e1fec9aa87bb012a023c00c8473006a0fd421f80fd0c1e26644d3925904160844323834112e103f63fd87b9012a11cc01a879f08fe0bd41fa81630aa2191c4bc40458f3e0fb402280a527da13ac9aa860f09461f043a48132808b0fb4239928d24b21f2425140358fee00d4962808f040610fc3af81b108d10066296801880834d541fa869d0c1d0066239879f00320d2ca6f4019832a29842ee887d16fa006402283ed258a0d1c1dd80fd03fe0804101857d0276166c3e1804127da0be49aa8c9282771e140db404594c2006443e81950bba1edc0228051200501164ab8045089104ce1a4845704d103167dd80f30189048630f862f0d1a259a08dc0151f4e3bc453083bb07e6268403f89b7201200140d2410d9322345c39390de81fb4c9c09840e38ece09c2048c7b901f900ae3708014805308043a74015802a00a467283f3022e33ac65d809117060df40a0802a8123000c052820d1f4e038c3e98275012218ac3b6402b99a200a4672801500060fcc65d811719d60fd45c1837d023601fc2ea811f19da00bc5be887d00a2400c086802b10421cbc085812119b1046e08b8ceb0052339400a800307e632ec1be8229014a046c42181a70dea1cbc0d4411b8052339400a800307e602943e081a8822f00a467281bd002b32740148ce5000602941fa83f31976046c03f822302762e0c11d8fa7002a0dc46758c590ae60f7442e859d04ee09e425a824519da045c0c882d50e45045e16383f5022e22b420582d1195500560148ce507e604ec7d38aff1706046c03f801519a2051c09985d10052339408d83f302762bfc7d3807f170600546688147266a04ce08b807f005233941f98cbb014a0fd4676841f0b623dec45788ab109224dc099888d039e337c07985bb0efe4094a69813f0bde1e120a3c13b170600a467286e3000504ce03f8ced0b6232ec3ee841f256232aa00ac02919ca0fcc65d8003014a0fd40998655002a008c67689351ef60b1c16888a9073232aa09dcc9d005233941f98cbb06de04ec0a0c565002d04ee0148ce507e632ec64e836f02d2046c03f8cd1023e00bc02890030292042c00b856f0aba175466c890519da048638185b50f0d046e0148ce507e63e9c57f8cbb193a4d6c5c1836f045200cc67687dd046e029409d8ceb023633442e7814709b632ac0d383e9092222a4131889b131211841638121261e4ef4349859919bd046e399802919ca0fcc65d830526b62e0c1b78229006633b40378441093a046c37a8943127a005c1d788fb111e0e7c2ae8cd8827732740148ce526b62e0c1f98cbb06de15bc00b40298052054c0a0807f0006298465d813b014a0df40c583711706327413a8189127105060a08afe82a71c94675414182822e0c0ab8028828300a40a085af0e5633b20a0c1410756054c65d888b0282054c65d8ceb07560fac1f6944503fe1ee43db8ced043232ac5d183a5193a0c6c244415387ca04ea0a0c1690376000c0b98ceb134a244448c88411162050465d8ef119da0864655817502a5) (q (ReplayFast.packedGroup 6 0x23c02b807917b2189435486b10d5e0fd434c881301e200a40df8025005e1cec49985cd007a495c00f83b507561e343d686f4803f007414786b10bb209544dc81770e3a007a01ec5cd1266233c03f811f1fc60ecc144924b059e0afc2ac8275192d00a63fd92c500520112012c3f5020e059413e89610aed0076464803d0092104c23e84790d6211bc35486af07ea0464012801d2746026401883b515160a6c9d7923500ce1ddc6874049869203b201ec43d01e2007600e80258006009421e828f011e026404b8048803b11e423793a3082e0fd45ec93af027e1664377857d000607fc312847d0d6211bc00e8abd18ea10dc1e7829b009e18cc28940258586003423e847902821ac4952802529d600742ba81690826105c237828f0d521abc5ec80530c2e017401e90852436018481a405d826e34aa00ec41308fa11e435886a90d5e0fd408c852f088e00741618669058a003400c86370d9e4bd41a3810100a500765ec8447082e11e41fa83db027e06b4161400d858a0134006847908e611240258442801b0b1402682c317b21894358809f2302007400b800d068e0f0412d84e900ba110c2eb93911c7901762378413275e014a006c2c5009a007445282c304c62f6414786a90d621abc1fa923503ce20544b9805d017a11bc21b93af0752003205ec8a50376039c3898b0f0751027e162825d009a0b0c35486af07ea29b45bf80e9013e110c33480750c6e02c41468165066e09ac05cc023133102c603a848317b20fd4087930f28c64e4405e896b017218d204fc2c5009a09745368b7f01d2189414786a90d621abc23784370826185404f80b100b20fe445285c9001a1e5456b85ab137903a64d7850b002d039e83791bd23560e3c8e5409d88be000c35486af07ea01a4334863700ea0cdc12e82c481130fd431b824d01f5012e35486af07ea01a4334807500961d4421a8921008620dca62404b8d521abc1fa80690cd218dc03a85770a8a012c2bb80690d521abc0448275283e0fe445280ae811301a40b28e3c80970a44196828a801b0034812403d869200f2006d1b523720034837403d800e0d2c0254007814a00f42d383f5000e03fc088403d88fa11e427586490d6a4d3446c8417082611bc1fa808901d2268c07384ab013a20240ea836d007a0d341a1814681db0d041a5806a8113104c08880b31a2101ae32483f5009611bc26e92f303aa23642108725023a11e423e84170a7e022401e8183088e01ac324842100322622044c04b25e6105c23e84dd0c9223640ea811d084211bc1fa8089087206da035c42111b24d54035828d132e148c49a404b809606dc001828f0d9e023c024c1b7009211e45ec811907ea11bc358847d0dde005c00e80252452487c8459149092a4882068c0f70a15009e21f856f119203441238443021a4cc401388c901da1a6428d816d1312046c44540ed848e110c086843f119215bc2b48109002a31841a681b3002a2a0c0529331004e01e40bc808d130e4dd422782fb023e1f94281829500fe0d24076410d848e110c01388c9051e042400a810d161a388a086c2470886009c464810d051e10fc084874d00ae045c01f8127226225f48a04127848e110c013828f161a042208bd0ed213636a4870410d887e15bc0684109919210fc2b7800501a3029408884b12922080c9638fa6804b104c012401f905e09e400f82bc81430fe400b408b8fce022c65e409f8292400c0848576810f1ac4040d44500110186051808680bb04e400e88a5138500f621c82c1007a19a49b2925f0519012e4bb8002807b01ac918402d830a02a2002c0a5009604b408b8003000a00b415c903102aa482404080a5009604b40018005005a0ae481881552412192c8d3828f007a3e9c13c8275010a017414a907d22f205a40508086807b012c0018005005a0ae48d3857f111600f455a404b8006001401682b9234e0184025834d06920344a6f8ab480970554904804b002a000c002802d057240c4040c0f3061241f4042815680c30554904804b0006001401682b92062469c7d38275010a0432025c003000a00b415c90310096469c05293ed0de2189402687ed20fa03cc579850b0a260f9443891ce807b0d1c068402d805a000c0aa9209058a015c901402da252012c03f8155000a000c86c803d00c2020404f874d24062654903802d23f5027e86c9209234e092c00183f904ea09f467d811f05fa480c67091a706fa1cac323850f0a421c7465f8637240a526c2d48cb68103020402581552412001412580a518ea0fcc1f592c7258a1e7427593550032191c688809f0a1e4f3c90284d50e95020609480a500060554904806101024fb400a83f3009601fc3a681270f9e344490189170a42268480485af240904a6903912921b200f4001802d23f62654901412780060554904806101020fcc05293ed0406001409d8ef104f213ac22b40818406012c0aa9209234e000c052823f275602cc0994061a55a000a025d1a7000a02940dd8a6100c204b400e8169027208cc86c8127225216e4040804b0436480408187112315049e8d3800305720134818925b021b41f407985128103000c0aa9209234e018400e813921b205a4052812d006606ec1479129021a217c41c812709f61cb2030ca610066055490484eb26aa3e9c03080090b22115a030c1552412) (ReplayFast.packedGroup 6 0x298403f821f003215640068015014a1a6401a86d91052098c010803119ae33145c08ca912c629940a780d90d720f54071403189fa2dd43658c8e804333a45c386cb1941007e392800080370034323815a801301c41f34001801a0054010801b00020c44004803300fe087c00f80311de20232018c00d002a00cc03f85ad09761f943c183110006047c7788fa7140227f401884d100fa03cc03d895b033606740cc880111420edc07c4031829e053465a89851921007e7788cb880130034000801b003e00240188d11001a13ac9aa80031f320bc400a83110abe0b0c022899704ea4e3c10192c7130e06fc4d68cb51962032465b83d30d721cdc1864045801a005418486991f4e40246428c8d111608bc1d584ee806300349aa800300123e64052801f00be04740068d108013003400f843b087a009c68840018036000c052801f001a000421d843d004e15dc05789850e9250c47d382f31a21000657e801b156a08ac00680150fca008405280031f3200c403f811f0b5a2da44878847009600041d58045097e2bea000c00d288a00240008af307ca00ba022c7731f320eac3ce87a5039606040cb80630b2e1a340c3804480970084006801515fa1f9400d8ab5045600c403f8b69121e24dc34c842116060bbc578804b15f6386c1d5831c80970084006801515fa1f945b4890f126e1a649fd4031801a1a6401986b508422c0c62d8afb09de0eac98680090b2212d200dc021001a0054001801f0d3215d42b080971f3200c45808afd15f21f7c398804b26aa13ac35a8b030036316c0bf8afa80371a6403f801b07420eaca6f404b801a005458087df006601fc5b4891111220fbc0018f99014a00347d380590d1e03340ac82630192144ca6740318006025c00f85610042003400a831100623e9c4c38cb5273e244447c805500b2012c13c82c28097003400a831100063e64025801b0f3e4b7406481a3083232dc262813f0b2501660068fa70d7a12d200dc00d1f4e000c7cc801a80ab025c7cc8575001a4d5427586b508421ffc107944101bd00c600680150612000c04b8f990d32537c97487f126aa13ac53083bb136e006e35e801a8043003400a800326ea138457b8ccf01820c246698c81122e32546ee8b7b012e0fbc7cc86bd132d007e006801f00324dd200fc075006200f423e802100d60d0400f403180ea11240018647051e0034018879f003210847d382af271e04441e8403180060104323800d00aa108401880192662262202ac0030082003401987cf00fe261c40c808c8063000c04780950c8e0a3c006935509d60164018806110b6015203ac34b001a006400440418d9e025c02040538e7a014a039c911127e024a038c3f5024101b61fa858080d30fd41fe406787ea134a031c3f5081d01861fa86f880bf0fd43b7405d87ea06d202cc3f5279d014e1fa8f04809f0fd439a404b87ea1a22024c3f50cb901161fa8636804b17d4348860a800f0094003902e80870d4c0318272800f0034003902b0dce0052020c34d036d00fe8e68014806f41cc36f90708063046400c89868053008c00a4007a34600dc89282a5006e44940038031161a475a003c02323d200948fc800723ae00dc15b8028806f008c01b8031205a47a401e807123f100f60068006806f47a401291f9001a00dc83c80851f4e298497581ef295100de01b91e323d2475c01291f9001a030c01d80f70146120c063879f1046186c92988c122ee4924492848d091e0b948ee915d26ca02ac0884037804a47e4325868d08ee11cc83c91f7001a017c35a80810001009634c8023004900a65869124804b37fc00a4023801a1bb2010c349003f11e402c401d8e421e7c01987970f42077400e800d01fe007c35580030886025404b808f004a1e6401086290106008c979816d0f9e3e9a011c08f012a077401180fd036a050c9344023811e025c04a81dd0052008c495833b0a120eb2011c023014d00a64818db7109900960e08b7d015213944a740218f420774127401f801a1e843cf800708fa021c02c401d803a10fc3d0879f001a001c23e808700410076019807e802717a4898400d803a1aa435783f517b2007c026800d1aaa0414130813100d2110c26f8507002648e433487bd0c6e012c1968024801b007c026801d0d521abc1fa8029001a158491f8097088619a431b8037008638f4239825d069202c201bc6a90d5e0562006c029003e1894357800d08762ffc0398036801b00a400e86a90d5e01a4221866900ea022443f800c806f00a400f804d003a1abc1fa807908760abc02b8bff102629b414786d501e229a467d924b19c20fe43ea8041005e0c6401f803701ee46c48aa8ddd1c4219da01bd0710bd241a2014c01f0c4a007435486af07ea11242978019012e02845ff834306c9009604e8134803f000c35486af07ea007c15e8669132a006429782c500da025404b8625014a005c1fc873502ca02e200fc01d0d521abc36a8443087e000c02b828f012e0254014801f08e611dc01b86d5051e00a415e862507ea043405280f127da00f401783f9004a2f1439a403d808a0124586913320a618c401e4049a0f603448d240458daa011458680db210203448d640458daa00f42f4910d01a2414201ed11b01a24162014c005161a44c48a080cb2135007e30a801d088610fc00182bd012e))) (q (ReplayFast.packedGroup 6 0x2dc4008802727c6321a008c3ef16e100360088c8d00360034643401b806a1c846468011802200ec6438235258e006a01dc07f18f600440148c8707620084576401180523ad46458df7047a32046418011077e321201cce63005100d601780339cce00a2017cef1004f323400dcaed0096298400d803e80470ec4010401b809617c4001801500be00a45b88023095e05d44878c7b126e009a007c003069a00b2005c003005215bc2b88565000a010400793e10015003e001802900fe0fcc2278055005e006c028800f00b9009e2d78026806300a40008c60805b0014162402ba92210dc01a40278ece0ec497e402580e64b9a006d3b104060094a7887cf000a003402440258b4e1744240848b2762080c9d380490fde4c3c1e18024803f019c0274013800a00640a940098c9e02640238005003203941a1834917fe025c04780290026007c004888b0e421c5c97f886f00960134028805905ce017400b946906d61f641b78027052a32c406a80b71946057435c84b90ece00ac341841b00a632d4364915b0716454a015c3d311ae236c486818d1dfe1cbc070866e804f222c028886f00ba0dbc013802a80130024017402b8052222c390871725fe21bc0258c91197e0b9c1e9946906d60d641a987d9194632c406a91970ece1ae401d4027814a00a4147841b0cbe37244338863112e248c00b802707c60c44017804b052a035c0b5402787060d4c8ca802b2616463a00fc029060e0c2401840138e9a00a400280e5012e0d2400c800900170074630400583420012004c3f30572007a002c003000a00a40048c610572025c0058013003a0fcc00fc3eb0cce0fb41008091004500761fc844f0095004e21e843b004d002e1a4800480130014014800102da1bda002c43b003a10f4002855b00510016014843b087a002400280572262444c01c85b9008643fc00980a500ca002a004c6e70006025c21d843d0012416488d9141004e03dc2c7801f0a1500268a08003012e10ec00480b5019e2f140a8802d00fe00f45bc90a10aca160a004d11b2282000c04b843b290600cc723914f000211dc022800927c205440b04013800a2c342c780132281015e02b80028087450432b8de7081a22d440188632576010c4428533220e0ddc1a2909b1e2244ec08980ac80af018c03080050876015c1479131228217a4711801d8002159400e40638032388c0144057a592101c8a0843f00ae00ac8a14061887a0182012d411281e009202bc05700810186020800300520a3c7dd80610b3a11ec23a84430a96106c5868e23069a2a0c00a802918c205c40288ab507e60c245c08b7125ce497c486896f16f1018602080291f76000c14780610902152c5868e23069a034c5418c6102e2298402840618082105c0148fbb002a02940018c61058a0d34541817100a22ad4530830901360de449a8b7080830114020800107e6000c014804b00a200bc161827504c63eb4a51805d296e1ccc447893d2485008e011813a8057008c015405f80462712028c02300a1017601180c880b3008c4d6404d80462622024c023096900fe0118212807b008c088402f8046124a00dc02326e9002e00080190aca006a003d01f000e406401e8023007d001e026800709f6002c814834d005e14042819021204a1c14022954c800f409c31e800b20520174812879f08e6407402f8ff51b0a22d492980590092404c1a48343000e037480a405f80ba4094005847f20510176813863d00b20d341a4802f0686001c0e288c30206405202cd0050c0a409a026d005080e04aa005c407027a0d34203802f009a3fd4005805900de17b4308812f204d0136203813d009a00ac813403b824a127a005cff5203200ec32084fb0a02140c00b9021204a1c14813840d116a22fc40188c1105a017429985412036195c213812b001640141a485c5000d0176278954b0af2273c80e40598dc2409a008c7d70e6207b400884cd27f623d436b8258804316bc973890f126e1f6c958400d801a0082021c2a10085015636a808a801300340044051802a0232024c00d0c3501160598000808302ac0004035800205ba010c077000100463eb8010802b000c02080230042000c05280150f460be200ac571002a06ac0108003089e0b8c1478001012e48fc35e8277006a0114024949118c22a0c7dd88df00a203145808aef070e0dc4189881a80a3000c162825d004202945ce806d013501260228003012e110a022c003012e008435e923f04ee00d499982c504ba09e47908561107a000421b843512b2518c09180bf07ee081c16983310e82012424583c306420452010c003255a012c1f9800329d6005480483ef13424ba43ea94df00a2025c02a807f004224ec2d7890f108e29e41a381e91a2607340a5804480ab298402540518472012e0118fa6808b06741ea85af03922d9c0778aec806b014409c849b0176042c02e8069037100c6580888b15e50086112822115f9007e1f98000803b191c00e801a80330464000c0010e560004001883d001a007c00c84931f4e261c04680210222377422780c880430034275935501d6115a00cc003001a0064018802100124e3c30d89948063298403f800d002a0004001883d003e1a6480489a1027613f40ba8af1061226da010c001001a4d540108a790406090a010c001000620f400f8917015e) (q (ReplayFast.packedGroup 4 0x1400c8ef1000233a45c38cef09760032000c00500320024530807f00360fac0ff800f002e00bc01582c7140a004c00380270022000400583b11959006e1a480088003001400c8a6100fe006c0148001112a318200dc0290b5e00940118c8e803300140d9800880232e0444f8b74801f0c24014400d9bba0c2400b8ca080130004004800f0051002e0148cad0042339a004c02d0005001600180150052001400c8c61000a0064014801b003e0a54005800f00120d347c980110b0d002e014831116ed001601480051cd6002a002c031003a15bc0df855f008a0014014801b003e0a5433784bb1f5e244447c800d00c20312006c029000a0c44a6a8c91278e32d2005c00b001900be0af800c8057199c006402785a6003200fc44f0019006e171804a802f245c006400f801e3c22009c2790019003e0078002802305c400b400f84a2004c1624007800e00a400280011d5d001e1628001037600a401e84bb000e009c007816929ae004400d832728c5003e01480011702225412f825d003e333c08f8a83001e3aba00fc49908260e14221805b003d009e01484bb007a06ec0b387212012006e01589ae800f001c07a8036802300547748028801b0044019800d07764baa008c03918fa00341dd803918fa222c0178c86801b00345b8857f001a) (ReplayFast.packedGroup 0 0x83f30009000600a800500020064057819315f9000600a80030052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36897 : (runProg 6 (evenMask 217) (s36897,get4 s36897 0) p36897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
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
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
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
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h22 h24 h44 h72 h86 h88 h90 h92 h100 h102 h104 h116 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36897 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3317,Z6737,(R u1 Z3 1)⟩,⟨(R u79 Z743 79),(R (R Z4271 u22 22) u86 86),(R Z7748 u104 104),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5091,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2501 u104 104),Z6032,(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨(R Z163 u36 36),Z3551,(R Z6998 u116 116),(R Z163 u36 36)⟩,⟨Z961,Z4656,Z961,Z961⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5320 u22 22) u86 86),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u49 Z2707 49),Z6190,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3735,(R Z7183 u44 44),(R u1 Z411 1)⟩,⟨(R u24 Z1188 24),(R (R (R Z4797 u22 22) u72 72) u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2145,Z5460,Z2145,Z2145⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6340 u116 116),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z600,(R Z4004 u72 72),(R (R Z7471 u104 104) u116 116),Z600⟩,⟨(R Z1415 u26 26),(R (R Z4948 u22 22) u86 86),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2305,Z5833,Z2305,Z2305⟩,⟨Z3175,Z6570,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3359,(R Z6823 u92 92),(R u65 Z27 65)⟩,⟨(R u15 Z760 15),(R (R Z4306 u22 22) u86 86),(R (R Z7823 u44 44) u104 104),(R u15 Z760 15)⟩,⟨Z1785,Z5171,Z1785,Z1785⟩,⟨(R u113 Z2527 113),Z6072,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3598,(R Z7050 u116 116),(R u1 Z200 1)⟩,⟨Z979,Z4710,Z979,Z979⟩,⟨Z2003,(R (R Z5351 u22 22) u86 86),Z2003,Z2003⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6216 u44 44),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z474,Z3774,(R Z7243 u44 44),Z474⟩,⟨(R Z1257 u26 26),(R Z4877 u72 72),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u122 Z2174 122),Z5604,(R u122 Z2174 122),(R u122 Z2174 122)⟩,⟨(R u122 (R u90 Z3004 90) 122),(R Z6438 u116 116),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4060 u22 22) u86 86),(R Z7639 u92 92),(R u15 Z633 15)⟩,⟨Z1494,Z5008,Z1494,Z1494⟩,⟨Z2351,Z5854,Z2351,Z2351⟩,⟨(R u122 Z3221 122),(R Z6610 u44 44),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3434,Z6884,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4444,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5197 u22 22) u86 86),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u49 Z2547 49),Z6110,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z244,Z3642,(R Z7114 u92 92),Z244⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z4747 u72 72),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5390 u22 22) u86 86),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),Z6256,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u90 Z501 90),Z3861,(R (R Z7275 u104 104) u116 116),(R u90 Z501 90)⟩,⟨(R u122 (R u90 Z1321 90) 122),(R Z4895 u72 72),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2217,Z5651,Z2217,Z2217⟩,⟨(R u127 Z3056 127),(R (R Z6482 u92 92) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z688,(R (R Z4128 u22 22) u86 86),(R (R Z7671 u92 92) u104 104),Z688⟩,⟨(R u90 Z1532 90),Z5042,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u102 Z2379 102),(R Z5942 u116 116),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3253 127),(R (R Z6642 u104 104) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3496,(R Z6943 u116 116),(R u1 Z103 1)⟩,⟨(R Z913 u86 86),Z4522,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u102 Z1905 102),Z5265,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2632 113),(R Z6150 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3690,(R Z7138 u104 104),(R u15 Z320 15)⟩,⟨Z1075,(R Z4769 u72 72),Z1075,Z1075⟩,⟨Z2112,(R (R Z5410 u22 22) u86 86),Z2112,Z2112⟩,⟨(R u24 Z2872 24),(R Z6284 u116 116),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 Z555 79),Z3885,(R Z7357 u44 44),(R u79 Z555 79)⟩,⟨Z1382,Z4920,Z1382,Z1382⟩,⟨(R u100 Z2277 100),Z5748,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3124,Z6538,Z3124,Z3124⟩⟩,⟨⟨Z719,Z4184,Z7708,Z719⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5066,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5992,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),(R Z6684 u44 44),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3322,(R Z6757 u104 104),(R u1 Z7 1)⟩,⟨(R u79 Z747 79),(R (R Z4286 u22 22) u86 86),(R Z7752 u104 104),(R u79 Z747 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5124,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2505 u104 104),Z6040,(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨(R Z167 u36 36),Z3559,(R Z7020 u104 104),(R Z167 u36 36)⟩,⟨Z966,Z4672,Z966,Z966⟩,⟨(R u102 Z1975 102),(R (R Z5324 u22 22) u86 86),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2727 113),Z6198,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3746,(R Z7222 u44 44),(R u65 Z434 65)⟩,⟨(R u24 Z1192 24),(R Z4810 u72 72),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5496,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u113 Z2952 113),Z6408,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z609,(R Z4028 u72 72),(R Z7583 u44 44),Z609⟩,⟨Z1452,Z4963,Z1452,Z1452⟩,⟨Z2316,Z5838,Z2316,Z2316⟩,⟨Z3197,(R Z6576 u104 104),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3376,(R Z6827 u92 92),(R u65 Z32 65)⟩,⟨(R u15 Z764 15),Z4320,(R (R Z7843 u44 44) u116 116),(R u15 Z764 15)⟩,⟨(R u100 Z1796 100),Z5175,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2531 113),Z6080,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3614,(R Z7070 u92 92),(R u1 Z211 1)⟩,⟨(R u24 Z983 24),Z4722,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2022,(R (R Z5359 u22 22) u86 86),Z2022,Z2022⟩,⟨(R u102 Z2782 102),(R Z6224 u116 116),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R Z483 u26 26),Z3799,(R Z7250 u104 104),(R Z483 u26 26)⟩,⟨(R u90 Z1262 90),(R Z4881 u72 72),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u122 Z2179 122),Z5626,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 (R u90 Z3009 90) 122),(R Z6452 u92 92),(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R u79 Z646 79),Z4080,(R (R Z7647 u44 44) u92 92),(R u79 Z646 79)⟩,⟨Z1499,Z5029,Z1499,Z1499⟩,⟨Z2358,Z5858,Z2358,Z2358⟩,⟨(R u63 Z3232 63),(R Z6620 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3456,(R Z6894 u104 104),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4464,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R Z5203 u22 22) u86 86),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u113 Z2573 113),(R Z6122 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3649,Z7119,(R (R Z271 u22 22) u38 38)⟩,⟨Z1037,(R Z4751 u72 72),Z1037,Z1037⟩,⟨Z2086,(R (R Z5395 u22 22) u86 86),Z2086,Z2086⟩,⟨(R u127 Z2846 127),Z6264,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z507,Z3868,(R Z7283 u44 44),Z507⟩,⟨(R u122 (R u90 Z1332 90) 122),(R Z4899 u72 72),(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,⟨Z2230,Z5704,Z2230,Z2230⟩,⟨(R u127 Z3063 127),(R Z6488 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z693,Z4142,(R (R Z7680 u44 44) u92 92),Z693⟩,⟨(R u90 Z1539 90),Z5047,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2384,Z5962,Z2384,Z2384⟩,⟨(R u127 Z3257 127),(R Z6647 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,(R Z6973 u92 92),(R u65 Z116 65)⟩,⟨Z934,Z4622,Z934,Z934⟩,⟨Z1913,Z5293,Z1913,Z1913⟩,⟨(R u113 Z2636 113),(R Z6158 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3701,(R (R Z7153 u44 44) u104 104),(R u79 Z344 79)⟩,⟨(R u24 Z1135 24),(R Z4782 u72 72),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2119,(R (R Z5414 u22 22) u86 86),Z2119,Z2119⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6302 u92 92),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z565,Z3914,(R (R Z7389 u44 44) u116 116),Z565⟩,⟨(R Z1392 u92 92),Z4926,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u100 Z2282 100),Z5819,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u63 Z3136 63),(R Z6544 u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z723,(R (R Z4192 u22 22) u86 86),(R (R Z7715 u104 104) u116 116),Z723⟩,⟨Z1629,(R (R Z5075 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6000,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),Z6696,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3327,(R Z6776 u116 116),(R u1 Z18 1)⟩,⟨(R u79 Z751 79),(R (R Z4294 u22 22) u86 86),(R Z7759 u44 44),(R u79 Z751 79)⟩,⟨(R Z1737 u38 38),Z5140,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2514 49),(R Z6054 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z181,Z3575,(R Z7031 u116 116),Z181⟩,⟨(R u24 Z971 24),Z4680,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1980,(R (R Z5341 u22 22) u86 86),Z1980,Z1980⟩,⟨(R u113 Z2739 113),(R Z6206 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3760,(R Z7230 u92 92),(R u65 Z447 65)⟩,⟨(R u24 Z1202 24),(R Z4836 u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2166,Z5587,Z2166,Z2166⟩,⟨(R u113 Z2958 113),Z6416,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4037 u72 72),Z7599,(R Z615 u92 92)⟩,⟨Z1456,Z4986,Z1456,Z1456⟩,⟨Z2326,Z5843,Z2326,Z2326⟩,⟨Z3201,(R Z6590 u116 116),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,(R Z6841 u104 104),(R u1 Z37 1)⟩,⟨(R u15 Z768 15),Z4348,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1800 100),Z5179,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2535 113),(R Z6090 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3619,(R Z7102 u44 44),(R u65 Z225 65)⟩,⟨(R u24 Z987 24),(R Z4733 u72 72),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z2028 u104 104),(R (R Z5365 u22 22) u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u102 Z2793 102),Z6236,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u90 Z488 90),Z3813,(R Z7258 u104 104),(R u90 Z488 90)⟩,⟨(R u90 Z1268 90),(R Z4885 u72 72),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2184,Z5636,Z2184,Z2184⟩,⟨(R u63 Z3024 63),(R Z6464 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4100,(R (R Z7653 u92 92) u104 104),(R u79 Z657 79)⟩,⟨Z1510,Z5033,Z1510,Z1510⟩,⟨Z2367,Z5864,Z2367,Z2367⟩,⟨(R u63 Z3239 63),(R Z6631 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3463,Z6907,(R u65 Z69 65)⟩,⟨Z864,Z4488,Z864,Z864⟩,⟨(R Z1892 u38 38),(R (R Z5207 u22 22) u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2577 113),Z6130,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3665,(R Z7123 u44 44),(R u102 Z291 102)⟩,⟨Z1063,(R Z4761 u72 72),Z1063,Z1063⟩,⟨Z2095,(R (R Z5400 u22 22) u86 86),Z2095,Z2095⟩,⟨(R u127 Z2852 127),Z6270,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z524 15),Z3876,(R Z7302 u44 44),(R u15 Z524 15)⟩,⟨Z1341,(R (R Z4905 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2238,Z5730,Z2238,Z2238⟩,⟨Z3089,(R Z6507 u104 104),Z3089,Z3089⟩⟩,⟨⟨Z697,Z4162,Z7691,Z697⟩,⟨Z1553,Z5051,Z1553,Z1553⟩,⟨(R u102 Z2388 102),Z5970,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3261 127),Z6660,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3522,(R (R Z6979 u92 92) u116 116),(R u65 Z127 65)⟩,⟨Z940,Z4634,Z940,Z940⟩,⟨(R u102 Z1957 102),Z5298,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2665,Z6170,Z2665,Z2665⟩⟩,⟨⟨(R u24 Z363 24),Z3708,(R Z7158 u44 44),(R u24 Z363 24)⟩,⟨Z1168,(R (R (R Z4787 u22 22) u72 72) u86 86),Z1168,Z1168⟩,⟨Z2130,Z5431,Z2130,Z2130⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6314,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z579,Z3950,(R (R Z7429 u44 44) u92 92),Z579⟩,⟨Z1401,(R (R Z4937 u22 22) u86 86),Z1401,Z1401⟩,⟨(R u100 Z2286 100),Z5824,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u127 Z3152 127),(R Z6552 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4240,(R Z7723 u44 44),(R u15 Z731 15)⟩,⟨(R Z1656 u88 88),(R (R Z5081 u22 22) u86 86),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2454,Z6008,Z2454,Z2454⟩,⟨(R u127 Z3294 127),Z6713,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,(R Z6819 u92 92),(R u65 Z22 65)⟩,⟨(R u79 Z755 79),(R (R Z4301 u22 22) u86 86),Z7783,(R u79 Z755 79)⟩,⟨(R u102 Z1756 102),Z5167,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2520 49),Z6064,(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3587,Z7045,(R Z188 u72 72)⟩,⟨(R u24 Z975 24),Z4696,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1989,(R (R Z5347 u22 22) u86 86),Z1989,Z1989⟩,⟨Z2753,Z6212,Z2753,Z2753⟩⟩,⟨⟨Z460,Z3764,(R Z7234 u92 92),Z460⟩,⟨(R u24 (R Z1208 u22 22) 24),(R Z4855 u72 72),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨(R u122 Z2170 122),Z5597,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 Z2997 122),(R Z6430 u44 44),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4046 u72 72),(R Z7633 u92 92),(R u15 Z619 15)⟩,⟨Z1471,Z4997,Z1471,Z1471⟩,⟨Z2345,Z5847,Z2345,Z2345⟩,⟨(R u122 Z3214 122),(R Z6602 u104 104),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3418,(R Z6867 u104 104),(R u1 Z41 1)⟩,⟨(R u79 Z790 79),Z4422,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u100 Z1848 100),Z5189,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2541,Z6102,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z233 65),Z3635,(R Z7109 u92 92),(R u65 Z233 65)⟩,⟨Z999,(R Z4740 u72 72),Z999,Z999⟩,⟨Z2040,(R (R Z5369 u22 22) u86 86),Z2040,Z2040⟩,⟨(R u63 Z2814 63),(R Z6248 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u90 Z497 90),Z3830,(R Z7269 u116 116),(R u90 Z497 90)⟩,⟨Z1280,(R Z4890 u72 72),Z1280,Z1280⟩,⟨(R Z2210 u44 44),Z5640,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3045 127),(R (R Z6474 u44 44) u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z669,Z4112,(R Z7663 u92 92),Z669⟩,⟨(R (R Z1526 u22 22) u26 26),Z5038,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2375,Z5870,Z2375,Z2375⟩,⟨(R u127 Z3249 127),(R (R Z6636 u44 44) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3489,(R Z6914 u116 116),(R u1 Z92 1)⟩,⟨(R Z888 u26 26),Z4500,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1897,Z5245,Z1897,Z1897⟩,⟨(R u49 Z2598 49),(R Z6142 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3683,(R Z7130 u104 104),(R u15 Z309 15)⟩,⟨(R Z1070 u86 86),(R Z4765 u72 72),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2107,(R (R Z5405 u22 22) u86 86),Z2107,Z2107⟩,⟨Z2862,(R Z6276 u44 44),Z2862,Z2862⟩⟩,⟨⟨(R u79 Z544 79),Z3881,(R (R Z7340 u92 92) u116 116),(R u79 Z544 79)⟩,⟨Z1350,Z4914,Z1350,Z1350⟩,⟨(R u100 Z2270 100),Z5738,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R Z3097 u44 44) u58 58),(R Z6516 u44 44),(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨Z715,Z4172,(R Z7698 u104 104),Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5056,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u102 Z2392 102),(R Z5984 u92 92),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3266 63),(R Z6674 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z141,Z3545,(R Z6989 u116 116),Z141⟩,⟨Z950,Z4646,Z950,Z950⟩,⟨(R u102 Z1967 102),(R (R Z5314 u22 22) u86 86),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2673 u36 36),Z6182,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u24 Z372 24),Z3719,(R Z7165 u44 44),(R u24 Z372 24)⟩,⟨(R Z1179 u88 88),(R (R (R Z4793 u22 22) u72 72) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2135,Z5442,Z2135,Z2135⟩,⟨(R u49 Z2927 49),(R Z6330 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z3986 u22 22) u72 72) u86 86),(R Z7446 u104 104),(R Z590 u44 44)⟩,⟨Z1411,(R (R Z4944 u22 22) u86 86),Z1411,Z1411⟩,⟨Z2295,Z5828,Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R Z6559 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4264 u22 22) u86 86),(R Z7730 u116 116),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5085 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2476 u44 44),(R Z6020 u116 116),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3298 127),(R Z6726 u44 44),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3318,Z6748,(R u1 Z4 1)⟩,⟨(R u79 Z744 79),(R (R Z4272 u22 22) u86 86),(R (R Z7749 u44 44) u104 104),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5101,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2502 u104 104),Z6034,(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨(R Z164 u36 36),Z3553,(R (R Z7017 u44 44) u104 104),(R Z164 u36 36)⟩,⟨Z962,Z4657,Z962,Z962⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z5321 u22 22) u86 86),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u49 Z2713 49),Z6192,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3739,(R Z7185 u116 116),(R u1 Z414 1)⟩,⟨(R u24 Z1189 24),(R (R (R Z4798 u22 22) u72 72) u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2154,Z5462,Z2154,Z2154⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6342,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z602,(R Z4018 u72 72),Z7475,Z602⟩,⟨(R Z1416 u26 26),(R (R Z4949 u22 22) u86 86),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2312,Z5834,Z2312,Z2312⟩,⟨Z3177,Z6572,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3372,(R (R Z6824 u44 44) u92 92),(R u65 Z28 65)⟩,⟨(R u15 Z761 15),(R (R Z4308 u22 22) u86 86),(R (R (R Z7824 u44 44) u104 104) u116 116),(R u15 Z761 15)⟩,⟨(R Z1786 u36 36),Z5172,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2528 113),(R Z6074 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3601,(R Z7056 u92 92),(R u1 Z201 1)⟩,⟨Z980,Z4712,Z980,Z980⟩,⟨Z2015,(R (R Z5352 u22 22) u86 86),Z2015,Z2015⟩,⟨(R (R Z2778 u22 22) u38 38),Z6218,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z480 u26 26),Z3793,Z7244,(R Z480 u26 26)⟩,⟨(R Z1259 u26 26),(R Z4878 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2175,Z5605,Z2175,Z2175⟩,⟨(R u122 (R u90 Z3006 90) 122),(R Z6440 u116 116),(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R u15 Z634 15),Z4064,(R (R Z7640 u92 92) u116 116),(R u15 Z634 15)⟩,⟨Z1495,Z5009,Z1495,Z1495⟩,⟨Z2352,Z5855,Z2352,Z2352⟩,⟨(R u122 Z3222 122),(R Z6612 u44 44),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3437,(R Z6889 u92 92),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4448,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R Z5200 u22 22) u86 86),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u49 Z2548 49),Z6112,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z247,Z3644,(R (R Z7115 u92 92) u116 116),Z247⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),(R Z4748 u72 72),(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5392 u22 22) u86 86),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z2837 127),Z6258,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u90 Z502 90),Z3863,(R Z7276 u104 104),(R u90 Z502 90)⟩,⟨(R u122 (R u90 Z1323 90) 122),(R Z4896 u72 72),(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,⟨Z2219,Z5660,Z2219,Z2219⟩,⟨(R u127 Z3057 127),(R (R Z6484 u92 92) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z689,Z4132,(R (R Z7675 u92 92) u116 116),Z689⟩,⟨(R u90 Z1533 90),Z5043,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2381,Z5954,Z2381,Z2381⟩,⟨(R u127 Z3254 127),(R (R Z6643 u104 104) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3498,(R Z6966 u44 44),(R u1 Z104 1)⟩,⟨Z917,Z4540,Z917,Z917⟩,⟨(R u102 Z1906 102),Z5266,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2633 113),(R Z6152 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3691,Z7141,(R u79 Z340 79)⟩,⟨Z1129,(R Z4772 u72 72),Z1129,Z1129⟩,⟨Z2113,(R (R Z5411 u22 22) u86 86),Z2113,Z2113⟩,⟨Z2873,Z6286,Z2873,Z2873⟩⟩,⟨⟨(R u79 Z556 79),Z3886,(R Z7359 u116 116),(R u79 Z556 79)⟩,⟨(R Z1388 u92 92),(R (R Z4921 u22 22) u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2278,Z5750,Z2278,Z2278⟩,⟨(R u63 Z3125 63),Z6540,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z720,Z4186,(R Z7709 u116 116),Z720⟩,⟨Z1606,Z5070,Z1606,Z1606⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5994,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),(R Z6690 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3324,(R Z6759 u44 44),(R u1 Z8 1)⟩,⟨(R u79 Z748 79),(R (R Z4288 u22 22) u86 86),(R Z7754 u44 44),(R u79 Z748 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5125,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2509 49),Z6042,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z175,Z3560,(R Z7027 u44 44),Z175⟩,⟨Z967,Z4674,Z967,Z967⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z5325 u22 22) u86 86),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2731 113),Z6200,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3756,(R Z7227 u92 92),(R u65 Z437 65)⟩,⟨(R u24 Z1199 24),(R Z4811 u72 72),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R (R Z2162 u44 44) u58 58),Z5499,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u113 Z2953 113),Z6410,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4032 u72 72),(R Z7590 u104 104),(R Z612 u92 92)⟩,⟨Z1453,Z4980,Z1453,Z1453⟩,⟨Z2317,Z5839,Z2317,Z2317⟩,⟨(R Z3198 u58 58),Z6580,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3378,(R Z6832 u104 104),(R u65 Z34 65)⟩,⟨(R u15 Z765 15),Z4324,(R (R Z7846 u44 44) u116 116),(R u15 Z765 15)⟩,⟨(R u100 Z1797 100),Z5176,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2532 113),(R Z6082 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3615,Z7071,(R u1 Z212 1)⟩,⟨Z984,Z4724,Z984,Z984⟩,⟨(R Z2024 u104 104),(R (R Z5360 u22 22) u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u102 Z2787 102),Z6226,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z484 u26 26),Z3800,(R Z7252 u44 44),(R Z484 u26 26)⟩,⟨(R u90 Z1264 90),(R Z4882 u72 72),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2180,Z5627,Z2180,Z2180⟩,⟨(R u122 (R u90 Z3010 90) 122),(R Z6454 u92 92),(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩,⟨⟨(R u79 Z647 79),Z4090,(R Z7648 u92 92),(R u79 Z647 79)⟩,⟨Z1500,Z5030,Z1500,Z1500⟩,⟨Z2360,Z5859,Z2360,Z2360⟩,⟨(R u63 Z3235 63),Z6622,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3458,(R Z6896 u44 44),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4468,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,(R (R Z5204 u22 22) u86 86),Z1871,Z1871⟩,⟨(R u113 Z2574 113),(R Z6124 u92 92),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3651,Z7120,(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1045 u22 22),(R (R (R Z4752 u22 22) u72 72) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2087,(R (R Z5396 u22 22) u86 86),Z2087,Z2087⟩,⟨(R u127 Z2847 127),(R Z6266 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z512,Z3873,(R (R Z7284 u44 44) u116 116),Z512⟩,⟨(R u122 (R u90 Z1333 90) 122),(R Z4900 u72 72),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2235,Z5726,Z2235,Z2235⟩,⟨Z3068,Z6494,Z3068,Z3068⟩⟩,⟨⟨Z694,Z4144,(R (R Z7682 u92 92) u116 116),Z694⟩,⟨Z1542,Z5048,Z1542,Z1542⟩,⟨(R u102 Z2385 102),Z5964,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3258 127),(R Z6648 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,(R (R Z6975 u92 92) u104 104),(R u65 Z117 65)⟩,⟨Z936,Z4624,Z936,Z936⟩,⟨Z1923,Z5294,Z1923,Z1923⟩,⟨(R Z2645 u116 116),(R Z6160 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u79 Z346 79),Z3703,(R Z7154 u104 104),(R u79 Z346 79)⟩,⟨(R u24 Z1136 24),(R Z4783 u72 72),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2121,(R (R Z5415 u22 22) u86 86),Z2121,Z2121⟩,⟨(R (R Z2907 u88 88) u116 116),Z6308,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z568,Z3922,(R Z7390 u44 44),Z568⟩,⟨Z1393,Z4932,Z1393,Z1393⟩,⟨(R u100 Z2283 100),Z5820,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u63 Z3138 63),Z6548,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4194,(R Z7716 u104 104),(R u15 Z726 15)⟩,⟨(R (R Z1653 u88 88) u92 92),(R (R Z5076 u22 22) u86 86),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6002 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),(R Z6702 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R Z6781 u92 92),(R u65 Z19 65)⟩,⟨(R u79 Z752 79),(R (R Z4296 u22 22) u86 86),(R (R Z7760 u44 44) u116 116),(R u79 Z752 79)⟩,⟨(R u102 (R u100 Z1749 100) 102),Z5141,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u49 Z2515 49),(R Z6056 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3579,(R Z7041 u92 92),(R u100 Z182 100)⟩,⟨Z972,Z4684,Z972,Z972⟩,⟨Z1981,(R (R Z5344 u22 22) u86 86),Z1981,Z1981⟩,⟨(R u113 Z2744 113),(R Z6207 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3761,(R (R Z7231 u92 92) u104 104),(R u65 Z452 65)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R Z4852 u72 72),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2167,Z5591,Z2167,Z2167⟩,⟨(R u122 Z2992 122),(R Z6422 u104 104),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4038 u72 72),(R (R Z7613 u44 44) u104 104),(R Z616 u92 92)⟩,⟨Z1466,Z4987,Z1466,Z1466⟩,⟨Z2342,Z5844,Z2342,Z2342⟩,⟨(R Z3202 u58 58),(R Z6592 u116 116),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3413,(R (R Z6864 u44 44) u104 104),(R u1 Z38 1)⟩,⟨(R u79 Z785 79),Z4356,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1808,Z5183,Z1808,Z1808⟩,⟨(R u113 Z2537 113),(R Z6092 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3620,Z7103,(R u65 Z226 65)⟩,⟨(R u24 Z988 24),(R Z4734 u72 72),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2029,(R (R Z5366 u22 22) u86 86),Z2029,Z2029⟩,⟨(R u102 Z2796 102),Z6242,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z489,Z3816,Z7261,Z489⟩,⟨(R u90 Z1271 90),(R Z4886 u72 72),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2189,Z5637,Z2189,Z2189⟩,⟨(R u63 Z3025 63),(R (R Z6467 u92 92) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4104,(R (R Z7655 u44 44) u92 92),(R u79 Z658 79)⟩,⟨Z1516,Z5034,Z1516,Z1516⟩,⟨(R Z2369 u38 38),Z5865,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3242 63),(R Z6632 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3465,Z6908,(R u65 Z71 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4492,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z1893 u38 38),Z5209,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2594,Z6132,Z2594,Z2594⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3668,Z7124,(R (R Z294 u72 72) u86 86)⟩,⟨Z1064,(R Z4762 u72 72),Z1064,Z1064⟩,⟨Z2096,(R (R Z5401 u22 22) u86 86),Z2096,Z2096⟩,⟨Z2855,Z6272,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z531 15),Z3878,(R Z7327 u44 44),(R u15 Z531 15)⟩,⟨Z1343,Z4908,Z1343,Z1343⟩,⟨Z2240,Z5733,Z2240,Z2240⟩,⟨(R (R Z3092 u44 44) u58 58),(R Z6508 u104 104),(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨Z702,Z4164,(R Z7692 u44 44),Z702⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5052,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u102 Z2389 102),Z5978,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3263 127),(R Z6662 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3524,(R Z6980 u92 92),(R u65 Z128 65)⟩,⟨Z941,Z4636,Z941,Z941⟩,⟨(R u102 Z1958 102),Z5303,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2670 u36 36),Z6172,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u24 Z365 24),Z3710,Z7159,(R u24 Z365 24)⟩,⟨Z1171,(R (R (R Z4788 u22 22) u72 72) u86 86),Z1171,Z1171⟩,⟨Z2131,Z5432,Z2131,Z2131⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6318,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R Z587 u44 44),Z3958,(R (R Z7431 u92 92) u116 116),(R Z587 u44 44)⟩,⟨Z1402,(R (R Z4939 u22 22) u86 86),Z1402,Z1402⟩,⟨Z2287,Z5825,Z2287,Z2287⟩,⟨(R u127 Z3153 127),Z6556,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4254 u22 22) u86 86),(R (R Z7724 u44 44) u116 116),(R u15 Z732 15)⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z5082 u22 22) u86 86),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2468,(R Z6012 u44 44),Z2468,Z2468⟩,⟨(R u127 Z3295 127),Z6714,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3353,(R Z6820 u92 92),(R u65 Z23 65)⟩,⟨(R u79 Z757 79),(R (R Z4302 u22 22) u86 86),(R Z7799 u104 104),(R u79 Z757 79)⟩,⟨Z1765,Z5168,Z1765,Z1765⟩,⟨(R u49 Z2524 49),Z6066,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z194,Z3589,(R Z7046 u104 104),Z194⟩,⟨(R u24 Z976 24),Z4700,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1990,(R (R Z5348 u22 22) u86 86),Z1990,Z1990⟩,⟨(R Z2774 u38 38),(R Z6213 u44 44),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z463,Z3765,(R (R Z7235 u92 92) u116 116),Z463⟩,⟨Z1235,(R Z4856 u72 72),Z1235,Z1235⟩,⟨Z2171,Z5600,Z2171,Z2171⟩,⟨(R u122 (R u90 Z2998 90) 122),(R Z6432 u44 44),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4048 u72 72),(R Z7634 u92 92),(R u15 Z620 15)⟩,⟨Z1480,Z5004,Z1480,Z1480⟩,⟨Z2347,Z5848,Z2347,Z2347⟩,⟨(R u122 Z3215 122),(R Z6603 u104 104),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3420,(R (R Z6875 u44 44) u116 116),(R u1 Z42 1)⟩,⟨(R u79 Z791 79),Z4424,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u100 Z1853 100),(R (R Z5193 u22 22) u86 86),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2542 49),Z6104,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3637,(R Z7110 u92 92),(R u65 Z237 65)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z4743 u72 72),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2050,(R (R Z5370 u22 22) u86 86),Z2050,Z2050⟩,⟨(R u63 Z2815 63),Z6250,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z498,Z3854,(R Z7272 u104 104),Z498⟩,⟨Z1287,(R Z4891 u72 72),Z1287,Z1287⟩,⟨(R Z2211 u44 44),Z5643,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3049 127),(R (R Z6476 u44 44) u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z671,Z4116,(R (R (R Z7668 u44 44) u92 92) u104 104),Z671⟩,⟨(R u90 Z1527 90),Z5039,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u102 Z2376 102),Z5882,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3250 127),(R Z6638 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3491,(R Z6927 u44 44),(R u1 Z100 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4502,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u102 Z1899 102),Z5261,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2606 49),(R Z6143 u104 104),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3684,(R Z7132 u44 44),(R u15 Z314 15)⟩,⟨(R Z1071 u86 86),(R Z4766 u72 72),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2108,(R (R Z5406 u22 22) u86 86),Z2108,Z2108⟩,⟨(R u24 Z2863 24),Z6278,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u79 Z545 79),Z3882,(R Z7348 u44 44),(R u79 Z545 79)⟩,⟨Z1364,Z4916,Z1364,Z1364⟩,⟨Z2272,Z5739,Z2272,Z2272⟩,⟨(R u122 Z3100 122),(R Z6524 u116 116),(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨Z716,Z4174,(R Z7700 u44 44),Z716⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5057 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u102 Z2394 102),Z5986,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3267 63),(R Z6676 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z146,Z3546,Z6992,Z146⟩,⟨Z951,Z4648,Z951,Z951⟩,⟨(R u102 Z1968 102),(R (R Z5315 u22 22) u86 86),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2700,Z6184,Z2700,Z2700⟩⟩,⟨⟨(R u24 Z373 24),Z3722,(R Z7170 u116 116),(R u24 Z373 24)⟩,⟨(R Z1180 u88 88),(R (R (R Z4794 u22 22) u72 72) u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2136,Z5443,Z2136,Z2136⟩,⟨(R u49 Z2929 49),Z6334,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z3988 u22 22) u72 72) u86 86),(R Z7448 u44 44),(R Z591 u44 44)⟩,⟨Z1412,(R (R Z4945 u22 22) u86 86),Z1412,Z1412⟩,⟨Z2300,Z5829,Z2300,Z2300⟩,⟨(R u127 Z3164 127),(R Z6560 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4268 u22 22) u86 86),(R Z7734 u104 104),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5086 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2477 u44 44),Z6022,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3299 127),Z6727,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,(R Z6752 u92 92),(R u1 Z5 1)⟩,⟨(R u79 Z745 79),(R (R Z4282 u22 22) u86 86),(R Z7750 u104 104),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5115,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2503,Z6036,Z2503,Z2503⟩⟩,⟨⟨(R Z165 u36 36),Z3555,(R Z7018 u104 104),(R Z165 u36 36)⟩,⟨Z964,Z4658,Z964,Z964⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z5322 u22 22) u86 86),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u49 Z2717 49),Z6194,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3741,(R Z7197 u44 44),(R u1 Z415 1)⟩,⟨(R u24 Z1190 24),(R Z4807 u72 72),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R (R Z2157 u44 44) u58 58),Z5463,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6344,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z604,(R Z4020 u72 72),(R (R Z7480 u44 44) u116 116),Z604⟩,⟨(R Z1420 u26 26),(R (R Z4950 u22 22) u86 86),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2313,Z5835,Z2313,Z2313⟩,⟨Z3186,(R Z6574 u104 104),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3373,(R Z6825 u92 92),(R u65 Z30 65)⟩,⟨(R u15 Z762 15),(R (R Z4310 u22 22) u86 86),(R (R Z7825 u44 44) u104 104),(R u15 Z762 15)⟩,⟨(R Z1788 u36 36),Z5173,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2529 113),(R Z6075 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3602,Z7057,(R u1 Z206 1)⟩,⟨(R u24 Z981 24),Z4716,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2016,(R (R Z5355 u22 22) u86 86),Z2016,Z2016⟩,⟨(R (R Z2779 u22 22) u38 38),Z6220,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z481,Z3794,(R Z7245 u116 116),Z481⟩,⟨(R Z1260 u26 26),(R Z4879 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u122 Z2176 122),Z5606,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 (R u90 Z3007 90) 122),Z6442,(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨Z643,Z4072,(R Z7643 u92 92),Z643⟩,⟨Z1496,Z5010,Z1496,Z1496⟩,⟨Z2354,Z5856,Z2354,Z2354⟩,⟨Z3223,Z6616,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3445,Z6890,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4456,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z5201 u22 22) u86 86),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u49 Z2551 49),Z6118,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3645,(R Z7116 u92 92),(R Z269 u38 38)⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),(R Z4749 u72 72),(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨Z2083,(R (R Z5393 u22 22) u86 86),Z2083,Z2083⟩,⟨(R u127 Z2840 127),Z6260,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z503,Z3864,(R Z7278 u44 44),Z503⟩,⟨(R u122 (R u90 Z1324 90) 122),(R Z4897 u72 72),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2224,Z5693,Z2224,Z2224⟩,⟨(R u127 Z3061 127),(R Z6486 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z690,Z4138,(R (R Z7678 u44 44) u92 92),Z690⟩,⟨Z1536,Z5044,Z1536,Z1536⟩,⟨(R u102 Z2382 102),Z5956,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3255 127),(R (R Z6644 u104 104) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z113,Z3500,(R Z6971 u92 92),Z113⟩,⟨Z922,Z4548,Z922,Z922⟩,⟨(R u102 Z1907 102),Z5287,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2634 113),Z6153,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3694,(R Z7147 u44 44),(R u79 Z341 79)⟩,⟨(R u24 Z1130 24),(R Z4773 u72 72),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2115,(R (R Z5412 u22 22) u86 86),Z2115,Z2115⟩,⟨(R u24 Z2875 24),Z6288,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z557 79),(R Z3894 u72 72),(R (R Z7380 u104 104) u116 116),(R u79 Z557 79)⟩,⟨(R Z1389 u92 92),Z4922,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u100 Z2279 100),Z5817,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u63 Z3127 63),(R Z6542 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z721,Z4188,(R (R Z7713 u44 44) u104 104),Z721⟩,⟨(R u24 Z1617 24),Z5071,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5996,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),(R Z6692 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3325,(R Z6761 u116 116),(R u1 Z9 1)⟩,⟨(R u79 Z749 79),(R (R Z4290 u22 22) u86 86),Z7755,(R u79 Z749 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5126,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2510 49),Z6050,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3561,(R (R Z7028 u44 44) u116 116),(R u100 Z176 100)⟩,⟨Z969,Z4676,Z969,Z969⟩,⟨Z1977,(R (R Z5326 u22 22) u86 86),Z1977,Z1977⟩,⟨(R u113 Z2732 113),Z6202,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3758,(R Z7228 u92 92),(R u65 Z440 65)⟩,⟨(R u24 Z1200 24),(R Z4827 u72 72),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2163,Z5503,Z2163,Z2163⟩,⟨(R u113 Z2955 113),Z6412,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z613,(R Z4034 u72 72),(R Z7592 u44 44),Z613⟩,⟨Z1454,Z4983,Z1454,Z1454⟩,⟨Z2318,Z5840,Z2318,Z2318⟩,⟨(R Z3199 u58 58),(R Z6584 u44 44),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩⟩,⟨⟨⟨Z35,Z3380,(R Z6836 u116 116),Z35⟩,⟨(R u15 Z766 15),Z4340,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1798 100),Z5177,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2533 113),(R Z6084 u44 44),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3616,(R Z7077 u44 44),(R u1 Z213 1)⟩,⟨Z985,Z4726,Z985,Z985⟩,⟨(R Z2025 u104 104),(R (R Z5361 u22 22) u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2790,Z6228,Z2790,Z2790⟩⟩,⟨⟨(R Z485 u26 26),Z3810,(R Z7254 u116 116),(R Z485 u26 26)⟩,⟨(R u90 Z1265 90),(R Z4883 u72 72),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u122 Z2181 122),Z5630,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u122 Z3012 122),(R Z6456 u92 92),(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R u79 Z648 79),Z4096,(R (R Z7649 u92 92) u116 116),(R u79 Z648 79)⟩,⟨Z1503,Z5031,Z1503,Z1503⟩,⟨Z2361,Z5860,Z2361,Z2361⟩,⟨(R u63 Z3237 63),Z6624,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,(R Z6905 u92 92),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4484,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1886,(R (R Z5205 u22 22) u86 86),Z1886,Z1886⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6125,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3661,(R Z7121 u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1046 u22 22),(R Z4757 u72 72),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2089,(R (R Z5398 u22 22) u86 86),Z2089,Z2089⟩,⟨(R u127 Z2849 127),(R Z6267 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z518 15),Z3874,(R Z7285 u44 44),(R u15 Z518 15)⟩,⟨(R u122 (R u90 Z1334 90) 122),(R Z4901 u72 72),(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,⟨Z2236,Z5727,Z2236,Z2236⟩,⟨Z3071,Z6496,Z3071,Z3071⟩⟩,⟨⟨Z695,Z4158,(R (R Z7685 u92 92) u116 116),Z695⟩,⟨(R u90 Z1545 90),Z5049,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2386,Z5966,Z2386,Z2386⟩,⟨(R u127 Z3259 127),(R Z6654 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3519,(R (R Z6977 u44 44) u92 92),(R u65 Z118 65)⟩,⟨Z937,Z4626,Z937,Z937⟩,⟨(R u102 Z1955 102),Z5295,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2652,Z6162,Z2652,Z2652⟩⟩,⟨⟨(R Z349 u72 72),Z3704,(R (R Z7155 u104 104) u116 116),(R Z349 u72 72)⟩,⟨Z1155,(R (R (R Z4784 u22 22) u72 72) u86 86),Z1155,Z1155⟩,⟨Z2122,(R (R Z5416 u22 22) u86 86),Z2122,Z2122⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6310,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z576,Z3926,(R Z7423 u92 92),Z576⟩,⟨Z1399,Z4934,Z1399,Z1399⟩,⟨Z2284,Z5822,Z2284,Z2284⟩,⟨(R u63 Z3140 63),(R Z6549 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4224,(R Z7718 u44 44),(R u15 Z727 15)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5077 u22 22) u86 86),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6003 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),(R Z6703 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3343,(R Z6806 u92 92),(R u65 Z20 65)⟩,⟨(R u79 Z753 79),(R (R Z4298 u22 22) u86 86),(R Z7761 u44 44),(R u79 Z753 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5165,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u49 Z2516 49),Z6060,(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3582,Z7042,(R u100 Z183 100)⟩,⟨Z973,Z4692,Z973,Z973⟩,⟨Z1983,(R (R Z5345 u22 22) u86 86),Z1983,Z1983⟩,⟨(R u113 Z2745 113),(R Z6208 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z455,Z3762,(R Z7232 u92 92),Z455⟩,⟨(R u24 (R Z1204 u22 22) 24),(R Z4853 u72 72),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨(R u122 Z2168 122),Z5595,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z2994 122),(R Z6423 u104 104),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4039 u72 72),(R (R Z7624 u44 44) u116 116),(R Z617 u92 92)⟩,⟨Z1468,Z4989,Z1468,Z1468⟩,⟨Z2343,Z5845,Z2343,Z2343⟩,⟨(R Z3203 u58 58),Z6594,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3415,(R Z6865 u104 104),(R u1 Z39 1)⟩,⟨(R u79 Z787 79),Z4360,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1817,Z5186,Z1817,Z1817⟩,⟨(R u113 Z2538 113),Z6094,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3632,(R Z7107 u92 92),(R u65 Z227 65)⟩,⟨(R u24 Z989 24),(R (R (R Z4735 u22 22) u72 72) u86 86),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2038,(R (R Z5367 u22 22) u86 86),Z2038,Z2038⟩,⟨(R Z2801 u86 86),Z6244,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u90 Z491 90),Z3817,(R Z7262 u116 116),(R u90 Z491 90)⟩,⟨Z1274,(R Z4888 u72 72),Z1274,Z1274⟩,⟨Z2203,Z5638,Z2203,Z2203⟩,⟨(R u63 Z3035 63),(R (R Z6468 u92 92) u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4108,(R Z7656 u92 92),(R u79 Z659 79)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5035,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R Z2370 u38 38),Z5866,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3247 63),(R (R Z6634 u44 44) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z88,Z3467,(R Z6910 u104 104),Z88⟩,⟨(R (R Z886 u22 22) u26 26),Z4494,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z1894 u38 38),Z5236,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2595 49),Z6136,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z300,Z3670,(R Z7125 u116 116),Z300⟩,⟨Z1065,(R Z4763 u72 72),Z1065,Z1065⟩,⟨Z2102,(R (R Z5402 u22 22) u86 86),Z2102,Z2102⟩,⟨Z2859,(R Z6274 u44 44),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z539 79),Z3879,(R (R Z7336 u92 92) u104 104),(R u79 Z539 79)⟩,⟨Z1344,Z4910,Z1344,Z1344⟩,⟨Z2241,Z5734,Z2241,Z2241⟩,⟨(R (R Z3094 u44 44) u58 58),Z6512,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨Z708,Z4168,Z7693,Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5053,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2390,Z5980,Z2390,Z2390⟩,⟨Z3264,(R Z6664 u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3525,(R Z6985 u104 104),(R u65 Z130 65)⟩,⟨Z948,Z4637,Z948,Z948⟩,⟨(R u102 Z1959 102),Z5304,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2671 u36 36),Z6174,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z366,Z3716,(R Z7163 u44 44),Z366⟩,⟨(R Z1176 u88 88),(R (R (R Z4791 u22 22) u72 72) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2133,Z5436,Z2133,Z2133⟩,⟨Z2912,(R Z6322 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R Z588 u44 44),(R Z3980 u72 72),(R Z7439 u44 44),(R Z588 u44 44)⟩,⟨Z1403,(R (R Z4940 u22 22) u86 86),Z1403,Z1403⟩,⟨(R u100 Z2288 100),Z5826,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u127 Z3154 127),(R Z6557 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4256 u22 22) u86 86),(R Z7725 u44 44),(R u15 Z733 15)⟩,⟨Z1659,(R (R Z5083 u22 22) u86 86),Z1659,Z1659⟩,⟨Z2469,Z6016,Z2469,Z2469⟩,⟨(R u127 Z3296 127),(R Z6719 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3355,(R Z6821 u92 92),(R u65 Z24 65)⟩,⟨Z758,(R (R Z4303 u22 22) u86 86),Z7804,Z758⟩,⟨Z1782,Z5169,Z1782,Z1782⟩,⟨(R u113 Z2525 113),Z6068,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3595,(R Z7048 u44 44),(R u1 Z195 1)⟩,⟨(R u24 Z977 24),Z4704,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2001,(R (R Z5349 u22 22) u86 86),Z2001,Z2001⟩,⟨(R Z2775 u22 22),(R Z6214 u44 44),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z466,Z3767,(R Z7236 u92 92),Z466⟩,⟨Z1247,(R Z4857 u72 72),Z1247,Z1247⟩,⟨(R u122 Z2172 122),Z5601,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 (R u90 Z3001 90) 122),Z6434,(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨(R u15 Z621 15),Z4052,(R Z7635 u92 92),(R u15 Z621 15)⟩,⟨Z1481,Z5005,Z1481,Z1481⟩,⟨Z2348,Z5849,Z2348,Z2348⟩,⟨Z3218,(R Z6604 u104 104),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3432,(R Z6876 u44 44),(R u1 Z43 1)⟩,⟨(R u79 Z794 79),Z4428,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z1859 100),(R (R Z5195 u22 22) u86 86),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2544 49),Z6106,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3639,(R (R Z7111 u92 92) u104 104),(R u65 Z238 65)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),(R Z4744 u72 72),(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5371 u22 22) u86 86),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z2821 63),Z6252,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u90 Z499 90),Z3858,(R (R Z7273 u44 44) u104 104),(R u90 Z499 90)⟩,⟨(R u90 Z1319 90),(R Z4892 u72 72),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2212 u44 44),Z5648,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3050 127),(R Z6478 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z677,Z4120,(R (R Z7669 u92 92) u104 104),Z677⟩,⟨Z1529,Z5040,Z1529,Z1529⟩,⟨Z2377,Z5922,Z2377,Z2377⟩,⟨(R u127 Z3251 127),(R Z6639 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3493,(R Z6929 u116 116),(R u1 Z101 1)⟩,⟨(R u90 Z904 90),Z4510,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u102 Z1900 102),Z5262,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2608 49),(R Z6144 u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3686,Z7133,(R u15 Z315 15)⟩,⟨(R Z1072 u86 86),(R Z4767 u72 72),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2109,(R (R Z5408 u22 22) u86 86),Z2109,Z2109⟩,⟨(R u24 Z2869 24),Z6280,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R u79 Z550 79),Z3883,(R Z7350 u116 116),(R u79 Z550 79)⟩,⟨Z1366,Z4917,Z1366,Z1366⟩,⟨(R u100 Z2273 100),Z5740,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u122 Z3109 122),Z6534,(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨Z717,Z4176,(R Z7702 u116 116),Z717⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5058,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2397,Z5988,Z2397,Z2397⟩,⟨(R u63 Z3268 63),(R (R Z6680 u44 44) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z152,Z3547,(R Z6994 u104 104),Z152⟩,⟨Z952,Z4652,Z952,Z952⟩,⟨(R u102 Z1969 102),(R (R Z5316 u22 22) u86 86),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2705 49),(R Z6186 u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z375,Z3724,(R Z7176 u92 92),Z375⟩,⟨Z1181,(R (R (R Z4795 u22 22) u72 72) u86 86),Z1181,Z1181⟩,⟨Z2141,Z5457,Z2141,Z2141⟩,⟨(R u49 Z2930 49),Z6336,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z593,(R Z3992 u72 72),(R Z7450 u116 116),Z593⟩,⟨Z1413,(R (R Z4946 u22 22) u86 86),Z1413,Z1413⟩,⟨Z2301,Z5830,Z2301,Z2301⟩,⟨(R u127 Z3165 127),Z6562,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4269 u22 22) u86 86),(R Z7741 u104 104),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5087 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2478,Z6024,Z2478,Z2478⟩,⟨(R u127 Z3300 127),Z6731,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3321,Z6753,(R u1 Z6 1)⟩,⟨(R u79 Z746 79),(R (R Z4284 u22 22) u86 86),(R (R Z7751 u104 104) u116 116),(R u79 Z746 79)⟩,⟨Z1712,Z5120,Z1712,Z1712⟩,⟨(R Z2504 u104 104),Z6038,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R Z166 u36 36),Z3557,(R (R Z7019 u104 104) u116 116),(R Z166 u36 36)⟩,⟨Z965,Z4660,Z965,Z965⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z5323 u22 22) u86 86),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u49 Z2719 49),Z6196,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3745,(R Z7220 u104 104),(R u1 Z426 1)⟩,⟨(R u24 Z1191 24),(R Z4809 u72 72),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R (R Z2159 u44 44) u58 58),Z5485,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6404 u92 92),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z606,(R Z4024 u72 72),(R Z7481 u44 44),Z606⟩,⟨Z1447,(R (R Z4951 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2315,Z5836,Z2315,Z2315⟩,⟨Z3191,(R Z6575 u104 104),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,(R (R Z6826 u92 92) u116 116),(R u65 Z31 65)⟩,⟨(R u15 Z763 15),(R (R Z4312 u22 22) u86 86),(R Z7833 u44 44),(R u15 Z763 15)⟩,⟨(R Z1789 u36 36),Z5174,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2530 113),(R Z6076 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3613,(R Z7063 u44 44),(R u1 Z207 1)⟩,⟨(R u24 Z982 24),Z4720,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2019,(R (R Z5356 u22 22) u86 86),Z2019,Z2019⟩,⟨Z2781,(R Z6222 u116 116),Z2781,Z2781⟩⟩,⟨⟨(R Z482 u26 26),Z3795,Z7246,(R Z482 u26 26)⟩,⟨Z1261,(R Z4880 u72 72),Z1261,Z1261⟩,⟨(R u122 Z2178 122),Z5625,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u122 Z3008 122),Z6444,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R u79 Z645 79),Z4076,(R (R Z7645 u92 92) u104 104),(R u79 Z645 79)⟩,⟨Z1497,Z5011,Z1497,Z1497⟩,⟨Z2355,Z5857,Z2355,Z2355⟩,⟨Z3227,(R Z6618 u116 116),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3452,Z6891,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4460,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R Z5202 u22 22) u86 86),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6120,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3647,Z7118,(R (R Z270 u22 22) u38 38)⟩,⟨Z1023,(R Z4750 u72 72),Z1023,Z1023⟩,⟨Z2084,(R (R Z5394 u22 22) u86 86),Z2084,Z2084⟩,⟨(R u127 Z2841 127),Z6262,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u90 Z504 90),Z3866,(R Z7280 u116 116),(R u90 Z504 90)⟩,⟨(R u90 Z1331 90),(R Z4898 u72 72),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2229,Z5701,Z2229,Z2229⟩,⟨(R u127 Z3062 127),(R Z6487 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z691,Z4140,(R (R (R Z7679 u44 44) u92 92) u116 116),Z691⟩,⟨(R u90 Z1538 90),Z5046,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u102 Z2383 102),Z5960,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3256 127),(R Z6646 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3503,(R Z6972 u92 92),(R u65 Z115 65)⟩,⟨Z923,Z4621,Z923,Z923⟩,⟨Z1911,Z5289,Z1911,Z1911⟩,⟨(R u113 Z2635 113),Z6156,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3697,Z7148,(R u79 Z343 79)⟩,⟨(R u24 Z1132 24),(R Z4781 u72 72),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2116,(R (R Z5413 u22 22) u86 86),Z2116,Z2116⟩,⟨(R u24 Z2878 24),Z6298,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z562,Z3906,(R Z7383 u44 44),Z562⟩,⟨(R Z1390 u92 92),Z4924,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2281,Z5818,Z2281,Z2281⟩,⟨(R u63 Z3128 63),(R Z6543 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z722,(R (R Z4190 u22 22) u86 86),(R Z7714 u104 104),Z722⟩,⟨(R u24 Z1624 24),(R (R Z5073 u22 22) u86 86),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5998,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),Z6694,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3326,(R Z6767 u92 92),(R u1 Z12 1)⟩,⟨(R u79 Z750 79),(R (R Z4292 u22 22) u86 86),Z7757,(R u79 Z750 79)⟩,⟨(R Z1736 u36 36),Z5137,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2511 49),Z6052,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3572,(R Z7029 u44 44),(R u100 Z177 100)⟩,⟨Z970,Z4678,Z970,Z970⟩,⟨Z1978,(R (R Z5340 u22 22) u86 86),Z1978,Z1978⟩,⟨(R u113 Z2733 113),Z6204,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3759,(R Z7229 u92 92),(R u65 Z441 65)⟩,⟨(R u24 Z1201 24),(R Z4835 u72 72),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u122 Z2165 122),Z5506,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u113 Z2956 113),Z6414,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4036 u72 72),Z7595,(R Z614 u92 92)⟩,⟨Z1455,Z4984,Z1455,Z1455⟩,⟨Z2319,Z5842,Z2319,Z2319⟩,⟨(R Z3200 u58 58),Z6588,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3395,Z6837,(R u1 Z36 1)⟩,⟨(R u15 Z767 15),Z4344,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1799 100),Z5178,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2534 113),Z6088,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3618,Z7078,(R u65 Z221 65)⟩,⟨Z986,Z4732,Z986,Z986⟩,⟨(R Z2027 u104 104),(R (R Z5362 u22 22) u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u102 Z2791 102),Z6234,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z486,Z3811,Z7255,Z486⟩,⟨(R u90 Z1267 90),(R Z4884 u72 72),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u122 Z2182 122),Z5635,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3018,(R Z6460 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z656 79),Z4098,(R Z7650 u92 92),(R u79 Z656 79)⟩,⟨Z1504,Z5032,Z1504,Z1504⟩,⟨Z2364,Z5863,Z2364,Z2364⟩,⟨(R u63 Z3238 63),(R Z6630 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3462,Z6906,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4486,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1891,(R (R Z5206 u22 22) u86 86),Z1891,Z1891⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6128,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩⟩,⟨⟨(R u102 Z282 102),Z3663,Z7122,(R u102 Z282 102)⟩,⟨(R Z1048 u22 22),(R Z4760 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2093,(R (R Z5399 u22 22) u86 86),Z2093,Z2093⟩,⟨(R u127 Z2850 127),(R Z6268 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z519 15),Z3875,(R Z7290 u116 116),(R u15 Z519 15)⟩,⟨(R (R u90 Z1335 90) u92 92),(R Z4902 u72 72),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2237,Z5729,Z2237,Z2237⟩,⟨Z3080,Z6500,Z3080,Z3080⟩⟩,⟨⟨Z696,Z4160,(R Z7690 u104 104),Z696⟩,⟨(R Z1550 u86 86),Z5050,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2387,Z5968,Z2387,Z2387⟩,⟨(R u127 Z3260 127),(R Z6656 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3521,(R Z6978 u92 92),(R u65 Z126 65)⟩,⟨Z939,Z4628,Z939,Z939⟩,⟨(R u102 Z1956 102),Z5296,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2658,Z6164,Z2658,Z2658⟩⟩,⟨⟨(R u24 Z356 24),Z3707,(R Z7156 u104 104),(R u24 Z356 24)⟩,⟨Z1167,(R (R (R Z4786 u22 22) u72 72) u86 86),Z1167,Z1167⟩,⟨Z2125,(R (R Z5417 u22 22) u86 86),Z2125,Z2125⟩,⟨(R (R Z2909 u88 88) u104 104),Z6312,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z577,Z3946,(R Z7424 u92 92),Z577⟩,⟨Z1400,Z4935,Z1400,Z1400⟩,⟨(R u100 Z2285 100),Z5823,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u127 Z3151 127),(R Z6551 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4228,Z7719,(R u15 Z730 15)⟩,⟨(R Z1655 u92 92),(R (R Z5080 u22 22) u86 86),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6004 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),(R Z6704 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,(R Z6818 u92 92),(R u65 Z21 65)⟩,⟨(R u79 Z754 79),(R (R Z4300 u22 22) u86 86),(R Z7766 u116 116),(R u79 Z754 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5166,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2518 49),Z6062,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3585,Z7043,(R u100 Z187 100)⟩,⟨Z974,Z4694,Z974,Z974⟩,⟨Z1984,(R (R Z5346 u22 22) u86 86),Z1984,Z1984⟩,⟨Z2750,Z6210,Z2750,Z2750⟩⟩,⟨⟨Z459,Z3763,(R (R Z7233 u44 44) u92 92),Z459⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z4854 u72 72),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2169,Z5596,Z2169,Z2169⟩,⟨(R u122 (R u90 Z2995 90) 122),Z6428,(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨Z618,(R Z4040 u72 72),(R Z7630 u116 116),Z618⟩,⟨Z1470,Z4990,Z1470,Z1470⟩,⟨Z2344,Z5846,Z2344,Z2344⟩,⟨(R u122 Z3208 122),Z6596,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3417,(R (R Z6866 u104 104) u116 116),(R u1 Z40 1)⟩,⟨(R u79 Z788 79),Z4368,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1846 100),Z5187,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2540 113),Z6096,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3633,(R Z7108 u92 92),(R u65 Z232 65)⟩,⟨Z990,(R Z4738 u72 72),Z990,Z990⟩,⟨Z2039,(R (R Z5368 u22 22) u86 86),Z2039,Z2039⟩,⟨Z2806,(R Z6246 u92 92),Z2806,Z2806⟩⟩,⟨⟨(R u90 Z495 90),Z3823,(R Z7267 u44 44),(R u90 Z495 90)⟩,⟨Z1277,(R Z4889 u72 72),Z1277,Z1277⟩,⟨Z2204,Z5639,Z2204,Z2204⟩,⟨(R u63 Z3037 63),(R Z6472 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4110,(R (R Z7662 u44 44) u92 92),(R u79 Z660 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5037,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R Z2372 u38 38),Z5869,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3248 127),(R (R Z6635 u44 44) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,(R Z6912 u44 44),(R u1 Z91 1)⟩,⟨(R Z887 u22 22),Z4496,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1896 u38 38),Z5244,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2597 49),Z6140,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3680,Z7126,(R u15 Z308 15)⟩,⟨Z1069,(R Z4764 u72 72),Z1069,Z1069⟩,⟨Z2105,(R (R Z5404 u22 22) u86 86),Z2105,Z2105⟩,⟨Z2860,(R Z6275 u44 44),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z543 79),Z3880,(R (R Z7338 u44 44) u92 92),(R u79 Z543 79)⟩,⟨Z1349,Z4913,Z1349,Z1349⟩,⟨Z2269,Z5736,Z2269,Z2269⟩,⟨(R Z3096 u44 44),(R Z6514 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z714,Z4170,(R Z7694 u116 116),Z714⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5054,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u102 Z2391 102),(R Z5982 u92 92),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3265 63),Z6668,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z139,Z3536,(R Z6987 u44 44),Z139⟩,⟨Z949,Z4638,Z949,Z949⟩,⟨(R u102 Z1960 102),Z5310,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2672 u36 36),Z6176,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u24 Z369 24),Z3718,(R (R Z7164 u44 44) u116 116),(R u24 Z369 24)⟩,⟨(R Z1177 u88 88),(R (R (R Z4792 u22 22) u72 72) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2134,Z5439,Z2134,Z2134⟩,⟨(R u49 Z2926 49),(R Z6323 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z589 u44 44),(R Z3984 u72 72),(R Z7441 u116 116),(R Z589 u44 44)⟩,⟨Z1404,(R (R Z4941 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2291,Z5827,Z2291,Z2291⟩,⟨(R u127 Z3162 127),(R Z6558 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4262 u22 22) u86 86),(R Z7727 u116 116),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5084 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2475 u44 44),(R Z6018 u116 116),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3297 127),Z6720,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,(R (R Z6822 u92 92) u104 104),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R (R Z4304 u22 22) u86 86),(R Z7808 u44 44),(R u15 Z759 15)⟩,⟨Z1783,Z5170,Z1783,Z1783⟩,⟨(R u113 Z2526 113),Z6070,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3596,Z7049,(R u1 Z199 1)⟩,⟨Z978,Z4708,Z978,Z978⟩,⟨Z2002,(R (R Z5350 u22 22) u86 86),Z2002,Z2002⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6215 u44 44),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z472,Z3773,(R Z7241 u104 104),Z472⟩,⟨(R Z1256 u26 26),(R Z4876 u72 72),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2173,Z5603,Z2173,Z2173⟩,⟨(R u122 Z3002 122),Z6436,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4058 u22 22) u86 86),(R (R Z7636 u92 92) u104 104),(R u15 Z622 15)⟩,⟨Z1482,Z5007,Z1482,Z1482⟩,⟨Z2349,Z5853,Z2349,Z2349⟩,⟨(R u122 Z3220 122),Z6608,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3433,(R Z6881 u116 116),(R u1 Z44 1)⟩,⟨(R Z810 u72 72),Z4440,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R Z5196 u22 22) u86 86),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u49 Z2545 49),Z6108,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3641,(R (R Z7113 u44 44) u92 92),(R u65 Z239 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z4746 u72 72),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5372 u22 22) u86 86),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),Z6254,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z500,Z3860,(R Z7274 u104 104),Z500⟩,⟨(R u90 Z1320 90),(R Z4894 u72 72),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2214 u44 44),Z5650,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3051 127),(R Z6480 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z678,(R (R Z4126 u22 22) u86 86),(R (R (R Z7670 u92 92) u104 104) u116 116),Z678⟩,⟨Z1530,Z5041,Z1530,Z1530⟩,⟨Z2378,(R Z5935 u44 44),Z2378,Z2378⟩,⟨(R u127 Z3252 127),(R Z6640 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3495,(R Z6941 u44 44),(R u1 Z102 1)⟩,⟨(R u90 Z905 90),Z4512,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u102 Z1901 102),Z5263,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2610 49),Z6148,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3688,(R Z7134 u116 116),(R u15 Z318 15)⟩,⟨(R Z1074 u86 86),(R (R (R Z4768 u22 22) u72 72) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2110,(R (R Z5409 u22 22) u86 86),Z2110,Z2110⟩,⟨Z2871,(R Z6282 u116 116),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z551 79),Z3884,(R Z7355 u104 104),(R u79 Z551 79)⟩,⟨Z1367,Z4919,Z1367,Z1367⟩,⟨(R u100 Z2276 100),Z5747,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R (R Z3122 u92 92) u116 116),Z6536,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨Z718,Z4180,(R Z7707 u44 44),Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5062,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2401,Z5990,Z2401,Z2401⟩,⟨(R u63 Z3269 63),(R Z6682 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z158,Z3550,(R Z6996 u44 44),Z158⟩,⟨Z960,Z4653,Z960,Z960⟩,⟨(R u102 Z1970 102),(R (R Z5319 u22 22) u86 86),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2706 49),(R Z6188 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z406,Z3733,(R Z7181 u104 104),Z406⟩,⟨(R u24 Z1187 24),(R (R (R Z4796 u22 22) u72 72) u86 86),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2143,Z5458,Z2143,Z2143⟩,⟨(R u49 Z2932 49),(R Z6338 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z595,(R Z4000 u72 72),(R (R Z7469 u44 44) u104 104),Z595⟩,⟨Z1414,(R (R Z4947 u22 22) u86 86),Z1414,Z1414⟩,⟨Z2302,Z5831,Z2302,Z2302⟩,⟨(R u127 Z3166 127),Z6564,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4270 u22 22) u86 86),(R Z7743 u44 44),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5090,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2479 u44 44),Z6030,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3316,(R Z6736 u92 92),Z3316,Z3316⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36897 ok36897)
