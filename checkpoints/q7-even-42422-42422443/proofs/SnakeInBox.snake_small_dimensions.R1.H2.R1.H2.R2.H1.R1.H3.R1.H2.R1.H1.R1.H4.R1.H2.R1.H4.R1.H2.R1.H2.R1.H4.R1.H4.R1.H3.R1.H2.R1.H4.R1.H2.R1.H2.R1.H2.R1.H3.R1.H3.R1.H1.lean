import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s36879 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293461) (lf 8560262118987189125158) (lf 57349)) (node (lf 121506572181645) (lf 1135006070465912884) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035945575395639430) (lf 1116992771199516716) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 7785406520) (lf 7047274535) (lf 7047274535))) (node (node (lf 4899151881) (lf 3457353) (lf 103361878130744) (lf 4899151881)) (node (lf 8486322024707295297670) (lf 702640711539064848) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1974479) (lf 7896134304032744914996) (lf 1974479) (lf 1974479)) (node (lf 7584211047) (lf 5460866824533992112136) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187983) (lf 3252619) (lf 1044942873474957380) (lf 1187983)) (node (lf 8929061901273753084066) (lf 837753097467297816) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 66526426882073) (lf 9298167932724164952142) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130803) (lf 7969876220142187741192) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429905047) (lf 819744752848519196) (lf 14429905047) (lf 14429905047)) (node (lf 1126003273486450858) (lf 819740897712635932) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16980353181) (lf 1062926485121916940) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609606910172) (lf 8707754992490189996044) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1335435) (lf 3440927) (lf 93466273447978) (lf 1335435)) (node (lf 516119) (lf 1080966176089964602) (lf 516119) (lf 516119)) (node (lf 12175328519692063694914) (lf 1135020364117164076) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 66528037642313) (lf 1044957722250641476) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624254603) (lf 3277139) (lf 972888576092618808) (lf 13624254603)) (node (lf 58827831894059) (lf 6641611572038928285712) (lf 58827831894059) (lf 58827831894059)) (node (lf 16309248211) (lf 9150593965840568942644) (lf 16309248211) (lf 16309248211)) (node (lf 70926084186217) (lf 6936642379230459625480) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12013707411) (lf 3506557) (lf 1044956067614490716) (lf 12013707411)) (node (lf 4094074901) (lf 6862999526919656341528) (lf 4094074901) (lf 4094074901)) (node (lf 16711884953) (lf 9298276025712291807322) (lf 16711884953) (lf 16711884953)) (node (lf 70926621122617) (lf 8707908112678497615880) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 119307280507029) (lf 107214463729708) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685107357) (lf 8043591149838238384156) (lf 12685107357) (lf 12685107357)) (node (lf 106390194929471084095537184) (lf 1004423673115541524) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105583) (lf 6936777493816350752788) (lf 2105583) (lf 2105583)))) (node (node (node (lf 9463472261) (lf 3408175) (lf 8707854088174666743850) (lf 9463472261)) (node (lf 6509830173) (lf 1135020366734786638) (lf 6509830173) (lf 6509830173)) (node (lf 14832722117) (lf 6862999539014284247086) (lf 14832722117) (lf 14832722117)) (node (lf 7449960523) (lf 1004418179181199434) (lf 7449960523) (lf 7449960523))) (node (node (lf 10537246859) (lf 3277149) (lf 120954064437304) (lf 10537246859)) (node (lf 59926403964941) (lf 981863889644355600) (lf 59926403964941) (lf 59926403964941)) (node (lf 120960776290452) (lf 1008908577555415098) (lf 120960776290452) (lf 120960776290452)) (node (lf 2105585) (lf 6936741458422261956616) (lf 2105585) (lf 2105585))) (node (node (lf 10182836931262867980292) (lf 878301992559493136) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135801968418983) (lf 7600896311467144855576) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407790235) (lf 1004410478170505224) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905708339416) (lf 7305676342096147333132) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10537361555) (lf 123158389325868) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 8043744272225569259548) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 122606955462698) (lf 1876163) (lf 1876163)) (node (lf 17249050865) (lf 7305793440084505690132) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10134560903) (lf 3440955) (lf 8560172053591711318066) (lf 10134560903)) (node (lf 434221) (lf 1135043458626453624) (lf 434221) (lf 434221)) (node (lf 1062970471896088716) (lf 8264961099116549947444) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 68727060930661) (lf 122609640308818) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11745222791) (lf 3178861) (lf 972880881390387260) (lf 11745222791)) (node (lf 1071952929991475342) (lf 702645107706527768) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441649815) (lf 1135024762163740744) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528306159669) (lf 882780298319167496) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 6641530511650192507012) (lf 783715955561054232) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 66524279119897) (lf 8043744270026546003992) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101305051) (lf 801717705861644300) (lf 15101305051) (lf 15101305051)) (node (lf 9298289549712696230074) (lf 990868890009927692) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569877) (lf 1008901984982138926) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630279) (lf 1008901980485435436) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 1062972119552196658) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 882796790993584166) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3424537) (lf 801734195918815274) (lf 155659)) (node (lf 8117288054694580748428) (lf 963877534855512118) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 40136939708425) (lf 1080966172666970156) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 1004423675799896124) (lf 15638257863) (lf 15638257863))) (node (node (lf 79174032212100) (lf 3244363) (lf 972885277557686328) (lf 79174032212100)) (node (lf 3825524745) (lf 9297861653864642740240) (lf 3825524745) (lf 3825524745)) (node (lf 1974497) (lf 9150512901047276126260) (lf 1974497) (lf 1974497)) (node (lf 7449731119) (lf 6936606350433440595976) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715085) (lf 3424633) (lf 8707836089169320017990) (lf 10805715085)) (node (lf 1482805) (lf 981868287690637336) (lf 1482805) (lf 1482805)) (node (lf 66526426767385) (lf 9298140915524447191126) (lf 66526426767385) (lf 66526426767385)) (node (lf 16577880279) (lf 882780301540491272) (lf 16577880279) (lf 16577880279))) (node (node (lf 48929945346069) (lf 927848736091652124) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548349) (lf 963856087935975452) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 1004393986301149204) (lf 778327) (lf 778327)) (node (lf 1139548160517701820) (lf 8707836057283482812428) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 8707709972986590625834) (lf 7158066364012550996100)) (node (lf 1319055) (lf 1135014320964337722) (lf 1319055) (lf 1319055)) (node (lf 99740291233317385788735498) (lf 1117010363385823276) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108807751488355205487820872) (lf 122608700784708) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13624369291) (lf 3424599) (lf 111058459639864) (lf 13624369291)) (node (lf 10994736881380318601226) (lf 810727102596153360) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 14832836819) (lf 9298276004821570879540) (lf 14832836819) (lf 14832836819)) (node (lf 1657395039200723052) (lf 8559955857719852957704) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12013756563) (lf 3441023) (lf 12013756563) (lf 12013756563)) (node (lf 103366241173652) (lf 8043591147639215128600) (lf 103366241173652) (lf 103366241173652)) (node (lf 51133398278219) (lf 9298276037806919712880) (lf 51133398278219) (lf 51133398278219)) (node (lf 66527500640313) (lf 7231790286609372577804) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 119307280490633) (lf 102265520603180) (lf 119307280490633) (lf 119307280490633)) (node (lf 139100906021021) (lf 9297969746852769595420) (lf 139100906021021) (lf 139100906021021)) (node (lf 17248821465) (lf 122605479559188) (lf 17248821465) (lf 17248821465)) (node (lf 2056415) (lf 801722105317441556) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221601413) (lf 3522863) (lf 891810587452309554) (lf 13221601413)) (node (lf 10805813401) (lf 1117010368419266646) (lf 10805813401) (lf 10805813401)) (node (lf 14832722061) (lf 8855247898978539700270) (lf 14832722061) (lf 14832722061)) (node (lf 16846266603) (lf 1044946171204460618) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 3375457) (lf 7305793462074738245692) (lf 1171471)) (node (lf 59927477723149) (lf 1134986279256653840) (lf 59927477723149) (lf 59927477723149)) (node (lf 1761367) (lf 9150548933142830039098) (lf 1761367) (lf 1761367)) (node (lf 7986896979) (lf 8117333079141820743688) (lf 7986896979) (lf 7986896979))) (node (node (lf 10268876947) (lf 107212047974416) (lf 10268876947) (lf 10268876947)) (node (lf 135252212596902) (lf 9150422813661565763608) (lf 135252212596902) (lf 135252212596902)) (node (lf 9224371956933029609626) (lf 1004421473286946824) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615707) (lf 8707628891700623392780) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111123) (lf 136350381572140) (lf 14698111123) (lf 14698111123)) (node (lf 1614019) (lf 9298122869240100470812) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 990885382885965866) (lf 1892547) (lf 1892547)) (node (lf 17249018081) (lf 8707836061681529323540) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 8560181060790966075442) (lf 13355835527)) (node (lf 1315106070263595012) (lf 6715299469142098378768) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 61028197556239) (lf 8043618184630142189620) (lf 61028197556239) (lf 61028197556239)) (node (lf 13429734148749317144620) (lf 1062972122102333528) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1187857) (lf 3342701) (lf 8707908141265799938108) (lf 1187857)) (node (lf 16107552912) (lf 6862891440528599253016) (lf 16107552912) (lf 16107552912)) (node (lf 135804116066455) (lf 1135026961187029064) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724936103172250681444) (lf 972852292208754696) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3691192343) (lf 927848735823216664) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 9298122867041077215256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853149) (lf 882782499154460684) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366109) (lf 7231970430594467725324) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280084) (lf 1135002774548742190) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 56630687948871) (lf 98960878764076) (lf 56630687948871) (lf 56630687948871)) (node (lf 893029) (lf 107758515421240) (lf 893029) (lf 893029)) (node (lf 3260685) (lf 972868784883171366) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 882798990016839722) (lf 1204357)) (node (lf 8117414157133615890572) (lf 1080971125167358006) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57730333745221) (lf 123151745351724) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 909834883244310596) (lf 16577781959) (lf 16577781959))) (node (node (lf 1138699) (lf 3359055) (lf 107759924707384) (lf 1138699)) (node (lf 860217) (lf 79169669398544) (lf 860217) (lf 860217)) (node (lf 1728595) (lf 8855401024664405458996) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 7748263089678137262088) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 3539321) (lf 8707908146763358076998) (lf 1204243)) (node (lf 4094074931) (lf 1134990677302935576) (lf 4094074931) (lf 4094074931)) (node (lf 15101272279) (lf 9150666042126304673878) (lf 15101272279) (lf 15101272279)) (node (lf 16577650871) (lf 8117513223126915891208) (lf 16577650871) (lf 16577650871))) (node (node (lf 48932092846089) (lf 1008913529384468508) (lf 48932092846089) (lf 48932092846089)) (node (lf 33539064438813) (lf 1116978477548273692) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827031) (lf 882786897200971796) (lf 1827031) (lf 1827031)) (node (lf 1056879) (lf 1062926485658894348) (lf 1056879) (lf 1056879)))) (node (node (node (lf 73733) (lf 3326245) (lf 8707746001783609655338) (lf 73733)) (node (lf 1826971) (lf 123158389325896) (lf 1826971) (lf 1826971)) (node (lf 15772377291) (lf 1117012562409111596) (lf 15772377291) (lf 15772377291)) (node (lf 1117024664621465828) (lf 1004421477447696454) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 15944059559947) (lf 3277145) (lf 1062964968028782648) (lf 15944059559947)) (node (lf 1053944579064422562) (lf 8264952072126085890064) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14832787605) (lf 1116992771199664182) (lf 14832787605) (lf 14832787605)) (node (lf 16175194349) (lf 747672308692598792) (lf 16175194349) (lf 16175194349))) (node (node (lf 15944596496403) (lf 95668450910254) (lf 15944596496403) (lf 15944596496403)) (node (lf 103366241173652) (lf 9297969744653746339864) (lf 103366241173652) (lf 103366241173652)) (node (lf 51133398212635) (lf 122610042732607) (lf 51133398212635) (lf 51133398212635)) (node (lf 113643491687329514818043960) (lf 747674507715854348) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 972865490711134356) (lf 13086818348) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1135011022429913244) (lf 981870486714122268) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 942181) (lf 1004411579695415334) (lf 942181) (lf 942181)) (node (lf 2105473) (lf 909808493555810324) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1543577607) (lf 3326259) (lf 1044932977064607794) (lf 1543577607)) (node (lf 10805780625) (lf 1117012567442522202) (lf 10805780625) (lf 10805780625)) (node (lf 1613965) (lf 1080959575597318190) (lf 1613965) (lf 1613965)) (node (lf 16040943787) (lf 111058459811914) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301739535) (lf 3490145) (lf 7969885255928744820796) (lf 5301739535)) (node (lf 11745452199) (lf 9150548910053085855760) (lf 11745452199) (lf 11745452199)) (node (lf 65426915254343) (lf 1008919572671742024) (lf 65426915254343) (lf 65426915254343)) (node (lf 7718199347) (lf 7231925392399170682888) (lf 7718199347) (lf 7718199347))) (node (node (lf 99516339658901) (lf 1008913528579162128) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825655861) (lf 1008889885857742872) (lf 3825655861) (lf 3825655861)) (node (lf 53332555816989) (lf 1062972116733624328) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599019) (lf 7748434228663000907788) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618171440365453450) (lf 810743601377476654) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 8855446047466539712540) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 122607492333618) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 6936741474914936373286) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7305658333200028598407) (lf 3260741) (lf 945853786067976242) (lf 7305658333200028598407)) (node (lf 6912663591) (lf 7895891089861657165840) (lf 6912663591) (lf 6912663591)) (node (lf 13893198023) (lf 9297996781644673400884) (lf 13893198023) (lf 13893198023)) (node (lf 139104396091627) (lf 1062970465587028060) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10035172900632860393480) (lf 3441009) (lf 891820486144081988) (lf 10035172900632860393480)) (node (lf 32439284424723) (lf 8043483061248158040088) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798002144061472918) (lf 1117024657037197384) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724936103172250566708) (lf 74774575775752) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10268893331) (lf 1080971123154092056) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393267) (lf 9298140881439586730008) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843421) (lf 1004413776973873164) (lf 1843421) (lf 1843421)) (node (lf 114852675792889672658419804) (lf 8707709956493916209164) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86322065875085) (lf 981891933230809140) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217785703672605851654) (lf 1008905279020367916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 122609103093816) (lf 15906709733) (lf 15906709733)) (node (lf 3408145) (lf 91267250192422) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 972870983906426922) (lf 1204359)) (node (lf 516129) (lf 963877535123947578) (lf 516129) (lf 516129)) (node (lf 12101532535098123534344) (lf 981897974504865836) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1908841) (lf 1004421477313478724) (lf 1908841) (lf 1908841))) (node (node (lf 5033517067) (lf 3490127) (lf 1044943972181000248) (lf 5033517067)) (node (lf 1400875) (lf 1008885487811002384) (lf 1400875) (lf 1400875)) (node (lf 12470512451469747699730) (lf 8855419039062914973748) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16040714415) (lf 8707493781512778776584) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422773267) (lf 3391869) (lf 8707908148962381332554) (lf 3422773267)) (node (lf 4094107701) (lf 8264925054926368129048) (lf 4094107701) (lf 4094107701)) (node (lf 123709622509721) (lf 9150593986731289870426) (lf 123709622509721) (lf 123709622509721)) (node (lf 66528440393817) (lf 972852294088065032) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 84628054252196339615170568) (lf 1134996726765027356) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723570810925) (lf 6862999529118679597084) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555800609) (lf 1004413777510744084) (lf 53332555800609) (lf 53332555800609)) (node (lf 909375) (lf 6567806583544469602324) (lf 909375) (lf 909375)))) (node (node (node (lf 4630618117) (lf 3244331) (lf 891806192492920874) (lf 4630618117)) (node (lf 999887088542466190) (lf 138546787188803) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1663173) (lf 1135030259721961516) (lf 1663173) (lf 1663173)) (node (lf 136355549880548) (lf 1062972120894373958) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 9887652990688889487364) (lf 3490139) (lf 1062968266563715128) (lf 9887652990688889487364)) (node (lf 3020251149) (lf 9150404794865009737744) (lf 3020251149) (lf 3020251149)) (node (lf 14564237461) (lf 9150593966940080570422) (lf 14564237461) (lf 14564237461)) (node (lf 16175177961) (lf 8560036922513145774088) (lf 16175177961) (lf 16175177961))) (node (node (lf 83417800140907063963435012) (lf 89619861700624) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 65424633258007) (lf 8855256894083166552088) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003542139083) (lf 1004393985495842824) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956185305) (lf 747674511742386188) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1269787) (lf 117660831105068) (lf 1269787) (lf 1269787)) (node (lf 1548449) (lf 1134992876326420508) (lf 1548449) (lf 1548449)) (node (lf 13060808272824844976194) (lf 1004423674323501094) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8658034801) (lf 1062930883168108564) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4764852231) (lf 3506487) (lf 8707709977384637136946) (lf 4764852231)) (node (lf 1843361) (lf 1135030262339436640) (lf 1843361) (lf 1843361)) (node (lf 15906611397) (lf 9150548926545760272430) (lf 15906611397) (lf 15906611397)) (node (lf 9224444023324234301610) (lf 1004423677276291154) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956875) (lf 3260771) (lf 8560199080687033729084) (lf 9731956875)) (node (lf 16040452263) (lf 9150593946049359642640) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 981902372551442504) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315699) (lf 8560090965708674318344) (lf 16846315699) (lf 16846315699))) (node (node (lf 12147957909) (lf 1135014318145765392) (lf 12147957909) (lf 12147957909)) (node (lf 8120639543) (lf 8265069170114444247064) (lf 8120639543) (lf 8120639543)) (node (lf 1567305453124927516) (lf 1004384090159480844) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846315707) (lf 891789696731381772) (lf 16846315707) (lf 16846315707))) (node (node (lf 18143888187405) (lf 927837191689322542) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940559313576148996) (lf 9298275991627431346204) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8929278100447367282850) (lf 1004421476105519154) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 6936777503711955402790) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1677795333) (lf 3211591) (lf 972880879511109688) (lf 1677795333)) (node (lf 819750800901554310) (lf 9150269686876188377104) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893165199) (lf 1008905279020531764) (lf 13893165199) (lf 13893165199)) (node (lf 16980484325) (lf 127551134302303) (lf 16980484325) (lf 16980484325))) (node (node (lf 1224996691971768328) (lf 3539313) (lf 8560280149878373056580) (lf 1224996691971768328)) (node (lf 102816619602099) (lf 9297861658262689251352) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526963769431) (lf 9150548944137946316878) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986896983) (lf 8117414143935113560072) (lf 7986896983) (lf 7986896983))) (node (node (lf 12282159251) (lf 107212853051420) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 9150666008041444212760) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101304989) (lf 1004421473555382284) (lf 15101304989) (lf 15101304989)) (node (lf 139105067180221) (lf 8560172032700990390284) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88521223348365) (lf 1080971125033140276) (lf 88521223348365) (lf 88521223348365)) (node (lf 118211393151111) (lf 837769590141796396) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892455) (lf 127558314950712) (lf 1892455) (lf 1892455)) (node (lf 3522833) (lf 7305793449980110340134) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 90117) (lf 3326229) (lf 8560280133385698639910) (lf 90117)) (node (lf 121508719730837) (lf 1135014320561684532) (lf 121508719730837) (lf 121508719730837)) (node (lf 8486466157489704943750) (lf 1135007169977434156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 14966227000) (lf 6912794663) (lf 6912794663))) (node (node (lf 79791760533807327459983364) (lf 3490121) (lf 891820483057057848) (lf 79791760533807327459983364)) (node (lf 466983) (lf 8043483056850111528976) (lf 466983) (lf 466983)) (node (lf 1695889) (lf 8043708256622689763380) (lf 1695889) (lf 1695889)) (node (lf 7584211023) (lf 6124949611188743929864) (lf 7584211023) (lf 7584211023))) (node (node (lf 88520417976457) (lf 3277175) (lf 1062957271984472132) (lf 88520417976457)) (node (lf 8929043885775664726162) (lf 83567715909656) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526963769417) (lf 9150666037728258162766) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130791) (lf 8117450172732132589576) (lf 16712130791) (lf 16712130791))) (node (node (lf 7896026202252887867526) (lf 878301993364799516) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1126003273486450842) (lf 837755296490553372) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1826911) (lf 1062972117002059788) (lf 1826911) (lf 1826911)) (node (lf 1153060609606910140) (lf 891789699818504204) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1597579) (lf 3473695) (lf 7969840210036866383914) (lf 1597579)) (node (lf 86441664369572614215221262) (lf 1080971125435793466) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175256455500754599946) (lf 981902372551442476) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121098345) (lf 1062957271447494724) (lf 8121098345) (lf 8121098345))) (node (node (lf 11476787339) (lf 3293523) (lf 990902974870536248) (lf 11476787339)) (node (lf 10994520702001000833034) (lf 7895990169053459496976) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14698569875) (lf 9298167918430513791028) (lf 14698569875) (lf 14698569875)) (node (lf 13577380161132323242088) (lf 7231790284410349322248) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161191059) (lf 3539325) (lf 14161191059) (lf 14161191059)) (node (lf 7852236853) (lf 810731500642664472) (lf 7852236853) (lf 7852236853)) (node (lf 136904298930329) (lf 9150666047623862812768) (lf 136904298930329) (lf 136904298930329)) (node (lf 66528306077785) (lf 1044909888126124040) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 119307280507017) (lf 100066497314860) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091067) (lf 8264952078723155656732) (lf 16980091067) (lf 16980091067)) (node (lf 12987084341976450695200) (lf 1044957719029415956) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 7231925398996240449556) (lf 2105567) (lf 2105567)))) (node (node (node (lf 10000343173) (lf 3440943) (lf 8707908131370195288106) (lf 10000343173)) (node (lf 2214797329) (lf 1135020368882270286) (lf 2214797329) (lf 2214797329)) (node (lf 15906463941) (lf 810743595270570030) (lf 15906463941) (lf 15906463941)) (node (lf 8255266891) (lf 972888576562495562) (lf 8255266891) (lf 8255266891))) (node (node (lf 10537279629) (lf 3293533) (lf 1062977062656868408) (lf 10537279629)) (node (lf 4094009357) (lf 1008885487811231760) (lf 4094009357) (lf 4094009357)) (node (lf 118761350267028) (lf 1080966172667084858) (lf 118761350267028) (lf 118761350267028)) (node (lf 1990771) (lf 7231889363602151653384) (lf 1990771) (lf 1990771))) (node (node (lf 10182836931263069331460) (lf 837759150552727568) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 135801968418967) (lf 7896044216647034552344) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956933029675210) (lf 1004411577682149384) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315186392) (lf 7969759128750899150860) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10537361547) (lf 131952334995500) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 8265105201110486532124) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 882798991828877354) (lf 1876131) (lf 1876131)) (node (lf 17249050849) (lf 8560172037099036901396) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 8707746006181656166450) (lf 11208302727)) (node (lf 368645) (lf 5756068777307456864272) (lf 368645) (lf 368645)) (node (lf 1695823) (lf 8855256909476329340980) (lf 1695823) (lf 1695823)) (node (lf 62129722662957) (lf 1004423677678944344) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 13892706439) (lf 3244397) (lf 8560280145480326545468) (lf 13892706439)) (node (lf 1433745) (lf 6420169582758764707864) (lf 1433745) (lf 1433745)) (node (lf 135804250415255) (lf 1008926169741606984) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329415221) (lf 891787497708126216) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1237015) (lf 837759151089598488) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 8265105198911463276568) (lf 8120639513) (lf 8120639513)) (node (lf 123709890977949) (lf 1004400582834143244) (lf 123709890977949) (lf 123709890977949)) (node (lf 2072701) (lf 1044912086343680012) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569869) (lf 1008913530592428078) (lf 51131384569869) (lf 51131384569869)) (node (lf 47834058006599) (lf 1135002771930857516) (lf 47834058006599) (lf 47834058006599)) (node (lf 860261) (lf 122607492825138) (lf 860261) (lf 860261)) (node (lf 3211529) (lf 891803990382542886) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 9518817189505810874372) (lf 3473689) (lf 7748434245155675324458) (lf 9518817189505810874372)) (node (lf 8117414157133615939732) (lf 981884785264377910) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57730333745223) (lf 113254932742188) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257831) (lf 1044957721713770556) (lf 15638257831) (lf 15638257831))) (node (node (lf 83572078723204) (lf 3260747) (lf 990899676335603768) (lf 83572078723204)) (node (lf 7046897703) (lf 810727101253910544) (lf 7046897703) (lf 7046897703)) (node (lf 1843345) (lf 9298086853637220974644) (lf 1843345) (lf 1843345)) (node (lf 16175194347) (lf 7231754255613330292744) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187981) (lf 3449251) (lf 8560280150977884684358) (lf 1187981)) (node (lf 3825639475) (lf 1008889885857513496) (lf 3825639475) (lf 3825639475)) (node (lf 12691900407449987498056) (lf 8855446079352376918102) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577880247) (lf 8117459179931387346952) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 963877533110681628) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064504365) (lf 981870486713892892) (lf 33539064504365) (lf 33539064504365)) (node (lf 778319) (lf 1004396185324437524) (lf 778319) (lf 778319)) (node (lf 1153060608667254972) (lf 8560280119092047478796) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 1089541) (lf 3227941) (lf 7305793452179133595690) (lf 1089541)) (node (lf 1826977) (lf 113262784528456) (lf 1826977) (lf 1826977)) (node (lf 14698537163) (lf 1135024762163740716) (lf 14698537163) (lf 14698537163)) (node (lf 136905372803303) (lf 909835982755938374) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624500363) (lf 3490135) (lf 972892974139195448) (lf 13624500363)) (node (lf 102816082649227) (lf 7600869285471334072336) (lf 102816082649227) (lf 102816082649227)) (node (lf 14564352197) (lf 963870381587365942) (lf 14564352197) (lf 14564352197)) (node (lf 1657395039200723048) (lf 8707529810309797806088) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14161240211) (lf 3473791) (lf 14161240211) (lf 14161240211)) (node (lf 12617949362) (lf 8264952076524132401176) (lf 12617949362) (lf 12617949362)) (node (lf 67626206978131) (lf 122605479125012) (lf 67626206978131) (lf 67626206978131)) (node (lf 113643749955258445950943320) (lf 7969660049559096819724) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 119307817394313) (lf 107214866432044) (lf 119307817394313) (lf 119307817394313)) (node (lf 12685058205) (lf 837755297430192156) (lf 12685058205) (lf 12685058205)) (node (lf 15101272225) (lf 1004400584578973734) (lf 15101272225) (lf 15101272225)) (node (lf 2023663) (lf 846758097833099284) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221666949) (lf 3162419) (lf 945853783786061874) (lf 13221666949)) (node (lf 10805813393) (lf 1135024766928781398) (lf 10805813393) (lf 10805813393)) (node (lf 15906463885) (lf 9150395804158429397038) (lf 15906463885) (lf 15906463885)) (node (lf 15906726091) (lf 1044957722653294666) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140973579) (lf 3408225) (lf 7969876248729490063420) (lf 1140973579)) (node (lf 1433647) (lf 9150512881256066826256) (lf 1433647) (lf 1433647)) (node (lf 48934106587207) (lf 9150593969139103825978) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986896947) (lf 8560054936911655288840) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537312403) (lf 927848735286345744) (lf 10537312403) (lf 10537312403)) (node (lf 135252212596886) (lf 927825091357114392) (lf 135252212596886) (lf 135252212596886)) (node (lf 9224371956382669815962) (lf 1004423672310235144) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615675) (lf 801717703244398604) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 136352529055788) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 8265123215508996046876) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1044957720505810986) (lf 1892515) (lf 1892515)) (node (lf 2105593) (lf 8707908119275567382548) (lf 2105593) (lf 2105593)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 891810590539431986) (lf 11208417415)) (node (lf 1368103) (lf 6862873421732043227152) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339946054) (lf 8264979113515059462196) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13429788193594314407980) (lf 118755041206360) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9346855575561) (lf 3285391) (lf 1044938475428446268) (lf 9346855575561)) (node (lf 1466419) (lf 702645109585575960) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 1080987063388209224) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724936103172250681396) (lf 990866690986672136) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5838675991) (lf 963859940656201752) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550600218) (lf 8265123213309972791320) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353243) (lf 1004410478438940684) (lf 16980353243) (lf 16980353243)) (node (lf 68727329366077) (lf 7969840193544191967244) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280076) (lf 837768497676632116) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834057990151) (lf 927840484519739436) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564549) (lf 122608700391480) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 990883183661088806) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 891806189405798442) (lf 1335429)) (node (lf 270363) (lf 1135007172595253302) (lf 270363) (lf 270363)) (node (lf 48933166948361) (lf 131948912115756) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 1004413780731969604) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885787659) (lf 3408207) (lf 909835981346619448) (lf 2885787659)) (node (lf 860169) (lf 927820693310373904) (lf 860169) (lf 860169)) (node (lf 63228026216531) (lf 9150548929844295155764) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040943823) (lf 7969624018563054534664) (lf 16040943823) (lf 16040943823))) (node (node (lf 1543675923) (lf 3187075) (lf 1044943972986585158) (lf 1543675923)) (node (lf 3557187605) (lf 6641611576436974796824) (lf 3557187605) (lf 3557187605)) (node (lf 16711885015) (lf 9298239994716249522262) (lf 16711885015) (lf 16711885015)) (node (lf 9150697582724241866934) (lf 8707809033486695284744) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84626873552489231146975240) (lf 1080953531236483100) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570860077) (lf 1134992876326191132) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827023) (lf 1004410478975811604) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 747678905762365460) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630585349) (lf 3424553) (lf 8117459198623085019178) (lf 4630585349)) (node (lf 1237135) (lf 131948912115779) (lf 1237135) (lf 1237135)) (node (lf 14698504331) (lf 1135026961187029036) (lf 14698504331) (lf 14698504331)) (node (lf 131957033582820) (lf 1004423676470984774) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 15944059559941) (lf 3359067) (lf 115456506216504) (lf 15944059559941)) (node (lf 1053937981793255562) (lf 8855247882485865283600) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14161584277) (lf 1135007169977581622) (lf 14161584277) (lf 14161584277)) (node (lf 16175194345) (lf 6936723444023752441864) (lf 16175194345) (lf 16175194345))) (node (node (lf 15944596496389) (lf 734170311808974864) (lf 15944596496389) (lf 15944596496389)) (node (lf 12617949332) (lf 6863008534118911098904) (lf 12617949332) (lf 12617949332)) (node (lf 50033349713947) (lf 127558314950719) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643749955258445145505848) (lf 6936723446222775697420) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 972861642219094152) (lf 113260637044780) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516155) (lf 1008892084880998428) (lf 516155) (lf 516155)) (node (lf 942183) (lf 1004413778718703654) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 972858889278521364) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 1062947375842525234) (lf 2617319431)) (node (lf 1319065) (lf 1080987066810892384) (lf 1319065) (lf 1319065)) (node (lf 1941725) (lf 1116988373153153070) (lf 1941725) (lf 1941725)) (node (lf 16846250187) (lf 122609103437898) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301723147) (lf 3514795) (lf 8560181066288524214332) (lf 5301723147)) (node (lf 11745452175) (lf 8265123208911926280208) (lf 11745452175) (lf 11745452175)) (node (lf 48934106488855) (lf 1080977167783411784) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 7305712368694143107080) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537345173) (lf 1080971122617221136) (lf 10537345173) (lf 10537345173)) (node (lf 31339772813337) (lf 1080947480969412632) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605853) (lf 74774576095240) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 801717707270930444) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 819750800632234030) (lf 1286173) (lf 1286173)) (node (lf 1459221259681833026) (lf 9150593952646429409308) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1990851) (lf 882803389875388466) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 8560054953404329705510) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3293509) (lf 1044932977870307378) (lf 1122313)) (node (lf 100617059360903) (lf 8043465042451602014224) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040714443) (lf 927840484519903284) (lf 16040714443) (lf 16040714443)) (node (lf 16980484331) (lf 122610311397468) (lf 16980484331) (lf 16980484331))) (node (node (lf 1224988445433233416) (lf 3457393) (lf 945863681672626244) (lf 1224988445433233416)) (node (lf 63225878470707) (lf 8264843990133075312664) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798001593970114710) (lf 1135039055815114824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 7231970428395444469768) (lf 2023543) (lf 2023543))) (node (node (lf 10268893319) (lf 1116999920173121560) (lf 10268893319) (lf 10268893319)) (node (lf 103916399583387) (lf 8855446045267516456984) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980386013) (lf 945832893937762316) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658419772) (lf 846753703544717324) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914386186389) (lf 1008905283517022260) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217821732469624815622) (lf 1080962874132037676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 122609640030264) (lf 15638241477) (lf 15638241477)) (node (lf 3440913) (lf 8117414160427787976742) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 990885382684344362) (lf 1335431)) (node (lf 221207) (lf 981886984287633466) (lf 221207) (lf 221207)) (node (lf 12101532535098123517960) (lf 1008919572671741996) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 66528037642343) (lf 990899676537126980) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9597722763) (lf 3539279) (lf 1062958370958917688) (lf 9597722763)) (node (lf 32438747504683) (lf 1080943082922672144) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470512453668770955282) (lf 9150566944242804670516) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8855513644349823500462) (lf 6124985639985762959368) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570453523) (lf 3416479) (lf 8560280160873489334360) (lf 5570453523)) (node (lf 3825639445) (lf 8855220865286147522584) (lf 3825639445) (lf 3825639445)) (node (lf 136903762043033) (lf 9298167939321234718810) (lf 136903762043033) (lf 136903762043033)) (node (lf 66528440393785) (lf 8560280116893024223240) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 84628054252200188107210760) (lf 95668450738220) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723570810909) (lf 810733699665920028) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010313249) (lf 1004418175557320724) (lf 70925010313249) (lf 70925010313249)) (node (lf 115457138689183988937637950) (lf 765693304271880212) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 172037) (lf 3309867) (lf 8560199070791429079082) (lf 172037)) (node (lf 1318945) (lf 138551552344136) (lf 1318945) (lf 1318945)) (node (lf 1810635) (lf 1117024657037197356) (lf 1810635) (lf 1810635)) (node (lf 1925227) (lf 108859436556358) (lf 1925227) (lf 1925227))) (node (node (lf 9887652997286160605194) (lf 3539291) (lf 118755041148984) (lf 9887652997286160605194)) (node (lf 7315234859) (lf 837748700360425488) (lf 7315234859) (lf 7315234859)) (node (lf 14832672917) (lf 9298167919530025418806) (lf 14832672917) (lf 14832672917)) (node (lf 1974509) (lf 8707610875103090622472) (lf 1974509) (lf 1974509))) (node (node (lf 10182728842672787832836) (lf 107212047745040) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93696104730989123407855638) (lf 9150404799263056248856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139035) (lf 1004396184519131144) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153058410315186392) (lf 765688906225369100) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3959660571) (lf 119857706909740) (lf 3959660571) (lf 3959660571)) (node (lf 2105533) (lf 7896134290838605381660) (lf 2105533) (lf 2105533)) (node (lf 1892581) (lf 1062940778773078054) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 81371645542420) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4764917767) (lf 3522871) (lf 846774594265645106) (lf 4764917767)) (node (lf 1368227) (lf 1135030264486920288) (lf 1368227) (lf 1368227)) (node (lf 14832672909) (lf 9150593962542034059310) (lf 14832672909) (lf 14832672909)) (node (lf 1941613) (lf 1044957723190165586) (lf 1941613) (lf 1941613))) (node (node (lf 9731956871) (lf 3309923) (lf 945859283626115132) (lf 9731956871)) (node (lf 16040452239) (lf 9298167898639304491024) (lf 16040452239) (lf 16040452239)) (node (lf 103367511432038939215052822) (lf 1008923970718318664) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16309182643) (lf 8707664918298619166728) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312389) (lf 878287699444989976) (lf 10537312389) (lf 10537312389)) (node (lf 66524279136281) (lf 8855364980474223640600) (lf 66524279136281) (lf 66524279136281)) (node (lf 1567320846287716380) (lf 1004393985764278284) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16846250203) (lf 909804095509299212) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129505521677) (lf 963865988708352046) (lf 51129505521677) (lf 51129505521677)) (node (lf 1459221259480481796) (lf 810743593928343596) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1876069) (lf 990889780932476978) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 7748434242956652068902) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1677860873) (lf 3260743) (lf 990895278289027128) (lf 1677860873)) (node (lf 1035927981531652258) (lf 9297843639466133225488) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16040714383) (lf 1080962874132201524) (lf 16040714383) (lf 16040714383)) (node (lf 1135039063399416036) (lf 127558315049064) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 79724190736521) (lf 3178869) (lf 8707854102468317904964) (lf 79724190736521)) (node (lf 100617462112403) (lf 783709901133545496) (lf 100617462112403) (lf 100617462112403)) (node (lf 53332287348761) (lf 8265123242996786741326) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798647) (lf 8560136001704948105224) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642899) (lf 783715955829489692) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109995) (lf 9298275989428408090648) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218653) (lf 990868890211549196) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067049149) (lf 8707745985290935238668) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 103914654638229) (lf 1116991674574110772) (lf 103914654638229) (lf 103914654638229)) (node (lf 1035945575865442498) (lf 100060390408236) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449944167) (lf 129749620613176) (lf 7449944167) (lf 7449944167)) (node (lf 3178773) (lf 8560172046994641551398) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155653) (lf 3375385) (lf 8707908129171172032550) (lf 155653)) (node (lf 121508719730829) (lf 837769597188259894) (lf 121508719730829) (lf 121508719730829)) (node (lf 48933166964805) (lf 102259413696556) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 882808887433527356) (lf 16040927463) (lf 16040927463))) (node (node (lf 684626317392527492) (lf 3162443) (lf 909834881834975288) (lf 684626317392527492)) (node (lf 319497) (lf 8264843985735028801552) (lf 319497) (lf 319497)) (node (lf 16175079631) (lf 8265069185507607035956) (lf 16175079631) (lf 16175079631)) (node (lf 7584210991) (lf 6272523563778688778248) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940489) (lf 3375481) (lf 909835984165224518) (lf 9731940489)) (node (lf 8929061900174174208146) (lf 927825091356885016) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332287234073) (lf 8265123247394833252438) (lf 53332287234073) (lf 53332287234073)) (node (lf 16712130775) (lf 8560172030501967134728) (lf 16712130775) (lf 16712130775))) (node (node (lf 1253401) (lf 837759151358033948) (lf 1253401) (lf 1253401)) (node (lf 1126003273486385306) (lf 85766739165212) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 794719) (lf 76973599350796) (lf 794719) (lf 794719)) (node (lf 1153060609606779068) (lf 945832895347048460) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1335443) (lf 3490079) (lf 8117414162626811232298) (lf 1335443)) (node (lf 1319067) (lf 1116999922454822970) (lf 1319067) (lf 1319067)) (node (lf 12175328513094792527882) (lf 1008923970718318636) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584161865) (lf 1062972120760156228) (lf 7584161865) (lf 7584161865))) (node (node (lf 13624270987) (lf 3342675) (lf 1044946171204288568) (lf 13624270987)) (node (lf 10994736874783114616842) (lf 6715425569931664982032) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 133605092909203) (lf 9150666023434607001652) (lf 133605092909203) (lf 133605092909203)) (node (lf 13577380161132323242088) (lf 7305577260705321746440) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013723795) (lf 3359103) (lf 12013723795) (lf 12013723795)) (node (lf 7852171285) (lf 7600869289869380583448) (lf 7852171285) (lf 7852171285)) (node (lf 1117015867454570648) (lf 9298240000213807661152) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 66528306077753) (lf 1062924286635638792) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88520954912905) (lf 100060054863916) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916399665309) (lf 8855247889082935050268) (lf 103916399665309) (lf 103916399665309)) (node (lf 12987084341976450662432) (lf 1062930883168428052) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2056439) (lf 8560090972305744085012) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 846774590507515954) (lf 13221568645)) (node (lf 6509830169) (lf 981902379597906006) (lf 6509830169) (lf 6509830169)) (node (lf 13624713357) (lf 8043591159733843034158) (lf 13624713357) (lf 13624713357)) (node (lf 7181262891) (lf 1004421477716131914) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537246853) (lf 3342685) (lf 127551134302264) (lf 10537246853)) (node (lf 7315365933) (lf 1080943082922901520) (lf 7315365933) (lf 7315365933)) (node (lf 120960373522580) (lf 1116994970222919738) (lf 120960373522580) (lf 120960373522580)) (node (lf 7852679251) (lf 7305676339897124077576) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321931657363) (lf 878304191582781456) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968320663) (lf 8264979098121896673304) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191345281055680184474) (lf 1004413776705437704) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140754200363224) (lf 8117333081340843999244) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 12550643867) (lf 131948912074796) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 8855401011470265925660) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 1004410480452206634) (lf 1925351) (lf 1925351)) (node (lf 2105597) (lf 882786898610257940) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13355786375) (lf 3522875) (lf 882803391284674610) (lf 13355786375)) (node (lf 827437) (lf 684626311150501904) (lf 827437) (lf 827437)) (node (lf 61028197556295) (lf 9150404814656219037748) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930605) (lf 1044957723592818776) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892968591) (lf 3260781) (lf 8707854098070271393852) (lf 13892968591)) (node (lf 1974447) (lf 6641530511643681980440) (lf 1974447) (lf 1974447)) (node (lf 135804116164807) (lf 1080983764853276744) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867109) (lf 909801896486043656) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1677910035) (lf 89620398800920) (lf 1677910035) (lf 1677910035)) (node (lf 1531963) (lf 8855401009271242670104) (lf 1531963) (lf 1531963)) (node (lf 1810651) (lf 122604942196748) (lf 1810651) (lf 1810651)) (node (lf 68727732084829) (lf 1062926485121597452) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 85835946946058649289785356) (lf 1080959579020197934) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 56630151028807) (lf 819754091852234796) (lf 56630151028807) (lf 56630151028807)) (node (lf 7852630117) (lf 122608163455032) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 909818389160460326) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3490073) (lf 801734199945347114) (lf 1106053)) (node (lf 8117414157133615939724) (lf 1008913531129298998) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 48933166964745) (lf 117653516124204) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 1062972120223285308) (lf 16040911047) (lf 16040911047))) (node (node (lf 83572548509830) (lf 3293515) (lf 1044942872669356088) (lf 83572548509830)) (node (lf 7046750217) (lf 819734300642869264) (lf 7046750217) (lf 7046750217)) (node (lf 1974417) (lf 8043744285419708792884) (lf 1974417) (lf 1974417)) (node (lf 16175194343) (lf 7305541231908302716936) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715081) (lf 3473785) (lf 8707854103567829532742) (lf 10805715081)) (node (lf 31339638579221) (lf 1080947480969183256) (lf 31339638579221) (lf 31339638579221)) (node (lf 12691792317210438467608) (lf 9150593984532266614870) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577781975) (lf 8707754990291166740488) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945329673) (lf 981891931620196380) (lf 48929945329673) (lf 48929945329673)) (node (lf 33539064504349) (lf 1008892084880769052) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843423) (lf 1004400583371014164) (lf 1843423) (lf 1843423)) (node (lf 1056891) (lf 8707854071681992327180) (lf 1056891) (lf 1056891)))) (node (node (node (lf 872488965) (lf 3260709) (lf 8117450191423830261802) (lf 872488965)) (node (lf 1269911) (lf 117660831105096) (lf 1269911) (lf 1269911)) (node (lf 15772278987) (lf 1008926169741606956) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803301) (lf 1004413780866187334) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7453250302387237781643) (lf 3539287) (lf 990907372917112888) (lf 7453250302387237781643)) (node (lf 129205167022219) (lf 7896017190651223769104) (lf 129205167022219) (lf 129205167022219)) (node (lf 14564352149) (lf 1008906378532159542) (lf 14564352149) (lf 14564352149)) (node (lf 1657395039200706664) (lf 666607519426314248) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14161436819) (lf 3506559) (lf 14161436819) (lf 14161436819)) (node (lf 103366241173652) (lf 8855247886883911794712) (lf 103366241173652) (lf 103366241173652)) (node (lf 51133398278171) (lf 14965792824) (lf 51133398278171) (lf 51133398278171)) (node (lf 113643749955258445950943288) (lf 8707529812508821061644) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 720660063086346376) (lf 10939334700) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16980091061) (lf 927827290380369948) (lf 16980091061) (lf 16980091061)) (node (lf 9445746397716005191840) (lf 122606687027238) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2023647) (lf 882786895388934164) (lf 2023647) (lf 2023647)))) (node (node (node (lf 882786900221427845) (lf 3277107) (lf 972875381952938034) (lf 882786900221427845)) (node (lf 1319069) (lf 1008926176385433690) (lf 1319069) (lf 1319069)) (node (lf 1810629) (lf 927837185985019950) (lf 1810629) (lf 1810629)) (node (lf 15906726059) (lf 1062960569982378058) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140973575) (lf 3440993) (lf 8560172059089269456956) (lf 1140973575)) (node (lf 11142328850567594852366) (lf 8265105194513416765456) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 65426915254355) (lf 9150666026733141884986) (lf 65426915254355) (lf 65426915254355)) (node (lf 8255332435) (lf 8707628889501600137224) (lf 8255332435) (lf 8255332435))) (node (node (lf 12147925139) (lf 963877532305375248) (lf 12147925139) (lf 12147925139)) (node (lf 135252212498582) (lf 963853888912949272) (lf 135252212498582) (lf 135252212498582)) (node (lf 1810525) (lf 1044957718224109576) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 7231925394598193938444) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111115) (lf 138549404860460) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 8855419025868775440412) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1062972119015325738) (lf 1990891) (lf 1990891)) (node (lf 2105585) (lf 1044916485195890708) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13355901063) (lf 3195205) (lf 909824989048946738) (lf 13355901063)) (node (lf 3691372583) (lf 684626313029550096) (lf 3691372583) (lf 3691372583)) (node (lf 12322920488879339945998) (lf 8855274923874838855732) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13429788191944845590572) (lf 122610042962008) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 18143082815497) (lf 3375473) (lf 8117459212916736180292) (lf 18143082815497)) (node (lf 32439284441139) (lf 7600761203478323494936) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191327264458147414166) (lf 1117015860944044104) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724918087124272316468) (lf 1044909887320424456) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5838659603) (lf 963877532842246168) (lf 5838659603) (lf 5838659603)) (node (lf 103916399648939) (lf 8855419023669752184856) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853149) (lf 1004411577950584844) (lf 14832853149) (lf 14832853149)) (node (lf 68727329235005) (lf 8117414146134136815628) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663780156267462668) (lf 107214463893556) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 56630687883271) (lf 963869282075574316) (lf 56630687883271) (lf 56630687883271)) (node (lf 958565) (lf 122608834625592) (lf 958565) (lf 958565)) (node (lf 3326221) (lf 1044926379994841126) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 909820588183715882) (lf 1597573)) (node (lf 270359) (lf 102265520717882) (lf 270359) (lf 270359)) (node (lf 57729259970569) (lf 136347495497772) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 945863680263340100) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033271307) (lf 3440975) (lf 972886377069330488) (lf 5033271307)) (node (lf 7046897673) (lf 963849490866208784) (lf 7046897673) (lf 7046897673)) (node (lf 50033618214931) (lf 9298122882434240004148) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040911055) (lf 8117197971152999383048) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422724115) (lf 3219847) (lf 945866980207509578) (lf 3422724115)) (node (lf 7852171315) (lf 783709902878392344) (lf 7852171315) (lf 7852171315)) (node (lf 14564384921) (lf 9298276023513268551766) (lf 14564384921) (lf 14564384921)) (node (lf 2039929) (lf 8560262102494514708488) (lf 2039929) (lf 2039929))) (node (node (lf 84628054144109948558278664) (lf 1080971123422527516) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 68723570860061) (lf 6641611578635998052380) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 1004411578487455764) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 6936723450620822208532) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1409392645) (lf 3522857) (lf 8560181056392919564330) (lf 1409392645)) (node (lf 1826967) (lf 136352529055816) (lf 1826967) (lf 1826967)) (node (lf 120410416439435) (lf 1080987063388209196) (lf 120410416439435) (lf 120410416439435)) (node (lf 136355080093924) (lf 1044957722384859206) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 24740957921293) (lf 3391835) (lf 990910671452045368) (lf 24740957921293)) (node (lf 1053944578863022218) (lf 9150395787665754980368) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14832836805) (lf 9150548930943806783542) (lf 14832836805) (lf 14832836805)) (node (lf 1974511) (lf 7231871349203642138632) (lf 1974511) (lf 1974511))) (node (node (lf 29139004497941) (lf 734172510832263184) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 819738699897421848) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 1004379691844468744) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955257345633878072) (lf 8560036924712169029644) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 972865490711134344) (lf 113262784528428) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 516151) (lf 1080949679992668188) (lf 516151) (lf 516151)) (node (lf 942187) (lf 1004418176765280294) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 990873288056438804) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 97864319959090) (lf 4764803079)) (node (lf 15100813465) (lf 1080987068958376032) (lf 15100813465) (lf 15100813465)) (node (lf 1810573) (lf 1135002771931070510) (lf 1810573) (lf 1810573)) (node (lf 16846250155) (lf 1004421478253002834) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723143) (lf 3539297) (lf 891816088097570876) (lf 5301723143)) (node (lf 16040452267) (lf 9298140877041540218896) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151174) (lf 1117005965339246664) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880243) (lf 7969795155348894924808) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516071190661) (lf 1116999919636250640) (lf 99516071190661) (lf 99516071190661)) (node (lf 66524279136309) (lf 1116976278525247512) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057693) (lf 122604674252808) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 846753699786588172) (lf 16980598971) (lf 16980598971))) (node (node (lf 15944730714125) (lf 837765199141748782) (lf 15944730714125) (lf 15944730714125)) (node (lf 1459205866317692932) (lf 9150666010240467468316) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1990819) (lf 1004410480989077554) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 8707628905994274553894) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1140924423) (lf 3342661) (lf 1062947376379822130) (lf 1140924423)) (node (lf 127005875364007) (lf 8264825971336519286800) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893197967) (lf 963869282075738164) (lf 13893197967) (lf 13893197967)) (node (lf 139104396091621) (lf 1062977062656868447) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1224996691971784716) (lf 3482023) (lf 8117540277710028996676) (lf 1224996691971784716)) (node (lf 11289920813158069854226) (lf 8855139800492854706200) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1777753) (lf 1135043453861691464) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 7305757404690416893960) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282175639) (lf 89620667007004) (lf 12282175639) (lf 12282175639)) (node (lf 138001394393259) (lf 9150593950447406153752) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101304989) (lf 1004418175020449804) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658288700) (lf 7305793435686459179020) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386186381) (lf 1008905279020490804) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217821735768159698950) (lf 1116991671687872556) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676933) (lf 122610042732600) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 8560136018197622521894) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 1044928579018096682) (lf 1597575)) (node (lf 221199) (lf 1008908582051905594) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 1080977167783411756) (lf 1663051) (lf 1663051)) (node (lf 7584161895) (lf 1004423676336767044) (lf 7584161895) (lf 7584161895))) (node (node (lf 10403029131) (lf 3162451) (lf 108859436351544) (lf 10403029131)) (node (lf 32438613270539) (lf 1116971880478507024) (lf 32438613270539) (lf 32438613270539)) (node (lf 14698602707) (lf 9298140896832749518900) (lf 14698602707) (lf 14698602707)) (node (lf 1974385) (lf 6567707497755597504520) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 3441021) (lf 8707908156658962727000) (lf 10134659219)) (node (lf 7852204085) (lf 9150368770466037219352) (lf 7852204085) (lf 7852204085)) (node (lf 16711950553) (lf 9150666044325327929434) (lf 16711950553) (lf 16711950553)) (node (lf 66528440295513) (lf 8707854069482969071624) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 84628054252200188107194376) (lf 98966985670700) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723570745373) (lf 7600869292068403839004) (lf 68723570745373) (lf 68723570745373)) (node (lf 12987084341976450695256) (lf 1004421474092253204) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105595) (lf 765693308298412052) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630683653) (lf 3326251) (lf 945849388021465130) (lf 4630683653)) (node (lf 2214830105) (lf 1008919579315667022) (lf 2214830105) (lf 2214830105)) (node (lf 1941707) (lf 1135039055815114796) (lf 1941707) (lf 1941707)) (node (lf 7315742795) (lf 122608835002438) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887652997285959254020) (lf 3178845) (lf 1044956066809086008) (lf 9887652997285959254020)) (node (lf 33538124898317) (lf 9150422809263519252496) (lf 33538124898317) (lf 33538124898317)) (node (lf 120960776290500) (lf 9150666024534118629430) (lf 120960776290500) (lf 120960776290500)) (node (lf 17248952553) (lf 747672312719130632) (lf 17248952553) (lf 17248952553))) (node (node (lf 10182836931263069331474) (lf 783715955024183312) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 93696104730989123407757334) (lf 9297978751853001097240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 1004400582565707784) (lf 138003407855819) (lf 138003407855819)) (node (lf 140754200477928) (lf 6936741460621285212172) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 6107144219) (lf 119859854393388) (lf 6107144219) (lf 6107144219)) (node (lf 17181409440) (lf 8043708243428550230044) (lf 17181409440) (lf 17181409440)) (node (lf 1925349) (lf 91267250511910) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 8560136008302017871892) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4765048839) (lf 3359035) (lf 7305793456577180106802) (lf 4765048839)) (node (lf 1400995) (lf 1135039058432458864) (lf 1400995) (lf 1400995)) (node (lf 15906414733) (lf 9150666020136072118318) (lf 15906414733) (lf 15906414733)) (node (lf 68727060930667) (lf 1062964968028889170) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11745222795) (lf 3342691) (lf 8560262131081817030716) (lf 11745222795)) (node (lf 96218744414351) (lf 9150666003643397701648) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748167) (lf 1080981565829988424) (lf 119311441748167) (lf 119311441748167)) (node (lf 1126035163082014898) (lf 801715508247674888) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 12147990677) (lf 89620398571544) (lf 12147990677) (lf 12147990677)) (node (lf 3825639449) (lf 9150512885654113337368) (lf 3825639449) (lf 3825639449)) (node (lf 1567320846489067548) (lf 765688908842614796) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 16846250171) (lf 945832893065134092) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537050976269) (lf 963877534318641198) (lf 33537050976269) (lf 33537050976269)) (node (lf 1876165) (lf 95662343831596) (lf 1876165) (lf 1876165)) (node (lf 7315726437) (lf 1004423675128807474) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 801732000922091558) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40133852274697) (lf 3375433) (lf 1044938474622779448) (lf 40133852274697)) (node (lf 1035923583015338118) (lf 702640709660016656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8781650092016033906830) (lf 1116991671688036404) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 129750157590623) (lf 1957999) (lf 1957999))) (node (node (lf 9731956877) (lf 3277173) (lf 990899677946413124) (lf 9731956877)) (node (lf 133602945179827) (lf 810731499300421656) (lf 133602945179827) (lf 133602945179827)) (node (lf 66526426882121) (lf 9298140911126400680014) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986667575) (lf 8707709954294892953608) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159239) (lf 810737553593761820) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109979) (lf 783712100156801052) (lf 138001260109979) (lf 138001260109979)) (node (lf 2072797) (lf 1044912086343999500) (lf 2072797) (lf 2072797)) (node (lf 141304224653501) (lf 7969885229540465754124) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914654638221) (lf 1116999922052169780) (lf 103914654638221) (lf 103914654638221)) (node (lf 963883583311200390) (lf 1008906378532012076) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7986815079) (lf 129757338239032) (lf 7986815079) (lf 7986815079)) (node (lf 3227925) (lf 8707755006783841157158) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 548869) (lf 3408153) (lf 1044926380800540710) (lf 548869)) (node (lf 6936696433977169445004) (lf 107214598111286) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729259987013) (lf 1008908577555300396) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 990895278490615868) (lf 16577798375) (lf 16577798375))) (node (node (lf 684626317392527492) (lf 3195211) (lf 945863679390810168) (lf 684626317392527492)) (node (lf 860199) (lf 9150287701274697891856) (lf 860199) (lf 860199)) (node (lf 15101190289) (lf 8855364995867386429492) (lf 15101190289) (lf 15101190289)) (node (lf 7449927727) (lf 630578718380752904) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731940489) (lf 3408249) (lf 8117540278809540624454) (lf 9731940489)) (node (lf 8929061901273685835922) (lf 963853888912719896) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526963769369) (lf 9150566962934502342742) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130743) (lf 8707745983091911983112) (lf 16712130743) (lf 16712130743))) (node (node (lf 13745439023113) (lf 107212853280796) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126002723126591642) (lf 927827290380140572) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778331) (lf 122604942688268) (lf 778331) (lf 778331)) (node (lf 9445872513899808129212) (lf 8560262104693537964044) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597587) (lf 3522847) (lf 8560136020396645777450) (lf 1597587)) (node (lf 1319063) (lf 1135009371618508858) (lf 1319063) (lf 1319063)) (node (lf 12175328519691862294538) (lf 1080981565829988396) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121032777) (lf 107759924928580) (lf 8121032777) (lf 8121032777))) (node (node (lf 11476885643) (lf 3359063) (lf 1062960569982206008) (lf 11476885643)) (node (lf 10994736881380184383498) (lf 6862999522521609830416) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 8929206034056095482002) (lf 9298239976024551850036) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1657386792662171752) (lf 8117233999950018412552) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161207443) (lf 3383707) (lf 14161207443) (lf 14161207443)) (node (lf 103915996995733) (lf 7896017195049270280216) (lf 103915996995733) (lf 103915996995733)) (node (lf 1794139) (lf 9298276029010826690656) (lf 1794139) (lf 1794139)) (node (lf 66528305946681) (lf 666609714423037964) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 119307817394325) (lf 107214597963820) (lf 119307817394325) (lf 119307817394325)) (node (lf 139100906021045) (lf 9150395794262824747036) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101305049) (lf 1062972117538930708) (lf 15101305049) (lf 15101305049)) (node (lf 2056431) (lf 8707664924895688933396) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10000375941) (lf 3506479) (lf 882803388063350834) (lf 10000375941)) (node (lf 6509830161) (lf 1008923977362178134) (lf 6509830161) (lf 6509830161)) (node (lf 15906611403) (lf 8264952088618760306734) (lf 15906611403) (lf 15906611403)) (node (lf 16040960235) (lf 990902975072010314) (lf 16040960235) (lf 16040960235))) (node (node (lf 702640716170477700) (lf 3318163) (lf 129750157590584) (lf 702640716170477700)) (node (lf 7315234829) (lf 1116971880478736400) (lf 7315234829) (lf 7315234829)) (node (lf 120960776175764) (lf 1135009369000837178) (lf 120960776175764) (lf 120960776175764)) (node (lf 7852679219) (lf 7969759126551875895304) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516071190675) (lf 89619861930000) (lf 99516071190675) (lf 99516071190675)) (node (lf 100617260679318) (lf 8855274908481676066840) (lf 100617260679318) (lf 100617260679318)) (node (lf 9224371956933029675162) (lf 1004418174752014344) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 8560054939110678544396) (lf 2056315) (lf 2056315))) (node (node (lf 14698127515) (lf 131954482479148) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 9150548916650155622428) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1004421475568648234) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 8560181044298291658772) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 7748524321546269409330) (lf 11208351879)) (node (lf 434181) (lf 6641512492847125954576) (lf 434181) (lf 434181)) (node (lf 43435743043599) (lf 837768491569725492) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788193594314408036) (lf 1062968266563772504) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7600842263877932630150) (lf 3309933) (lf 990895279899902012) (lf 7600842263877932630150)) (node (lf 1974417) (lf 6715317487938654404632) (lf 1974417) (lf 1974417)) (node (lf 118211661586583) (lf 1117012562409111624) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727597867061) (lf 945830694041878536) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1677910023) (lf 107212584845336) (lf 1677910023) (lf 1677910023)) (node (lf 33539064487979) (lf 9150548914451132366872) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353243) (lf 846753702135431180) (lf 16980353243) (lf 16980353243)) (node (lf 70926889558109) (lf 76973599031308) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 85837127537679366701088780) (lf 1116988376039227438) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 56630687899719) (lf 837768490630152236) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693637) (lf 107756703440952) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 945847186716295206) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3522841) (lf 846770192461004842) (lf 1138821)) (node (lf 8117414155484147122316) (lf 1080963977066709046) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259986953) (lf 119852807815212) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 1004411581708681284) (lf 16040911015) (lf 16040911015))) (node (node (lf 83572548509828) (lf 3342667) (lf 1062957271447273528) (lf 83572548509828)) (node (lf 466953) (lf 837748699420786704) (lf 466953) (lf 466953)) (node (lf 131956429406352) (lf 8265105214304626065460) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194319) (lf 7453115184498247565320) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187977) (lf 3506553) (lf 990900777458040902) (lf 1187977)) (node (lf 64325255864371) (lf 1116976278525018136) (lf 64325255864371) (lf 64325255864371)) (node (lf 12691900407449987383320) (lf 9298167937122211463254) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16577781943) (lf 891787500795248648) (lf 16577781943) (lf 16577781943))) (node (node (lf 48932092846101) (lf 1008895937198424092) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723570860085) (lf 1080949679992438812) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827035) (lf 122605479067668) (lf 1827035) (lf 1827035)) (node (lf 1056887) (lf 8707908114877520871436) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 8560172049193664806954) (lf 1409359877)) (node (lf 1269903) (lf 119859854393416) (lf 1269903) (lf 1269903)) (node (lf 13893197963) (lf 1080983764853276716) (lf 13893197963) (lf 13893197963)) (node (lf 1117024664621465828) (lf 1004418178912763974) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1155085) (lf 3211609) (lf 1044950569250865208) (lf 1155085)) (node (lf 837765199679471754) (lf 8043591143241168617488) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14832787653) (lf 1080963973643829302) (lf 14832787653) (lf 14832787653)) (node (lf 132507192107241) (lf 6272640657369000624136) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (node (lf 12148162708) (lf 9150395792063801491480) (lf 12148162708) (lf 12148162708)) (node (lf 67626206978123) (lf 122608700391487) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955258445950812216) (lf 6272640659568023879692) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7969714099905612644488) (lf 4832387116) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16980091037) (lf 963856087936204828) (lf 16980091037) (lf 16980091037)) (node (lf 876645) (lf 1004410480183771174) (lf 876645) (lf 876645)) (node (lf 1153058960071049438) (lf 891794094777892884) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 1105927) (lf 3309875) (lf 990889780730855474) (lf 1105927)) (node (lf 15100813469) (lf 1080983770423492698) (lf 15100813469) (lf 15100813469)) (node (lf 1941701) (lf 1008901980485648430) (lf 1941701) (lf 1941701)) (node (lf 16040943819) (lf 1062972121162809418) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154255887) (lf 3473761) (lf 8707746011679214305340) (lf 3154255887)) (node (lf 11142328850567594819598) (lf 8855401004873196158992) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587159) (lf 981897974504865864) (lf 48934106587159) (lf 48934106587159)) (node (lf 8255332403) (lf 801715504221143048) (lf 8255332403) (lf 8255332403))) (node (node (lf 86321931657349) (lf 981891930814890000) (lf 86321931657349) (lf 86321931657349)) (node (lf 1107986125593821334) (lf 981868287690866712) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725987057755) (lf 1062924286098661384) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599027) (lf 7305712370893166362636) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698373275) (lf 138551552344108) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 9150566931048665137180) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 122606955954218) (lf 1925315) (lf 1925315)) (node (lf 2105569) (lf 765703199876530214) (lf 2105569) (lf 2105569)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 8707809056576439468082) (lf 13356032135)) (node (lf 3691307015) (lf 7600743184681767469072) (lf 3691307015) (lf 3691307015)) (node (lf 12322920488879339913230) (lf 9150422829054728552500) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13429788193594314358828) (lf 1044957723861254236) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10035172900632860393480) (lf 3408241) (lf 8707755023276515573828) (lf 10035172900632860393480)) (node (lf 63225878454323) (lf 7895909108658213191704) (lf 63225878454323) (lf 63225878454323)) (node (lf 9076798002144061571222) (lf 1135030259721961544) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936101522781798452) (lf 1062924286098341896) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5838921751) (lf 1008913529116033048) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648923) (lf 9150566928849641881624) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766813) (lf 909804096918732812) (lf 139103053766813) (lf 139103053766813)) (node (lf 68726792364093) (lf 8560136003903971360780) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736230924) (lf 963877534721294388) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98530627489893313900199942) (lf 981883680853491756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 827461) (lf 111057050353720) (lf 827461) (lf 827461)) (node (lf 3375377) (lf 1062940778772758566) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3473693) (lf 945849385739550762) (lf 1138823)) (node (lf 270351) (lf 927848738104918074) (lf 270351) (lf 270351)) (node (lf 57730333745161) (lf 138546787188780) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266164902) (lf 1004418178778546244) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885804043) (lf 3457359) (lf 990900775847247928) (lf 2885804043)) (node (lf 1333122668064718856) (lf 981863889644126224) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 12470512453668972421186) (lf 8265123228703135580212) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16040911023) (lf 8559919828922833928200) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 3375485) (lf 8707854105766852788298) (lf 5570207763)) (node (lf 64324987412501) (lf 7600842268271616311320) (lf 64324987412501) (lf 64324987412501)) (node (lf 136904298930391) (lf 8855446081551400173658) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528440393833) (lf 8707836055084459556872) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 84628054252200188107210772) (lf 1116999920441557020) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33538661785629) (lf 7895990175650529263644) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010313305) (lf 909808494965243924) (lf 70925010313305) (lf 70925010313305)) (node (lf 974959) (lf 8560036929110215540756) (lf 974959) (lf 974959)))) (node (node (node (lf 106501) (lf 3162411) (lf 8707755008982864412714) (lf 106501)) (node (lf 1826959) (lf 138549404860488) (lf 1826959) (lf 1826959)) (node (lf 8634058124478159274122) (lf 1117015860944044076) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355549880550) (lf 1062958370959122502) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 9887580933094851559428) (lf 3440987) (lf 1044953867785797688) (lf 9887580933094851559428)) (node (lf 4094009387) (lf 9297969740255699828752) (lf 4094009387) (lf 4094009387)) (node (lf 14832836757) (lf 8855446061760190873654) (lf 14832836757) (lf 14832836757)) (node (lf 16175177961) (lf 7969741112153366380552) (lf 16175177961) (lf 16175177961))) (node (node (lf 29139004465157) (lf 878287698908119056) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772796967) (lf 8264961083723387158552) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 1004384089891045384) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775456473) (lf 8707610877302113878028) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 972865490711117960) (lf 117658683621420) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 516143) (lf 1116978477548503068) (lf 516143) (lf 516143)) (node (lf 942147) (lf 1004421475300212774) (lf 942147) (lf 942147)) (node (lf 8658067553) (lf 1044916484390191124) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2617368583) (lf 3473719) (lf 8560136024794692288562) (lf 2617368583)) (node (lf 1319057) (lf 1117015865977405536) (lf 1319057) (lf 1319057)) (node (lf 1941645) (lf 9150512897748741242926) (lf 1941645) (lf 1941645)) (node (lf 15772246187) (lf 990907373118521426) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301985295) (lf 3162467) (lf 8117477222917199183932) (lf 5301985295)) (node (lf 11745419407) (lf 8855446040869469945872) (lf 11745419407) (lf 11745419407)) (node (lf 103366625961301253300994070) (lf 1135020364117164104) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16846315731) (lf 8117369107938839773192) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268876933) (lf 1134996725959720976) (lf 10268876933) (lf 10268876933)) (node (lf 3825655833) (lf 1134990677303164952) (lf 3825655833) (lf 3825655833)) (node (lf 1567320846489067610) (lf 666609717040283660) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16846315739) (lf 882782497342423052) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237069845) (lf 95668450951214) (lf 51129237069845) (lf 51129237069845)) (node (lf 11953940559313576148996) (lf 9298239962830412316700) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1597603) (lf 1004411580500721714) (lf 1597603) (lf 1597603)) (node (lf 3252619) (lf 801731996895559718) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40133852209159) (lf 3162439) (lf 882808885621522488) (lf 40133852209159)) (node (lf 127005338427527) (lf 8855121781696298680336) (lf 127005338427527) (lf 127005338427527)) (node (lf 16040714439) (lf 981883680853655604) (lf 16040714439) (lf 16040714439)) (node (lf 16980517101) (lf 1062977070374420584) (lf 16980517101) (lf 16980517101))) (node (node (lf 1224996691971784712) (lf 3506545) (lf 8707836088069808390212) (lf 1224996691971784712)) (node (lf 11289920815357093109778) (lf 9150287705672744402968) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 53332287348809) (lf 8265105228598277226574) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147447) (lf 7969840191345168711688) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429659287) (lf 85766403620892) (lf 14429659287) (lf 14429659287)) (node (lf 138001394393243) (lf 9298167903037351002136) (lf 138001394393243) (lf 138001394393243)) (node (lf 16980386013) (lf 972854491702034444) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672121417788) (lf 7969876222341210996748) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719730843) (lf 1008913530995081268) (lf 121508719730843) (lf 121508719730843)) (node (lf 127008023109831) (lf 1135006070465789996) (lf 127008023109831) (lf 127008023109831)) (node (lf 129757943210180) (lf 122610311200824) (lf 129757943210180) (lf 129757943210180)) (node (lf 3490065) (lf 8707709970787567370278) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204363) (lf 3408159) (lf 1062942977796014122) (lf 1204363)) (node (lf 188431) (lf 1008913531397734458) (lf 188431) (lf 188431)) (node (lf 58829979639883) (lf 1117005965339246636) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584161893) (lf 1044942872669577284) (lf 7584161893) (lf 7584161893))) (node (node (lf 11476770955) (lf 3227987) (lf 945866977925742648) (lf 11476770955)) (node (lf 58827831877675) (lf 1134986279256424464) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134419) (lf 8855446060660679245876) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946281) (lf 666607515399782408) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403094675) (lf 3473789) (lf 8707908158857985982556) (lf 10403094675)) (node (lf 64325255864341) (lf 6715425574329711493144) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101272217) (lf 9298239996915272777818) (lf 15101272217) (lf 15101272217)) (node (lf 70926621122665) (lf 990866692597579784) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 84122774184073) (lf 98960543219756) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685107381) (lf 7896017197248293535772) (lf 12685107381) (lf 12685107381)) (node (lf 12986944728738600517664) (lf 990873288258060308) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105591) (lf 801722101290909716) (lf 2105591) (lf 2105591)))) (node (node (node (lf 565253) (lf 3359023) (lf 8707836073776157229098) (lf 565253)) (node (lf 2214830097) (lf 1080977173353726030) (lf 2214830097) (lf 2214830097)) (node (lf 1663117) (lf 1135043453861691436) (lf 1663117) (lf 1663117)) (node (lf 7315742763) (lf 945866978798223434) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887652997286160605188) (lf 3244381) (lf 1062970465587003448) (lf 9887652997286160605188)) (node (lf 59927477723179) (lf 963849490866438160) (lf 59927477723179) (lf 59927477723179)) (node (lf 990910679371776148) (lf 9298276005921082507318) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1974505) (lf 765686707202113544) (lf 1974505) (lf 1974505))) (node (node (lf 10182836929063844724740) (lf 878300893047848976) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 100617327796375) (lf 837753098406936600) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855771) (lf 122604673761288) (lf 138003407855771) (lf 138003407855771)) (node (lf 140754200477912) (lf 7231889365801174908940) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 6107389979) (lf 123156241842220) (lf 6107389979) (lf 6107389979)) (node (lf 1597507) (lf 9150512887853136592924) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 122606687518758) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 846758101591228436) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 7748515314347014651954) (lf 9597689991)) (node (lf 1466531) (lf 1135039060579942512) (lf 1466531) (lf 1466531)) (node (lf 15906611341) (lf 819754093060210740) (lf 15906611341) (lf 15906611341)) (node (lf 62129722712109) (lf 1062972121699680338) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13892706443) (lf 3211625) (lf 8707836083671761879100) (lf 13892706443)) (node (lf 131403384938639) (lf 9298275985030361579536) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415303) (lf 1117010363385823304) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727597867123) (lf 846751500763332616) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12147925125) (lf 107212584615960) (lf 12147925125) (lf 12147925125)) (node (lf 8120639541) (lf 9298086838244058185752) (lf 8120639541) (lf 8120639541)) (node (lf 15101305051) (lf 1004396184787566604) (lf 15101305051) (lf 15101305051)) (node (lf 16846119099) (lf 972854491232010252) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237020685) (lf 981880387217866798) (lf 51129237020685) (lf 51129237020685)) (node (lf 1613957) (lf 927837185984806956) (lf 1613957) (lf 1613957)) (node (lf 7852597349) (lf 1044957721042681906) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 846767993437749286) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4899086345) (lf 3424585) (lf 1062952873400696888) (lf 4899086345)) (node (lf 1035927981061849222) (lf 6641530507245635469328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1843407) (lf 1135006070465953844) (lf 1843407) (lf 1843407)) (node (lf 7584211051) (lf 129757338304620) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731956873) (lf 3309941) (lf 8707908145663846449220) (lf 9731956873)) (node (lf 6863008549520194945170) (lf 819738698689380376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106505241) (lf 9150593980134220103758) (lf 48934106505241) (lf 48934106505241)) (node (lf 113038991888536552793096246) (lf 846751504521461768) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14429642887) (lf 878300893853155356) (lf 14429642887) (lf 14429642887)) (node (lf 846779546229620890) (lf 810733698323677212) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1810589) (lf 1044957718492545036) (lf 1810589) (lf 1810589)) (node (lf 139104127525053) (lf 8560181039900245147660) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 103914386137229) (lf 1135006073083625524) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035941177349128326) (lf 1080963973643681836) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274567) (lf 7785144376) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 8560199068592405823526) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p36879 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ee07d91888fff170c2de82bb2316457480c47458eaa1eba3a0c7450f3e1d023edc7c10f0116de8d4882a87cb1d4c3c043d3914e249c402410d8ed219b207dd0bb01f61ffc363904d021a42242fa90b923160f4c85080a11ebe00dc8ca88290fa620dc3ed91a087a703ec086916d2111043685d87ff0d8e413436290ab0b6e16d407d8091003e003c2ed85c10b7e37d41e8914907ca0f4c43588730fa61f7c442882f021a3d7c050809d0136027c8509019084e3ecc29391b5094e131c8e1907903fe0c9c8ad81772395467e43b886aa29304347af83d108be3ece30c85f6821b0f4430c810d0bed1ffe3ff90b90bea42241e091b501f6024400b800f2176176c2e085bb1bea0f948d1886b10e61f4c3ef888511ae20bc0868f5f0142027404d809f214240648e1864520f216e421284630bfe4254201810522920212086c5db217603ec2fa908907ca468c43987df105e21bc3eb87e7236a005c7d990a1233e21ac3e988370122005c2e185bb0572191414382a5021a3fa27d9c091003e003c6fa80ab0152029480c82b9017a45f413481d31f660c248c28160a397069411c51a387820f4a3ffc65b01f618642fb916d0ffd463e470891311ad1ffe30c865b0bee03ec8c590bb0bb642840508f5f006e0a1c7f487db106e1f4c4149195238e0c5482647db81f6428405590190c7e462c04880170b8616ec152810d859609f207dd1a12176468c2e185c10ffe03ec84480450052472c0868fb3007617d485c85db0b76463c13e9019059618fc15d8269105220b43e987db106e23f415291c9013242d422090a0a3971b1436390ab025a41328e4c7690ddd46de2e185bd057646da086d1a30b8616ec6fa82871fd209f416b810ca38f00dc1638268a38b18f433447ff8b86170419283151f6641340218121005103ee01f83c1234642ec07d804100863d7c7d9918310e61f7c417917d0572467a07dc03f234642ec2ed85c30b8200a48df887110e61f6c3ef87ff105e467c01f91c1022237d48e1907905723d7c07d81051f66031c19281d302814706134917d062a47047d951c386460adc13451c1824241328dfc3c107b546f631f82c10cd146ee3b5866aa37309240d851b7856a406207dd1a503fe047407d80c6a36b17d401f9088a367031c0f881f9047146c6030805f001a46941b98238a35f0f5c8d6c66d235721bc8d4c90111c5469e34e82e8a34b07f408180c6a347018c8d05191a32220da086c5c30b82010c014811d034a043404251a1850e3fa28cfd019231f170c2dd8287231d465e844803f232d46763ed88fd0ddd46562f990b70bb6170c2e085bf0b7637d48be82691f660a4c14383090646012c0908ee91fd20c14181907900c60cfc13e836f0052037411c81fb034a05828c6c2c7006e42ec2ed85c30b7e0f048ca918d22fa09a48268fb306120c8c090830520f20d941b69019012618fc8cdc2a7106e1f4c43583daa32b0f042ed882f0fbe21cc1ed518d8bb642ec163831504d1461e388818106950f961f290a10156028480c8f5f05720f94850919510de1f5c3f380a11ebe461c048918d01710f968c383c10bb616ec0488023002e465c435886f10e61f4c3eb87df110a235c471882f233642dc2f890b92176462c31e866d04d2109437184630b720ffc1f29094a337005c00784151dd246660878088a30f37d401c803d00663d7c7d98ee9013a461a8cbc3c10bb60f6a8cac3c10bb602847af803907b5464e4429191922621aa8c7cfe905a209f28c6c0e9002e003c03f80891dd1462e15d82c72032027c7af516d8bea42e4048916d1f66462c7af82c70bea42e431e83c52176176c25d84b3216a42ac3b4852922c64504213518ba2da3ecc2f990b71bea02748c3918985263ba28b6d16d08a23d7a8b6c5f5217218f404882c722d9461e00b800f0136041c0439185834a067c11c51838bd600f41ed51818db21d7c182517f822e05028bec5ed064a09a28bdc711030213ba8bcc2410446168440e8927119145de1e386c5022e126a8bac0d10cda19a43da877501ee246448d87f0a2e705048b8c82d22df23ac3ff516d8bd200dc1e290bb064a09a4414882b0fa61f5c44287e711c6109c05e866d0aa6113485a516b82d61bd40cd91698e66203640688d3121d459e3a98546811f027c063408d811e003404651658c5e19be39b87390f5d19ae33785af0cd5458e31e866ca2c300148ab515f813e457616882b2a2b7058400f811d0212031a08ec11f023a08e28acc84b122623ea3c5c5930d3211f23c4c7890f3a1e2a8a1c06d0051001e00380032285455e36382f4a2ab05d40d6515385a20ba28a8c79b0d5624948a7c92711d94536489888490ef1f4c43b514b922620da8a4c177077208e28a3c63f054945160bb823891431f6c45048df8bfe0fc23eac7d511bd21363ed884c90f31f5443c51438c7a10928a0c8851226238289fc6bf0c6522363ef888c9073240441c513d81f244ee46787f591ea1fd289cc17b02fe00a289bc17d02f200a289ac17302e200a2899c0cf01ed44c6037827ea25f2174493891681df02d407742dd84b60b74157512d844e08b4106512b845208bc106512986464302893d129224e0c74185905aa2530c648945127a24e44a6191831120a9449e822831521014496033806b04710f561e083d4a24700c401d80371d01) (ReplayFast.packedGroup 6 0x224242ec92710b9214e49388528dff23ac37f48fd91d623f2460c8eb118122c647588b0917f240445f4889920222223f3c9010fcd22be48a88ae91af244c46b47d192261f4244ec91311391e6e495879a920724bc3cd48dd925a1e6a46dc9290f352366492879a8dff240c37f45b991b216e246bc8d70b71209e46e85b8904b236c2dc4223904a088a411c823044520864138222903b208411147e1903a088a005c7e100151f763ee800a8fb31f6400547d18fa2002a409c2410b0a168c465891b102606ec0f489190e961dd4464892710ba0c5c1b44fb38bca3eca1b4c3b306d10dae1d9836a8a6b161c29a44d58b12135226cc58909b1135e2c484d689b7162426d446b8b1611aa237c58b08dd108e1e28422884f0f142134421878a108224dc3c7093516862c285a08b3b16142ce459f8b0a167a91bc25d24d5459e2c79166a443096c91051f98b2247e2919c25d246d47ce12391d684ef19148f940e181c209da1ebc6db07ad460e1e09182a38f17a48e347ff849e1ffa8c0c25f230120de1d9883688fb164c23e42af84ba0aba159c25d05650ac612e82b08a87163c2a14437879a10da13fc25b04fd09ee12d827a8503096c14042b584ba0ad216ec0a305b90bfe12f82fe8607097c18144a7879e129a13cc25b04f110061e5840089e7164427944f18b2213c2277c59109dd0c1e12f83068603097c180430584be0c121ffc3cb07fd0fee1e583fa87fb0f2c1fe44eb8b2213aa276c59109d916b62c685ac8a97163c2a545478b1e151a2a2c58f0a8915262c7854888070f2c201520b84ba482a2ebc5d7246545ee2c8917a8423097c1085225a44a0582940c19724ff2334404c90b101103be11f80b501de08740f2527d82a606ba13ec61504f949ee3328eee903f207c1115279807a0f628f4d1e907b149de08b923c9067242c41948ab91a622aa42ac90b10a949d60338238a4e749b43765271838a081a937c6ed07b249b643988fea4d70b4c05182b2a4d3200447f526780ce03748b646758c26182c39e46718ce219d42ec42df8f5e0b7c11c440380de1854201526584be1d543a7830681bb038406e802887b30f041ec52638b9200748b652618e0e497e0ba834aa4bb06ec0f4525b8be218d292cc24111aa07a440dc8691035079e0f482c903cd495e12881aca4ab1d541c05253816a45740f345a58b0a1692928c60b0c69493e0ba8346a49b2334484c90b12114926924924d03c2078c740524d9d4e077474a524b8c1618c2924cea11d12077c77c524780c649160218084a4870b44158524195ee2d241c88b0ea47f1e7c3d28780a47b0f0401e813f23d20f6291dc3cf0792130a91ccb5500f62b1a91bc3cd0cae176291ac047011d48ce2e4801d04fd48c6112822d035948be31f80930b720a9446e883d90ce20f2916c22b046a06b2915d21d049208b41055229802a00740425227a43e4882912c0190109488e18380290556072c1c2522180c609fa90fc6130c1e1eba90ec2490359486e3aa8382a4331f141de5217808606a40455215879618241ff521384b6182c13d521184a6453e1d683bc907f453c41f520f819e0b3a906c1c50419482e32b80ab056948263d986e70ee90a8e04982a2a40f024c153519b8582466a902c50919b5480e28084fb09fe33b2795cf2b032206347934f2b9ebe062c795520188e610da8ffcebf1f36063480c51fd8f4a1e743a151fb8f6a1dd28fcc17709dd47de01c83daa3eb089411681aea3e7026415343db8bce0f6a8cdc5e70c7e0f040498039233521ce4638872a3e3089411681b4a3df045c01d832522fa45c409f4801918e200235ec6bd0d661eba8f6c3630dd947ae1e081df23061f5c8f4c8751007219c40151e78b8a171c3b051e58b7a16fc3b051318c2a44c28f1c5f10c16462a13bc7a704ee0b828f0c7cf04b20ef28efc7c50f0d477634283b7019e0b328edc919123623ba8ecc6850cca1aa28ebc5850f7a168a8eac5e50ed619b28e9c5e90c7e024c8e382a523a3452c41451cf90961fea8e6d18b0f7e1eba8e5c3cb0b261644201510381320a92425c91310951f4e14782851fc106de2f685e9220506ce0d98227036d0f5e09684a686770ed419d408380660f5c04187d310d9470e01983d684fb096c03782d904f94706493883ea36f16142d181e7236b232c8d8c91b1025465e129919582ee06d2826c6f72099463e3de85850d0611bc355918da29e22428c5c7510e9e17628b6c25b04f944c612d9130a2bb087407a515b8ea615bc3c35149837a14da85ac6850d5542ae342826d059d234646988d0a09b0ed41368685059e087c19e48e3808e0474014488582ea094c0da48378e9a06fc1b4468b8eba1a2c3d747ff8b1a15d42d647e38b1e1d7c3d742118db604b4181420f841e089410847df8b72463c33647d7862e04540a047d3922a1f8a2edc107011103ee2df85c30bb603ec85b85f10be642e484490bb007e46347af87df1f6641e43ff826923820c2418a8885209a21ac43783050fa61f5c1b2836d106e238c80c863f054e19b404c87692142112485a47ff8bb603ec85b85f1217242ec2f99089007e1f7c7d99079231a3d7c2e185c10b7a37d415d918b0ffe46dc80c8fe905660dcc14282d31dd201048d291b1020a08e489a80849f670c8c16282688fbf20bc3ef8873110b03ec85b85f3232d)) (q (ReplayFast.packedGroup 6 0x3da99fc15303654cf63a9933b838e4bca99cd2cb0d514cde2d2927f03354cd6062815b04114a5e3de929723e54cae05a932aa66720243f95331906221d2997c07d0a0a03e4996d13b0b494cae067829b01ea4774994d1c10fdd4c9e11981aca64b09542d65323a26e0d32990c0d708dd4c7e3329266a63b155496d531b8ebe152a96dc241016a47cc96d88cf043a1fd407a46fb8dfa05bc26d46878e9606ec1d985550f6e09042c288c9119621748d888eb06d60da40f481eb0eee1dd48db80930c7e1b1c08a866911c2452c42588d7054a0bd437d868711b14b7e34192dea613073c2a4515d8eee248e40d892288d745741d7846aa5d706fc3a6836a9e873d0c163903e88d711ac8ae8ba72612328463e848d156a01fc120838907460b945fa8c6f189602d40dd80cf053603e43f791c110ba4bac166531983d64a8407a5317837e14da98ac229046606ba989c17506994c46031916ca61710ac2a2515da612328465487b708d64c2c55a824722ba2e9c126848118fa322403f80d101ee1fd446785a30b4a15342a784f50a0a13dc64d8b2f1926054c0e3849d0412114425f530fa52e168a8aed3091942091c3db83890aaa168c46588cf23621fd48ae530d8c1645b2985c2e708d54c26244846aa60f05ac0cd5305838e1522981c68308d911ae1dd846aa603185420052ff837a154c97ec7490a6d4a26441892088d74a241d7846aa5e710ac2a452e98bd24b9616391c70b6e19b2235cba7194a4a241c483a317ea31bc0dd92fd19421ef4120846b156a02d496d854d0aa2326c3a98c7d0c4a01fc07c92e925e54b6e12092e488d732941c4928917ea0e8c63792fd194231f412087bd25824b6c47b850511a22cbc2d1857d08d6154464d52fd8376122c55a8c7d0c4a4b0c03f87ef0fee4bd442e88f70f1a0dac15d86a6a5f709240a98208a5ef10bc0565289994a32a497b928919420e241d08bf518de19943a592c7189631f431286a711ee23b43fb885d05c62ad4123807f01ee03e410e92f985720daa976c7b525da47ca963c74b125a1a1414d88ed2382217496382cca5131ed412785790b5a122c23f8ab5191231f45fa807f0d06189433292890d46090c47b8b2f1132146496a8c92a5ef329465487b507122e9c97b8ca10aaa09042d192ed0cca2fd297bcba7194a32a45fa866518fa189435388f70fee4b0e2458ab5047e01fc96152f5847e11fc96192f399121fdc34188f70d554bc621586ad839e1d7c2a446a78d5a1e4435352ef8482168a976c8cb119e23ac47987770f2a1aa2942cc7d00fe4a12975c79506d54b0624192c118f94a1607b80d125094ba63de842b0a92150c117849d192613dc2d288cd119e21fc47984190d560f8433e847ca5cf19e43c0446b8c4a1ef43a9848325b6322427a84f70d06324c3558177093a23dc2a184ed113210741f0846aa5cb47cc971d1b503d54b863e887fb027d4b7e068846ca5bb1fd407b52db891a120c6528c890c4a1ef434192cb0d554b660dd81eaa5af1d4c2a452d588fe12246448ca501a24b4e34183e308dd4b468d88806a59f087c0ca52cd825e0822965d2bb0b494a262449289091211fc6528c890c4a199406892b90d594b261f18418a58f08741b552c5a51a0222961c0f701a211fc64452c19912189495fc6830d554af62d192bb91a223da95cd25301ed4ade44887eea56b15c42d652b3821e0232958c62521694abe28f85aca55b1a2416752ab8c16488241ac83511f14aa607b92a7a4a61aaa952c1eb254703e4950c7f5102d4a7e4508870a53b1d2429a529b81a21f8294cd1db0eed4a5e3bb929591d6232a949d1f3252344ec07b483d907a209a947c07b016a03e2946c05f00c208e2945c7dd10494a263da8ca4a50f17c4318515d97ea02d48ae81eaa50b1204644513da27a47ca941c22311b949ae1728c4aa4cf03d435492538ff223e2921c041018e489e00b8084a44717ac937520f8be2492a900c0c1005147ae06880f6a3c71edc8ecc5550b41474e43288d4a3930a641b551c3825a1b6c18251b78eea17943bb51b384be488a8d7c23f24a5469602391b2a2fb0f3490051798b0a45e28b5c3c1235d457e12d9226a29309048db40838782020a826c3592099440e280916a925f096c933492d8f6a4762495c5e5239104362f2810c9253096c9214927876e483a492c25b23c50f6e1e083da92370b1c8e949198782470a48ac03d23d5244e32291029217161c8a448df8786237a480c03b22f923d602091a48faf00f43eb48d38082176a463c7bf0f0922e612e915e859b0edc1664429878a10a22d1c5850b450fce1e183f2867b0ed419e42cf876e0b3a212c3c5084921a601e83d489330f1c24c43ef87860fba1f8c3c307e10fd61e183f4892f0f1c24b45378b0e14da236c58b08d92086434882090cb21a4432485b90d2216a424c869109120d64348834901f21a440747f990d21fe2111c8d30445206646988189133234c44c488391a622e23fbc8d30fed219e46988828017219c005483190ce20c23f6c8670fd9214643388508fbb231c3ee48c3918e230a3f5c8c70fd5228e46388a291e723d4479489791ea225a440c8f51101211647a88449153242c454487f921621fa475c91b123122d648d88b490bf246c42f48d9924e23623f0c9270fc122ce49388b2914f249c4534891924e) (q (ReplayFast.packedGroup 6 0x507e123884ca83b091c2d2541b8dfa05bc19e5419873a0a6c9a654178aaa07aaa0ac16b0dea1362a09c831104d1e6e35188f30f3550461c9854f21c945761ca915ca81f2334467890911e61ccc3cb86a2a81b44dc01482fb0695502e34186a891c7027c12e88e2a8133bbc0c68fb8a5c709040de855125c6168231cc2410c7104ae1ad812aa80f0d6c0b486f7067948169028b7516a213f45b15205a406481468653f7986e30442848b0aa7e74fcc9fb5405a80630cc2a88b92a807153c2aa8b8aa57f188c95f5401a802500c27c8ce70a9e33d2a01cbaf0aaa3382a00c50309ee341c2a78d14a7e714149f953ff830213ca99bc245266d4ff62a78af8a7f71d2498753f9848a066a9fbd3f519be141c5a653f589f213ec5aa53f38a0613dc5b353f18dea1cba095c16927d1049e095812704714fbe5bd84f916d14fb63128418a7d7083490681c305694fa63dd82450a0e4cda9f3c1c504714db603e936ca7cb2dec2a78b6e838315fc99a81c100514f8e3de86650e92153c3bb53e1a4da1ba29efc1c325ef037c97b539582de4e529eec1fb02394f6e32682b2a7b31d340df93d790ba0daa98bc74d262d4cf62b5933ca7ab15ec127920ca6fb4e440e79285070918e60dd874d0aa20dac9be81ea8c6f18dc2dd8638a7a7034411f93d1a6a64f3e89d80f488d71ef4123846aa79b05240ab8028a797228424d53c9993603d20c4c2470b0a03dc3f787f50fc2233c0c485a4a78f010406353c5893a13ba951d2a303c94f0e40e880903254f0603e819aa77f195415a53bd826a08f40f453bb84824d4a9dcc7490eed4ede18f831706754ed69be81e8912f1e948c0834a88db11b444b88cea7670d1c3858304838307040a58208a7630bb441b53af85da0da29d6c12105fd4eae0c084f0a75305dc27853a78b424a5694a8774a74b216c48153a387be01329d0c4a709894c3e3db930ea73f4a542d15393a72612743d28546a73b0f3c1e68544a737071c2bf814b0946082421f8544a733071410552018afe08b40b9817125f64cd49005397843e03da9cac6fd06754e4e24e854509de10cc89c539188664e3e0e68548a6d31a0c3f787f7112223dc9b4538d803205829c5d2d103c94e263da823f0cca499e05a9266a6874d0c44a5333a666064a9c3c175035a01cc07b5385a56e03da9c1c51509e14e0607b92a103d14dfe49181eaa6fb2064431515d83761d2c8ae81eaa5db1994976537b808e031a409c55510254de603d9290a6ef20cc14b537581724dce3f688748fbb1f7441d53718faa21b29b7c043251a00a29b3d28d01094d2e94a85a0a613184420052c182ea06c2942c2b3055e195c98444d789f605ac2d284d7194b22a44664ca185320e1245ac8b51195324e121807b01ed213606880f488d71a0c06892668433229c46485a482cf11ac246846b091608620b2c16702ca0bd442687d898fb06ec9a54c658d0a42ac625c83f0d5108666508ca5250a085c10c8245165e11ac2418c890d0631f43de82e318961894960918f11da0f8c8e08c9321560b3c0bb8c6504d64d9a942d28519414d2e1ca934aa50b11ac2418c89250a035c1718c4aa6db05a40cd5285a50a32929b4c46f08161aaa942c46b021e31f43de82e318964b041db88f711da23448e085a5215613d42828c65110a2cba935c62500fe1a9c92980f8995308e419f82e099371fd4411489384d60d3234bc8b5112511ae34b846b23c131be312807f25512fd699980f68d2f326c34b926a956b09240a981b08d2f2ad464d84811912034463e8bf50d7e1aec3608ca1048e1a5c235936926de1edc65485810f0e1d54637936d25094dbe068824708d6168c2d2854d0a0a2cbc1248153041e082c05781c501ea31bc9b6c7ef05364dae8e09358a6d31a2406888c9119e470444887f526b211bc07a80f70582103c15e90e8a3eb09240a991f5040d4d9e388834c99373284652936717ea326c654869708d6093490c53658b4a49fc0ce4c9b8a9a2ad412386970cca153c64d81c70d2e2ad4235824d041a082c057815326ca2cbc47b807b0fee03e29b3cbf5194a2ad48f988cf11e61a5c23593650cb6199465485810f114d96353862518f94d5634280cf1192233c8e087f511e647749aa80f4a6c71fb447453618e121eba9afc68908d94d763ac838326b71b543d753598d120b329abc24d24194d5616086a8a69f23442d252f5807202f296ac49d0a8e1e9427752c3819e1a149334ba790fe10624fec23f26a61a1e1ca868693f7033c07a4697956a2e9c34b8489194a31f4312807f0f9e096496192f50fde1ed44488ca925aa15dc64985110b591a5e5d38ab5047e11ac650935519521a5c24086c10d764a1463e8c89269e1fbc3fa80d11122233c2d1859f0f2213d428284f708de2cbc64983e10afa05dc27887a523bd1a5e6508ca5156a4d5465489fd13f61f149ab854d0aa24d3c64d86730cf210f42c7875305d215242a1822f039e073425082b50bb2487c34b82e0a6af08fc5fa80b5227a01fc63e5355847e15549a988cf0fea4a146528bf5073a4b6a9a9c5550f6e168a9a8c8cf11e61fd446491c1019e1a1485a8927051a03da9a7c46b0a9a15443c3875319354d360dd934b8e960daa9a4c64d056145162c8914491032204467414f829e0514014534785360daa9a2c8db268722a426d534180fa) (ReplayFast.packedGroup 6 0x1e6c2a680c30b222dec9f786f50f7639942d08b2f119a0c7c4848732a7cb1e6c3d1858d0b221eb42be84b716ee399439d93ee96df2d6427c8b5c965f12d42548e211cb600f42f581170d8a2cba5b5c58d0b1e2dac06187a30f5a399439d8b6ea6d7114c3cd526988ae39da689c5910b1e537a5b7c4f916dd2f160078436965f04fc567d2690ddd1e6e3d487a3159e1e141d687a90f462b3c3c287810f5a1cf473d8df91cde34cc2c6831d165e1c6c59587bb0cb6160c2c7859316522c942a88ae5075219dc5908b2d0e9a1a0c3cd4acf8f461eb439e8e7b1cde16342c78acf178a4f94689854f0dce2ca2689cdf906be2cc25e2cb7716561b9c5ba4acf9cde16342c78acf15e12e5e1d5820a95e32bc45cb8b6b0aaa2dc25cbc5510aa62dda567c22b04620eac0ae820a83cf149473240c381861e8c2c685910f5a079c566c73d0a49079e2c880c31bf21e8c3d68e7b0e7a39943938b66818737e411a822b01862b3471081e702a6368c0d8803d0952396c73d86c5022e0c7ca548498959b08d411584bb096a06c20f3c0c308a6030c2268e2129ea35fc01c83c10afa15342c685910b2639dc8fb88750fda10ec72580950cce2a8c0f38d0f1a16199405c80e9091d079e31e83c123ee21ac8a68095084e06f4a5888750fda00e42c88241159a344ca4b9423016a232c56791b1021e079c097922c959b025434194f895472f2405e86651789199e31e83c123ee21ac8a68095084e52c443791a910ea1fb42f380390b221a7424694970cce0b045668aa3016e091c06882e528462e5c9b588c89547090405a942311920b948e08aa326b3035c9ac4acd8b1a16445e180b5159953d622a80c39bf216342c8858f1cde53f46d180c31a0a53d45e185531a1e541c18d8c8ea9eb16442c7858d0186341452394fd1b4639bc11881d325f6115c228843f1cee3884725803d0bce46fc29488751cb6200c1eb813b022a377a061d4fd1b4639bc11894f525f6074c2c685930186123c22b8451087e1a7473b8e211c9600f42f391bf0c7a21ac43a886f229a200c8d4813b0cce00242a78426a9eb53f46d18e6f29ea53fca83d4fd0f521e8c3c085910b1e0cbca82c44f2a07537c26255018cee123aa7fcdf9063653faa7ece6f1bf2054c0ac94fd29f653fe2c8858f191a15445cf54f5a9e616442c794f4a9fb05646fc858d0b22323ca7dc31d1cf553e6a7587bd016e53de12094e90b4553d66848551179153ce2c8858f0a9e15545e054f18a1a22be457886ca9df045c362928aa9db06f48a454eb8f7a47cca74d2bb0d55539e10a85a4a9cb048c25354e38c521a7433d54e18a02323aa6fc3cf07ad53760879246a9b701941fe54d98f8615eca1054d78ebe073c1c251618bd623ec47f884b10e645841ec54978c7a4ff62f39496a6031b3c3a582f6a43701bc98043a7874e486a578caf127fa2bca3a2c7c10e89473e08a86c7062e04fc8e782f68ab7156c2ac8767266d53561b282b4a9a71bb438a8634a9a30b448b6548d812a5232480c2c71201533e15c8ecc9d3b0c541928e9ca99b025408b81df0a5205043fd914d113a109ca65c5b509351b3636686d106d153268b787e8a98f0db49055173a2e6471aa62c6c5022e077c08688e111ce239444e8801118623f424c813b02d61794362811703be1da4495813b0aba1ba418f93e8a9870c8c1618268a9830db415a54bf8ea6150aa5ec2d127b552ee2e3827ea9730acca5bc5c522d952d604a80b8a967071c2a554b1812a52be31e8424a95b18fc1609206a9571d543c154a9914a529e401813ea7ff1c449ff51d181260ae415391d1294b00fc13453d587524f52a51c03700623a2aa50d29f237d527e03288d2a8cb5194134426f84de09c4945549d82361b4424d405791fa2392005c09700ae002aa4dc5290935526631f8668a92f46fc8d58668a92b1afc31754938e4a1bb2a48c0110032517aa32d465105d523e31f810ca91b14a4213548b8b6e19a2a44c55322c5521e04a8424a90b191441e8276a90746441ec5481a2960a9aa3ac2b128ea0abaa3fc0430352021aa3ec16b27e220340cb547b812602e29a7d34f10b151e62838d04a8c3177c18b946090f70fcc24c88a110f551de27d8d18a8c31b1ca3054758b8a005c14054738ec61bbaa38c5e904d216dc8b1546f880a0f62a36c4dd28d701942005469813219142135467812a02f2a32c873237d518e0838086a8c31c8c376545f821e021aa2ec45d041104b609686db060d5166a2c80b8a3db2124481484f8d8e0454a2e82f5109e212c40088fb23da04faa2ec35706b204fc93486eca8b7024c05e54598fce20aaa2bc41307b1515604f82aea8a700fc1ea54518c121002a27c6d102361262a26cb290a9e2cc2a25c8fd0dd9512613494478dda511647e882ca8871b1c37654418a421cfaa1fc159036150f60318278a82b1404a0a543b973631fc1ca8c66894b171c1ff84a509e54d6e36c935aa8731d2c3bb54378dea13f4395535f81ae4d7aa1ac177035d4e7e10e80f6a6a74e7c3b852958a9e1d243db824126a60e6c94a446d848e034423685a4a28708e40939142a86705ac3dd9431848a065c40488cd0b4950be0e7875f0a8d50b63df873ea74f1edc9d3542b8f921cfaa14c5750f925082a13c1bb284b1d2c1b454238f6e153c2d15421849e16b295ac7c92569)))) (q (q (ReplayFast.packedGroup 6 0x75c2adc3150dd9075e7378e7b0d8e001c2808507062a16342c886ef191e154c0ae8bc2826f1b1c40185eb07820c5c3eb81150dde1bb411e81bd26020bdc17a85530a6a0e540b488b7117621544328821280e002c9a640d39cf617ac8df887111fa21d4401886b10960f040038d330b22163c09b8e5b079e0f5c6ef86c70ab639bc23484ad1b460c5c3eb81150dda08f40eb82f501a6155437740d38b1a16442c1858f0b26341467d816f282a034c454881c88d3001c3d1858d0b221eb42c78e650e7611a4a3b8d0688d316342c8858f08d1156e73d85910b1e0f3c1eb8ddf0d8e21c447e85eb000e1634254936b1cca1bb4234c50128f104de73d85eb237e21ac44e86c5092e126c08b8da3026e39bc6fc8e7b000e1e8c3d6873d08d213ec9e544698b1a163c68c84b70e4e399209bc0071cf617ac8df887111fa1244362886b113a125c24d81170a9a368c088816b293a377c46083d1030a12f427a813700e6010c2348309063a05840e9855a88d3001c2c6858f0dde1bb43b3876d1c160c9c64b824508830d8c881413789ea17ac8df886b113a1b1424d81171b4652746ef849710e223f4003858d0b1e04dc37786ed0eda382c1938c9706c650ca09bcd4d09ea17ac8df886b113a1b1424d81170222001c24b816b10e2230418e81370ece0c246d18007030a16342c8858f0b2650c42ac8ce303a610240b08e35001a0ff209bc4f5118223f42f5855728661ba2061c7150a49001e2208e4b08d218f40038e21018639bc09b8e5b0a52213c73d86c509360024002842715f3464c1ed484f8c7a227c450888910e2109c00183da826f11a40038e210b22163c1e783d71bbe04dc6d1803d022a2dbc1ed41378b22163c1e783d71bbe030c7378469000e38842f38137029212b42538e7b1cca1b0c3b48af9234621c447e83150ddd030e2208e4b0186025422a8d7e81874f9443a8803000e38840618da3007a322473d884f098532260038e21007a4f9443a88030b22163c1e783d71bbe4f8473d40c38882392c234863d000e38849f2886b229a109c2f383c5026e030c3d187ad02b212c425b8e5b1cca1cec73d84950926132c6448e350066235c6a685f900ca472a9f2c469000e38842f383db234600f457c8da3279712dc73243e9900604ea003ce7b000e396c36284411c960fa425a84b927ca39bc6d1888b0a52045c9e543e9800e396c73d84690cb6110472580c30f521e8c2c687ad0b1e399439d83e9097639bc3c085290ed2348427c8d1aa7cb001c72d84411c9611a431e84b51cde52342288d7e87d3001c72d8137018608d41158e65035e132c9348e34800f11a473d85e507921104725863d078a04dc06182350b2208ac2c783d70966377c6d186c7022a0c5c25784ab1cde06bc495926911f623fc71a914d11ae20041f48007027d49a62c8859329b511a623492691afd46768ce887095f32be42028e34a7c3045418b813e88d339dc23484531cdd32262c980c3099638d444e86c50882392c1e2849b0fa2013c8e585f911ae37e420f8727063a3222427c4a91cb637e408b831f027d11a673b884f08d12dc618e8df8909f00e42278e2088d339ec09b87a30b221eb42c78469089e213c72d83cf07ae377c0ac84ad1cca1cec18a8b2f02cd213e73d8e210bd646fc435889d229a1104725854d012a04dc061858f09221b142948423093652740888ddf02b212f42908df9109e38d41f18ce706be31da427c2350b221eb42c9840307f60d343f4c5c70605133627e8ce288d3110472585910b1e368c2348e21079217b419294cd1cb60f5c6ef884f1bf111a60ef89152306377c43a8d131006396c08b813a888316442c785930f36372c2668e5b0882368c2598123096238842538e6f1cf617342f58437014235fc01c91bf10de46a423484478582523a220cb711afe16442c783cd099a396c1eb8ddf088239dc22184471c4239bc48a8e7a88832dc46bf80350f36372c04985910b1e0f342668e5b07ae377c08a82c127c238842208e6f03be02f43f4916f02754f865b88d7f006a16442c783cd099a396c1eb8ddf022a0f0473d91f7062e4a2ea53887496e316442c783cd099a396c1eb8ddf022a112c73b84451c42179c01e91bf16df21d44018313027d1336266843f1afd2dae1b283b08f37163c2c984cf8156195c21b44cd887a39dc22d83c723ee21d441891c729f637e2234c43d1ced116e21c8e20826f1e6c09b8e65096e12d42548da31c42396c73d8117007a460c43a8803027e0c7c6fc4459802e031a09bc4f50f36030c2c88593026e0f2425d84af08b611642208da31cf62dac72d8d7f1cee392c5b883c7092a132c01a80950c7a179471a83fb07fa17e4027928a826f1e6c2bf84f5026e15340618d330f46160c3d68e211cf62dac39d85eb0e9203545b787b709f213dc57b8973234606f4120887111fa2dc4376839b26d6396c26184cf099a04bc0f4881111661f8446c84690a6d4dae2c8858f07ae12c46ef83171b452dc62c8858f09261b1c72d83d71bbd2dbe73d87ad09ea1e8c39d858d16ea2cbe3938df895f316442c9841307fa01946a640d58b1a164c5b740d381a603543e841378b1a1e6c2be8b770afe2be4120858f16e24f946d1936b1cee030c3d187ad1cf617949f787150e7612d42548b2f1c42396c09b83db09264f829f7c58d16ee) (ReplayFast.packedGroup 6 0x369a000c0010186134c26684b90966001c3d187ad0e761194259886d0a52035420b840b1a8e49a4717486d8b1a16442c78d191a0e13dc06a44658b0634c47368e5510da1192266c0010186134c2598007097213342ef87231caa1b140038a511782180445d4a518bfe22ee2d9886d8c7a113c73444cd8b1a16442c78e6d1cc214a443684cd1a0921b62c8858f09f2140c66c47d58faa2ef473644d3800e394c45d84d30e4621b245dc7a30f5a12e439d44d3800e134c436c4b91c89134e06a8417081635149348e2c81ab16342c8858f19ce33b466f93f50aa2054c5db40c38002001c06a84ad09a60f042f08039018621b47208e530d8a46fc43588d70b22164c30085ff1b66100c716486d800e178445d829310d922ee01c948d232646fa436c4ad1a8e1d9e0d492b28187035400384ad01860a4c3b38d468187001c061886d05263512436c76701a9213e24a83eb0fa11d9e0d487a30b1a16443d68acc8187035400387a30b1a16443d680c3052635540d48acc818716d400080d509a600e400385e1237e21ac44e8529093604448a68095084621c446088fd10ea1fb406187670dda0c7400387a30f5a163c39e8d3f082a339a3b3c725052634fa061c09509ea16342c88073008606a406186e90dda1d9c184816103a602dc2ac876581a2091c2fdd32d01ed16ce1e2948d111a20922cbc5910b2618042ff8daf0806383a269c007052237aa232c5290d8a177c1e2948d1116223447e88a1104a1ba424b849b0bf617f42ff87650ece05b49a240d58002001c3d187ad0e7616cc709846501aa0a1c6d740d59c52386439185df078a16442c785930806383c2ff84d30a52385c1e783d71176375406a86c311ae23ec2ad44d3846a16443d6858f14a212f41eb88bb0b8e0d2c9104465800e38a470c87231a5e1eb43d1873b0b1a16442c1858f0b26350420b828d1b5e100c7078cd519da339c66f846708ca16642cb85310a5e134c26892828b671eb43d1873b0002001c5df85b30fab1c943918df48b6700e42f091bf10da1f542d9884e978316442c98db7080638c25dfc007177e18042ff88b6977f001c73680390bc246fc43687d50f5a1e8c39d884f177b1ca47014b7180c6022a2d9c5e10b6618042ff88b7097a00e42c8858f0b260f3c1eb91bf10e223f43768b7108060c546eb4b71862a36aa45bc5910b2636fc2018e3c909f00e42f083c10b1e213c7298e6d082246fc435914d116e235c67380d58b1a16442c9841f19fe33e42a884fb177e054c06a48bb8b22163ca7248b78b22163c2da86c3291a5394730484f807217848df887111fa213c25e487b82420c12427c5e10b22163c1e783d70246129c36185cd0b7e1ba437687630ed20c546f08dd90822538a000c0070b22163c73985df000221ec70e884f1cb20f3c1eb84ad1bba398c36384110e460c54937484f800e39cc000887b1c3a177c8df886d0faa124425e88b70e2a22ec70e858d0b26213c34e8b6f821e123a427c84f0c52101c7198b2f80ca485a45bc87b092212f400388b711770a4c6a548b78b1a16440d4852490f7001c73987a30f5a12cc25c8e590e76398c391887b082e102c6a592691c6521ee2c8859310ca132c719840324d236e41468d4a90cb164466f4001909e00040028039005a38746a584b3097249a472c8e631c661b14265840b10f5213e2c885930c0217fc6dc84031c651ff6326867a8fb34aec354452d8bc611a601b826888b714a4a4e436786ce09da09bc5ef2949025e160945b26e60f6a03bc05d0c060fc202cc6c5159e45fa003c00700b2114471040079cf601647108d7f00ee025c23480070872392a003c007089a39ba003c09524d238d41e180450792001c0c285910b1e14a472d83d70966377c6d18317022a00d40ef81410ff61ff43e887e7009e02dc0748084812f49a471a8d7f0b2208ac118858f0b2612d425584b91cde396c6d1820903be025c7258529177a2f041f18bb0812f12e46d184ab1cb612d47378073006a1e6c2218dcb1cee0b0431f94c480ef01dc725805908b501de6bf8d4d005a01647108e7b000e08ac118858f078a025404b8e6f026e12ac25c8e5b1b4608243628529022e077c5d8849b00ee22843ec4137800e3994234818d0a52368c2598e5a812f01647108007096a12ec732818d1b45016601f8e7b0bd646fc43888fd026e1b1402c8097064a1bb20f3c4f50985025e73d8137012e01620ebd24d0e65034e160945a812f16342c88007030a1c5436285eb237e21ac44e8117093214040f340599cf604dc36280d30bd646fc43888fd10ea1fb46d1884f00b21bbc0eb8e6f096e2cbc7324059909e368c73d81370d8a124406985eb237e21c4460886b113a0f441e08007030a34cc3d487a30b1a16442c1858f0b260c241b086e710ca39bc294852d1c961e6c6e588b70aba074c11e84bd09ea016424c8d0f02221e043398bc502c101660b586f5092a065c40288a70fc2136c04b80590fa122de2c68591000e061438a850703cd219673d86e7000e16342c884b71cca1404283857d1a1d213e73d81370d8a17ac8df887111fa2dc437641d78b1e164c29485530ed2392c73b879b0896192c21b8dcb1afe024415c80bc826f034c73d85eb237e21c447e886b109621d40038d330b22160c2c78e5b079e0f5c6ef86c7026e368c25684b11cca)) (q (ReplayFast.packedGroup 6 0x90c997528f847e4a3a917c2c1245d45f6327917ca2d7179c8b5532d8bbe524a719c5051c6516ce04985b28b3717942cd531d807a46fa980c03928dd4b9e2a793faa58f0904a0b529784864db2941c75f26f948061139200a4fb0e4c9634813871e204a70cc6051c3125b6120896c9b7315446dc5279820a4f1a10cc4f90431357e2f08d5ea4eb00e48df526f8a4250fa908c253035947de2bf9334a3a315f497351cb873a4c72855c3b7215539ce1608e72a2eb00fca515147872a509a89ec56d26753e961e091f69cf71474a144e778f8a48421f5c5e107d537662f78dd89ce7024c8a34e6f8bd6515a732c7112755398e30286070f5d396e30594d09cb3155494b4e418ad23902725c6f70675390624e81c70a8d38d6124927c9c6702041ab93f89c5b17242e0862e9c4301b41fe4e1d845a089c10444a5803205ec2524e198c8e17c42ec4e1780d208e2707ce0f20e60c947d24e0f862a0c4c7e64e0da43e09fc0b992749c174d6c182496d8aa216824b5c96b12da17626d0c4f91b41382645f889e8d271a4c2ec4df98cca1ed43544ddf81a21a0c2374ddd84b21f3c2d64dd9807e51926ebc09f0569373e3d087a70f01373612683bc9b971a0ca754db9837a368a6d9c24103d1368e12081ea9b431eec9f8405980760c9402c4d7f9ca61e6c6e74d718b1a163c6718bb10aaa33a210cc7bb048a0864a0a4d5f880e49e26a6c117293534ce44e8498991304546444d3183fe48d2697c2b91225347e0208d1e9a571eec9714d1f80c6518a2edc04100c6176a67bc2911b59337e1b683b0993714a4a65948c99130c4c91e4bd7803e2f1600880c69787154c5e14bc1821648d25dfc57f04112ef60ff937a9777212c46b82f70c765352551c4a70985294630085ff11770a44201c5910b2637b42018dac915b1aec17448ab813e0aca436c64d1171219643294e11655219627c8507164d213e2658d0689a7134c003471f9b36537c6c647178816101c70c46e39abe1e6c6b846678c7a235a321c2472279190618183868bbb393c2948e5e89ab13545eb45b3857a078c05e459b8ed21ba22adc3c1088e46ac8fb43f18d8a1bb2000c00707e200041488dfc8a5f007c0b044d38522363a233c8750fda51ea000c4670c7e00043cd83f1083e00dc00385e309a6074c29744d388ce18fc000879b07e2107c01b80070bc6134c297d45b0fda21d44748669052218941ec84391bd5134e00083f109a6119a26acd1f0aa23492269c4d30f36107c003852f087618fc3cd841f0bc6156c33684d50b2f0a446fb455b8f521e8c47088e9229620c4a5691c706ca0c243c083b08a5f1ea43d1858d0b1e10ec3c38e0909aa30e42a88c3289ab16342c78553280630b2269c63f0f36107c00385e30f521e8c1188389070a10e421d878709aa078c2698e1d0cda0e6c1ca91d089ab00dca2d8b8317261fac1c7882f238d134e47088e9229620c4a56838d238d119e000879b000e0a446e0441f858e0ae46e643f1887a00021ebc12102c1076e9b883d882db46fc08cd3730179016e11f93808003000402d811902da0f5c25d84b70f5a1e8c39d81db0c7a00dc00385dd096216442c9841f05260fc41438d471aaa34e46a08d4908061c8c2088d430996337a20fc3c5105220bc43991bf1c2e38a42cb86c511ad0fc603981db0c7a02541e28037000e17742a691c7052237ac8df949710d621d443786250c3a453446b87ed235245aca588427296a02f43a486e3047e0e6c8ba43eb882a24621ebc007052237c20edc1db1bfa0c242588e5f000e39fc2ef86c50e4a511c296416d8232016c163816d058638320b6c389000e0ae40b681db9bfa001c3d187ad1cfe1cf4392831d02cd05b611a87ad05220a1c1498dc11bca36b469f832700c60b441a582788233114c00040d58c9a0ad2061d37307b1016e0008d99018603546c98039000e178420383d910d60f1426984531b4e18f42be857f02da36346898d9b0072001c2f0840707b221ac8a680951b4e18f4213853309a621d43f694b1078a34ac08c884f0072001c2f0840707b221ac8a694b108ce21d43f68877012a16442c183f30cce015402d8aa3047e326c07b416d91ae1b1c6d44119858e02e206ac0070f461eb406a8da9096a367439d8723095e21942658d9a81ab102c25a8d9c8187001c6ca85930b220462000c0af000e164411582310b2600046d08d990412030c26380d51b2a046620192691b120a3469b40d59b5236846c985df007246fc435914d012a02bc1158231041213d406a84270c8619042da8423078a16442c7840708ce05b466c85df007246fc43583eb02321f420b6c491098904660b685df007246fc43888c111fa34ac2c885830b1e366c1e783d71b1a04640ed86f50ab5076e26c88ad1152208446d81db0b36156206ac4d30bbe00e48df887111fa21ac43b83c51a5616442c1858f0a5214bc6cd83cf07ae363436380d50e2e1c7c46b8641083e237445585b309aa1364203805b07e116ce2c685910b2633dc2a88bba89a716442c986010bfe36242018d9481ab1b1c2ad40c39b52001c3d1858d0f5a030c6ce873b0e4603542668417081634dc9348d94899b2edc2a88cec81ab16342c8858f1a32341c27b8ce68187177c2558d9b0d8a03546ca85ff018511962278da681ab16442c983fb0bf2030e2d9844f0c7a) (q (ReplayFast.packedGroup 6 0x5756a97862129d1574e31086aaaba306f42a88db2ab9f13c490255cdaa56572e95d86a69eff10247bf55c98f7a4ce2ae3c81903c957165878505182950ce9fb85072865127e24f8524ab871d240de85530a6956869dd91d318f94f2e3d595a09b431eec27c93cb1b4157061168233015a44d2adfc1c725f54a5e2849296ab7b470c9ff480d82d620349f855bb82ba083aadcc15d2ad547663d9850723b156de03e86210dea05ac43e55b58a0204bc0cb55b38abe53f2ad8c5111cc956be28c81b0aa1f0954a8755ad88aa377205fc7bb0dea13e405f55ab9de2102484855a982a24872ac0c2f92b020e0aad3c041010d569612394e2ab470fe403855a188ee518aacfc63d0fbd2a8e2b28aa2ab3b048c25e4bab871e2eaaacdd095216e101c844534b8aaa4d2a440c8810831566624f84eeab2f31fc63c854f18ed105eacb8411082e3bcaacbd0cd08263bea77bd0dd2196105477b55958dce31e2ac9ce65240934762a88d1cab2318341fd510f8b76443a9f9d0811f560c5c8225205a7e64812655c16b02d232aaa7dd59129f6564c27c8a2cab23564452b55938a0653eaac8ca4909ee28d2a7dca4709fa28c2890c24129f5443e2de869aa1fb43f48908407221d442e885840921f1539e1f1846f112a224445488c929ce50a2ac7c09d013608e2024c049018d5636094836f05fd54a637a83e32a52136aac5c651056556261769394ab0f029c11c5585ab0a344427b8cf0ab0b140c27c8cdcab070bac41b5581845a0d2aabfc3cf079212f2abec5650a8544bea0c912f287107a63a48553037a07a28dac555236a4b1aabdc651056155e64d889ad0bb1557630286328d1b0954346868f0f421eac28c94632aba16b2491c5c70b9a1a6a0f4c1e912464822abbc3cf07964ffc4dc557586960d240be916caae71e9c3d09572aa171edc09a85552a1555ce33b857d0f01459e1169166a82b1244a0a5571894210ac2a1556f808e0582ab6c6470cf555ae2bf820eaad3096c12f8348aacf1944455550b847a168446688cb101246c4a8581968d2b451c1ca81bb27691a4e34a8692a5a3140412192d0a4ff49fc0ca434f83024ffc36d834eaacb0f3c1e584eaaac7097c1e786db0bb155864ae895f0bb1272e4e489cb0bb127064df89c10bb1557e3a681bf0a691cd639a8c3709ee30a239ac50309fa3092398c7350f1e1cc2aaec7ab26e20fec8fc84b12869556e2b58548aab31bdc05d82ed27ca241410a88531c954e0e0bb9382aaaf05dc28a93c49b47368c2cf5555845a13ca719c1691c654a06122816925014d0e06b816f26854d2e9a594388e5f1b9c397534387c61bf49a1554daa9a1492aa9c1692aa314143db9336aa9f189c20d554d893a4ffaaa5c1c70ada1522a9dc56f26094b4603e953a83274b440c9554986da0ac2aa3c7bb0b49551600f801901cd4a06940859eaa870be48c3554183020d3aa9fc16f09b154f661b835b17f9496692c85a2a36b46d42d04da3a36a368a9d5c62327551cbe3b987930e5d506e1d183ad06094e961da86fd274a506a9a1d34308dd5296a528ceb0a12348aa9dc16b2a660f4e1e9819aa75709149d546a38f721a8aa99c50902d654ca1d3c2f9074d54e6116834eaa6f05a4725553584824b661c892d8a69f1eec9a7538b826a4e2aa99c3e32a631bd426d490791d6241a9a7c245269d54be3de85a4aa5b05a40cb552b8f7a16729c5c23d2716065aa94c21f08dd4d3ea038507269d549e01f91beaa4b04740c1552386f208e2a90c6f706b61cca9d5c7bd27561692a8fc12904712036406819aaa3b1ef4a3b551b8ede1dac8605519893a1492a8bc117093154560cd880d0e5d544e0c0834caa23410c8188407206d543e2b892aeaa1b1414a0e51119e4243fc2049110a94f00fc7825485a90a51f219ec85306794dfe09494a6a21315fc97d50f7887211342a450ef837a4dfc9dc4e9d9d3a43bc20690f69d3b102420991088fff3a7475683131db907be1b6832e83db07b410981ee833b14443ff4199833a08540cc550b843607a2a84c3251bb1541e28f94ff8ae23772a7ec5111bb953ee2aa93bb236a07ba409c7b7102553e629284a909e553d6035827ea8f30274a3c54e38f764f92a70c56b0f01535627d8cdca9a3073c1c354cd80de45b28b4c6f722d24a5aa65c6e719e13c3e37393f09e133c3c79184071e1153160e781c7076152a603684e10801529e1b78304a94b14142838cf0a947141c695549d8a0e30d2a4dc00f002e022aa49c7bb048a141c2d24459801a1162a47cb0b09f22c1aa42c5070a023092a3ecb0f186e13ec614547983ea031a9fac04727e951de2829336a8df46ac1ed54658a024c1a913c00f244d518e28c93a8974f2e9c44a487d87c64b2426d88a710f9220644085a487e721ac43b83f2a8af0dcc15a54478a3e1ffaa19c503160550a61f184daa84f04841815417823a0582a01c40f082a43ba9fdc51d091d4fd60ff8161003e031a9f7c127094d4f9628180bf83ae169205dc6f70e65000e05f800301754f860329214a79749342d246a38d461ccc48488f0a757233c47986a2a7030494181537d8d8e488a9b9c16b266d4dc603283fe85ef1b1c08a82f6a6db1db478e536b8282002405e5365822a455a9a6c017056545ce01b9172a56b147495a5345878a521299dc50128f94cd61229364a65f) (ReplayFast.packedGroup 6 0x46c36856c18f5657ec1a65525aa4a08e2b5fc2b71e913e8e7d1906506263f12b5ec5ef0bc64232b5dc5c50b7a18c2b5cc5cb0b8618c2b1cc25d2c71547e732939d29994f960bc951f20631c1c1a54f3f9e7e40c415c8f7aa68711c49f049058d124d0a19ec5030f76189c1ac826d01764f94482821506795ade31f866cad6b4d8ca2d56b181261f426fbc5910b265a8a6a5c58d0b265ac22cbc5970d7e164c6fb8d4b0b1a2dbab59d375123137de1478df6ad63041c35f848ead5f49d493695eaad5b027c0ff810b26f55aae2f886b90cf5165e2cb8006ad531b1424d56a78aaa09049d356a58e0a13aab51c60907f55a862b59390ad330734b4c41af849206bab4fc1cf0ebe0e0ab4ec25307795a6e304946aad330724014557d886255f2b4bc68f2ab945a61ad9168a637073c98d53b585364ed23abc7570eb61762b4ac5ed0eda0c8caf556938bd649d294fc5eb253d5a46168939cad1f077c445968d91821562b45c4a91ce1228e45188fe8853162c2c380990c8a10a2996c31f265922f6b3e88bd2d0146ee16491baad13125c70a568787b222bc285567b8b16161cb3d5685896235cab41c32502794a7e1ec929f092f1b142c38589092d38262c385890d8a5a047048496ad03161c2c2968082070274ac791850206569ab3fc5870b121b14b3f83daad031da42ab567fa53e125ab3ec58b0b0e18f4210567b812a108ab3cc1df0ab122f68a688bc8247048c01446d18da20bd2b3bc63d084d591628d9644994b54bc65284da8287035c0a156758e0e1eba8b4c50922d11106121807b088159ce28495208c2b01bc30a51258c5a18ac2ec502ba24a0a027d1c325062a3e8a7bed02b205e103c7614f779eee3df42038f86ace3157c28f8ddcacdf2c8c03d8aa88c2b18541ff566d810201fc533566b982e2fa43738c14acd31c3427853bf86ea4efab33c5c50b7a18d2b32d35b060151262f694489dab3b5476984051da1598e03d8aeaa76b06ec9da8c7c8daf33a41f18cfc8da71b5c36987ae89e71c243d786d709e55986305827e920f241c904565f847e0e7405a81eaaae31d5cab85267847e499ab2ec52128594ab606b92ac9beb37d411c565b8d1209b449356598f2e1ccab2bc7030e021762b2ac64d1bad594e3e596268ce31f1c33887010e79594637a85010e65593e38285130e7554c60b585012a6142d696590b4a783090c9e0551d81025472b26c51d0ae63772b25c7bd283959263df8780907f188c3dc80cf216a20fc85556478f72507446688cf121223cc39587970d55139e273806d0801591638284f0959f17ac3eb86c7159d590e34280cf18dd59063258436ac7f0fecac8963d8c221ebaad5ce630c5d4276ad5909cac7713f48b845238f92148c2d6563984b60b82b1bd20b05c101a603483fcaba71a149af55298d0a0b3c41f935f8f72574a0a1c68926be050c16751ed8b160edc34491ed059d45c634187b90c421aac47888f7115254a209cd171027154a644c9528ac6b188439956338dea13f4a14563182a6082a4d6c9ad136200a2b17c5bb0b8a19eab16c065011158ae11f839d016a43bab14c6490cf5589e1d58dccabab1ee4aea54fd8ae653f2b12c62d0c56462a0a1c899108d04f60a180050279588e3048632a9ef1ef4a7b4d17822e045482f4bd19a2e34942a98bd0aa77189435340598bda0162980c5e7260154de1ad9536869f1c441a753218d124c82252c709094939be0198e6eaa271d4ca9d54cd8e22544a9cec6152999450e1e59142a7274e749c94c65876e31920b2c16902c958867b18f59080e3d5aaecd5d92a5d579e0ac84c6a343468485b46af8d5e579aa47c6230c4e52166758ce50aa22ed2800c29105064002a3ed47d290a523a998d331238d587e3dd85a0a4ff091493f561d850e3fc2b0dcfeb050e42f27b8d6191ee13cfe16382bb1e7d58661629618a087410c7c75619858e0aec79e469b87222f4a302c6050d35585e7b782b9204d57ee03195fa9f1322fc4374f2f85860adc79782871e8d3d0e2f591a2816f077c0a08009016d244e7a18f888d47188c35147d98f7a1f64a95460f8c1e09ea41ec645107a244a95ec7bd257a1aa2b0ac2bb2039584e1618f48ac233a5c1458e82ac1f05640d94ebbac1e3c841458ebaac1f0a541449004ac1b583414782831d75583677782851fdd582e7b282b9203d578616395e09f1340fc15c8f889def3bdc80282851e413bde14982871d75105e20b8ef6ac1302040cd4e8d9d1a101c74b5113882a1024889537d8e464df2797c2c3056e3cba742c2b71d09581e1428f34ac0b095c1d69218ac070a3c1428ff0abdb580415c95ecac033a0c1438e96abeb04dc99894529d7357fcafa829105063ae2afad5f51dd957fe1478293050a3fb2afec5e30bd217bc87f55fb8c1e45b2afcc60f05b245b2afbc3ad0f0957d61438eb0abe71b1491155f19fde0aec7e755ef8d8e1bbaaf6cecb050e3abaaf5c6c50ddd57a6af48efb050e3acaaf4c28505263fd28c9d1930849368e1208da2abcf1814af2c5f10c653fa677482851fd1578e14982851fa5578615d8e84a0870ae482154cfa99e3a627a1c2bb1e85437e89a81b49ffb0adc86f405380aa014c7fe55df807a488aaeec2bb1d7d576e15d9010abb31ef4a7455d7858e430a99cc7bd048a4ce2814c2c71edd3dc67b882b92051))))) (q (q (q (ReplayFast.packedGroup 6 0x1f140eb854d2e46174c2e085cf0b920efc1de822504a648a430e89c112de02d42eb807b26663a1c4bc89f706ae0ad41d38a0c8c3b08fc30e80b50d2e0e5c1c886c923e6190c46787f5283e01ec4b446c992e227e4511807b074e3a1c1ab8a108d2f02d496d8e8900f625c230ec5d30b82173c2e489b5138e5584068937923e50efe3b1854d07120e8c49b856b077e271c5278a3f016a507c9508db8877f161411f83bf0f7a4b6c8f989b5137a26ac46480d10d06372c0de874d0766236495e861f0c3a1a5c45a86c92b3d24de11f85d30b82173c2e489c1147a287c05a80d103764c622ebc3cb079e05a40b58a0d27fe291a0ebc1d70ae225420ebc1d705ca254a0ebc1d7126e0904b91894b0a9a1a0c3de85a31196233c47588f30bae25543e5893b1282251449f8389073a25643aa87830cb61aa249fc3cf079a4c6c4a793e3127d25063de854d07221f6449fc57d12b11f6633294388baf15340eb89372e46252c341862329ed160611283bc83af5c8c4a5858b0a9a0f341e781d712820ed42eb89550f761bdc17289530d061f6446488d90e8e52cc4a787490b0225623ecc7bb0b3a140c4a441d783ae25542ebd653127e098449d41d787960f3c9ff894d049a5c8c4a584f903ae24fc1d5921905ca25644a986830fb2199449d41d787960f3c9ff894d0dea13e43dd835f05ca254c31181d70b3914c629882e52e46252c4a989490bae25542478ddd0a2213d48b8894c8baf5c8c24793fb1bb914c629889830bad263634193aa8baf5c8c17285d723c2123a2ebc2e507920f3c26281ff0bad260e12683af2431257e3dc862322d114c60118015018e14c2426c23f102e46c43fa88cb2776213451e453185ca14c42ebd71b0b82173c33d4531ae36196cb918027003a008c00a8677134214c411f85d712be26d44e380d1135a54ec03f92b892ff1fdc07b495f847e43f22ebce7724525cd41e683cf0bae293c4e38971016a01ec74a8e910a523a3a2ebce77245208fc3e280230b9e175c8f083bd044a0e9c15a895f016a25e403d896908d625ba4bcce851d11257e2e985c10b9e17244af9577138213ecb9945d7a45208fcb9a85d712f202d44da89bd12be269c2c580d1037a01ec1da816906ae492409793c292f308fc935897900f6259a4bcd22907920f3cb0084bd27f638b2298d7232e362684b9a86770f8a196c1e78979131226544c6858b01a21a0cb8f8983076a25fc73b922912b6090c0b4807b01ee1fbc44887e1260614cc2988f10ae3f0f2c1e793ff131647841de89910476094cae4971989f6256a220c7b90c4611024d0d7350cee196c1d689a112f225fe130897e934308fc4d090fd816a09844fc926b13d926862e980270b82173c1e485c9002a0f3c4de89a121fa15444e084c52a0e058287ec01d0b820f242e480150796022431989b12e3243f418e971eae67174c2e085cf0b9226d44e3973313815cd61e683cf297d5cce34195c8ae634eec4098686ae5f034434193888d2f4c0c34b890aae5b05dc276572b8e0a5592b94c8cf0fea507aaeac5032ba95c9e12a8522ae4b0e54a1c57238d320f2c1e680e508f95c8611482e0ae3f42f420a8eeaa1cb5c7487282bb20495c7615b82c520815c6e1e483cd08c15c661e483cb21f23c0c876c40f21d91e2e072878aabf309240a8820a82fb1c1c1a58349046a05f4afc87aeaaeb1c1c1a486752ae94fc618b93f0972f09345cb41ef83de0ccab8bc24927cd5c560df92fcae27424418d8fc483ef004400781f703a15c4657e850517d15c3eb8785090a062caab87cc790a0e2c8ab86d4c506ee479ab84d709069916be2d78424ae17137426257098c221c44a354ba7974e4c8219ec6f706795c1e120855124b12206281862711015c1628a91f8a3a7474c8a357038aaa090498757018f7e1cf2b7fc6110e0a51aa29ec53d09894e4e2b293928c8f191c32487aeadfb141c0b4835b27f1548e19f9522adf71c1ca1656f98f7e1d0aaccc7052b315bde3d587a10e855276a4e8b0ca9571f14a5556f583fe55ba9bacfa500724dd21e9c50102d60f4ca9856f382ee1c1428d84eeade309042a885a2a7db54bc466887f27d942d631287bd0a0a42d2b77c2472a8d1a968ed86a4a3d347a409e56edadda01fc0408a64addb2a4403d8b02aa831c44aa056eb84a645523c3c6210f0d5ba62b987c30b595b9e2388e20adcb11c430a46578156195c15956e38d7e18dab70c60b227d5b7e00b800f23315b763839312ac6b1bd427e9634adb706ec1ca81eaa1df154c87756d98f965a72aded5bd230d22d6120855123ae22d429a56d790e649d2b6ac3091bb15b4e2e385bf0c694d862c89360ada34d6c18341c98392128c2a2555985ae45b2a61c36f060d52de2f694c2a7ab17bc93a41238086048a07cc2d1296e22e2079c0f3042e03e23c3c5030f7a55623b8c6e50cc21dc21d4c7550f864f541d484570f0d4e1606893851bbd14de2d188b50a6d5b3e068918ead9b1994b1556cb85120a3439956c98eaa477ab61d62f250d544e15782b1003e5b0a9a6c27b04f217149a6515bab9647ca2b7c7cb1b99112e0e395130ade456c225820cab0f0abc0519586a6534ca407b533386ba01ec121813526664a3ab63c5050b495b163de94e92c954d563de93552c954cae11f932aad8717142e683052ae91b4631182968237) (ReplayFast.packedGroup 6 0x17042e785c900460e242be83a7149215c4523850712d60f244c5820324750f262b289ad148d0e9e1d384f5000a008c2be8a4b0a9a174c2e085cf0b920f2c4b582451342075c4ee838907920f3c1cf96531432262c26189b9025e4ed21e5c57d07920f3c1e5895513dd0f2e17592611412292c3db8389079a0f3c1768a1926360e84522898b037a4a5418b970680470fcc3b1802314920f2c4c5800505d613d42e985c10b9e17242b88565148e2914283896b138e0e6c4f78159065126b64e38a4487e715f452540238f9615f452583f30b02008a1f9c7b7074f0e9c52340238796262c2be8a4b03ae277400282eb0a9a008c2e789b905660e741bf9619225e28621e5c5750ade291c27a85d30b82173c2e489b0800b0fcc1e58005135926c6524850712d609240a98997840e256e11681b0800b0f2c002857112b615fcb8c899092b715fc4c884f92db2265a1e5c57112b626f400284f90a0225bc1e583cf0afa296c50189b102b227dc37390db09964352501c4f90ba617042e785c9073a27024dec95b07e613d42e985c10b9e17242b88a470a0e25ac2be8565149629144de89c7949609040e983c9079e130c097815903d2271a4dec39d1371256e2b883f3000a256c52b8a472db225bc27f8a3092b70fcc002895b0ba617042e785c914925b644b585051459256e27b84fb29f65b644b3494d90d64f521f9c00509ea55941e583cf0f3e13b4013c2270779001627a80050612009c4da89a0854f1c1c39f402789ea48ec002894d003a17240eb82a70502174c184802706060f241e583cf12b61c9c7eb90471e964124825805d0c0610149ea84cb07e5256e2e98309004e0c0c82a895b06aa2822153c309002a080c01381610ba626f4182941b054e0db4abb8a4b0dce0d7c4e7d02105723d9a4dec1d724c6493a4a6c00506120e2427a85d3004e17042e785c9079a0f3c4de857f129a0c0c182931b054e29244b58707139e27e612992c0939f29144c581bd025e1cfca1587b12e0e291a153c5d30612009c182836d06ca0f241e683cf054e27e426591151f0a40f44e790f293f30f241e583cd220a3e0c8789039139f025401b85ef057219144e791be854f0f241e583cd054e17b418e90931eb2404c841809524ea0ae432289cfa90221aa153c4cb063a0f241e683cf213e3d7480b9087012a0ae432282a7080a4644a29494d800a0f2c1e7894d12b60c744e7495b87960f3c83884cb20d525362be84f5000a15fc52485cf0b9226f42e085d312d6292c18487cb03ae1cfc3d2895b129a0c747a549f1847e1a524a6c98b0046173c1d889b9056602d41c3894d13db043c8f849cfa092132c82549bd800a0c2427a8185134348ec0138015134126b62bf898a92b715fc2b885651316291c94a8a44800b13d42e985c10b9e0f242e489b1040626f44e3832702b2256c4b589ed14921d040028f5320ca3764163857d2d5641d2002c9b109ea080c4de89c712b6173c2e481590b82174c4b589ed14921d0419383c9079e00147a6905f006e1b14a2482c720c61dfe3bf96aa800b001428289ce800b17ac4d686c50dda488c47d80051a6527b628389cf8ae2291a4adc9b1040613d42a689bd138e0564193812f2e56273c4f6899712b6141c2b8899093db13d4b9583cb079e4ffc2e789f1135a27b482a8f4b0bd61b1401c95f52d5e488c16387630e46414cb55905093db00742e4839f075a075c14089ed0e4e0a0c7ee49f189ea5cac1e4904720ca1c9c1cf83ad13db25cc5308a25047a1a524e7c159003a0f2400a89cf080a1034a2f8ed0939f0f2c0ac801d0792005482e841301163b4a4e3c027002a05844da89ee937b13d42e98027137a0c9c18189ed09fa13dc0b389f70e0e50aa4dec9c7137a0f2c4d684cb209241ac01f87272be526b601183cf1ea226b482549c7937a0f2c1e784fd080a419c7a7906b0bde1b149399274937b0f241e583cf20be132c82e49b587960f3cb9649b189ea48ea4d6d5f505060ae41638fdb201652f483749ab84621eba22dc03f0bde116a4d3c2c71ebd116ea50845a9343080c0b049958d7218ca4c4c707069125c6a588969a29a2566435927492ab05642614953838a0dfa4a7d7292c95252e868840721b9251600e8015233125062468632927f17a431e941304d124ee8c08542926f1edc8da48b5916a3ba449b82911e2924de2e085c9227d22d614785c10b920a4c89f90b6909b1e943ce873e8d9314a4a344697848e03d2298c247279e168a1d3c51d0ae255fa0ebc2e30a620e9c2bf81d68baf188c0b341d785ca075cb918989132a034434185711322091c3de8c6f130d15ce3dc80d10d06188c95443a78a620e9c0eb97230ae626d406889cf047e175a30ec16b09f64cda2ebc2e5138e1a0c3da8c6f136115ce17281d7016a08fc2a69723079a0f3c2b98a3f14be034407a87f12362597cb6d81bd14464c6c527457383ae02d411f854d2e4615cc2eb8a43145203440dd83912631175e05a823f0f6a19948ae972f142d15ce1e783cd2636075c05a823f0a9a5c8c2eb839f0ae60e7452180d101ea1fd446791f323c2296a2b9c1d72e4647842b945d7816a08fc1308a0313e21ed4332839d21dd15ce05a854d0ae64b6c5278a5f109a36e22b9ca5514b629343da96cc874f0e9c29843bf8526581a1d3c1d305ca008c00a80c70ae6)) (q (ReplayFast.packedGroup 6 0x7a44ea802504ba004c4c48349068e279c379879f044e14041de881b13d2260c1d6897b02c227444cd81bb026a0d849c582b91f35206e291896113ce14040b583d503d607a44ea874b0f66206c4f2891713c2266a48bc52312c214040f5891d12121cac31089d69037148c4b081eb05ce24f4121807b06c65452291c25f04b6148c92789d28a47094c1ea81eb03d22754010825b002628bc40d89d11cee05444f4897b13361d2c0dd8917228e28c449e80c7016a148c40c892113c227944ef83371e7128c60f489d51036274473b89e902a225ec48b91471336170c01085d104b6172c12e82e713ca19ec332960d24f2582c4eb8633066e1894802491783d22754517881b13a205444bd81bb1cee27a43a5899b04a60f540f5886310ba206448b8523127a0b9c4f289e18f6a19943b94523816a597c963854d0a462782517c2531459054612f815107560ca2516c9e703d60d644ef89e52d72188c86249df83d22754498825f0042096c12e80130f9a0b9c1de899b127a09844e883ab12f6031c05a8f311e763d2c4ecc29f053a0bcc178826504c609ba1eac38904be0f5419589d083d707ac1c481e913aa097c4ec89d10662266c1c8815d12f527660f583d583d227541c5899a83d727640f5897b04be0eac0ae83308677279c12d825d13bd07ae12f81eb13d20cec1ea89d093bf0b9c4f296b91336188caf49027057204147b7433b93be258419d89e703a60094009830906c204d40b0825f062a3e7a4efc1eb13d239dc4ecc9d1103709844cd433b83d627a440d89d1064a07ac4f4881b03d227540e98025002627640f589e92c9a27844cd8241103627440f489d50376097c12d825d2dba59744e986f30e0a0bb44ed816f06a2402419d88590572571a4ecc96102c2201a40dc25f07ab0eb419541eb83a607a44ea825f0036008412d801303d60f544b0823d103604bc4c489d31336216c2e9881912421f644f282e7127a031c0428357016a01ec743485b8a9a15544f0851d1bb9206e0f489d5100f097c12d8989065e274c4e8835305da04d47cf43d583d61d8c1ea47d98f6a1f621ead6d903d2074c1d8825f070d07ae12f89e70dce27440f58961070f056419741eb93ce07ac2a685550aa627844ef848b091211fc6ee95b3127a275c4f289d909ea56dc4ed41eb847a279c3d981e913aa097c12d8363133607ac1c389d32a82276c197816b2b690e1e0f489d513ce1ecc11e899b03d60d8c1ea838683d71d2c0dd8805100e21748d888eb18fa07ac1608776870f05a41c3819a832708f40c985d287ab170c12d85cb00f624f4aff82e70c610e1e28489d683d3097c12e81e9073e0f520f4c25f04ba0f544e8825f04ba254c4bd81cf13be06f4012801307120e8c4f4855310b625840b0823d277a04d40f488111036279c459929d092228b41c389e0945b15c428e84c090b7274442d950713c1216e1d189e904be09744a9897b039e277c51686e713ce148442d8386945b0e8c4f4825f04ba254c4bd81cf252a277a42dc85b1036097c12d825d0f9621344c4873f0702274c37987050b020e244ed89d12ba205bc9db4387839e277c3db8551048223542d141cf839e0e1a515c23d228e1554431869511a2063c2d045818f4a1e7c1cf85810705229e1f18891114e11bc3cb942881771eec05d4a29875e477a512c4dd2435288e36391610dd9287e1c1837f115719544554a1999de2ecc2a98ce2942f1a44b604a118e06185a506c04501111d6600287590eba4492504c95700fe28da1c3c25f04ba1d7c1c34a07893a5bca501c1810e2253e473249f793ee3bcc20790cc93ef10242038efa93df17ac1ec49e3a1720aec80c49dd8f7a50c24e3c40f210525167b184071eb1172677184071dd9170620484152131075eaee8eee803b4f0403e8bf4802b11f42474005938e075c00e85c10b9200549318633000a22d60458eb8800b007400a9199128a001445a49c783ae498c00a82e7003a02244de48b58a4222d24e0c6331d7126f635f8eb893735784a6749b58f4e1e124d8c415206926b62be88c693431c1c1a645a18f6e16824cbc3a11b9926467818f0b080e3c6a4c5c62706b256924c3c25312e70e8c90c496d8f7625b24b7cf99062a3e724a9c3a112a525ae123935492cf0ae47af495186ba0d8c0b34945928a25424aac247252125460eb895124c63ae24a8c5c10b9218d24a4c7cd2c4d207e13592ac81e31fbc07843a5874a4e623e4d4072dfa0a34a9045d3872a49722e7c8cd292516b611283848a1f095c1de43f39bb23c0a1eac37f070208941e7c79d07790f363e485ac800b001427a957e800b115400243cb8492265a1d3c50f115e0f52011c62322a1001601183cb09ee13ec1d385710b12132400282eb29f6259c930857d0afe15945038a3b130e28bc1da816f0f6e06f41208481091a5bc451583cd12910f2e1d385710046132400282eb146253ec27f896f24c215f42bf8565141a296c4c88a4d02de06f41e585890a9a174c2e085cf0b9212042468a3d12a208fc068881f2362597c4e043a78ae2008c1d384c909ea1d04a7d43cb876e0f2a1e6d29b11910f261f19320874f17042e486328047008c27a89b52e5615c41d383c912cd0f2e0eb89e2879328c42838a34874f13d4b9583a70a0a142452b43a789ea26d4b95896f0a0625ca011c4f50ba6) (q (ReplayFast.packedGroup 6 0x236e04f93be81bb0014165816901b902de01a80b690b72a8c263472f8f661cba3c8c24124b11a963db934a87030e6ca85437f8b124e92178c23d23b10a861ad929683270aec7634025890210da010c0211306064a010d1e10042097c12e819324aa247448b402186fe26fc4ba82410326096c010802505ce0a842be8ff28543270c0c9825b0b9615342a889bb0ea6477c463928712c2272214ec551121500960b4838104be096caa089b705ce270c3de8947130a25744e48283050a0a1c881402186fe26fc4ba824104be09740c9925513520bc40b482a1053a00840b4838104be096caa089b7128e26144ae89c905060a1414387bb220500860098021018e097c12e819324aa26a43b1802504b63f6479986771fee17a4972830905da0c4c4d18f95128e05821bfc2f102d20a6c12f825d03264954130891d13d50bc61bf81690d4a0b9c4df8939019e0bc442d8847059a1e444bd485b85ce24e41788169019e25d4120897e85e3097c12e819324aa17542e185d10b960bc403d89171cee5582352c19302d20b2c29182e8870309b44d1437f84be09740c9925506fe287412f825d032649540b4802104b6004c35280c7128625f4b0c83811e7a3d2451086b91e5d1a960c9852384ae48621bfc37f04be09740c9925512ca581448b437f84ba064c0b480210026031cb0c837f131e24d41c089930a4619dc12e96128a47064c12e86771ee10e0634287bd189647721bfc19302d20b2c12e83911ee219dc174433b838e15a497d42f3849258c20e7c03928b5064e0b4825f004a096c12e8013039e064c4e6826d0676254c1c089750f3a2474179899d030a0e6c09a81611f290cee0c98169039e09b412f825b1352247442d899d05da3f620c9c1cf12ae170c2e8819305ce19ec0b4825b04ba0cec332899b04da148a19dc33b039e170c2e8819305ce19ec0b4825b04ba289c136829b1fa20b147ea433b839e170c2e8819305ce19ec0b4825b04ba09b44b181cf0326170c2e882e70cf6255c19d825f04ba254c4cc8397123a27fa19dc25f04ba254c19a825b0cca0dfc19d8523856e3f521bfc16904b609b47fb41cf82d2255c34285c30ba2064c173867b04be096c12e8523039e254c1bf8a0b1302284c4d18553073a1ed43328ff7050e1a92291c9570b8617440c982e70cf6236c50989a30a4619944cd48db82d2255c34283b704be096caa08947124227344ae89a9136e1ed43a58589130a272437a88db1212188c1b19650930b097c12d898892cb096c12e8fd10506403a490c5c30ba2064c173867b02d2096c12e8921144e0a6c4c28f711fa20bc44b249859242289c12f885b07220ca40ae89989243170c2e8819305ce19ec4ab825f0cca266c42d892107260ca40ae89849337096c12e8f711fee04141428efc92af170c2e8819305ce19ec0b4825d14ba270c4ab826d141e0dfc510829b07260bc47b889658506041476f437f84be096c12e838106fe1e94a9c495784be096c12e89571442254c4c9839d12c73f4415d8ff692af05a412d825d05360e4c7e846a58d4a4ee20c9c1690596064c174494784be096c927452394260e4c502433b82d20e74136898085e3096c12e82f085e717542e185d10b965a74ab042f1850a3f420c9c19305e2004c00d80890b86172c19d807b05e6259219dc19300fe0bc6009801b0112170c2e5894705e20bceb6c86350675064e291819312ae1edc009801b011200844bd8963018e1aec179497d930a02d44a1497b82d217542e185d10b9624e4abc80cf048e03dc3fa88cf2d8e5074ab085032db2272a4b1c25f04ba254c009801b011225ec50a826113d6250c0b48247226644ec3db94230b46153450d96c7038e57e44b1497b82d209741c9829b1d81255e009801b011205a4291819304be09744ab89cd1412091c89987ef238225ec4a98a2705364d642408a4092f727344ab802104ba004c0638999016a25e20c9ca59032626fc12f825d073a0e4c50e8953131d064e0c989be92c3188c7fa41938042174412e801312c2294c3e6897b018e3dc4b55819292f70984b1389f292c305a449ec2cb234d07a6129921882d305a417181e8926740048d049318c461aaa490c395073a26a248ec25f0655245e48b891d13520e5c4c2491d87160e344ba4917933a27ac1c8897c90b7216c4ce89eb072627fa42dc85b071e0e644d4485b939a0e2c513481b82ee59121eac7bd0d064a9ca0f41e982d20b940f483d5091d201e7f78631850e430a1eac4892a0e006c009945f07a90a762e1825b0b960a744e04523853a12241eac5c30b9618cc19dc25b1d710bce12e89b885e301fc0408932853f1424adb429d8036004c044426f877e58020f5cf31050a3a1a0f4c0e50d3258e20c9c25b03263ccc1438f6e8327096c12e82b91fa20a1c81341699336148c4b0881b13a605a41ea81eb03d22754498825b06ae09bc130891d13a20eb4b2989e912f6201cb01812f10b6064a137c9170a460f5400d825b04ba004c1378fd1050a3b0419d808484df098c132893103d227541ea881b13a6245c14f829d05762484143863105e60bc4137463184be170c2e5905720b21ae431849218a4625841ea801b04b6004c19d893d010a01ec759491d84be096c12e9045201e27647ef49179036274c1dc8a2c9037148c4b0825f04b655044ed816b07aa) (ReplayFast.packedGroup 6 0x10240c588689a6717ac8c18a5310e20d6ca254cd9846a1eb42a684c51a260d2c5e483c30b1e164c6f58d931c52375418f81150d8e34cc66c8d4100aa062c8e7813f06ca1fec40087d111fe02444958e252c82384c04a80991ad659546e24cd99bd64aac66c4d338076364a680cd01007a00cc69b4d019b2600bc6a04cd9850636ba625c2bb2d6d2fd611587a307792f265cb8df71bda153411a85910f5a163c141828f1b62350c95580630696485ca8142a98c16010c8b68029059602441544869a51621a25cbc7ad0f461cfcb714b4f8b1a163c5418153169e2d442a78b5696df0a0c6d84b619aaa1da46a84acf8b8a4c42551c62517351f5e8d1887111fa21d440183170d8e1f5c37781d30ec62a0a544c293000d2a162288208899b133467341518b1a16440a84a838b1a163c50c8d710aa2153c5dc4a4397de2fc42a78bf68daf17b418a95ee8bbb1e8c3d4854d0f021b5c6d384b30972397c73484cb15062a1421c85dc8daf0f0c3d187a90a9a1e042c8858f0b2617a452184b9095636a46c48d9b0ed2180c3628a890dae3422544cd9b0a5236643cd84451512362a521c7a30f5215343c08a431b5239b42598a831cc2132c54285290872394a542c58d0b22163c66c8d050a0a53cc0a98b6094870f0c2c785930ed22a0c6db8d9d0c0612cc72a86c5150a1b5c521879b088a371c544c41f0c7e1f7a542c5910b1e342421c8a42950716342c882310b1e2a0c6848d0f0aa229545e48a8516d12a0e2c682310b1e2a0c6778ce909f615445ab8bb9150b11448844a838b1a164c27b8a6187c6340252fc50309f2338252ec5910b1e3784a6f8e5e94b70c5c5674a5995122a0c2a78a8494af178498e4a5589f614146704a53a30600f49454a4f8d725b0a526c58d0b262dba525c6830f7a4b7c8c686a89493537c6f94a4781a21a0c98f4a458bd649cca9346e3919e1fd434b40238dea1ee4011441f8dc629143cd841e948b0b1c2ee46e39b0635d415d85290dc5290e72285291ca929060ae8b96947f005c0444a3d947636a418a8d8c94770c941898de2909f16442c78529109d28de5098ca28a7b15f491f40f1848603c229cc5390a7928d63ce87a52881160637e953e804f1604ac0834b0f3a009a518c7cb004e40c2517c3251e5928b6339867912b9289e0209366944307f40474a1d81be038c4714a1b82425bd250ac5eb0ed246741ed47098e1205ec2764a139746154c64b4a0f816a4f42505c7f701e928267b383151e9528161928f9e93ff1c1439f478786aa1e1a4f9c24925f6054c4ad49eb8f7a1aaa4dfc0cf137d27a624e84ec93cf46c4b2f49e58be219ea4efc06d1c2d276e2a9962a93b31ef497749d78f8a57da4eac8490411112e12687c5075e112a4e9c0e3005127462be8788939b15a44e5c1c705e5272624e93c50ace459a4e1c065141927060de82410a6d26fe12392928e1313ac73287090605126e08b849a93771d4c3c149b78a2a46524d9d5bd13531854a66499b8f561e8439e40f181a205ac03e88a701e12666121807d25724d7a306c60b0c65048e306963c800b00140914757800a1d5a4c9c0052d31261600296248ce30014338495d800a595a49cc005264524be00290de924b0014ae04693800a1a4a48ec0051c31240e002940c829f00140a748e3800a4f320e0c005038122b600288e290cb00149004849800a4dba422c005125d208e00291b28c6b001449245d9800a47322eac0052315174600291368b87001489a45b5800a44e2014c00500510dfe00285d885cf1884a1b4151a8fa09844328166821b1da433540858dde16d4086401b888e015c2cd40138c6a22b400d825b002626140a8893906fe2724173895d010a0d5c4cc437f915a054449c8993004205a4165839f13520eb44e6874b019e0ba44c286350dee1ecc8f6848113650b9e45681511272264c010816905960eac4ba823f073e26a40dd83ad139a033c1dd82e9130a0edc4ca89b70b1205bc3f0882311922114b2d89b3090a26ea0a8c993130a18d4456802102d20edc2ea85c30ba2172c4cd89a906fe0d5c1ac9561139209440a8891d07760b9c4ba89cd13861d2c34287b5132a26dc2c486fd11b2240c4648849255a26cc24389bba77626fa4cac7050a361cfa1bfc8ad0c6a264c4cd89a9130a05a401083bb075a0b9c4e689c3132a1d2c34287b506fe26dc4d1c705133b144c39f499b873e00824c9c985115a26741a8863504be096c7eb83151fe12616456825b134618d400d80131326251c4c289c906c626542468939010a266603d8eb0932b22b44e4863504b6270cb5c86231fd9264e2ea85c30ba2172c4d189472ac122d62e185cb227d18d60b4826d115a170c2e5863502d209b44568993116918d631a89851345264e4a389a293170a1c7db48ad915a264c00d80130112262a4c9c8ad021e262a4c7c5e7010522b60b482cb115a043c2e1825b0b96265475c498b84b60974b0682bb13160a1414795f09317096c12e8ebf05063aba45ac25b0036004c45a49819f9e0a1c80e497f9e620a1c7b1497d8e2a50ca352c2410d4924de12089368fb30e4c3ec497b8dee262a0bec7cb02f9259612296c692c71ee4b1a4961848a42d24abc75329c1254e27b89049287144cacc49358252530a490c7532ab515e601b94b6875315e41d4491d8f96453a48bc5652ae1)))) (q (q (ReplayFast.packedGroup 6 0xe2400d8cf91a0e343465a8bc7069a5744135881123822174956883718b2332417182e5130e30a45688d112396345200dc08b0006165c25b801b09620c741418e61099622da232c0030b2e1e8c11582030779111618e828f1aa90f0e00184b70b2d0bd6185831d1bc5022e18d831d1b51006e18e8e6c80070f0c00d818500061e8c2c685910f5a2b3400d8185000608dc11a87a30b1a164411582310f5a1d0c02cd2051be9006e001800705220bd400180070bc6006c6f58d3f1c06549c43888fd0116359402c84d3088a374418a86c70dda0a1c3ea8cf70352347a222c003000e178c6f5952710e223f4701854d0b22163ca6f84bd1be606a4b4a8de5083f0c9c50d40598006001c2f182f51bd6549c43a8803007e15340978059098a344c6e8408b8006001c2f182f51bd6549c43a88030116000217ac00305ea134c1e18e0308a23594045916f105a113c4808dfc8787000c148800685eb0bd493480030f5a1e8c39e8007025e12e425980010faa0a4411b8235045608c46f68d651be637d4222884f1be10bd600187ad0f461cf400d80071a7e355418e872502ce0bd40ac922c85eb16342c8852500061e8c2c685910f5a1d0c09fd2051a91022e2c8858f03be00d409d8059022e29246e84059822a04fc18683171c05006e54480038006113c02c8b97000612e417a801b0786354200dc08b172e000c25c805905ea126c20f8465003614a421c8d988037022c3628b970b1a000c2c8822b046a12e402c81ad0a4a1c546a2879b088a34ec00d8d348a53062c21c8df08937380c6b88da8883f0bd402c8b97000612e45b083c30ed2380c0c58da88787369c0c58dfc85eb2e5c00187a30f5215343c0822b046a12e402c81ad0b1a08c42c78a8515e1022e1158235172e000c25c8059035a12ac6fb854d0f521e8c2c885931c5e366c6f98d470316022c20f878116be2da41f18b5681172e5c00184b90956366c6f980591a8e062c730822b046a06b42a6858d0462163c3b1876915e2517472f4059972e000c1ef83dd011637dc02c8b6f1bd901665cb800307be0f74045849b0a520bd402c83c28a532e5c00184ab1be60a0c6da449b972e000c1ef83dd0116107c2ee408b80c64944290808a80b3119400187a30f52153432d878100b2380c7298d7f0636111431f92e91b0d016608b858d0b261b1419280591256074c47d8a83113a5aa424c855114c111965cb80030f461ea42a6865b0f0212e46fb85910b1e164c2948cfd19d234241f18ded1c7a365418f86c51a9a228c49543c38786107e227800287870bd45cb8003097239fc6d38dfd0d8a0c7c2f680592bd6077c47d8d83113a11146a68e4e85eb0bd4228800285eb2e5c00183dd05ea061429083c31c060a0c9288dbe8787000c1ee8769083e0f0c6b2828324a2356a20fcb97000612e423243c3806e1b145cb80030956045c19291ef027e1fec44e863709361ae420f4337a29a227464d42f5972e000c2a68231097208ac10483df046a1eb4046949116e20d3417a8337065e0ccc1cf8306866f2e5c00184b90b1a163c02e830314790bd600183dd0b8e2502001c337000635041478dea80bb284c2aa854f1741000e2f7952710e223f40018b9700ba0a0c14782f5063a37641e1852b0b0706a4082808c8a572e5c17a85ef2a4e21c447e84ad1a8e34e436295eb0c1629145b0871524b50f0e5cb805d05ea0c7425683371a8e34e4af58b611a6a0ae469d8e5b05a2005c9ed4337972e1d9c02e42f59aaa36fc031921680072e5c02e8e030bd60bd418483371a7e06a402183152a4e0c8c6e888751bca0f5c3f68a1b03a63594130808d01d2000a19bcbc90812380c2f5891910de46a443888fd10ea1fb417a8b9700ba12b46f98e032d2a379418a8dd106121b141e1859b0dd237f43b183370a422d3c5418a1b03a63594130807b00050f0e5cb805d1c0612b46f98d2d0a9a1ea43d185910b06163c2c987150dce098419b87811bfa30846198c2b021a1a0c2958022866f17c414286b9249636b217acb9700ba380c2f584ad1be61b145e482f51a7e10240198919142a488c4388dfd0e2a23f4af58763149d0bd65cb8e03095a37cc362858d0b2206a42928715148901765e4854d098a344c66c86ef0fae00f451d805d1c0637443638915142a359422b8dfc80bb1f5c01e82350f5a344c1a592ab00ba378c6df833705ea17bc8df42f5822a16442c7886b10ea212c40182f5027e1b0c0c29491094d017611a87ad1a260d2c95583c30b22163c2f5918310e223f44348dab00ba340408884a70b8e1b0c2df94d29a0321a48c18875100621ac01e87d1028202440e981df24f2358a434d18310d6212c08a8d328faf08d43d68d1306964aac6c78da91b1a36242f5830f066e549c36385910b1e21ac438884b11fa455c37681110e2a5b4c25346ef99b208d42a684c51a262f242c8822b0b1e06b468087d71b1e36a469b8d8d0bd61b1c204830f237e2854911886b10e2369c42588fd0dde1d8c1ac91570222129c2e696aa8faf344c4348d3f1c06374420485eb0fad21a66898869063e0c346f148699a2616342c8858f10d2044408a84a71a7a378c3618409031617ac8c191e910e2074c47e947315e121a66a188690ff621ac09f91831ae3062c6aa4d439a7a378c0c58a5290d3212c4348d338d8e34cc9b248699aaa) (q (ReplayFast.packedGroup 6 0x2ec252ec73f0e020c0a52bcbf109ee2fb2485c5f32d2e011421c848308fa038c04444e989d24c22452cbf117ca25ec5f4488184524c9a428c17501151b3606f80d9091d14d6122808127d904ce3dd824700fe2202013c2f9073e009a005c74d0482141cb0f88c91166242c1e281bd0a6a232c8d8885d119a21541d987bb1b7236cc1b583690d9a4ef404a813302620594a279179114a002c42894070235294e24e957c94a312742b2942e949f06f43da839d0aa64ee4944929c949b0db48e14a4984aa05dcad74a3d873e478251dc5ef2a4d037606e82e0944f0b4432b4a1b80d6019c045423980be08e250ac5ef1911284e18b936493bf07c404549d58eaa0e8c3c24915814e022a45dc7070e7922de31183630e6122b63a583952d4d228e068868318dd21a612681c50742081a31ac5f10c6a58a2427c3a318d5000600089de9093000451341238002048a3ebc00113a91f5600096648f5f0004a0b46478002191a3d6c0012e2d1ea600095228f470004a92466f800219ba3cdc0012b0d1dfe00096d082070004081474580024f92279c00109e51c7e0008e0a8e2f0004ad546f98002563a369c0010da51bbe000963e8d7b0004815468b80024b122eec0012ce9176600091848b37000470645978002398a2c9c0010d79164600087448b1f00049ad458d8002450a269c00127b9132e00093e68927000445641278002049a1ebc00110910f0e0008ca885eb00049ae42df80024a32154c00105bd08e600091a4846b000490f422b8002457a101c0010bb1079e000868a82a300048b2411d80020472088c0010f5d022e000823880b3000436993ee8037257439f40078002277c1ff40038bc20f62000c1510116000400385930b220164a6d84070bc2079c269803d022201cc00d80030b2e12a452b8e3d1c5e21ac43a88710d8a045c44e880311fa4cb4529951722fe0aa437641e7878604420a8c15100b10446088800101160f442c9859100b2536c7188717000e054635f8a4c800304440f3800100b2080c2c685910a4a06a40018597095206140a8808b003635d41eb8d5882a30544b7184d282a3022c00d85ef2bea49dc16381511cbd00061158235000204bc0d885dc8003080c6bc96e3000108de0c292b283cf17743d187ad288104fe24986f909b1044637787ad09ea1e8c045859b080a04fc26581e7046e1cfc045801b0b1a16442c792030c6e5b4c35b84a7022248f42f385eb1cfd08de04580030b2e079c258871f003635646d482f500721b1c91187271b1d079e0f38d9b09ea1e8c3d6873f003616342c8920502b208da0f3c08b07a204bc0f3471f9a960162377c2030b3604fc26580030b2e1bbc2698001096235d2377c08b0b3604fc26580071abe21c447e86ef0116166c6af88751062006c14891c71c06022c2cd8d5f10e223f409f84cb0006165ca30845314b91bbe6ba8d131b0e51846b1459b8b36001c14388ba8b37022c02c80030b2e164c9f082031ada114c71c8fa500364cc209fc5910b1a166c09f92048ccf018c986414384da050a09fc08b080a04fc00d859118e9166e0458405003616442ee859b18e9177695980588b3708d4115926e8117022c1018d6b1c52006c00185970b1a164c2f6859b091e10ec229869d1c2638948e382c70b6e47122cdc10f00b114aea2c852c8a53471c01b94588937171c2df863288bf31e427c8c74827f13d411a822b287d016602c82350f4616342c8822b0f5a117c0da873f027d117e0018597096a000c2cb84b700b235046aa801b0006165c11a858d0b2208ac0d6852509521c546a386c51489016614780588893045c529440385c6484a1ebc5ef24ed0f4e3dd83c7837a5c1a17ac5910b1e1c7a11bcc79046313e40b34059845608d4118812f035a0162118c0030b2e08dc11a822b0462363c17a84b71be90bd611a822b09ea06d402ccd3f1c06006c00185970f4616342c887ad00b212a425b85251be6363c25a87150e7a1b146f58df72bbe10246f64059846e08d43d1858d0b2208ac11887ad0e7e0162154c23d07a5080e00184550b2d054600184530b2d022e001844d0b2d006e00d8e0301160c8c6f2408b80360f5c6e88e03064a363c09082f50612000c2cb82350f5a022c1a683030b9a05443bf8dfc82a3006c70183251b1e000c2cb83090f5a0f5c6e8823501160d349d68365040608ac25d8deb0b1e1644a6f8df31b5a0f1c6e085ed05ea1b142c982bb2336359450d8449036a37c49f093450c0637b2045c01b04d6100c17a860b078e370400185971c060c946c783d71ba204842f6825f061208dc11a87a3045608c43d6808b06ca080c39f8df524b605446fe84bb036a18fc6f58063055200fc20294828407006c70183250786363a045c0030b2e080c305808b0f461eb443d85bf05ca492c25b873e8117000c2cb823504564c448b6808b08890f1e00d8e03064a363c1eb8dd1061208d43d6836d275a21ec1a685cd12510bd600d8e03000e177c528858f0b220f5c6e894df1be61b141e380030b2e0c94000849b1aca37ac17a84491bfa549c22f8df08937000c2cb84bb1b1d119600f82b488bf199c4354445801a4e321ebc01b062a380a17ac00308be165a045c4b70369006e1af83510612000c2cb82350f4616342c887ad0b1e164c185808b05ea04bc2228043096e1cfc23283d717ea) (ReplayFast.packedGroup 6 0x96c1a34b4f8b8a005c8b6449f8a4a127c9ff454b8a9612c45a74939aad224e27c8c40d21053e1627a95ce9f0714140408ee88c83007c0e586409f031f1c39e4147828e06c2279c4f32409129617f84a50601384e4c28e129eff314c1368cb09efb1edc9a94f758e224e0a7b9c7052df13dc620390bc801715440054d8b9b160442352c3950d493db61b883009eb3286c8b64f4d8aaa30fa612cf4d1eb230945854f6587c24c8269bc753022130967ac84ff184919c63388d369eb33d3427b8505160d3ace14782831d653d3e7a78f5185220a3c77d4f4fa0fa0a4c76f428b85163bec1448ff485170a541458eb29e5b3cb414882831fe905560aa8147005114a604985289e9b2c0c60884fb18193d2627a919515053d06428937f249d3cf63e98ee09e734e74b844f2fa31242da295c0370a5525f64be95c527ed3ade14782831d6d19c633887032e011c4e11a827a84632fc41188bec83cf17142e6871303cd2f865f08bfd184a241460d4a61824636b249fc3c5127d286650c8a61177215446744f2d9fbe0a1c83e4f2b93261512760ce8905723b0278bc2c3056e3d122e8c22d015a174229fc53f09890efeaf495ed2bc60af41df4f119eaa0ae48074f0ba04a0ae47b64ef5839a072c3b046299dd60a4c85e41db8bc2076c3144ecd963209b459b44f389e659a41bf4ec59e960ae48044967a03a0ae47b1470d92ce406230bc70d0c2d3abe7f0828721193a9614190069d47404415c8f569d231a44afd4e8f858a0aec8134e699cd23b32746d00f057641fa742c11d024e130a740c2bb058e3d1a73fc2bb058a3b02736cf7105865afa4c7c055131d3496692892e9cd30adc77e4e639ffa40fa08dd0090236405a730d01f056e41fa72fc5c3005204740d84e5b8caa0ac272ace291ca70a3c4dc4e4f8caa0442722c28f1e2d38f674382c71ddd38e61618f649c630b141638f549c5f0b1c8474e2d855e35543cd4d078002341c0454e29ac160b1c15d8f3a934f269c85c4e25abd20b1477b4e1982ee1c4a70bcd47058e1c22709c7c10f05383638281829c171be45de4e0385560d2a6c3c2ab24bd35fe6c38d7e8c9319243b04dfd814e515a6fbc36d060217346eb46bda462455435e4df5803e0aba6f9c0a7056937c62f88dca9a4b011c0d947338f721cca631c7bb0f663492624cc4918c6321c4828c908d7b182c35e4ded8c9a1ff44ae877d0e7d37ae2f892872c5e1df43bc8716949f19945274bcd8cca4b9a26ac4d50aaa153c5e64de58f561e8439f4de3829a00a2495d159125537163d28dc49bc3423c7778409213535466a8879a9bab1114a3f4dd19a02489a0fbc3770a7607da6e5c6470cf5371e27f8d0a8ceb19d439e8707050136ce32a8db29b8b19641554dc1825a13123afc75f29a136fe0209479109136de30085ff1fc5355600b8d549b6b461c90d4db386ea0ac26d8c7cb0bb936be05a8ba491771f2c45d4dad800210026d5c00d28f2286a6d4ca1b04f1092e12582089b4f0aac0884d9d8f4a0dc41a547098e123a3420a8f7e9ac7358c7dc4d9b8e0e5c026ccc7bf0bb936562298ddc9b2713d4ac94d8f846a09fa6c6c111046a0aac13f47099eea3de42078e8a842308443844d8ba6c21c341bf4d2d8b56169c2888d2c9b131b4c2624d5f856a17146af4d3b9a763aac0c78f169b0f3cac740818f1d25360e2be84609aff3cac7434d799ebe1c8c7b143ff82460ffa6bacd751f863aa42048fc69aeb35d420a84071d4935d6751840f1f810aae387870b06fd05a6165816905560dcc2e1808a9ae30ad46b6c5cd060d194e32981109ad74f644644d65a4fe25926b1c31320a5357e2e687129ab71ee43dd8cea9ab33e8c3ff84151c1d355600f81829a5b022c3d18183024e1312269c4d303f607cc6964d5186e6022a6a6c7790efa04426a5c4810c2913a603684e89a7f34fc6a590eb0e4e43726a5c7250e5243826a4cd49219a102c8644d49880a10448694d47a222500c78384071e1926c67be8d4713623b126a3c40708123b2a6a2c51f0361350e203909a9a83257439e4d138342069c04549f793ee344c8644d3fa10241f439190789a7b1e143d286170ba934de69b87a52e01287e04f8a1f055d33f667e8f6e9a7706440c58fc89a73163c1a0864706fd34de3df87829a6b144c90d4d338f4a1e7439e4d2d8306022a689d0d3082a3bd2686d081064a3eaa684c12117e9080e4ae82029a0f13841fe4d01834606ac0454cfd8e4a3dca67cc121005133de3dd85030dea539a084c10901fa022a66cc5c3237132d657f8afb16062c144828b06995331644174c89ae1e059a637c1e10ede2ea262cc03510021fac9b545b7a15a077c7ae410d8b6e0432615c037296930a6458850a8a530b1c2944c2188be059a052c0a9014a1762517ca2f1f212fd62c7830297c715045b84bc997923e0415c903697930aec1638f40976313fc6874b978d6655725b8c653086d2dbe29f89aa914b22945454b618a7a080a4a9cc2b182e30845f18c3912a6300a3acc44d2566043c35f8759091d2d7e04a81df006a02f4a64813c969f1d5c2a44a578ea607423fdca5717d11d6624497270c6d0cde3ac81108283045c0ef8035066e1fec0a0445f88be140c27e8c8e959b1f2c39f4a8984c22a0a542c10f141910ce219854495071cd460a8c0d09f23042530c5550a9e))) (q (ReplayFast.packedGroup 6 0xd5c65c802719961a6c69383931e9e0c9c436d18724091a6e1d689830d363d3a22eca23149e2dcc0778b750c463ae44368f4f1dda164c1d6845d211a104c5a8445d8bea11743fe896690db0adc161901d10da3d8a671c07b048615ca527ca2301de164c7498e9d1d52130c26384910afe159488894a51766338c5278cee9d5317d422e87fd1afe0ae48ff4e9d875a0cca749ce9314463ae4077859302ba48148888ced294a13ac24e86230962286485e4c2990e21c8c6144e938b2603bc511911119da52943118eed2c0a3a4a737c4b31a7713ac9024b7796e619945bb4cbb875a2742131c26319760aec0f791fe9977098c16382bb1afe375c8ff4bb193a20eb42c94a238c6e03be07787409033430c1498eee8dd70a4475442639a765022077ccb704c62ddc5b986650c32164c13280ef0dd6131c2a686a711de23ac3ec8b450de30e7c19946eb8be61834b0640ef96a2164c6f2884d16e6199430c812f02ba2bcc1ce960d0c1618cc2f986a711ee20643fb87cb0bba44c49098e9d05c603bc53a4265996e450a131c593109a379465b86f106ae1bac4268de50de20d5c65d818f03221c547fa89e50cca3aac5d883091e4a5834783826304ca291451186c7080a3b6c78683272d2239a2378ce6f201e1bc2737c7151fea27941848f13215a50243328cef01023bc47708e9f0b6200f473750ad9fea17cc319860b2c1a0b1c15d81eb23fe07bc6eb4f138e2a3fd44f283091762371c3328cef01023bc477082630b6239be93683da9b8f3bbc040807904ca39ba5d8c5f3096618cc30586092c1a5a943328bb119dd32de426942d0f7e1c0c8e886328de3371c67546eb9b6232da2d8c6f10b621baa511c30924460f6451186c510e23b6c78988fd064e12c4378936d1df939be8638309211e39bc91188710d8e1b1447e905321621bc419384b120fe1db48564f439d463d0c4e74e6f9dde431c737908e997736c465d49db8cca1ed44ed4de382be378a6bccd791ecd435604f90c985aa562a7ebd5cb2c95064e14781929f070b8c22c4f1995fa01ec5454f159f260a1474f4ec78faa09b41768fd69a133bc418a83251d9e342474f4e9b85063a6a42cc2851f25215e42c885711a223cc8f986a70a9a196cb244ad38aa62b4a2c9c593227e164c7638afd17e22fa47c18357109a37943e585dd17c93b1e2c98ec71e2a1234b768f191dd13c5676385931e2a436c81ac7cb054d3c5607d8f2f0c1a3fa2763d0d50b27164c1308c8902ce445427686271d8e1234b368f149d8f059c276862719124412749d23900f6141c56145938e8240d42c9826121921afc1478eb70c163fd431985f11c8a0b1c15d8e9311723b1a864cde5109a43cc28283571b62318281ac5930f960a9c4a0d0c906a20d7459a45938b2640d407d8ee91fd23cbc130860b128259b281ac59301f63ba47f48f2f04c2182c591863300f612345544593a06a21346f287410b260984595913521df1c143e581108b27141427f8261191e1c14a16859321de450e7fa96aaa06b098481a513f92fa43e488a44ed92a22d541af8b2289d745ec89884eb09da184ca7a51399e7a3b8e20984051dc544de2278eee9e2b1afc78a513589ee1414593512f82163952892c6650d4d446e1cc866513c2476c353511581f63cbc9288fe8a223529404091078c4a3bb2882c637216943f634295c89e330c7478c50f992a22c3c1af8afca1eb18cc3e58596a06b403c81a50f3965613dc8078b26a1df14140408c9f24f6328a870ceeb0ed23bba86fc5f32c45436e1ae835115fd43568078c248c0f3fd42f8867b0c66181c6a650d195fa0d5c5f250c998be0d5c59150b5851e3c52856d07b058a42fa84fc7cd1b9942660948304a0f33d54163907ea0e3095c3e583bca04b25441af9024a0df3b7c1618e86a0d71afc3a0496f92de0c4c192900ca0cf0b0c7c74f879f0e0b1c88e5063a05243a2115c22b05c13f862e68fe0a0bf376487c504ba096100282cc7b70ec93a16742885a9cdb586473650579e5209a2825d1e7024541260fe81f5011537163d58dc4963f2c7c0b34923860a248c38f504586c60d5c6004cbf86ae32fa81fc7a51c81092e0e3824a963f0d8c58f424b8ad2092a81ec40b2b3540e660a8623182540de7db831320a140d663c8b2309f631d2815c6ad238504a609481250115409e0b386270c4631ea812c351167534de18e8dd880ef01dca2946538f8a34da327c64f0ca5407e09a8198a02717746c74b1f86b22c7a807c7cb13fd102e205908d080a4262205c40b0822420a794c03f1e51402e3df8d40a00f2574a16453b8a7611827fec70f26213fd62e285bd0c653ca601b803b1e513fce3d587a70dba1a4a03bd19f00ed3fb634293389fc316fc33d4fdb8d8e29127ecd11b21ea101c8834fd58c4a189c5ea4fd1a3ce08d27e4c23506fd119e01c84669edb527461d44d58b2a13526eac1a91ba90cde3e38336938315444e041038136040a29ac5050a69312e2f48c4a85cf1ee417340978072025a631c6d91ed9294e3dc8c62921709048f1475b8eb6294a219c90b0eb107360e684329f8f05d4ad449d58f8a27524a1c17b12853f0e30981109f8300ccb594fa38f72503a081c01702053e763dc92be8ee31ee43b8483d878a20f2481d56912053e6619083231f7528fe0078a3e9f2b06ec9de4e039c06) (q (ReplayFast.packedGroup 6 0x395469280a10f16123a394d6e31d7118ce3198e8685135984144470d85063ad2319c2931ec5164e7e782851d7d13ce0558d83076111761af83511801100e17282791d710a9e34c878b01ca58da140c687121501e614080790b590a56067929080f30a0435f80790be618cc305828880f30a0403c86bf052a18da03cc0790b260c24b768dd91e010a5614487cb05c60a9c909428180f23094807897c83274114587835915fd01e63948741052a064c03c85f104b624a203cc07903261ca414a84570be2100c1408eb70e19100e2f88a22852b21142c9829501de01e448980790b260a54077872909e621346f2840308b921b6a6683fb1c4218441a647298e52211603c85ac8e53064c31b42dd8d320b722d6cf2f052242d20c9c593052a03bc03c86bb13c6064c72244f39cc60b1415d902285bb0394170429580f20a2675b8fe881fb584414a82891e6903be1688647004e0ac45a782ae80f303bc90280790d7603f416e8eb909e6547c1688e5489e70b7403c80fd1d72191c35d8e5489d70b9413c42dd85ba13ac03c8d4b1cc913ae16e859300f21234360962705ca0bf622c827885bb3ae407ec6bf00f103be83580798b260b7419980fd1d7201e407e84eb05fa164c16e832b05f20bac7a7874101de057492084fb032213cc2d68e652d2239fc4bc84571cd116b65e38d1514563322279c0ef01fa1d0416e8f4f05fa164c19582f900f213ac0ae92410a0a32e2275c7270e523a4a17ec0fd1d720b742c98333226201e407e874105ba03bc2c98f4f06560484323920505fa13ac0ae84b1025a12742798af12e3a58bca7a8f850f3e1e942d683bc8c8f0b449a644f3a4ca275a16ec0fd05ba3ae217ec5050a0e0d5c65842fb802e074450d42dd81fa1d042c982dd075a0e7c1dd83b909e60cbc43682fb08a2206217dc593065e0bec17e834100f2096c729962f1b96191c2fa885b009a3994a8f884500de09f41e180291dea0442436c12d1a7513ce2c9807901fa0c9c43683b907760eac1cf83ad05ba2d147298e6f0bee4814275849d09e60b8c6d5827f23ce363a279d13104b609e4307827b00d617142794b45a26258bc13f94f5002e006450d81d113d2481234dc2ab069103f631b859301fa2ec46f2869b1996594c5e083328d37164c5d88de5109a1f2cb2985dd168903f65d8869b01de03f42c94b45acc23e0c90940fd909a37945a2832f0f96594c1cf85dd16d21dfc07e809b178911761978de5109a594c22e806700d61164084836f16d32ddc3e5858e968b21346f284032c1a1f2c1d6873f0e0a2d141a284f716ca19945b44b458a0a13ec5a24403864e1f2c1dc817d2026100c6d54d7f851210342098ff899971f2c83883bd2e420ba25d8c0790d362ec47368ccb05a209925d8c0791762164c16e869b19972cdcb064bb18d36394c03c4b3785060a3c1638e82944700844944979851e259e4bc82c31d810a3676f828d1fbd099683882e880f301e413283330b2524a631b8ff5200e2792131cb530c462d5203cc26500f22064228807984c61d042c98eb905ba01e44b389cf0e462de43128b5484c7098c31b48238cca2dea40cc455098d098e13182650b260cbc4268de50f960e7c26185dd025911763e5901284c711441318b36850309746f6426384c637aa132c26508ba3d3c14082c510310a0622e82651d72164c140845714450a0632694bd199624a416880170b76009c140445d84ca3ae441180790b260b7422e881903ae39bcaed841316aa2d4c311961488bb115c2c982651d720b74193882300f20c244b389cf0e462de4312845c90471d04132c6370b2609945d8832b024237944268cb7008e594c4114cb79c6238e483c4bb197625ab465b82650dd6164c193871500f20c240eb8d7f2bb6104c1a24d7fa18e414c7ed908e996f11445d8c265166f164c71482dd15e658321a2cb530cca2d5a131cde50c0d01e62c982631d7201e41a28bb110310d1603c859304c63ae422b8d7f05860ae47a78b3723fd01e61318cb7103201e41628f4e80f3098c65b88190b2603bc28287411d720c2419382dd1cde0aec03c42dd85a20e7c1dd83b91b6651d4abd82dd02220d146a84ccb85a21ff4b0282e8996f115c65b4cb9a40a2edc2758391096227546624cb784c63ae42c98cb70656288c32694bd05a224a400b82f904f132de2c980ef0a0a098c3a08eb90a0e0c241938b3708bb39bc22e4b378c9a2cda511c967052641ba131c5930d36288c1314b778f960ee42ee830782520c1a131cff504c5288e31b8a231bca213465b869b01de13ec28385050b26371c8778b4599c2199466e4b37873e24a2411cdb10f9641c42c782e908b2208a579c2c703d5288e42685f321e91bae29e942c8d37099431b445d939e3d0c75185eb10e223f4a218ec481df164c0778a2308ba1bac34d8b7316ea188c1ac8b37004e2d145798b77051e3c82579c3ad15e51a6e1b1819106ae348c65c802719961a6c693866505223c8203ccebf203a4044810900900f24df2375c45d1446164c40c86eb16ee0b141d68f4e97630b1416382bb1e9e35fc8ff809f05a20e7c15746eb8dd6288c22e881901de4444a528a4f8cca33ba375cbb108bb288c077859308ba293c3758e9c95e7260c7a7839115e51bae0c8818f0dd5293e5278e9d96e62dd439386231d270a3c7914a4f86c6) (ReplayFast.packedGroup 6 0xae415d8a2ea00f177c80350ef8c423122821c6270c4633aa740ce812085439e0ef855ca00f1c8c3745003a91e24a2687c28320053416a02900697872864494940109fa343c5e18d049a1733ac68584fd1a45432e21c85429a3b34745ea49e3847a278a85ac7b70b4942b65c68c39072a301a108ce65042117862f091a29f872a3454e8a65269e2a6278fc1f302c12f6605a8bd89daf3c7c18a8ed69e4744ac791460f84f6183c8f38fc29f0325747c04f85851e0a4478d4f439e860c647c250959ff2163c89350799a1a21ec89346bd8cce1af2523c7b5148d03c627f80f0a0df1ef4958506b81824f7a67cc3a126ad274e2ca89d297c70e8ca5540a981522f8a3abc25f19f1152e3ab854a9e933d244be40238b12008a822c23f263135962828d649a73097c69c480d8a022032812c0210ce1408e33f868111ad403e9ab820d03860352803cc39185a154c5c64465a19211925e9d34913aa1ff25e7c6ad0ea64e4406a492992522f4c5ec854f179d3fe66869427224d34f63e28d3c9f17154c61642ab85563e2a7f4cfa103c607847934cfd99fa3d527efc9b513aa1f1438f4fdb816a2e8a7e8cbf716fe15545f8452f801e14ba7dfd0c902213c8e791814b82b6052c0144d2197ae55ba494c9290aaa15446904fa38c9a48da7d0cfab20f6077c7aa4f9193aa03527c5c5d106953c461618f109e2f1e2c174446588ca04424d5c69901ca26aa785cf171e153e1618e90e69a1b3cbc7cc8d0c823300e408c4f838c46456a7acd16d1d713b5676a828f0c513d0e894907a9e5f0c6c18c831d1f7d0c3618693f29e4b04a417f4d1584523452791c1c3015928360318a0c9d5744c43c58eaa9a934dfc104494b9a92252c8654f1383f607cc16f4da1848e3682786c5252a3239a2784c5ad22d93b4e2038ed29dc712f477184a69e07200c09e4f018a224e8277ac4f919213b8eace84c6999333240144edf8f2a4af2494c9291a4d3b6e12085a48dc71b8c2ce4ed5abea3c0a762d1c309893b063dc86a893570df44d5808a975750ec7608bab17713b061cd838d198d3ade67a839b176d3aae9ce82790c1e019c23e4ea98d0a23724e9ca530f6e1ef469440df81be274a30bc6930c2d26d63d089b49d3b45d42f68269288a1b5a749c1290efd185e1fb86169d1b0c8c69d4e838be2588a73fc5d50f090df6045837d213139be0ee8f8a9cd355542a24e639fa245b2730c29320e538c63cf8e309ca7188c3534e4f838e151200ac43d002939163118fa29c734aeca9d4e318f4a1eac6c54ded85ba44c43c54dc782a64872511ca230cd1295e13d82350eaa295a6d8c5bb0b8a171c43d8d8694af09ec13c8da9046a005c00c8a569b570e441ce8cc69b1307cc9184d7f873e5b6269dcf09222643c4207910088cb19541bd84650efd346629080789a2b08bc5304a0f848e283a684cc1506b22fea665c7bb0e550c36186831f061e3e82186cfbf061a416a000c0010116001c06f8028966f004c59b4cc98b8601c2440ca1d110132e6a37866a922b028c48a445d88ba059c1ac8be49803031406085c2966f054c43281ac834306844e3c6f926f51726090871e8b83271c2e085c88c5718ac7748b3721112f1e00c80e702512f166a382bb136116464cd8590840f082c22a8206978301f4123929112c92ec6a8d90c70eda42fa29ec37b0a792dde5c2839518092da673f8e68866f1f1c00983370e3d038e0bf80e28b43091c2d04b618c7e1d725a7c5131b124e825a2cb0b161e2b846958b08966f102484a40e381c6568a58fce4f1bad271e84689c71dc12bce01c93fc945700e431f93fc944746ac1ec45d1846617424f1c23f14e925e68128b1e9253154c68c4925abb6423a436ce61058a3a32422c4f500f11fee84682931dc11d762f4948b04d1190677883251d3d18b68238315212118ae7718f911dc116b600c82fa8b37189461d42f5a4660bd4905453d8caa1d8203cd4ff00f110d611a8f588807575c7b143038c2a21b2156c12906050a2612987cd077905a60bb8e652cd209fa050c3bb1b66044203cc40300f247c412988850f9602848fe859b1d71028620180792db222141298013036614f405085f3009624bc0ac81530976213456696490e0225741d882ad0c81028603c81b302a601e48f88253232e06d40b988852cc206cc20196d90a7a0a241c480a102d212341718ff50936379408585ad086913ce3048dac886b05cc0b88013036604bc0ac815711c61fec1818925083a5b9c3158bdd17f613cc0a18435181518ae89c8d7f06163b522d6c3890f9604bc6d9865705625524530839f0ff611842b284f30b5a35fc303c30b063a3b720b4c40300f25b6429e81b3110a094c0da81732cc208cc00986bf05d23794170923502d116b679e84131a1113ce6098b851822303c3de83c682d305cc11996d904a605640ab88e302d213ca29ec6b90d5e181a050c079014244bc12981b502e62214b3081b32c1a08cc2498b3715e5028603c8253036a05cc4429661036608cc20187cb2db2004c0ac88e30a7a395405085ad05d2379417045ad8c5a1acc3158b6100360ec43ae86588a7b01e412981b50366055c0ac823308065b6435f82e902d20ec429e965c8807004cb71807923e2094c44281b502e6100c3948647226236a4a7a82e305b2184c2d6962f1a9a48622d6c5ad1e92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x136e03e871509b6033c5be82e5171e0f4c9af8363106a0a5a26dc24300fa266407b8b8f0fde0b948e08926842b2e148a18b910cfa2e3c246868f0d2229f45c38b7d042a2b8489f807d048647ac3f987ef101222a444882a12a664c845c08b8907c256c210ad14317222e1410a850309fa2e343468b88842b19f45c7869116fa1a3c5c3848d14fa450c5c88b8510fa2e343468b890dea0f8c1e48895113622a43fc84db042a01fc8f5468d8cfa1a345c7487d8cfa2e3c3478b87091a29f48a18b91170a1eec03f87648cfb450c5c88b850cfa1eac9af88f711a2226443e8a7d20862b8451e963b1bbe2e241f093a928c613d4b258b8ca08721f453e9143172219f45c2935f11ee1fdc03e8243133247ac067913890fb450c5c8867d170a4d7c47889090c421ee40298ae12ce62e04419808106c61b444b1826b299a2e223c7c16b208621f443f878f11e21aaa8afc0d123d6229c3f7515d84b24ad28a1d143171a14748a194ff1719450e2ca913f15c214846f2513f971a450c89f51598a0a2e128a1cb8d091a1a3c8a1514f8f7a4b2c7ce4a3d970e1a645be80cf15c228f48a78b8ca2af13e4b774a3d8d322df41db868f171e1ee433e87ab27962e145c4935f0c4254a42c486f511e24544135890912c64c4c5c0835516fe28f473b8b830e962e4a8a7cb870d1e2e3c33e82472baa2e12493c92716f9450e53e8b87170a141403e87650f7a1edc5c79573172544fe5c787bd0cfa2e144b2862529d144e65be8699170d44d65be80cf225b03dc03f8b84a2272e3c2468a7ca22312dc230510980a612348844e2f9c5e3d5a7dfd3bf1f7d030e01c80c325e9442657e8be917b62fcc4b08bf0a2030d749fc50f38f7e28b439f50f1aa7a2c2a857c87f0835410e27f92c89243248481cc6ad07613ff689d80f29ff7023403c42038be2080c94344e1958e02d45db42f7862e0bda036c4e100d9022600880190111039e02f80e69fab1f0c2bb86791cfd3e16562807b16a53d0666880d7189d3bd627085249dab33449ac8c4e9b831eec6e04ebb896e12e423046558caa0aca710d12d241a1e6a6e0c7bd187532ae3cb94e283071df43bc86731b1501b60368182920b2fa457e8bed09fe24125b8ccff26b2316a29ec58f0a7a04420b8c1711b0505be6558b4d02de2cd20b8c95716e21e020a3c171028d35c63c9872c868f0d1c7fe925e9a1337cc170412382461002399d24d0e65300e148828f1e092eae04a967695133f545db86231769263e8d68fa48f531884398476d9d260cba36ace290c530a4474041b78bde06da2efcc0306b230fa294d01b057642fa224d10f2ab90cb64ea934885f73e14314428d93723cfc20a8e80851700842ea88c684a3029c09483791ae1014e087810b00a6054c918910881ff493c989879f0daa3d041de40fd9512308206dc7551359036677a8166810714540bb81b080a7042c17d802100a608cc06c80db11c603fc92b4053821e01e4087805301fa056412891550a2a0bec87982e308a60cb426280832506537a07ec05304a2148428f82fb21e6123407e9155096e12b431b828b077a48643cf879d1fc24c4c92f843d2132150c3d4828d089228647858f431da9112631b8e8d225e409c521905e851b18dc7a7428b89060c0a07ec0530a420bec246863705c6094424692192c5e09ec75c405384a20b8c294815922aa48449188da900a5020e6e0832c80a7056412891550a42147c28a82fb21e606142418e2105160c241968053098a537c941812c80a7123431b828d0952014c684863701fa0b2475d4053891a18dc074844907a6014c164826e80a7431c777908f0bbe014c041428d9aea1c246a381dd0592444a145c48d0c6e03a44c7828b051914a612882fb077a1e7c290921905c6145487981850eda455498984b72436123431b80e908c2195c736852907a62e145f48c170736263a3b6c25105f60ef43ce848d0a4218dc90c82e30a3e145487984830eda495c9188e211b523fec81c8bab04de17046a382c908b940e688083849ff7123431b8f2c8edb18dc25b84610cae39b41e9845d12a6431485e876d20f9050e5fd8bdd0286302a76bcbc91226101479f42fb821e0bea4f6d04319d90bee03c82fb13da040468949ed80f209448aa848d0a4218dc17d90f0928f26e479f840917910bee17d851f13d9112684690c5215e11247db459b85063fea1e9d0390c4e166a17dc10f246247c425b85210a2a0564256814921e6094411782e3045a3544b7183bb246204bc1c4848d0906444421e913522720bec4a383d31d7244fc4c3836f143218a41478ed7204e3c6a89fcdb11e110f4e894912f02ce2fc45f783d316fd0bee75c82790e260ddc17d51398a861de4a6251358dde0fec3bc970ca2235b8c1c4848d01d2118405486ef0f0214a4a628e55222114a64d887091a8e44a4294512f936244ae15c8708a253170418e8d3aa22b0c846ec511396fa2e145c68b91067a2e02888cb85182a30446078d5b078d3a7618a8e9ca1a7486c17082dd2b21263e4fb90e9219a3bec4c790d297cb16fc5cb490597d62fb45f2890517b5380e85e8fb703be3d8a567d24f159e380a687cd0f2c3543ce08790f2a20b12e403c50f3a1e601e2880c48d0c6e43d63238eb89adb0db46b69548a1e712e4290825122aa48c4246863721e30b8c6d48eb8945f) (ReplayFast.packedGroup 6 0x3861d780e08f1f3ca48df40e18af6038422b820e899f11fc267475f8e9e1e0237dcf89237d038607083af0af610f43c443a986064ffa106c2d51b4d0386070857b03fe115c3c440e1841a07cc24580130af61e243e18fd50f0a070c1d480d509123c8c07082e8841b53642d5857b075e0832370d45b26c65ada368ca8b00fe2fa2346d2b5091d0ed61da86bb0b7601e4046843d1b2a123c12982e90f1651acb1681770bb3010c0d84535847e02d49514517ac360a4468744db873e0742251c2b920390f9e341868518ad0ed6087807885cf1a144968ec11a4d08ae11781c51a1108563c493bf2c9104fe082884881771774706401d803a2b8426d8215003a2b841f382e7172214d45bf96d900a629f405d965d2df60e8c3d287050e822e0409f8b83171218641a88b8f10ae562205dc01d15c2014c53e8247042a0f9c1738b910a6a5b643e583b517261edc1d880bb171e0b945be80cf01ee1fd446785a30a9a5014a1787e30d5a128c383865717ea1d7a05dc01d15c20b9c5c896d9042a0f9c29a83b100f21f2c029869d05d2145c3418b8701ca02ec2ec836f06e60ddc930822a817700745708253010602ec5c445358f96094c6bf8159028e4b041c3c77f070d145e28b8b93003a2b841738b912db2014c34e82e90f6e0f9c03c8a7d048e0ed4a7586ab0a9a501447b87f723d62e1c21592f10f160ec44e195e68a2f18945c242e7803a2b845c282e709b7541c5c6448780e601e205dcb8509ee02ea1f3c01d15c213d428f80bb17190ed65c2801d15c2014c03f8a7c85cf140c05dc01d15c2014c53e824705ce2e4c85a88cf0fea02ec5c782e522690b9e05d8b8f003a2b840298a7d048e08544ba82e705ca2df406783e717225bbc46787f522590b9e00e8ae11cee2e0405d8b8f003a2b840298a7d027e2e444bd8b84827f0074570825317022dfc1a887c1042a5b6417283a316fa295c7638b82817702ec3b1813f17220074570805314fa091ca9788cf11e625dc72986232bb2591c73b867f0d0217943ef86e116fd02ee09f8b91003a2b840298a7d172602ec5bf86e70c46591a05dcb9301762e0400e8ae105ce2e24aa18b830e961ef40298a7d048e54bc129918705d604fc5c888cf11e6232442e93511ca6188cb23914f16fa1dac5c380e506d206e48a242e7972604fc5c8801d15c2014c53e82472a5e23344848b8505ce1b7c372813f17220074570805314fa091ca9788cf0fea233443f897700fe5754079954f2046256205dc13f17220074570805314fa091ca9788cd12120d6431180ba827f0074570805314fa091ca9788c910ba233c3fa813f1702233442a82152db20e241da8e7707462dfc5c193b11716194c3828b8906a256221dac01d15c2014c53e82472a5e232442e88cf0fea04fc5c083b5119a22a45c984db0de61c145c485810df612441f0851717061d2c2434517803a2b84029889114fa145c3a48b8b2636107421592df170d145e3de8585003a2b8446c86850d062df45c385210f1610ec21c84bc89b7007457087cb042a28d40884487803a2b845c987cb076a22cc3de8585170626545c486fd0df623641f086850d062df45c3878b083a10ac5c594052e2904fe00e8ae100a629f4123821502ea4984175813f04a65b643e583890bba1d1c6ce8b8307620da4193821d270d04fe383801d2cba2b8200ec01d1709046634295d8803b121c5c7801d171a04644b084da823329f403e801d171a04fc5c987b7090e2e3c4b288cf11e61fd4466887f0a0a189464986a7265e106c7d280cb0231121e00e8b8d027e2e4c3db8b8512ca233c3fa848d14fa01f412282e50d190a861b883b0827f00745c68245170a020409f848d14fa0a845c887bb06c6524ca3b8485919e087c96e42a1827e1f0410a897505422e24382964f130a0442150c975042a04fc00e8b8d05420f9c5c08485170a091428b88051012214c466859f0a9a27545c1958916fe0eb44eb89852049121609f821512ea0d5c5c083e79b3626146cc413f970a020400e8b8d05421d8c122821512ee2e3c29a86252a5e2334467880910fe22a44798e3308362e042428b910e0e5bec329851317162e24a9d95d902d60f9c2f3867f027e1f7a242c01d171a09143de82a12a5e2e1446688091c662e04312808110fe106c464885d121214d41f08763030a1c541b1848529c639143d4951d266a2e243c9865b0436296c5018be30f122e0c1c48368890b0d8c00e8b8d0f760a8412280bf26e6188c03d9112854300748ac8b8c84434fa499a821f043608840c4401d803a121c53e401d830a03a400e8363172214747fd401d970a12145be80cf04860a845c4816b09fe0072243cb85090a2df42468b8f0d0a0a845c484ff01021894243878f170d145e0b584ff2c111216242847f170d12161728b8f090a0b8c53e448585422e24121807b01a203dc3f7889125a62e12150cb850542122c53e42a185422e44244824308fe2e3c28b8b8704b25ba45c987b511450a865c282a10da220d45c782e516fa1a242428b86906b29f403e8715030a1a74310808d0c6e202e1b18eec8da312345c7868509b70b8c5be42a1854229f42468b8f26be23c44198909091a2e3c3dc86212ce62e0404083630cfa1b42150c07d0486136c5c0895f05422e3c40582e50fea1a368998b7c89b7136c33ec26b2999)) (q (ReplayFast.packedGroup 6 0x37a1c5c38b25d5224e46491c111aa0edc41082cf02c6224a1e6c51d07992d161818e64961309542af92ae8f8712149f4478580f64e5c9f4420d8f721ed467a42039b2a16ac23f864d0f0a48dc10185770cf209745e989d5041a0b541688df30ef2341c69e47858a223652302c51129bd08366ca85ab0f8619342bb87850cf209741d18bd301aa083441c420388fe19343028d950f8609742d5864d0406165c3bc83bc8e2f19e48798716865b0b8c1964acd8cde483a196c64d0566005c196962f13ca043c7ac4a979fd23e847b081dd1f690cb62be832c952738c44ae852494fb01cc0da495f85360e4431c48a78cf217546c544db8756136a42dc0f724a627aa0aac33302aa4912371c16706b2318234ac03507b221d440180c30b07002409d41518baa0542294c47126e113561d6862e866b3eec19a828f1d590ea628d921a866b0cd41d48fcc8867018c8cc441f8cde01e21d4c2911f750d160878432866b043c19a84331f890cd619a86bf0c6e126c087808d01120f441a2881b10b50d1635f86372dfe2b3219ac6bf0c6e07b608785210119058621d878a82370c2c01840f19a9a0ec2071c20f003901a690d82dd00d2434a047c4d517a1011e071809d0136344c0b093f5075a038c04e809b1a2605849fa830903fe107c1c48047087e12dc00984ad002e3cac0478583097213d4057812f0236007419a8345230e149423f85ab1c16058c1d480f116222c145328b09160e03442a988a7102207b21d4cc17181e2a446058553037a034482240f1847a0ea440a81e5037a306461180f1152d0ea640488a9032a01f45498a9d2c662a521a2c4f5003a0ea46968b83068a2d121d4c9d322424b8c6194345986a30dc54c895f17f90cd627a8489090226f42928b83168a09ac30a91871f8601f435f80f30b821fcc6ec8291215d046e0b080e3013a026c68993f5008e10fc25b8013095a005c7958583023626f41cf87cd05ca398a08dc16101c6027404d8d1327ea0c2422b841f008e10fc25b8013095a005c795809f011e160c25c839f075214442d48d2d20960cd408d8529068a1a5415d90fb1e3a10248864345868a0a3c78e411b836e1b8c53e8b812bb6468c435884b0576046a5c0d08f214e42c422d905294fb0a441a2828f0c6e3c821a2cb7d06c60d12371c63717891a568198ec9081240b21d4c0e3013a026c6898161087e023c24783b91c163bd478b416181c6027404d8d13008e10fc25b8013095a005c795809f003e023c2c184f5015e04bc5c0845702c2274419591e10a4a0ea434a8b69051e21b234ad1e10d2a2e0a1d4c481137a0ea42754695a3c21a5461e8c3f18722c4454f87b9265d1a5600e8a7d0d2a50147c546958d2a274c5c2821d037a1b8c54b469585d643c44f182f90d2a301a5c2c9d322912e0e00e8c171822286460787b729d92e0606080e3a6f62ef407185a91b99038e009937b029607c40fc8a1b0b0626f42c1843f011e4dec0a98013029607c40fc8a1b0a4a038c247408f8a26023c35f93fb1702005c22c8bbd0add2e06a288f1695a71554569408f8a42023c9fa856f1a412dfe3c593fa96f73fcc23e408f8a2612e4023815d011e4dec22c8457013617dc6998b7b0f96048a5bdc013133634cc23e86591f024fea59ecb3d197e2dea59ec36306b22cf253ecbb1210241ec3b4907e82db00e40b6462f8be258bc53e862e923b1ba4361891c96fb33d4678866518292b86029848d068a2c0a1e5c2490362004c60083ca959f004c600492f80260f5c4974a7d8e721cdc6f846bd85223aba33ad6dd2dd6018c35e86748c0b0b543024a5b845a3542233d1a308ce07aa08fc11f1e3d28f677883151d9d270e14389c3058e0b1479949c39fee0b0c79b4999806e0ae4a3d49958d8e0c543918a44930b0c2466f8d0c92ef0a1c7e7476d8f96266c45d876c86eb1c1ca89837506da05f244ac7cf288d20e66aa89148ccf1f14b1345fb8f76140c03f85fa8bb347f4b7b901281bb0b8406e82290466176231ac229046606c20d7c15310ca06ba2e8c5d11b8a0d32295c073108902e6087962c806300c47ee828320a900c605c80310bb63d4a018d0550a560b4480682cb00623b74031863520ea199c8cc4635907241cc955860b0d72496c31a817c806320e483980310a5506860d381a090730a4482a46678082010c7a98fa90636246a295c52b04b625dc76e9311287a16ec2e28d868a5714ac33389771dba50f441c88bb21f2415241cc8391ea60b0c15c898520b640341b9837507720eec21a452b865e14ac4bb8edd033e0d1ca1e452b861220e47a988950cce41cc4bb8edd00c6491c13c80e9004e14ac4c2c2c7057241d49a4900c92ef199c730497580a6256614482e8828b014c0a28bd68343014c0d048398cce41cc41c82931db920e69888d1f287a16ec0ba8ace8ccf199c05ccedd051e4152018c92720ea0b1c01882d11072403441d80930fd621cc05c86bf00fe514c2bd906490730b2c1688838912b0254049889520d9249e305889b8d72579244aca27201920e6739900c8867270c21947e7812620e43f391a9295a02f41ca96b690fb0104a3c8a3f11ea1a2a42bcd8b024512968e193ff0949214e3a583952e052126a66939d2b7920d695989bc900b352410747dfa1a61e2a2bdc5f30c1903861d7857b01c21e223d4c51d0c6d) (q (ReplayFast.packedGroup 6 0x4424289812f09ea014c246817b02de31ec5918c79128227720bdc10f00f212e406b907109ea120c08582e3091a3124312817b1fea112439b96a30cde02844a3877913c905ee085817b0332098c74080ef2bfd098e0bd819901ae042c17182571d0241c41ba95ff14b636a20ccc10b021e0b8c196844f225e4e7475c417b8216043c74b82c71e420cb415c8eca81af122c06b41198f9e067206bd6e3021e0b8c029848d023205ec06b8b1b0332317206bc17b0232120c029848d01ae340c5bc8d230a0a091413193591086211c40488d1113238cc4b2859f26420f2465e89d307c23444732954d13063472131d6e3090604640bd80d7091a340c691805316f2141413180811876042c0878299053633344b383a1073e0e8c544895102ce0e046944263891a014c5bc80811876042c0878e97174e0b1c1f08f21065a113c89740d782325b8c08780d70333189c13140d782f60464241810104ae014c2468b7316b60cf42c285030f761a2406b8b3919ee2d943888181011606e40cc8af50482224c76d41998202095c0458053090605ec2468b5b161a042c26581c7168e2db414d93591082217c1c5872f165905ee08c84832dc6042c08782e300a605ec0cc850304da1a0cb1d8f9d229e23dc4768217048a0904468889923824c0c237952b083a0f84137833d059e0b3413582e715fe533458342e78a9a014c14d82e715d22b9c57780270d5a399424f9541069e2bc4a0d8fde85cf014c67c872f16862ccc252954084df0b8c0298ae315f61cbc1308b1284db140c310826d17be2c5c040949306c63a5c1638e4484db140c4b0906f0d0a2c1447b88ed2baa23448e08217048254ac1668aed0a9a0a6c67c8b40833304640bd86212dc6120c08780530332098c5ac4199823205ec31096e30216043c171805303322c64131c081101506667ce88ed238223c4b1d80d72a524d6413581991d9a53345b14199921221fc40486210a1202041b188b71d2e106c0cc82b92a1105ee08c96e30906042c08782e300a618940bd8c5b16ea33fc61b80811d2e0b1ca9d8f2111ee113c44c8f05264210140408cff18b62e9c1f08c3711e223b443f91c108362dc41e8912a82f718941f387bd13d623dc47688d1113247044b28b0f163a2d7406b932126b242ac96983e105362cec5b38d931692280c76d8cf915ed046624182e300a609b4137811918a633546768b5507ce035c3de82450d52319487e88f7073232c208cc48d1ab609bc13682e3023205ec24180531ca623c447b88ed10aa2424468889923820b9ca498263162a207c5a542e78c4633445a88c4f1daa0d8cb28904d26420a6c66d8cad07c2330450189d484c709b41378e5311ee2344311848d1ab60b8c08c817b2dc6120c085810f04ae014c13194932b9a3b6c2a68aeb075e38841df426f85c604640bd96e30906042c0878053091a2d4c6698ceb18a233c4a4988c923824ab49ac826b05320a6c66183a3077d09b617181192dc6120c085810f00a612341368b5319a633ac6288cf1292623248e087308233014c4be811884db120cb71810b021e0b8c02982e70cfa314c66a8b5507ce035c122826d059e211c46888452a5d09b65aa824518a609ac7bf826f26b2211c468889904da54ba33ec6230cfa31345a58685048a141caec467d9f3a23dc47688d12382524c3988b1485cf120c1718053091a33444f68ced16a2313c7ce83631ab623c44768855121247048269651255a32b433e8cda82f712340bd82e71822293c67542e7891a05ec5be8ae12dc6120c085810f05c6524c28388c9119e04648e088f305ce334c6288731a55a4d64135826f858209ba173c6651f3a335a0bdc48302160b8c029848d02f633c46298ced16aa33d460a83e724fa091466292bd0a9a155467c8bb682f7120c1718053091a356c0bd897d04c633446758c4f1e820b9c63288f7195a0e6644c826d9eca364a131c48d1ab6014c2838b1516962d4c13180d7231e31941f08d93166905ee2418053091a05ec66b8cf319de26345ab417b85c605ec241810b00a61234398839912622d4c6698c51292623248e092ad26b209b414d8caf004e330a498ce5311ee2344485949315d61cbe1d595b88733014c276872f1ca623c447b88ef12122344475839929262c8a397c053091a2d4c39794928e630b8c0bd848d1ab6014c4f68b5119d6313c7a082e706c649f463288f1198232b448480272b2a1cc2397c8cd1196391448488eb19e631ec1ccc3990e5d0466029848d18222c0c6098bdd07a6091408c417b80a612346088b0318263fb45ee40bb8f96396c3cd83752af638b40bd817f0176028248cc685059d07663dc893083ab1e346b84113a336025c4f8947a80a30114219402d8126179c1e0863f03b20754016916b0e7624647e087b510d603ac8a58e730d0a1aac47b822302260144b584a5b845e296a3efc0e50fbd03fe12980fe8cab19549424b8580ce55625c1c3a32d91278e12089e2865b123419649df83f2277a5a7cb4f098d288e126900e8e77179c51145698ad62f3a1bec6d906f9135e2e58db08433071c2b48013267a44f4215847f090233cc3d2879d0f4e393c0e48ceb0f6e120c248849d17022b1466e847d048e0f8410c824909ae2d4a10cccdd0922004c8fb84f30116163443280c116a62efc10c84ad0e7633c25c0c22923ee) (ReplayFast.packedGroup 6 0xbdeb49886b113a125c71f8039095a0ed472182b51c921adcb114091889e10f422b81070b0e161437b8090856b16242c286a283c3161c2c296788123162c2c385851ad235bc22991831af621ac438884b229a23042148423084215646ae80910c76078415a8d6706ca0db417b8d6087eb21ac438914d118210a41fa8d5d0ec61ff237bc6f71c22114c8c18e470e6221c237bc6f70b0e1614229967b2d1e386a398c1df2d191bde2f586bd92d259ea359c5890b0a17ac01c91bf10d621c48a688b12cf637bc7218e2b0e4e101428546a3882230a44f7469590622312344c1e302d90fd62c385850aad041e0838e7d089e389c1fa8e5108ae3614b3d914d12990fd6083843d1cf90fbe2f383d880ab162c2c4805508120fba083c107051e3802083cd53020e36142f4858b07ea39e41a28e270d1210ec4b88e508d130d1471381071b0a0b1c32d85890b0a11849a18e3b256606143448e6b26021014a7846898ece380419a8603863637621fac2911c01041e083843f1ca1041e02081070b16161c2c4863d0842221c43c962d11a638ec027806307ea180c6de42b186da493a078c2b101e21e6c2e285cd02ea386233ed5010c121e2a105c1c50742082a09cc03b027209a233acd5f1f7d066e03e8243119a233c40487f50336087c237459b808234922bdca1b1b1d15de37390c48a3302041ae901e89970e347ca44a58cca4af20a0cfe71e623e4c7f281411fd50ff61fe8031866a0c4c01843fd862a28121efc1bb06d10f76136897e86933abc35e859a85570a0c148900484db0a0c1488f34840715940e8417188561e2a092c2592dd2049425c82592dd203848f083ad091604946ea915d08fe15dc24487cf0a3e144402384450a5e0ff40b88deb0406135489784ed0c6604ac251412584da1f3c12c848b091215dcb74847f22ba478426581250556147c70792b30ffe35647c2862324710aae8f083ad22ba096423f96e901c2122424581670a3e144433a829f82ce0a7c5598c87165a32444a892d0853f0d241558b9f173a0a7c5724349955658ec55642ab847e0aac640844116490aae3dc88a284db1f3c12c848b091215dcb74847f22ba47842658125075a09b433e83d30a32383c2c9426d8aee1f3c12c844f0f021d4491f8451087247841d6848b09120384b74847f22ba132c09283a309ea004c28f851107be0f74155826d09490aae2bd82d1277e0d2441c426d9b6609b474082ab21de059a252cdb3094919f695984d48ceb31cc5918aa919c631ea2e8c4071791164e0b38be917e62facb1d8bec8af73a04136902689a70c7419a44a584da1292092c3ad0746470c092844f098904961d183ad024a1d7ca0d412589a604a409282db05ae1f5491f834c89ab5bb41e990f91dd9134e491801f178d132e8ae84890c6d12965548c7b1736319c9958c42893f304c05a8bb488df090c9a04469adb211a4383849f08de1294b2e83b088df094c3e581752dba498436c837d05ae11ba252c2530f965b742ee823505b24c446c48434893f094c3e581752dba49841b78d9d011608d45c2446f84a6498443d867488d305d4233c25324dd112611e952c866f1acc19b43e7abaa188465543c98a261c149e243bfa85e482a1ccc0450171095612a8d448357014c0d5868a871710ac23e437783be1a5219ec2c923a90c46188846885cf0b9c19e8ea106eb1afc171434f8576526219ec28f1f550b9e7de82911f550b8e95996d90c6d0b3e1688db307720eec52d8434827b035c17440b783be0c9440187ed016e01ec09e412b87a62a2405a812b09c10b361b186a285370d84787427b876e3aa2137c75904c710e423e425793163e4a125c32726fd05be0b781e103be3dba0b7ce6f21c5050eb318a808257188c5624101a926233448485070f764d3c37b96cb0255035e05d80d7021e1f2c17188bb02dd03c6abd80a0817702ec06b9071073e043c03c84f52c0a1f2c241810102160b8c12b8053091a3fd422484d50cde0ac4078812f064e12e4aba851d0a2612dc230841d0152022c0b18e55196a254c0a18be101021edc6b240f18176035c838839f091a3fd424d960509060b8c224810f00f219bc3b082b109aa0404085825701e105ee6fc86650f6a4a62078c49b116a03c42bd832f07ba0f7c21c85d1060d03c62b2853908c102ee06b87cb0906042c08782e304ae014c246807920e203c428980bb04c6126c7fa84490e6e279433780a104960ec41b883772aea36a40bd426d945e25ba125c86904961d82131c0d7117602ec06b90710f96043c17182571d72066613d87132e1a36a205dc0d7021e1f2c1718257130602ec45d8a571d7102ee02982e301ae41c412b83a30176120c08780791306144c07887cb0202042c246849b08921cdc84c8d4d2aea295c0bdc07909ea39544828cb5003a436c3ff813510b103c6087810104ae047406b90710f96120c171848d02f603c40b7cd330e263ae2078c48d05c6120c06b90710202095c08e810f00f205ec0b7851d0a26014c25c84b709ea1f2c0858ff508921cdc90996a30cde02840cc80f11306134c4f28071036e058c1318947196a2f844a990db01025542131c05301d225047148f3d08ce164a078c3b10a5e03c40b8419984ae014c1d08377088a1e8a0bdc7cb11761c1caba844902220dc4491416f85c6035c08780790a3a)))) (q (q (ReplayFast.packedGroup 6 0x54421e867c8ad30cb402c91e103061aec17482d108ae1934227962f13ca114c21e8a23091e1e2c75c8dd528da1312271d2b31d7101660c186bb065a0ba4168864d089e3e8c6fe845300b2279475c83e39a024aca06ac3b303761a5202cc64d1bfa3e8c1dc808b07760cb417482d513060e8c1d687791a9a0354905854909c6003c02c84c51a261eba0c1c6bb065a0ba416a864d089e09741da867b087a114c2b487c503060cb435d864d076a19ec0f48ffa87071e741dd83828307060c28640238e2a1a7431b802301d23fea011c65b0c461a7407484f5103a202c35388f110fe008c17483e3107211fc5a8483988320f84410c43d0f150f8e07486230046114c34e8457011a3a5c32d86a711e221fc476880b09ea1ee424781251042106441c884107c6228c11f851115dd210658280b515d920e627a86230cb61a9c478887f08320f84227845308ae023467c8841075620e42e0963b06be2c92420c5ab0b520ef241cc715075617044bc95bd06be2c9a410c85d16062d2c5ab80b50ae62bac1098cf9167e1d2c1c992f88047196c0748457101613d440e87b92dda01fc5a885a708fe2d2c068868324ce2bac0708b5719f22cfc1d9874b004614445a6480b81d20234311807b1015207672992bb2c951ffe46488cf10ba1fd49cf836a82c30584247400580a6004c0bb919523f206c40328a3f00091ff65f48c7f0cca31ea3f0cffd2ddd031e06386d3891a023443e8288818f031c4de450d897a1b4c77140c78d7e1ad4360845108aa10fc24687411a66143400680170032031c0239305169d1c4e39e8d330e0e1c4a3d1c6b502211e6674c82c51d111d8602f847c8473489c2bc823924891d7e52c8ad315aa154456d475ba44e0104ad3947911ea0b7a269c31b09a51cc6608801d180a27f460b454b8a96539214aca8b17e22f6c1238503052a5bba37dc5eb237d007e13d871f003e0abc094421b813e4f1a0c4c2470f7601ec28383632bb24fa499a8799043e086c0c446f7854e0ba235ed1ab18950aa61a082a88d6f344c680804c846b08d48b642af85a60aba13fc3410c2609fc00c877e8d6744ecb25427b85aa55ea02ac05504f500b602a802c8d4701548a8469580aa4f222f0c0551039088e02a82228b1701543f0458980aa20822c3c05511b9161602a88d88af301849224563855210d22accd33118d155e8608315209d143669990128a1714947fd44978eb638c2223c48119a1108e2408cd6884312045d6440585263a7a1fac87314750ad612994348137026c04e8dd0820f035c24740918ac6071c127820880071044001405580aa10140488d81056a041c1fa8d73095e35ec45e84391add0fd602a840507ea355c083858722ee227c4448055012210146c082b5087259f46b743f580aa02442028d81056a041c1fa8d73097638246bd440588a20ad21fac4b3056b108c2238033056a0a3c20242b5856a111c2118033084202441fa8e70880b041c04884051bf5111e08380551ad2024471182b5088d108e15a80550122041c2118d691c46111e70d88bd087e3842214c06100be277a211c423056a02442148e71007e0fd61fa843f1c8d10a621180910852353c2ed8dbb050637ea214c107007e1012211c2b5007e1082202c5eb0809108608385eb00aa02446c08d7b080b1becb4043f595f259f215ac0550122041c22a843b1b0235a46b7967d11164534450886b2306355c24b968483c324041928ca880ab041c02a85e503c200e4b3f91bf0d7a21c44609681056a38fc21d8e56856b078408380550bca1af415a83f5087612c46cb43f5807217948df887111825a0443a883110d6452c8e3857906120c547038ddb238629341b294ad1b910ad6083805503c200e42f291bf10ea20c448041e180aa041c0f082b5087211341fa812f08090fd60f082b508720fd42598d96880b391c6cb96810d2a24021fac2b503c2015408383f51c7e125c44f88bf2d02113472343f588720ad60f08e1100aa041c15a8e151c1210ec70d42b58876386c3b49681118a2304461883111ca23fc8e38579088e1b5c1848e051b8629346e941e1820e01542c594b111162304b4082b51c36107405780910b0e16146c1857f0aca15c468d8bcb19f6120424181e118590ad6226858b2962222c46096811142125c72b858b2962223c41889010966367a0f0c665016a2b5a02ac09100aa388c21c8e4d012a024402a8e23020e162c2c384231116228446084971cba12cc6d281e1095e39c202ac091020e17ac01c83f51cce0ad435e8e751c9a015471b93430842353c72e8413253d015604881070b12161420289ef10d621c443b88b100aa143411b8d4e8843162c2c393430c1211c46a783fb0826127466743f58072041c2f5809107ea3974a50849687eb0244b458091020e161c2c2969310e223042ac81df095a369217bc763200d0246227842107ea041c17b84571ad202446c8967b11162284256968888430bdc08385eb0d7a0fd40488457020e355c51d886b113a125c2568d7287eb0bdc2278457020e0ed422984210bd61af46bb8d7b085235f435b83f5147510a62c485850e46104428588af0bc110861da85870b0a35a470d967b111623042ab87630842387c1488de888431adc7fa867a85ef0244227843d08ae041c6b78e111b2e5a4c435889d092e38fc17b84ad0d65) (q (ReplayFast.packedGroup 6 0x17b602981551cbd098eb6c828900f218dc05f8253077a1e848f081e900a60ba451f93c7091e0394131816102e211f400a843912963ddc7ec8d0520060b2488e426385125b6406e8253077a1e7c3008637243640020aac48f085e11f2095c0df04c502fe05f815505125b64029863700f2437451f812b278e3daa05fc253077a1e7c8f096d90c0217b46108079017e34322f6c159066505562f6960f00a628fc2f682530042183c16f81548c1f056412e45edadb207a42f6860e8c632a0c0ac80828bdb094c1de879f05124784b6c81e90bda014c30086308bdb31fc5cd839d17d102feb6c82890c6e04bc12983bd0f3e1ec48f081e900a6010cb16868b02d24e0c0dc85ed0c1e18c45548c5f18ea2e6c63c9027047e0d6405f46318c621b9c1cd8bb315022ebc5448bb509f2591a318ccef06be297c06e460f9d6e059a2f6cd3f0bd918060bb800509e117b667a8ced176e15543c845e3943a18d22dbc1c9127514ae21e8f16890f486411491e10d5e3a0c00a428581ae5402042ceb3050a3acc1478f4f090e14ac0428ef31a6e3bfa295cefd16d20b1c1688e891156559c45c841f2d75121e35f8f4e85c70b4409e40859dfe0c7404284511d110216305808511363bf2042c5ed058e471c416882b11fa46a4042844d1df10a167a7860b0d7257947a74169910a10cc98940fb82ea4e0206ec4871dd203740318a85090e3ba406e806311a60a1407d84871dd20374087816905d20b4480c82cb2172183485b90890bde00fc7af8e731076452c43988e107b218941a7428581ba121c77481692112043c21e828508ae0ba485090191ebe0b2c697883b10e64f520b4c6bb091a42242438ee901ba018c35f86c10bb20b8c02180410022269ca848ffb0912120430a903d02d2304460a8a911b423032171c0dd090e10cc77440dd81f6121c774810f2342004c35f92b32dc62e5c1718ff5011228fc17487cb12ba3efc06e410b8216011a0b8c171091d13f6959807883e707cc0fd808a895f05dc28a92d488cb1c544a8823d0102440a202c24509fa1eec2d288cd115254c440486f5260e103ca7140bb880a1afc05d843921be2dfa202c6bf02790fbe70e921c866b1efc4ab4033864a134c019432d922a119212dc66f2929095e08883710e3d078615d8b6082f3274c2d24141864e509a08dc31d023504de6d481c70c1d045e123885a82275ad4a4c405988a201640878a0d068a0f7202cc01100b200cc19284af021e28341a2844f100e0b1c480882f18b204260ef851681c742941438fe480b301640878a0d068a00cc22684390022038c0088035015e045c36282c7064a45cc0a081df1c06180449f90a281c702bc2db82c703c10166227810f141a3fbc1a28630806700cc7788345021e28340c14033806634341999081089a43040088451089e083c863878918dd00ce29590bb002200bc22690c108a23d9c01981df087242a4a3387e5229a227425590b3022e326a019cf67139e0b1c02c90c680230044019844d1f5900ce008803308a63ee2019c01102f20f44163810880230044089832d1f5e095c0198e9f04b64d0c230403384ae00447938113026e00cc07142579f6e10141968faf04ae096c008811308c1095eb728256865b004479381131f5a04dc1968e9f04b604247dc432d9f5a1024afa82931f6e00cc686411382261afc19641139f6e044c202432d8be618341a28f14826f0b1c09b8fb881c72a5c07142a3a37a24f4739401188ae11447d6803f1f6a3ee419a87690df621d4438886f106223f48d48fb30dae312c7d58f9f1f360db400894550b620b4438a96e304ad04260848dd884b7096c12b83451f5a05441518f9a84b7249c12d42a38bde10f422b86bb027a3ec479382cb012a191415c82a52dae20ea12dc2851f36096c22b8f26850b0cb4a5e82cf05a22564913425b806e0cd47db85e308a6096c3f2886b13321bec0748a0d1f59096e7da82b90126018c12d914b089e3eb43448fab050a19e4339877d0ef2363416c8234850b0ae40498dd902da0c241fe81d307620d941b883bb05460b2c11a4137857205447cd4113821e283412b403380661afc7d684091f5e182408995e51f71044e7d684091f5e04dc6ec828502263e4cb488f9a826f0aec3268f9a806719347cd8fad006619c47dc83ef057621d44188113026d19c635f83351f5a17bc019807307b221c447e8013050a01e43178f930ec61de49078acd0e2a2472326c2cf10b11906165813c841709341054113866a3eb415d803f07fa0bac51d887510de1fb48d48c4b0ed23ed4089817988aa3c9a008cd0d07fa0c2400841099f5a0cd42f68d0d07fa0b1c0848f9b06da482c7d88fa5012a18f4437816d2352074c3368763130904267d682c7066a17b4686863f131e0c243b180972336074c5b5401186da375c04f8df70b9a0abc182937f213200440bc8109144115ee631958d0af5185e26986408bab004c33880130d72384a2b4c16b048601f48af425d844a256a0c1d61d218902163b4808482a31aec19682e905a2060c02c91e10ad2054421e848f0c9a0ccc3c58b2f13ca3ae20a8c32d00b247840c186bb05d20b54168864d04ba1f140f481510ba915a6196805923c2060c35d82e905aa0b4412e856903d24acc0a88eb88bab540433c8a9302221d3c2ea8d410c2e142a0a8c6bb0be2) (ReplayFast.packedGroup 6 0xd8c3c242f1823230d41788c132ca62fcc24189831879046608c82f185e21444a7f42f1866230f461a801d07fa105c61d82f111922174466890910aa20240c28f6d0f6e0be43e48bfe85f30be48c344178e0a1f2c4ce43fd986a0cc461e8bf306b7120c60943318aae0cc4a7e8c34866330ec1fe8bf3003a3704283823d09920cc45ff835b1012524c46787f5004e17b4b028c09185e2a6c0058c13265e01f407b81dd259d0d6e28388cd12da17b461743318b9e0d6c283880910aa1124a9b812f05d60eb419843fd81ae2a6c1ae94fd186a007420b8389071a30243aa89ad07f9105e54d8c35026a105c61783c71b82155e28987052859105e61a855707fb370420b8c1285f30bac17c914718110a064e28bf305020e7c604435186be0d441ae8c3b17fe11a4586403187fa0c7401847af96f2208c587479989da01ba3c7d43d0cfa0d1a3b4c5ad04691d8610e94248aaf144c2ab47598d1e0cca3abcb2b15ca155459845438f4a150a3a7d1c905b9116e08786368577116c15d82c71e891c8e9d993128e2f3a344fb469188e211820fec1fd028a1a4403c45fb848e17ea2b4c2c5205110061c684008313188c0c444ff89fe15a213fc79f04fd0d3e2f4834e86230b0c18841ab83564aca2e5c105248509d62e58274855f028c15746fb844a296a128c22f04a102de24680b68dd33c0426346e18ce6229a364c3d10f1d1b0e16086e0857f0afc3f346b98556201a1a3c175068d1ac6ac28d0a8d370c247fc4691820a36fa347c10510f9094611282508d130ec4a178d048c9b1934959467d97ea0d0412b45bf87760ebcb1389970e3e0c1435885bf2ad90d0e1a1808a8307060c1488ea48cf7004414882831f2d193635d851f0c9919de19290c48ce337ac357862f0e6e3532326c05305d2123c21e81510a2a1f7a325c11b141118d652b81988c1f283c9dd821d13ce232a300c0b525be17e695b941e8bdb1d4c2b389d68bd719dc4ab45c7acda59ba2d8c2df28bd15e61ce82410aaa199425287952e05155e38289c88a0b560c19844a3831a0042214c799058e0b0c77e41f1adb2059a0a2c0c119b209240f88145125d07e6020821b1a6210a40fc445b9f1a0ae482044259b6a262213ac5bb0b8a09d434d42f78f4a36741a583270b91043e3e5810f011a543c0f686bf0936043c046848f0026379439f89ff0bc65bfc17b847c88231afc7fa42f7887210ec2158ee2856f1efc5168110833f067c2bc428580760042095c0130256123a12fc11b0aad08468f0828483d71c1c49c40b78d221a3caa2406f83d63c444e78e29016e113c75181eb056e0ae480d85ef00725a4c4358871229a23f403784a3042218ec2e6864b202a0254a468427202e149c25694e501ba132420887232d0e153c13085b084235a4c43888fd05721aec10880dd076a265417b867b20120a1c3bc877d04be3f247e74211857208441498ebe842306a4a6e850480df1aec2f8806f0c5e37ac3bc8b970cdd01be21e9015012a5a4c43888fd10d6453435d806f202e523422d863b20125aac12f87790efa1c5a037c43d202a45342e3863b0b9a109c21282110a4e118c36394e500de40222e3c5f12d561d8c3bc877d0dae165cab19008842310f480a914d0bde0f0435d8427084a235c29384630bf2084438a9286842317bc52286e9062a1d8c8048fe129be01be193814104225334037921485ef1b0c17b8fe0816f38a42278011056e07ac75185ef0572406c0ef927510ea200c4e780b72d0608dc75f4505857225da15bc4531c5107ae71484531c523cec2278f6103d610f47ad80990c8a131c282886b10e223f48a68427084a171c364852708c63d7436d94df056e3d541938141135208422e3cf571ece17ac1e08f4b0d8e235c2fc8a091eae3d9c2f594430e2a496c6bc450594763d5a0f5ce29089e10f40f54493821e37520f5cf611eae3cec7ad81eb002228ec435914d0d9212b47ae41eb9e763d6c32280991ece3d5c35d918310d64534212846303d6043c247851f256507ae319892703d5120e1ae85050702007424180d706120614b7687b7082e124ca66826b0b862a6c4b2862526ee23322e1c7cd05ca265c4244493830a5bb43db861d1529120e06b835d0f6e105c546835d030a5bb4aa944178a0a066ca864369a07e555a176c74b05da0e3c1b4440183764eba131d617056e0b0c7a3420794f60204564414f808a053c3ac919900c63cb20a7c045040e10e40a7420789061e84b4e808c83f3008491a809f03e207e43ab8029143e0b4c08e40bf821e0234007c0bf001e0cca0dad063058a419a05fc00f04ba094c8f0820704c618d48a296d91a1a3082007c28923c2014c2478253077a1e8405f81b50086003c0a7c59b2331003e007843b13e6094c05f81b505124784029848f08ea010c010842f1cbe018cb6c863708e20ef43cf93a9085610ec0f482631786145a05fd1e10512014c247802102ae170c217817302ee08cc14491e100a6123c12983bd0f4211f420085c7033e003cb6c860102ee05d40ac8ff91841003e8f0828900a6123c12983bd0f421e74b6c81e9004211542288457087e003c0a7822d046605cc0bb819f180215242f68493017e098c5e184f31e925c7420b414f84a6003c02981b50206166c0a78bd70051166e0328760829f03040a7400f801e166a300d1f504c5))) (q (ReplayFast.packedGroup 6 0x159435640979dde3b8404b8e86815b1b3405641ef865e07bc6fa8d6c890b01bc1b9920a888b11c475d407d80fa1212221c4b90e8107e608281f887e71c6c39087250d450cde04987dd1ce50ba681e845b0c5509967b8909684770c6c1858fa683370464319412d86660cbc1cf812c814b069402181a90026029423a8e5e811f010c0d280532c5a054c0d496e9011e0e8c042817105d1023e0d29218810b02243458a3f03a101c60d4800e803701c4b6c90711ff613d417292b30f960ef411d856f23c2006c1998d0d0b8e0214047862f16d210a416a8556811f5b648f090710ade1f2c1de823b256601c41728ffb09ea006c1998d0d010a171c7fa84870f061d545b48dd7085102162e38be900ae00745458bf115fa54bc0cd87bd090a02140ee932e80e31f2c1de8227003601c44d090310e0e182c8b6801904ca0ccc19b4071a0e25b649599213137a0ba2023c42d08f9006e00d84b700435b6427e401b88861f2c8f09071077a268c11286bf091e006c4268de525e6143200dc6bf23c241c400d848f08da1cdc35f91e120e217c4b6c92b30f9615bc09784430042011c2304021891e1e2421f842b0042023c195853d1cda5bb468283f280431e248938f430a7a39b4682401b8f960ef41148227044a15bc83891e108865b640108071134621346f2873f003612f428685970e0210c42a54071a5661afc09780212c464fec3068b9702aa01c400a847d13420e1c4e88de308561114047c5c708520fcc3ab8a3714321d7c04787bd0909110e1a284428aaf1cdc3e5848f246a11542288bd7163e4bc45a745198ea65a8204bc0971d7d129e28a84a68a1f01ec88044cb883a292a250c3552e6112161238965090a3592245c78d0f2a1aaa131d00304c63412048c6e9012240e2241cbdd18222c0c5488c17019e091494890b482470194091446d8d3204f2224cb2b06ae3182222d0950d362f944cd4443817601e2211c4232bca1abc3818d4d090d108e00987bf145a1cf2204c8a502cd0a560b386d1052a2fa2202d46b23e236b21fec693002904e62f782c7238e04e441780090fd64bd21cac10504350e3e1c78ed31db10e3e204841520d1045e0688683022d0e1e21f847c816f02dc3ea43818a9e16821adc52113e50d562aa860e86a31c0436e400d801a005c139893885f30be4198c0d715910be667782f9031233ca17cccef0a0e01ec3dd876508450a5e34187bd08d902de17f80b71e49043e08787670e810a06021945f1e2611120f9c7cb2c9d021e043859b091d065e35f845a82fb0c2483c4169804239fa0a3c1f308890466148828f1d2d036e29280dc80af015c0a38b0d06c6015c0a38b0d02d230d408c8c27080a304a02bcc3b00ae30f40be8c090746036a0bec057187a30ec0be829717e505f661d8281003a04646138147161a05a461a84fb048a05ac09a817d10120d740cb417d98760a0400e838d028e2c3409a82f90f1a015c61e8169186a205443095d108020f7c6178bff05d61d4c0be42f998760a0400e8147161a05a461a82f917e6304c1988809119a2592198c147161a046461384fb0a310be661d8057187a0a5eb0283ad0afa2744243855880af30ec140801d0232309c0a38b0d02d230d427d82450f6e242c2aa88c9119621748d888eb052e132c1ca874b228e22b435296db18fa46dc36386ed00ae46f214bc119184e051c58684fb1216233440487cb02d6302414b8bf3073e009c2878bff15360d5c03d93f8852f04646138147161a13ec1ae83808503594c5f98169186a260c61e814706b62c320b4cc13028e2c3408c8c27091611fc54d84ff1839051ea838253052e2fcc0b48c3b0a4211a43e58d7f1bca051c1c34169852e2fcc73b8c3d04a60be40b48053153630d41238119184e13e48ab88c9119e21743fa8281077a1e7c1988bff02ea5bac013834b00e63024175876101ed0cc60298a9b066230d2140cbf307560a0400e4297986a04646138351187613e46e0830902d2014c54d8247283a2334467883310aa24243fa835517fe5bac03980f7019203fc13583d306be0a5a1aac35500224fc49ca43518a4230d408c8c27182613dc1a842f987120be45f98e77187a30d408c8c272db230ec27c8dc100a62a6c4e28c13283a0e3c3438c09004e25ec5ff438f80a62a6c61a8119184e0e24b6c8c3b09f20be45f98169003a0e3cadd922b015e01cc3f0438f8afe007217cc38904a605a490c8c3d07360e3c17c801c82d3054c0ac801d17e605a41cd838d187a261c604435186a203720b4c3fd02b22fcc0a48c350232309c60984f702d21ec46e0846914ba046c06e4169986a054c00e812f078e30bc2b28053186a04bc0a9801d078e30bc1fe815917e6110c0b48c3c888730d44098c0925e2123a0b4c053153604646138c1309ee507446688a902ae004c3a987c512ae47443398443092212842c0837f17fe1c3c0b44443897a110ca5f43fd84a605645f98153003a04bc61a81190a4212b425c81a9096e370460983c7185e50bc6048813187a1d4ca5f87c5243210ac4ab8deb0dde44a208cc3fd186a0464a838b0c87fb0464586851504a60ff461d80058e0a001440d43fd82322c3428a825307fa1c440028e6487fb0464586805315362ffc198c97b18250be660482f18afe082a08cc0d715360bc461d8119186a0914a4988cf0fea) (q (ReplayFast.packedGroup 6 0x146c00240d59826048c07a8bb501d603a467580d519ca04d40f4852316a62b1424f878913aa121c66185590722528c6784135826a304c07a8bb519e60e740748ceb0f6e035467292e3093e1a8a09ac12309ea04d40078b52826b03a467594a509f6105c66e412381ea035c562849f00ae04d463d80e919d6035c56280d519ca03d45da83891b72205c3fa941f19a62044459885d0246094ca42816f19e625cc661874d0c72257c2008837262e0a646288caf05d610748c387de82df035467280f5176a0e240748ceb1b7246c44658241284504d609182530712035467280f5176a06f407580e9075a05640b7808309ea1ac402595e682470e2406a8ce501ea2ed40de80e919d62d4c09180af294633c409a83ad082e53540b741358246035c3ad80d519ca03d45da838901d233ac0578db92362232c5a98241290a03ac63d93f5026a3a9c00881910b3d048e9598b5301ae2b141c480d519ca03d45da81bd01d252140758ceb093e368c7b081911d2903d607a898319e503d60748ceb0026035c56282471826093407580f502a621941058cc3072606b40918c7b07561d64adc412381d233ac06a8ce50a9e1d240d884f50a42532c9d340f581d233ac5a980d519ca09340758ac501ea31ec0ae965307560e94a528cc307020e4c464885d0a0903d60748ceb16a60354672854f158a03ac046807b06ba3baa075c0d701d233ac562824701aa33942be8cf30a9a508c2bf88cb176a46c40de965f00ad03a68ae8cf101aa33943e780e9112a15d40ce942116a6035c66e84f5158a05ac121847f19a6034407587f301ea02bc67c8cc3076606fc2f040eb81c233cc3d9889516a6242414d8c7b07564782074c0d519ca2ed434d812519e5035607580e901aa33ca074c12501d10356074967101aa2d4a075c6a301d211fc66980d12b6633742af80e1112a093c0e38e7b19e62d4c67882430f6614048f08a41074231ec66186e705360d841d9933b101a243c0758a0a81d31a8c074848f0aca048c67986a319d628cc10c92f1176a128466141238f8a1d4c8e8818f045e08b4112844b0ace1a8c0748013091e061c48b842b16a61a4ca5f847d093a048c0d684ad23e1063e2b392d70f8a1d4c21e8780830f304c6758bb5047a127c0c383550d2e33cc3f887f50ace17b43a991b1119e31eca498397026a33c40f288c703760e8c6614187843e0d5467985ed266631ea06acbb5047a1f3c12c869b19ca56cc66e80d702d62b1424f868701ea1fcc45483cd01aa330a075c12f030e03aa0c5c2c505863dea0b7cceb176a24dc679410596a20d8c676409b820a026c9e340c38d5a195472d938e805b024c2f3802d018501c683e818b02de07bc866807105ce15a4301418b80e20b9c18d816f03de433406b8dd903ce3d420b7c1ef219a01c4173818b21ba063c874845308ae3dbc0b7821b1e0621d49ea421b80e23cba0c5d0e90d7601c417381ef219a035c229843d08ae43647b7816f23c2123c231864d1df6062c10d8f03063e43aa10dc09510ea223c2d7927483df053c7a8407180e23d420f3c1e71d1d01c603881ee8207041408141efa9ba3cb20f3c21b0152454c796413b8d7a0f6a054c1ef0492054c4a4848d011202a40f3813b05fd079e0e2886900821a2a09dc1ef02a605d42468089015215fc4a491c30e46283426240a98afe07bc05482890d1e0d6a054c1db015207bc4a4845d05ca0d1a054c57f04da079c2468089147e076c0f7815301521a3c68640a9890207bc0a98059002209240c2894903a6004c35d869d0fae56fc2308285038a02a48be84370c7617142de85cd04b60c14afe8d630cd2239c253880127fa345c09d426d83ce13d40ed81ef12921224039848d15162fc414483af09022fdc82c8bea847309240a985f283cf07bc00981e7008205120f3c57f13e5076e36986bf021e076c35d826d058e1ae200fc36d003d076e03188d3091a076c03182d1147e52e20edc10f0d7e1aec314410f8da601bc35f82390d76100c0ed810f1c5e588420382c72135076e35d81db1c5e043e0f3810f00b1076e11c86bf0d76100c65b82cf1b6e1a741ee81e700721c540ed41e78d7632dc0f7848d147e120436082e504a603c407386fb0566451442881e68473123451f86bb1c5232dc9df806509021b041ff41ef891a02320cfc1ef0665040e11c8153033e040c9e346a582a60a021e4c1c707924e4c11391f68d371a6c351c0d715891a6e02b8553037a074c11f965f093e205c3fa80f50d0f034423f8cd2879b56cc2af8b0919ba0f34a178b53282a33c2075c0af01d608240dc82228c671a04917462b89020c0a307c4810c6d183603984f50fc10fbe0a983ee8be721940d845f19322442c20a90ec8bdf044426f8122878f2acc6d7805686ff461c6c38524861b2adc558854f155d09be18683191f31069e009837e82570e6c1e34053809606940d380788097012c226972700a6123c21c826f0a42004c3a085f309662874b7985ef16f5012e137812100961134b9380530a4212cc3a08de52de604ac2f7c6090809173e3c08c630f1109be2e78521036206cc3a08de502ee5a6c1374033806600422e7c52100a608bc98a80450d15166e22a86ac8b2f1a7418489af0e622a422abc2831d79152e76f8f7c81b7481406d453d90a64eec46591b10aaa54d416095a08a1b) (ReplayFast.packedGroup 6 0xe6426140eb8d064d7a06bcd952b5a01e422d84028027004c06b80ea8473004c11c430d81ae0c321e4c013079119560098880878f035c1e3408581ae0212328c0d71e31171e06b85c6852b035c14a43fd81ae004c1fe440981ae102231cc0d72449108e06b842283fb004c0fe463580263322043c0d7010d05160098144856f004c15b45e38026178a314c0d70d19055606b81548c1f035caa2460381ae59b2151c0d7054514ae06b852a82c3035c0b0417181ae05c22f9c0d70ebd17b606b86f6802b035c00a450b81ae142a24bc013092d0a7e06b829e89ab035c26a45eb80261b822f0c0131701177606b8dd08093035c02445d58026215a2e6c0132015022606b80888b97035c36840e781ae039a270c0d709c1170e06b89e28297004c0a545bd80263caa06fc01301bd16ee0098de28b6b035c5eb40018026000222cc0d708b116be0098da68b5b004c6a0459781ae5bb22c8c0131325163606b868a8aeb004c349456981ae51e22afc0d727f51566009858c8aaf004c47141c18026070229ec01310c90f5e00983d68a47004c2da451b81ae29da282c0d7154d140606b8ab689af035c55444c981ae2a92253c0d71559128606b8ab0893f035c5334029802600a2247c0d7153d123606b8a8a890f035c54c448381ae2992225c0d71539111e06b8a8c8843035c55e440f81ae2a3a200c0d714d50ffe06b8aa087d3035c56543db81ae29ba1e6c0d714f50e3e06b8ad88703035c536437f81ae2a421b0c0d715a10d6e06b8aaa8637035c559430581ae2b1a17ec0d714fd0be606b8a7485cf035c53842b381ae29a2158c0d714f10a6e06b8ade850b035c531427181ae2a1a136c0d71571096e06b8adc84b3035c557424f81ae29ca11dc6c71256284a110c28f1d35086e6eb8651163d08667a68c36840f0a4c86241ef864a42420f3d5f5202106beb0185571de106b64e181b4831f08ec6b1400990ea00241f4418780262574b7f804682df18c406e41438d7604f2091cf4f01e3006cb7140b79096045450986c704e22eea046c20b28a900ae35f808d016e1484046828904a60b9435d8be3020a03c436a80b7011a260c73b82890912094c17286bb17c61f04009802b0c6a05d44ab8f090ed216b42dd85c509ae1dec1bf81ad150a3b12015c7630d76123434e81231d721ae4042802b008a32e41a441238f8217aa05bc08d1306094c35d8be30f82123403c80b70086255c04240b7811a1d0435d8be300f239dc24482530f8227e405b8031091a076c204408d8d7632ec172848d0912023428587c10e2620d2046c2e502460ebc1dc86bb17c61f04246884914ae02344de41238d762742082c57d020904662e58078820b1aec24687db0f12236c35f848108a21a3c4de8615020a002c172898305f9041635d869d0b8244a46a389b103c20a3c14894a681eb0e3c830905d081e3b42050d6670c1e10da005c48901ae002c050812308d203d460a835f17d239dc013859681eb0284129828905ca06bc09181750d76035c0ed96eb138e3952050c0d71ff613d404686bb01ea260c0c382e50142031c72a96ed090503d6005869d01ae03d40828a91003a304458189af06ba12845f480271809041607a80d71ff613d40828bb31502050c3db87650841041607a800b01ae04145618a6d0a7a0d7455d80271551041607a800b06aa2d441ae928f18f21fbc01382e510ba3304a0c8c4e81eb035c005808d0d7603d45368aeb16062d5c05a8119004e0eb459f87890d7e0e44082845519f9046627680c70d7e046207ac00b06ba03d401384ed18fe1c1c35f859081eb002c1b180f5198e05bc66240f580160d8c07a8c1702de305207ac0d700160d740c783630f9a041467a870701e904163e686bb075a26ec17285d519ce314c0828bb709c2257a0c7c4ed18fe05be35f8d9a8017002c091816f0016035c0c3c7cd2c4e170c285416f80161f34b1380d7130611a40c385c305ca5bb461284828017002c234800b01ae061c548816f0039061e063806f01431c1c3e680a082df002c38380c70f9a035c0b796ed00de028617286b50bba028472d837b146105be00580d71ff613d40468707018e3a1c17286bf016a5c04241400b8016035c0c38b5119da2b0c03d8bb3047e05bc3f9880928ca336c388808d0f9a304405a82e50d6a044435d8e871156075a0c3c25305120b940c78c108017035c0058bb7030e094c14482e5003a063e0d781e6830f035c540824702862bac3e194928017035c0c387cd0d7607bc0c7800b04c22aa2005c0d7011a07bc5368ac70a0e1eeca4988cd1012086401380db1576132429e8391040e002c4ab8ac08433035c80f861d15522afca668eef01de57720c7c18701ae063c27a8ffa831f061c0f780b504821f3435d818f00f62d54b7788cf0fea27ec1728b14831f0d5405a82410fc203cc67a87f5119e063c2cf41ef81ae2a444be8b03182a5bb43dd8220830f090406b825305120b9435f81871192233c8e087f5035e079c5488bdd019e03dc03984811816207c75c41e784a605d40ed806f138e5baa0d7c175059e0ac43cd418785ca061c12087cd0d764eec2cf8edb0f7633d40c7c9570999061e27a80792a3e076c541416fa3d6111a091c175024504d62408b44824702a46e340f58d7e1cf2075c57f25f621f40d740e999ea0be45ab400584a6))))) (q (q (q (ReplayFast.packedGroup 6 0xbde2e0800a8573033419b4263919e23cc3fa88cd10fe01fc312953b01e6106c24585e700721b0c3ff403d85ee0ae427a803d056e260c00083890f7e135c5cd8c7904c6255c63b403d857200ac15b83a305ee260c27a800107121d8c18f8ba3094231ac64f823f016a06ec03f862524d614d407987f30fde1fdc43f885d11ee106c245803d02760daa18fc98309ea0adc1c487bf063e0c6c17e85050f7a189412081bb0b4a576446488cf0f2a255c42e88f306d60964a9d82c125c50c7e4c184f5056e0e24123831f17322e9403f952f0c4a233cb6287f511e61e54079953b05821ffa18fc24709ea0adc1c48263016a0c7c46787f501e614842e3431f8f7e54bc2cf8c99062f15341f242f78572260c27a82b707122fa45f8848d003a172c120802b0746015c5f3952f0f7a18940dd88c9119e590cb62885d0fea23cc3ca836b01e6246ca9d42db820e10e43c54263816a098a15cc3ad056f274435d8422855b05d439142a98d7619c211dc31704750a2e28983c884ff010c31c4145818a0512076c79d01d908360a983ca839b054c91541cb8f5609fa0d0c153034103860708a2882f31aecb1740e181c200020b4d2b309a9057e2a6868882270b0408941558c4e11920a6c3092129050e19f82a881db1e9c17b40df8c0e28f205fc22f0bc101a636087a2802b1b340aa400182f20ed40b4801501be01a435d845702a201bc08380010a26145405f8af106c624a205fc44f087a114c24e828b039a0fe42dd84c480031aec08380bf02a2115c227843d08a605e41da80df00d23c2c076814309ba11dc1fc84c5076a01a426e84df002a1aecb178fe101be057c0a685bb077216f400081cb0419050e35d81071042050a145c5431cd105e61da80690a2605a400e824b0d76015c1da84f5002a01a432d8515051605e446788f307a61a9a145c6bb00ae30dc01184868497090411f8486841b19241dd811081db05fc11692f701da16ec9d1416988ae1cbc06f401581be0eb490c82290d761f1433c857d00d205a44da801507ee041a06fc0690d76001c05687c50a560fdc23b85ea80d301a40568453017e0ed4034820d029a057c0ac85250496037c90d8eb884971aec31740df8d76041c06f8588841b01a4125950504190846359869680d312f41458779042201a4156852508f60ada156c21100d202fc32a406984221aec236828b0ef21df433c86730afa1aec00a85d5002e04f47c8806885170a2c15683b485171a4c33c86730afa1aec2e6828b136a182400a42ad83d21492131c1bd0aa2368a12bc55125b5084600383ad0421092e35d813d04960544034424b8d7605c409e420d865e02b20eac11d0282052c125834281db08b497b8522815b001c0a180ad02a20b72056c007097a02b40a18d35104102b6076800708fe054405680bf087a1aec22984bd0c5e58bc0a180e50d3220843ef82e12952137c75582fb0696075450c40ed800e11fc0a880ad017e113c35d845308ae12f431780ed0be244a48978fd081db054435d80ed00d204f2076c6bb01da04f20a5c3bb04ad03b625e84df0d7603b4256800708f211dcb1794a908fe0544056843d08a6115c31782e12e0a052c755834b024207540e182631e85070e1dd8090829702fc35d84bd0c5e409c26a86031d960ae474b40ed800e0544227843d08a612f407681432e161f7a076c0ad000e11fc05f844f0d76114c22b84bd0c5e13d44108d3b0b821c242f88d75063e077c5d282fd172a3f444b58ba2815b001c23f80bf089e10f435d845308ae12f41f785250a561aec2298007097a13741fc84c50296070c0a880ac800f1aec003810681230b6433e4007897a16ac1fd86bb000e18a46f540078d76113c21e8457097a169c1fd8091024a3f849bf80ed12421814262809107f6115c076812507620dc400384bd089e124c10640ed8b7e04840764007897a1aec2d58629097a02441fd85ab0b52001c25e864d1d720d042bd40078d760494b1784bd0b560fec0488fe126fe001c0a8844f08ae16a46e58111221e0b6c04582ad0c9a05d4894879909a90fee35d91e1020d03b625e85a70b561aec0708fe11009024622786a301da12f42d4950f292210f422b845301210a7e0a8806e81231aec8f0812505023f8404840ed8d4603b425e86bb0abe113c31b820d8d7612f42af81670b52543c10680d50046135a106c4bd0b521aeca87855f0a22115c106962f07f605448978592841b1aec070829e81db1a8c09284bd0d4600c489386bb0b52115c22785110abe543c140862f2c5e0fec89480d5041a05442768031224e0a04097864b147a01bc1bf8c1516063034b3580ed267512f66ca83b487fb1aec7f043b580f202fe34d80bf0c9a0ed40a9825d00250ed635d8107017e1ac435786bb1fc2193422983b107764bc42f1844f076a12f47718dcb09ca0ff2358c64d08a6113caf3869a8d5f1aec0838143017e1de43be86730cf2208434c80650ba91a8e35d81068d37193427e40bf8c9a02fa349c2292431195e31095cc8bbb2554b25408f811e4aca2dbc54f25d9162635d899b0029029e05385dc89c3138460a457580fa5132180c1592dd5030e32b80c283ab40ac2db41a783aa482200cc2ff06020064a5d4047834e15d402343b7876e033c2c4468da0921162345cb570d0f01ec1984669855e1b5222dc49d13d2) (ReplayFast.packedGroup 6 0x38e0048039256610ec083972701c60f4c85e40e3887600e49598009020e06140468439087a57f421f80e300c64664021801106ee57d450a83091e96147c12a84bf0db603ea071c43b00724acc0048107030a023421c843d2bfa10fc1ee837700221d9c6ee400980724acc0c2808d087210f4afe843b087e1204004851707ba0ddc0088043034a02342408039007e10e421e95fd23320b7c03196df2566038c1c4828881c70f6443791a90d3a57d435c8f2d06121cec335863b0ec6531421b40d380b602341e8803901a6010c3b380b92079034e02d8093001202341e886bb2bfa0044364887501a6004401c92b3030a5b7c0468093007e016c071852929b617143089557086d038e3f68803128a160c97a4009811a0f4435d95fd00724acc0c2803f00c618548cc80430022038c132894503be1b24004816c81c7038c01c40bd890200e402d808d0212185405e80e380160b94a1e40bd8d761a7401f80bd292e038a084c08d007e016c04c808c81c7350c86140bda14a101c84940998d761a7435c949701c5024e01c86d300724acc0498039008202e404c81450356176c08381c50bd9026601c96df24f1024e01c95072565023601b805b832e00e201dc68f06e900de02c8039006e3d5c2ed8348806f00ec02c803903ae423c09d96bd015e00dc049809520220234165805b1235023604a901100c6075c847813d011a1a7405486c1005608a40f08235077a0c24150409580c60b4416794b912ea526a049c059069102360eb908f202218fc7ab803702765af409e869d0d820d24089834f03c2018ca1e88e1061208d419f914b06fa481c1dc838d20ed016e31f809305960a948a588e110761fac18480bd2d6e074c3b1839b20ee0ec41dd83b906e20dbc0a1857a8077016401c803b012a10fc7ab81d7211e411c046804300220c4c8e3882f0fd6016c1004095a022289c1a4408d88660d2201dc059208e00e409d96bd210a02547ab808d202202640fc803b03c5026604c80591eae00e40eb908f02765af4414882b229a04248d48455003a422ca44967683f309a418981e382060042084c059211a00e40eb908f027602a402b869f0d423d5c02081e30c7a0f14b5e8de72296235c13b83670d9e1b2c17790770b0a1fbc1d580f3091902360fc839508aa02341688348812b016401c81d7211e421431e83c5208e04ecb5e908d1bce00dc04a826b20220424414882f105645343f591a929622eac05e94b5238a19b40688749047e03dc350869f270a1fbc2c285ff0d96235a084d6bd06220422135c0590072075c84796bd04d618b48e3426b905220ac8a591a90545080621d908a83c717fc05c908283af04ec846845702a240447ab800103ae00740f18309097a124c2d3801103be422a0f1cf5703ae00742968829229a0004229843d211642140ef8645291a004484384ad1bb9075e0008895256504ee09d8457053d04ee8478925058a042683b82cf069103f632684bc81a704241ee40598072016425c803900b212ec1cc92b309660564b968ddd01ba0d143a080fc816f0c94008403980723b8489b813b0c2e3bc405b8e87006e196c06980391dc2113421c90e128e23b9209dcef1016e3a1c32d80d30bd200e477084bb09663bac8708ee708723b9431e948d2282458a069c0391dc2114471e40b780721144770409f859e3ae202dc1df006a034a01cc0391dde016c2b8800080b700e4777805b0612115c14f8dd880b7016c01c80ad1ddd016e7788eeb00723bbc00085950ec6016c743969310e223f4460855d21ce078c00881230dae3b3c193809788fe001a02dc03908ae3bba01cc3d100b6025c74380390bce196c71e826b035e4384b498e9d1bb221bc76783232352048c8b1836d24163b9202dc09f021601e201cc09f0cb610ec7728039040200fc7788a3b10d621d48a588311f66048cb568ebf03ae04ec13b8dd90ec60d9418483b0807310ec772863d013e02dc7788e871f4a21bc8d4833d1dce0254435914d084e14cca5888750fda00e42a6812f0cb638f4615946701a2016a05bc4b1013f0f4432d82bf058a075c09182cf0cb60afc71e81d7058a048c46d90d5013e01e40088ee10bce0f044de8eb11d7219bc7788617230621ac05b96bb29823b3a15fcef11dc2542400840979de20f2c75f8ee11d0e156c04982c10072179c32d8fa52336025c9ba886b10de06ec8a582bf1ce6033c02d43cb9d0e3afc31f82c11dc2460c579886b0d3a452c3208e7284d73b8474383cb0d3a09ac1f28ebf0c8239cc1fa883a87cb0b3c00d863684d70b1c1358ee10072179c88383d92bea21ac43a914b0fda073c75f82cf02460c8c77841cf858e39cc4cc81cf019e246411f93288797196c7438e3d1dc228ac75f8039059e048c1e591bb1de10f2e47488311f663bc21e4c9f909f909f68c381810e2209f41b886d9136626ac424427da30e060438881110ac609f41b795bc834f1ecc31181a70f2e1e54483872c834f1ecc35588f111de242447581a6876f101430486110e850ed627d819529de13621a5c62306875b14a9787970e650cde31087b90a120cdc47c89112cb24d7a19bc7f9101e11bc10f93c0863f17e46ef42b989f21bd4652821f042105962aa91f3119623ac8d888c910ba23543db83b32e4a451c0dd96db0e96568405887750d8e05941db82b90b15)) (q (ReplayFast.packedGroup 6 0xe246d58397043e2154b4f8c7f05d6009c659868716ae35fc67a83591c9500be06a87bd066228e42a896f1119a232c46788a923621fd460b80b525b646bc32185311b560e5c0978073005e032c0668c7f004e32cc3438b571afe484467a817714be33842c0849525c1073e3de96f1048e4d4206bc57f0d21002e00580d68357002c16d41a580161ea206ac00b01a9014e00580528333002c1e3404b8016012a047c00b011d060600582e882fb002c3d740878016021a02bc00b00ad0056005801482c3002c0b04171801605c20b4c00b0bd9051e00587fc8287002c2c9413d801605a206cc00b01b104ee00583d2826b002c813410f8016126a086c00b14a5042600582e2820f002c2af40ed8016041a073c00b0a35036e0058ba481a7002c63640c78016321a05ec00b16f102a6005831a814b002c59640a18016324204cc00b193d01ae005825a80d3002c6534067801632f201fc00b17a900de0058c98805b002c09e402b8ed601c2012cc3f17b20a6a00cc7c512ad005e160802c80171afc35a86c109020094005801705ca006403c84b906660cbc1cf83b90efe183c7494019802e25240ed80190039009600b89490016031c35d802503b626f43238e54804b002c00b81a5003a00644de82e504f201ac012819302b24842012c01d003226f400586472262005c18486bb0b82079c084863f028500660058017018e4acc0ac801905ca50f428b83dd03be19ea00cc0892dbe4acc240800b002e0694244856505ca0a2412984db287a039c3188d011265002e012800b0032533428a92b30072005c06386bb0b2e03bc71440198016006401581db007d00ae0058489034a036c18080168033002c01284b5003226f490d82f68033002c00b830900310096005801706120694244813501b6583c00cc07303b60094afa8036801700ac00b8949002e002c00c92b32dbe022401382e5051212041a380e7064e0f241018d008033002c00c81a5091201e428584b72dd5006600581810e2218ac27884a927fd002e005806705ca0062033c017004e031c35d800b034a076c2448a8300d2118424092b302ea285c04496df002e056403381d1086e131c68285c507c62e1428b4067802e0564033406983b64acc24480512626145c49987a51a0a12ac86540678d7617dc06386c108c210c429c85ae80334acc0ba8f391ee9002e00b800b09020c0c18480c70d761a7475c801922ea351c0f080ef1361006624481a5002e0bec033800b08723ae42408303002e0c240d28489018e1aec07780791caa553400e8219030a056431391230031019e494836306022bc2012c07303b6120405e843b01a5006606386bb0032446488f8f8f16be3f2a00cc69d03c21d7431e903a802f0b9400c802500ce0cfc1a08017021a0694244939d01321494ade8d9d00d1026600b84fc80cf006400b81a50912461c2854019802e4acc0d289790072171c00c8031002e12240d2897901b6009408684eb02fe019a00cc1a5002e4acc4bc8039004a043406386bb00320db47148596802f009408681a5018e1aec04c80a9014a1f34015825305ca0ec40cc82cf1a9645540ba80ed046a10d425c8ebb002e53141b780a1028e002a052c57f014902a6012810d01123a443e682e50f1d0266012810d0f9a00ac12982e500f210cc0cc8043079100fe039808d07a2031c35d848108c2034c0044025821a069424486bb0d3a1afc4de80732dbe02a40ed810f0d7224cc54194cd08ba023401f809927fa32e431d876307622944012410f8912069408686bf106a26f40ed810f0152124c33d83250305043e0b38bf1091a2fa420485030bf64c4c927893301921c2c9bf8d00821b043435f828909c504362408615021e002c35f810d089a04ec68680770e2d04362408615021e002c35a86c10d7e031c35d81cf06820cfc034817d03561184086864f2dbe022444b843682fb163c35d87890912031c7a1817d06f61f8c73689971a09073e893813b890218540d581ce821b031c35d869d22ea34ec4fb813b1a8e17c40868fb2839f043c00586bf034a122414482e5256604ec14a41ab834a122406386bb00a20a2417285c708520a52087c6bf05120694959897921ea043a0d2c6bf05ca1f1c38989bd0d7e4acc2908740828f031c35d869d22ea351c2e080f513620c2c0f040a581520292033c067028d050e063917500721fec35d869d0e760a4c861413b818e1aec70b4137819a03da063c6d3018d0416040807f0561031e0638104821f1aec01c886d0b2d041624489bd0d82043c08282e52c4e427c4cb824d1a9607fc09b95bd22aa142a089ca1900fe17ca087c48905ca116403c810b020a1aec2288455087e1afc24089bd0c2a45b413c80f90c265bac0058f0d0be22f146824109a11e3784afa40fb966201ec28040e3ab660b9a052cdc7159e0fba04ac43f0b35016e039805a80ef010c2194009807210ec21e843f08724accb6f8009021e01bc65b920b027a025416a94c705a64efc24283a107460e0c12981110b1a1adc04584e9264a05c450c8516801300e49598185011a10e421e95fd087610fc00480d501c6118c23f8471085601dc05283dd06ee00440a9808f1431029601c92b3030a023403180a500220ddca848f6680ef57f4046803f07b221d43f6886b229642fc7b08517212e01dc0e78a272035) (q (ReplayFast.packedGroup 6 0x482c4dc4163828a058c05780d1002a1ef40e38983077200042b692fb041205cc20e8a4b0cca00545988bc1019905ce2a284b308c1058e0a28983002a091ca0f83d5148e07843f787f70c3213d444888f725be1074aa591fd1f3a059a0a2c1c71306005412383b9018e01a406887b723ee0514057941f0fea233c2d284f503f9051600a898300d215b40e387b725f602945e080d4813300541238389013205144c1816301a6031c01b80690e9606fc06887b72846153c97388c90a620b049eb4163802a058c64585b71905058e341817311ee058c6fc8c9c82e700543de824711a21fdc44c85a50b4647ac6ef840d2b2d058e0688683002a1ef4123886311ee37e4a0586ab140231c4331865f076606fc3a692eb106e161c16086cb0bfa078418f86950b721c7426883390dfd051600a824701320ee41d880db173a2e845cc87bd0d0606fc3a683b3028a23dc2c386ab1f3a1bcc30c970102cd051606880db0f7a091c46887f70446169464991eb02c613d453e8ae481330e241d083a301b62e845e68ba880cb127c25784a680b7066406d8db9006d00565f8805b013212840328ca3002a05cc62381452db215bc5958ba3031a4a3a0b9c01500ca328c5f8809909421a14067892d24fa4e244768c6b174647046e681c523ba1e74650414582ce00545f8809900ca328c332805b09421b8c4a88e53165623b4129817510ba0ef43cf931324be0b5c16882eb011606e40a28c6b0f5a535c5d189db192d05161c99424802b2fc404c8065194619943da805b13ea00041c483bb002a059c0a281d3132e31ac1d9874b12a2188c7298b2b11de054c475877307e61b9436f96e30d0219fc4138f031f95051600a8bf1077202640328ca30cca1ed402d84a11746051411f89db2586291c64b8c47190a5314072808b0dc625440ba8b2a802b2fc404c80651946016c250801518d60e840a2818103b100565f8809900ca328c3328173002a1fdc47b953b18f105ce5f8809900ca328c93e8c4706ca0ec402d8173206a11220b9c4a10132016c5f88065194606040ec80af039900560f68bf10942026402d8065194649f4623818103b202bc1b283b107760ee40b98b2b0892090c649870723d603240068c850e8a1a640a59031084a08b400a81c082e700146e383ef02c205cc2b6904a83b303cc0c6c7f711ee0a44892406597e2128400089830f8a2e8c0a2823f031a0e2442781bb00ca00f403c884d0f0201cc2a692a480cb06344278bf10712128402d8983174608fc0a2809902ce1b8c4a883591656076403280f283b3188c3dc81bb0fe61fbc3f887f7121221748d888f725b207940ec8e53091604bc3cb83df13f208ec27a872a831b016c0f482b712a22caa0c0cc7900fe128202dc4a100b600e4032c07f18f1016e039808d07a2019402d818104fe0a042b7405b80ca07b402d406582ce019463c809909420cdc595406582ce026463c806509ea188403980010a2a323c4b1890f121a219c47984192592574c1f08c85188e1e2c07286991a020e1c5f88485196d01960b380dd08be322403282530105019663c804323320374039808d07a20194b71840a80b71d0402d80dd002200e40d9818d1655060663c81530f9600141298203076e0602101cc790942124c03f80388403141493e848c83ff0b7401641f980e6024a0f3c1970d7102f6311857680cf019c1ab80bc83c70ac41ab826c807f00fc05a806a83c301a42808ca3129e322a0efc3cd0cca039a0edc0cd0cca03520a2cfdb094103a603f8500819b002467787cf019a543c5ab40cd819a061427e836319ea002428e8cee819b1a1c11b80388013014c345805316ae0354198824701d213d4a9785dd119a087c40480090a1e31fa004c33101aa091c07484f52a5e233c3fa80f30bba087c0298b57119a20240ca80092ca62ee460b81df019903a60298b5701aa0cc412380e92a5e1774466821f101206540978331019e315412380d52a5e2334454821f00121f2c2ca89ff19c21cfc3798ca509b20f8424881ab098503a60298b570012105c52a405380121484004833101aa1654074807300a6190c4df80af18aa05140e6c249000a1f2c1db816113e5051619880e900e603540298643177202d460b405381d200242ca80010a9a051450c81cd0202014c1a2825d23fa43da0e6c25301d201040e681030361073611682270b1905162a6814513e503a6074854d0012165499f91f1143203b42158a350a910406017846081d30cc412380d523ae233c3fa88cb23624cfc0d98bb9025e46bc60b402f885603b2004c59519ea00240e684f514be03a48bd849d19d200bc5dc815313f1002667a8cb306b232cc67a833101aa091c0808623107e5b8c5ab834318aa13d452f81db00e615cc66b869901ca0784004847c83c30cc406a82470686297c0bb84f50b2a0004a4f80b90732055c22d8ce9005e035c5dc41db82ee0cc406a8e35177200bc67489e907c244c40ed96cf19ad076e16e83f902ee094c15a89150aad073619880d519ea091c1a5833101aa33d4b7787bd048e4d441af818918aa31fc5ab8c17039a03345dc815303af0eac19941cd84a6153419881d702a60eac10781cd001e02bc30641d78662091c2ca80d51772286405a81590106338415c83e102e1033619880b5005e33a406a87bd13b24b6c3218531119a) (ReplayFast.packedGroup 6 0x233c40487f50ca203cc0ca80af259902660048afd002a1234029803680fb002400a801d1fa215445f78001003101d603e8be880db0adc1d7801c80cb01d409b405d8c361a04a7b405b806e002400a834b091900de02b8009805a002400a80a9006e016c06380d100ca0174054406582ce17ec06a405b801202a401b801500b6059c02ec2b700d20d542b780da80b71c5400480a9006e005400080d5026a5b8c281807f026601c43f083e1015e066416482bd0f1606ac0b09511049a10b49f540538312059a004c037001200044e8400980b6014c00a87bd006e1404004814700ba019412480b501321404036964a816b140405782c90582083c938854d0ada31c48f98d6b193901960a385010f7a2cc499782c92566048a02ec501025e054c03e8b3080b7016c2a6803700021e2402980150a02033402e81670c42140c7eb405d80a6033401b800101d21894b6c801b25663c8202dc053002a00dc02d915b00ba0adc31280cc80bb005402d813522b5016e0298037002a140415b816709ae140c32b4053802a15e43b1803700a60bf426b805b093e017403280998a0607c2032c05b093e1994ae6862103e101762a689cb0619016e33287bd1c722592029c0090afe014c3328009002a1ef401b805b041e04bc0a9805d00ca0b0c9764065802a15d4acb405d802a00047c69597265e513202dc05301da118c3328015048e00040578451087e016c935959680b719943de8247094a456c88b85310c8643ec33f80cb23260faa029c0ed001200dc000842b00a6030412680be80a715b40e38173041d0026076801500122ea402d80530a9a00dc9788b9907262e6c312807106ea048a029cba90cca014a02dc0091752199400a805d00a72a8c8ad4009802a02d48e58009193a154432180fb01d2014a004c05b002a472c21580090a1a31c2004c015239602d43de824707224b6c004932f0eae0194a97806d919e1fd407480f280cb140c27b8167140e325202dc015239602d43de8c8b03c20344235941f26d2051a01bc015071201940e980370af2016c28083b125b615342a88c9d25e21ab4645841d0c01016e1dd800112ae016c1d18015006e1ef4032824107720e24000806d016a4b6c2a88c6903764cac62280e501321fc43fa91b1119e0794b25812f09ea1bac0b3850709f22ca4646825d2289026605a80f300fe31da036c3bb07720e24282825903761d34b7889c11192107442e934725d60ffc14c878b05ba37b413e921a80b700dc0328389002a016c0368683013209642a894f70c32188c0b3803d0e81026605a80d107aa084430c84f50e82175a036c35b04ae320a02dc0010776255a01bc01500ca09040e983bb071200040548199006e031c1aa941f00d21fc41d191b101a6016c18b92d8806f01940e98199015200541dd802d0d3201b403c8073006e0d5407980690fea194c4678753002a0904000833523a2125c0b380d92a8d00de036807900e601940e98199015200541208389006e06f42a892a480db01940e981990712005427a8099006e06f4695893700d9026601680a9002a10ac3c580d507c20d54099806d80d200f40b340658772019404c80db074200b407280c3038e15b4215930b01161e2c27391c3024e14f413a806d09f9030e01680990152005406d898300d20e241d080d300ca00dc2a781bf018613d42d088c910ba22cca1292eb25fa0bac14c841d05ba37b46da878a8187005404c80db130601a401b854f01520e84069874b0f6e051403280790d4a01cc0df802d0712168c29b87ff083a0f2414c8dec817f44f43d3856d038e4c2c21591f7039202fa04cc09901860bf44c18500819f05cc10440c3802a0e240a28099019e260c1d08c71019a030c27a84f70a0613f464a800502cd033e0a2838901322ea41d18b99002a2ea45cd80c309ea13dc2818079173e059c0cb8f728187098ca974099828a01941c480150ec61994973809925da15340618ba125e20ec2061c0150712026497681450cca1d8c03283b90186054c01680cf0a7a06c427a952f1c72565a067c0e50a9a071cadf8acf0115030e1d0801507120264976854d028a199497380650772058c067927d188a44f421581c701861e9c2a281c923ee41ac05fc0bf0ab211f2067c7bd164231040678bc118cd058e1d08015071202640a2866525ce01941dc80e502c631a4590913d2736071c0c481712302022c27e8167084a01b20b1c14501321d2c1c480150002171c95984fd09ea54bc46787ff0fea0a6407980af137102660a2801507121994973876300ca0ee400082fd04b20e840e382010a0a0ffc3a580e5261e153404c930b23ee16c427e8171144a58320a2c065002a0914123849f01520bf44c183a10a020804282866507fe039404c87d9123e23cca9d84d68133153418695bf00f72b3c824406587760e2400a807b01520d6c17e87bd0d06260c1d085010a0a37e41d9874b11ee23b4477817b0b0a234442e88eb0a9a0c3437989e1038e0264a978213048a509424f806505d6497c37e84c881331bcc27a87190e7e059a03dc015048e026403d80db173a1a0c0a2854d0ad612945d44145802a036c1dd800112ae2ea41d8866509961ab203dc015048e0ee41c4800113060e840a2816319164bb4332854d00f602bc9358c7280f7071c8fb92fb04122c942d8817300f6)))) (q (q (ReplayFast.packedGroup 6 0x14e0fb856880970cbc0188004807b01e403185d8806f00d4102800508a200a400c8ec5006100d600a80298216040c03c40198032042c009c02d002611541054013805203c4009801908b2026c01a809508aa115c23f80371a0a0bea01bc03701f2389201bcb690226439201ac019006a116430a921501363ae201ac0350052478407640358d3203941c3402980320e8404d83a1073e001401685b5077600c4048802904420042014c325035d006600c81c5013a49e403c401980f20064014824d041a04fa014c01900f204641ca8253079e0e1200cc68f00f1005668683330009004e092800117c5003602b8c3f031230e2005c48300160a14006824f037a039c009800105f2170c3de85512de215e446488cb079a21748d8857d170610043a6839125b20dac05782990575004e09283cd03be039c3da800b050a0e74006824f0aa64ee448f88f322ba394c158400d81ce003423f83db22ba0ac41c0963b01c5003600683cd01ce002c14285c305f2000419a82b100260f6c34195d50701004e00683cd0ace000419a842b297e546427e400d8906002c14282f90af2039a005c00b13060f32005c019001a0e0417c800b000a039c4788909002a0ac437385030c42332c3c98012802b23dc44c88d1002a085c126800d0702039c17c87bd000200a42ce854d0a9e093c0e3828b05ce4b4c1ed80bf085603040674029802a084c006838105f213d42cc84f705ce250c38288ed10ba23dc441824d001600142bf828b049e4a74248917b09de0acc116817f05da47dc2008029018233e200ac00d07020be401a850309ee0ac4173801911ee2344a118014806b003417c90b5119e23cc00cc7630702039c24181df2a750056145824e801b002c0028125079a457415886e7001a039c1c086210027446c241400d824a0f343a38749049e44f41ed80e71c8239ec17382b12c760e02005c6670906077c1e683ab049a478400082f902ba15fc52083a5038e1004a08824e80131b9c0d34005801600143e7800908fe543c2b880c701aa02946ee851109fe0282005c0050ae2377428887cf2a1e11fc09280ad001645740b386232dc64acc2e38f210cca050a005c005024a01a48ae81670f9e00240058895033a2cc42208c94801700240028125175208fc8ae816700d21ee423f8c8b11460332004c00522ba059c00281250a0202a431196e300120bf444a849f091a254433280ad2185002600280090a9a37740b380a9024a14043da851f0a22127c26b8155094d00260b380a90c46003400281250a021ed424680090cca449424f88ef12a223ac005877709ea1e4c3ca82cc801b00141c491e08013001409285010152123433287cf0f6a135c310912511de23ac9dc8b0904b1001601b8009002a12340028afd00a600240028afd002a123401b801323e6233c3fa87bd001a007400c865101e6077403a4019807a00245fb8019001a007438a800515fa00542468037002647cc46591b111922174123899f00962fbc02a8be7228e174c08a96db006a059202ac0090aca001457e848d006e005452892f10d5a2fb45f5841d09f60a5a025c65d0cc247cc46588eb2362232445988912ba236e43a495c325fe00d409880b123f60fc436288fb229a227446b87d1295e12641f68dde807b0024006801d002a123401b801323e6232c8d888c91166000419a82b7007a2fbc5f183892ba22f9c097955f0afa124426040198012003400e87cb000a2bf400a848d006e004c8f988cf11e61fd446688a91012091c4cf87bd0ca21aa4353854b00ca324c07987970d0219fc30c861f043e032c059964f076a2fb2006c7cb0012001457e8015091a00dc00991f3119e23cc3fa87bd03a601b432880f3001a1a9c30c88bb2c9e434430e8bec801b0024246800515fa00dc00a801323e6233c3fa8c9301962fdc466887f0cc205b45f497110c4a106a002c009001a1484002823900390016004848d002a0034b6c838904a6012c29080050f9600dc00991f3119e1fd412387bd00f201cc07b80c9043a1cfc3c88701025e3a12006c009000200345f780190012017400e816700b60054246803717d2188428196470bca004c8f988cf11e603ac5f5800d17de267c5fb86df0ed61594978842b00aa0ec486b405d80ba00240b38037002a123400991f3119e23cc5f480eb17d603940068bef04a6071c29e808a80bb002400a848d006e004c8f982470f7a4d445ed400d802a00242468037001a007402e81cf17b501760b3800d0012007400a848d006e004c8f988cf11e6232445986231f3a122c5f5829d083a1e2c1f0813317d1016e00a8009091a00dc0098f8280ab197402e87bd104a223402a93d30a62032ca574055a3e6233c4798f9d290d00360b380150012123401b801323e6233c47988cb11d62324459885d13062fdc3a48771001a0e241d091fb17ce1b7c98b92eb17d24d7cae9868110790036004898317ee1d240a9816704a600542468037002647cc46882470f7a020c6e68bed04621e7c37a805517b6016c22e800d2dd6234cab54013801201f400989831485004e009809900fa00242468037002a273419d8369015e08c410880c900f5004e04c807d03a6002403696d90a42290ca628012813301f412681d30a9a0054004848d048e00dc57e809900da290c0e3828b17da13ec0b5964b119a) (q (ReplayFast.packedGroup 6 0x44046809302723d8a03dc05707ce091c20780050f0e111c156903703863432035c15300e614f4908406780d6019a03ac07f0102002a035c023005a43e40c9850b299a0eacadc871104e60304062890280cf4acc011859700710156016805509ea008c4be805702761cd461b844b04a605dc3de807f022e307c0729145156a007400786310362019c00294c5025e30fc0958c3080ab00b40118057004601d43128023186e112c3de95d92a5e01ac03f88a30f2a233446488cf07c2177460f887f11661fd4479878b02e2032c20d80552a76107461885e7053a05b203acc37048e112a019c4d3006501be60187fa801b2c44006848e80db0004012406b80fe4fb2032c3e102c1015603f80f280a700042b281008083246c8174035847e08f40054023805a007e00d80410c4e1c54b718019006a0eec1dc802300a600a474082d3023a015495996df07ae007c44a837303a2158499240558036010431387152dc6014c014807900323a0401184b7095a3aec1df84ce80a7008c01a83b90776006c38a96e3000e014c2698005073e3ae400d80410c4e1c54b71801925665b7c3478a491d0219d400f92c080a700d400d80410c4e1c54b718019000e100c3478eb88047001c02e805300361c54b71802280a700d403c868f0036010431380190e2a5b8c2018f870e4e001c0c1403580361c54b7191e100ca008c01a404180361c54b7180070082076c092806b09c5010600d87152dc6035400c80070c460aac8614035801e13f2011c01f000e3ae200fc76705a60f8c1168225003e001c0298251069a1e7c1de401f80464acc0a9824907760eac002801f0061008e01a93bf05aa0b4c9598089077634042f7837303a259c40b840218b8234ec18780f480370104010802900461f2c02a801900363cfc036806f13fe244c76b84132d3626e2037c06d0036010401080290046457402a8019032e251c22280ec80db015401080290082006c00c8f3f00461f2c39e828d1d025bfc2e8401b8046006c3a087cb00321cf43808703008217dc919802100523aea00dc041004200a400d80230f9600640cb80790e6e3efc0559110808300840118443068a4412010c02100360ee401187cb0082012c00f836d055e09ec749876d017640d2020c0410045009634880ec804301b400d839f077200840038075004a5334279802322ba03b40038168804b006c025806d073e00841dc8025046601ba012c0230042006c036812d09861cdc02583b90f964574003832d004901d600d804b004601b41cf83b90042001c116822f134201be087830680db008c00d83b90f960014018801f0083001c8ae802583fe03b2010c01b0772008c3e5915d0032266c69981f30e7a22ec38087030bee012c2d6893514c203b4023842d01ca19640cf801e8037006c00a8043003600640128e6d004200d4003802300b607ac01f80191cda43241ba800704a200542fb8b2f096e284423087cb05e900d605180a680430084011402580360dd40118041087e00948ae96d92dee021a012c01b004615bc04d401b806a008c012806d003601ba012c055003210a4011801b036a1054012806f88860052036c0190852008c02a818b082a006c0da4065800e017202dc4b9002900fe19591270009009600c8f69058e433a011c019000e00b4012824d004600fc0a982f1166e03b41538399293e035a01fc055004604140324023804a260cb7180550f9e2254b1381052566001401c802306ba05f2012d6e3000e00fc0928024807f00b4b718055000e016c03f806500d6009675c96e30032001cb6f86b924f20f7401f8665004901ae12996e30032001c3e28e7703d20e8c75c808f0d1e5b7c04486d50cd24efc15680ed05aa19d48a282a70bde0972033c083011e26da032d6e30032001c959850b0072008ca66897900ce199465d8b3c80b75b8c02a8007071e01ac138862500b60414959850b1dda53340f1405b80d615e414d8241005a0154312800704a607a41c483a3084206ec02d952f2bb223243ca868310ba1d3c1f4405b89ea13dc03c8361011e020a02ac05522ba049402d405580aa01944c181db00321f2cb2980050ade265c03692b301121a9423482ff031d01b64c1806c80cb015403782b7075a00645f1807500f20ee43e5802d000e01ec032804b003e0172032c2b7075a001400c8be3005212dc2978dcf042a1724032407b856e0eb400c8be31a3201d69598089011e11a417f804a80df006400381db03ce01b60ed8019000e5832034c18701d9019608d8e2880c7134c05b90c680ab0154003872880bb0b74076405580b601542a6805d000e00b41d792b301c20bcc4da875104550176b71805b00aa001c27084cd0a3249e41ee405b8032001c0ed96e30d71015667696e3060a0354003898309c257fc32140238032001c77b401980024574000812502f2496c00380fd1d71001e02d8055097a147c02a844f00b6049402a801902f2017407e91e108fe001c1d5861522ba496c897806f01aa066c27083630046002a026c2730096072c1e18d39022217d4324804d0b2101760a880558212015202dc1090002015600c8e2905220a3c74081971371014e194826f0009012608385130fbd006601681090052006416c82d7002a0eec1dc804b0396044409480910efe0cfc1e181f50df2014c024853f09b5) (ReplayFast.packedGroup 6 0x5c00e8005059e0b5c16c81cb02523a4c088833f07861be42b481f709b62dbc262400b802a008400680230016043c01687390e6e45741dc80130436017416b96d5213100360118dd90006185c2698415001900860018017000a002400e82cf2dc2182c005810f005a2e141cf83b9075a0b64183841f078647942a08048803b000c79e87d30e19005e26980b72e25005600180150612185c26980210022018c19281ef1ece0b1c00b81b3005e104c01a8b02802f37fc00880030526580c10382cf2dc6408400b80750752427200ac003002a06cc27e4015800a000c00a8001024a0aa41fe8179005a3ae404f8b8505b20e7c1dc83bb009a3a4a00ac023036e415c414882f1056452c43991a91476003e007828f0fa63d5c84782cf05464042007c00300723a2c783828305463ad41678ec2801301bc001c00904ce0c2400a92b3001e0a1c148800300220c947f892b300120c24130800f004e022400e87e92441009e234813a803b4acc00a80090612099c0078287052200c4001c073011a18640c2812f008606a403b8053233202e481e8fe30006013c06a886b0c4621dc1d388df0b2a118c076400f81125b7c00483092566094c00e81a907ae01dc007822f01fe56340cb811b20a20c54862401d801200740088325032e431200ec4d30013065c004801d000a009c1dd8007256600f401d81a308cd00f6003803d0077002cafa4009804e00b4165801d059e03f400a800900e6023414881970081009e00e92b3000a0054039803b011a0a440134041a1fe01047bc4027adb2002c8f080071cee094c07e96e3182a03341bf8631182201c487f876f004d00ee95996d90016015c00ed2b301fa0054004801d2db2002c0cb80550691007607e8015001200740cb86b907ba0eec01682c7059657d448d800b008e5b7c8ae85f705aa0b4c0348fbe803b00ec00ad2b3001201cc1e8802b089e011400a8253003a00141d5839f011a0a4414180510d720f7401691c7059620a448d914d008e482c7ff8bab0a4e021200ec07300a200ac1e8808d063a060a00ac051089e00ac9598009035a5b64005802d003a00540f48c16803b01148cc805f04a60b843d083bc802b5b64005801d02a6005200ec04504a616340a78b77003a0de41cd832b0009015e00395f480ab06b4afa403b832e0d22004c1f900760a44469805f0bb60184346807106324acc01196d923c2114400495f50691014e06e801b0021011e4c0829105063f4a015c345005601e201ac191094500be26980dc805702ecb714027819a0354311915b0056591a010c0970001006e00d81a10352054c00284b9096e147c0a4815700a601b40008ebb01da10bc23a8d13004e074400389871a0a097c1b78f42803712e402a802f09ea12b425b851d0a2634cc0009649006a08bc2a382290e2a006c6998005025e1f2c45d873d077a34543808281284e008460b8c1116062fec60783530a9e4a0201ac0550a3a000425b802f1a66592425687150036001401a87cb11761cf438080470282057c12f404780aa1f2c01788bb133605340024035895a00bc02a8d3302b61474000899b0a2612e42fb805703f6047c3e580350e7a29841a88703008e03b202bc56f00ab00bc011813c805f0694078802f005900d61dd858f03a900be25b8029000212e495980052dc6007c39b859701be04840a5846108e603b2013c1490c69003633b801080170034a8380230b2e008c006800b00ae04942258b0f187e090c3da88a308fe307a005c00d23c20034013802f06c6002c01183ab00ae00743dc803508fe228c582402fa56600e2013d2b3004e01d401c4027804643e2006c05500ce0024006802300ae007412590f907ce01ec19b8b0a801b5b8c02a862700124acc01780670002008c7768cbb021a25f400e800d0a16064c013918705d60d8c1258b0b1602474c2d2402f80ea002603280550c4e5b8c011807d00e60024038808d001e06a488a8010801301f4b6f806500ce015431396e300460e241dd927900ae00b400e824b07ce03b434c8009000a00bc035400980e602341e896e301120c240048987011e1c7c81b40098046015c61c800900a6341203ec06500ce015431396e300463bb403f807b80ae007412583e7090d01ae129816e80cb01541af800502b201541af80051cee01acb75805506b2019c31396e3004600b400e844717fa177c03f81330aaa019478d406b80aa01ac0d4807704a65b8c011835f200218c4002406b80e6094c03380550c4e008c1af80051cee1bc403d89f90c6201aa03dd6e300aa189c033835f000a1bc473b802309ea00bc038802d00f642b2017c4f5000a39dc04496df00e6189c0008023077649e402b802d003a092c03d84870ae6306c07286991a02136c1c5802f0bde0e6429d407b803a092c02b810d00e63b6c9f688cd07c221fcaa783d102e20584a02905e80d70d6400a838900ae00b400e844717fa2fe42ef89a500d60b2c3f096c52b421d2c72c86610dbe18ca035c057088e591c5fe406780aa019c03596e3010201ec0118627000201f40028057130602f461c407d82a606140e9807c8103008c03381532dc60154035807b06be0d640028bfd2c4e0eac7e381750f3e0d342ed956a80f7054c000807b06be075c002407b82a60bc40168023030a074c3138039011201ec03ec3092186))) (q (ReplayFast.packedGroup 3 0xac0018eb9033603bc006400b8612001c0158003089e00b4165845100160b3c0cd800d8022003402c401180060a441478ecb12363c82006c00303360a4c861891b2039002e0018eb8800f001c00580f0800f002c0068019000e000c712400d8016000c03c801100360032008c00b005a0c248f080012bfa000c03c8333005212dc8ba8269105e1fac0048eb91e9e0bec0cd82d10b6657d401289b0801b000c0028f2f00220c847a7400b80160c9c00d800300f1002e00588190029002e00a8457002a002c006802d003e1154afa802d003e004c1dd80030612185c01b83b10b2e5bac2e7400d802a004c1dd83b9005a) (q (ReplayFast.packedGroup 2 0x16001844f0012000c000801922ba00ea001c007007e001c00180290095000e005800300f200b48ba80050612007c007400b800601e4228800d000b001400d800a801f06dc13488291056452c8d48dd9001d002e01880078016001400380030066006c03c400b8016001c001805b00f1003601682cb0612) (ReplayFast.packedGroup 0 0x600040928007000a1044b5540078006000409283090159)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36879 : (runProg 6 (evenMask 217) (s36879,get4 s36879 0) p36879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h20 h82 h84 h86 h88 h92 h96 h100 h102 h104 h106 h122
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s36879 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3418,Z7389,(R u1 Z3 1)⟩,⟨Z715,Z4419,Z715,Z715⟩,⟨(R Z1815 u100 100),(R Z5350 u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2598 49),(R (R Z6491 u92 92) u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u20 Z161 20),Z3656,(R (R Z7642 u92 92) u122 122),(R u20 Z161 20)⟩,⟨Z969,(R Z4758 u100 100),Z969,Z969⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5560,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z2811 63),Z6713,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3854,(R Z7767 u122 122),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1283,(R Z4940 u86 86),Z1283,Z1283⟩,⟨Z2252,Z5834,Z2252,Z2252⟩,⟨(R u127 Z3045 127),Z6843,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4138,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1495 u95 95),(R Z5075 u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u102 Z2394 102),Z6095,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R Z3224 u122 122),Z7007,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3463,(R (R Z7433 u92 92) u122 122),(R u65 Z29 65)⟩,⟨(R u15 Z736 15),Z4502,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1892 u38 38),(R Z5396 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2664,Z6560,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z227 65),Z3703,(R Z7662 u92 92),(R u65 Z227 65)⟩,⟨Z1038,Z4799,Z1038,Z1038⟩,⟨(R u106 Z2115 106),Z5582,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2870,Z6737,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z440 65),Z3878,(R Z7850 u122 122),(R u65 Z440 65)⟩,⟨(R u18 Z1305 18),Z4967,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u106 Z2284 106),Z5868,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3084,Z6881,Z3084,Z3084⟩⟩,⟨⟨Z595,(R Z4260 u86 86),Z595,Z595⟩,⟨(R u96 Z1529 96),Z5110,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2477,Z6156,Z2477,Z2477⟩,⟨(R u127 Z3250 127),Z7096,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3538,Z7484,(R u65 Z62 65)⟩,⟨(R u15 Z762 15),Z4646,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1955 102),Z5419,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2712 49),Z6608,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3746,(R (R Z7684 u92 92) u122 122),(R u102 Z282 102)⟩,⟨Z1086,(R Z4863 u100 100),Z1086,Z1086⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z5668 u100 100),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6782,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R Z484 u42 42),Z4000,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1382,Z4994,Z1382,Z1382⟩,⟨Z2341,Z5992,Z2341,Z2341⟩,⟨(R (R Z3121 u92 92) u122 122),Z6937,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4300 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5178,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2528 113),(R Z6304 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3292 127),Z7128,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3593,Z7594,(R u65 Z116 65)⟩,⟨(R u20 (R u18 Z875 18) 20),Z4732,(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨(R u102 Z1975 102),Z5517,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2764,(R Z6672 u122 122),Z2764,Z2764⟩⟩,⟨⟨(R u79 Z343 79),Z3810,(R Z7726 u122 122),(R u79 Z343 79)⟩,⟨(R Z1181 u95 95),(R Z4905 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2224,(R Z5778 u100 100),Z2224,Z2224⟩,⟨Z2969,(R Z6819 u92 92),Z2969,Z2969⟩⟩,⟨⟨Z506,Z4062,Z506,Z506⟩,⟨Z1410,Z5042,Z1410,Z1410⟩,⟨(R u102 Z2376 102),Z6051,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3175,(R Z6978 u92 92),Z3175,Z3175⟩⟩,⟨⟨Z690,Z4354,Z690,Z690⟩,⟨Z1765,(R Z5323 u86 86),Z1765,Z1765⟩,⟨(R u49 Z2544 49),Z6444,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,(R Z7333 u92 92),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3434,(R Z7411 u92 92),(R u1 Z12 1)⟩,⟨Z719,Z4448,Z719,Z719⟩,⟨Z1822,(R Z5360 u86 86),Z1822,Z1822⟩,⟨(R u113 Z2623 113),Z6520,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3665,(R Z7647 u92 92),(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z978 20),Z4767,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5564,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u63 Z2826 63),Z6720,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u88 Z393 88),Z3860,Z7789,(R u88 Z393 88)⟩,⟨Z1288,(R Z4947 u86 86),Z1288,Z1288⟩,⟨Z2262,Z5856,Z2262,Z2262⟩,⟨(R u127 Z3056 127),(R Z6847 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z569,Z4160,Z569,Z569⟩,⟨Z1500,(R Z5082 u86 86),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6108,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3228 u122 122),Z7029,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,Z7442,(R u65 Z34 65)⟩,⟨(R u79 Z744 79),Z4512,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1897,(R Z5406 u86 86),Z1897,Z1897⟩,⟨Z2668,(R Z6568 u122 122),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z238 65),Z3719,(R (R Z7666 u92 92) u122 122),(R u65 Z238 65)⟩,⟨(R Z1049 u17 17),(R Z4816 u100 100),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R u106 Z2163 106),Z5586,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6745,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z449 65),Z3883,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1335 u82 82) u92 92),Z4974,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2300,Z5872,Z2300,Z2300⟩,⟨Z3091,Z6891,Z3091,Z3091⟩⟩,⟨⟨Z606,(R Z4266 u86 86),Z606,Z606⟩,⟨Z1536,Z5114,Z1536,Z1536⟩,⟨(R u104 Z2497 104),(R Z6168 u122 122),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3255 127),(R Z7106 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3543,(R Z7569 u92 92),(R u65 Z68 65)⟩,⟨(R u79 Z785 79),Z4688,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1959 102),Z5428,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2731 113),Z6619,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z300,Z3758,Z7688,Z300⟩,⟨Z1096,(R Z4867 u100 100),Z1096,Z1096⟩,⟨Z2189,Z5696,Z2189,Z2189⟩,⟨(R u49 Z2926 49),Z6789,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4012 u100 100),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5000,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2345,Z6012,Z2345,Z2345⟩,⟨(R u63 Z3127 63),Z6944,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4306 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5182,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2532 113),Z6335,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3296 127),Z7165,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,Z7602,(R u65 Z127 65)⟩,⟨(R u18 (R Z889 u17 17) 18),Z4738,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1993,Z5527,Z1993,Z1993⟩,⟨(R Z2776 u38 38),Z6684,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z353,Z3817,Z7730,Z353⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4909,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2235,(R Z5782 u100 100),Z2235,Z2235⟩,⟨(R Z2986 u42 42),(R Z6824 u92 92),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z518 15),Z4092,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1470,Z5046,Z1470,Z1470⟩,⟨(R u106 Z2381 106),Z6063,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3194,Z6982,Z3194,Z3194⟩⟩,⟨⟨Z694,Z4366,Z694,Z694⟩,⟨Z1782,(R (R Z5330 u86 86) u100 100),Z1782,Z1782⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6455 u92 92),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3376,(R Z7338 u92 92),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R Z7424 u92 92),(R u65 Z21 65)⟩,⟨Z723,Z4460,Z723,Z723⟩,⟨Z1832,(R (R Z5378 u86 86) u100 100),Z1832,Z1832⟩,⟨(R u113 Z2634 113),Z6539,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z194,Z3680,(R (R Z7651 u92 92) u122 122),Z194⟩,⟨(R u20 (R u18 Z985 18) 20),(R (R Z4789 u86 86) u100 100),(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z2083,Z5574,Z2083,Z2083⟩,⟨(R u127 Z2841 127),Z6725,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z406,Z3864,Z7794,Z406⟩,⟨(R u18 Z1293 18),(R Z4951 u86 86),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u106 Z2269 106),Z5860,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u127 Z3063 127),Z6870,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z585,Z4176,Z585,Z585⟩,⟨Z1508,(R Z5086 u86 86),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6131,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3234 63),(R Z7036 u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3496,Z7451,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u79 Z750 79),(R Z4576 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1905 102),(R Z5410 u86 86),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2695 u84 84),Z6584,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z249,Z3729,(R Z7676 u92 92),Z249⟩,⟨(R Z1071 u86 86),Z4822,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2169 106),(R Z5615 u100 100),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u88 Z2889 88),(R Z6767 u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z460,Z3915,Z460,Z460⟩,⟨(R (R Z1339 u82 82) u122 122),Z4978,(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,⟨Z2304,Z5934,Z2304,Z2304⟩,⟨Z3095,(R Z6920 u92 92),Z3095,Z3095⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4276 u86 86) u100 100),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1551 u86 86),(R Z5152 u100 100),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2511 49),Z6260,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3264,(R Z7110 u92 92),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3561,(R Z7575 u92 92),(R u1 Z90 1)⟩,⟨(R u79 Z789 79),Z4704,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5470 u100 100),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2739 113),(R Z6627 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3762,Z7700,(R u15 Z309 15)⟩,⟨(R u88 Z1156 88),Z4892,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2197,(R Z5764 u100 100),Z2197,Z2197⟩,⟨(R u49 Z2932 49),Z6808,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z497,Z4036,Z497,Z497⟩,⟨(R u20 Z1396 20),(R Z5017 u100 100),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2352,Z6024,Z2352,Z2352⟩,⟨(R u127 Z3152 127),Z6965,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z669,Z4314,Z669,Z669⟩,⟨Z1712,Z5187,Z1712,Z1712⟩,⟨(R u113 Z2536 113),(R Z6404 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,Z7296,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z139,Z3637,(R Z7622 u122 122),Z139⟩,⟨(R u20 Z926 20),Z4745,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 Z2004 104),Z5531,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2781,Z6695,Z2781,Z2781⟩⟩,⟨⟨(R Z375 u40 40),Z3828,(R Z7740 u122 122),(R Z375 u40 40)⟩,⟨Z1247,Z4916,Z1247,Z1247⟩,⟨Z2240,(R Z5786 u100 100),Z2240,Z2240⟩,⟨(R Z2991 u42 42),(R (R Z6828 u92 92) u122 122),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z539 79),Z4112,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1480,Z5050,Z1480,Z1480⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6072,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3198,Z6990,Z3198,Z3198⟩⟩,⟨⟨Z702,Z4404,Z702,Z702⟩,⟨Z1788,(R Z5336 u86 86),Z1788,Z1788⟩,⟨(R u113 Z2568 113),(R Z6464 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3393,(R (R Z7342 u92 92) u122 122),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R Z7429 u92 92),(R u65 Z25 65)⟩,⟨(R u15 Z729 15),Z4492,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1843 u40 40),(R Z5392 u86 86),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2647,Z6552,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z213 1),Z3686,(R Z7657 u92 92),(R u1 Z213 1)⟩,⟨Z1023,(R Z4795 u86 86),Z1023,Z1023⟩,⟨(R Z2107 u42 42),Z5578,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z2852 127),Z6729,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3874,Z7815,(R u1 Z423 1)⟩,⟨(R u18 Z1299 18),Z4962,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2275,Z5864,Z2275,Z2275⟩,⟨Z3074,(R Z6877 u122 122),Z3074,Z3074⟩⟩,⟨⟨Z589,Z4186,Z589,Z589⟩,⟨Z1518,Z5103,Z1518,Z1518⟩,⟨Z2467,Z6140,Z2467,Z2467⟩,⟨(R u63 Z3245 63),Z7069,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,(R Z7460 u122 122),(R u1 Z42 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R Z4587 u100 100),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5414 u86 86),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6596,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R Z270 u38 38),Z3739,(R Z7680 u92 92),(R Z270 u38 38)⟩,⟨(R u18 Z1082 18),Z4836,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u106 Z2177 106),Z5648,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u88 Z2898 88),Z6776,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z480,(R Z3986 u86 86),Z480,Z480⟩,⟨Z1357,Z4988,Z1357,Z1357⟩,⟨Z2329,Z5968,Z2329,Z2329⟩,⟨Z3114,(R Z6931 u122 122),Z3114,Z3114⟩⟩,⟨⟨Z618,(R Z4292 u86 86),Z618,Z618⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5156 u100 100),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6280,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3269 63),(R Z7116 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3578,Z7586,(R u1 Z101 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4718,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u102 Z1967 102),Z5497,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2750,Z6660,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z328 79),Z3771,Z7709,(R u79 Z328 79)⟩,⟨(R u88 Z1162 88),Z4899,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2212,(R Z5774 u100 100),Z2212,Z2212⟩,⟨(R u113 Z2956 113),Z6815,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u106 Z501 106),Z4048,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u20 Z1403 20),Z5032,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6032,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3163 127),(R Z6973 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z682,Z4338,Z682,Z682⟩,⟨(R Z1736 u42 42),Z5192,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2540 113),Z6432,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3323,Z7321,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3644,(R Z7638 u92 92),(R u20 Z155 20)⟩,⟨(R Z964 u84 84),Z4749,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2010 104),(R Z5547 u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u102 Z2796 102),(R Z6707 u122 122),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3832,Z7763,(R (R Z379 u24 24) u40 40)⟩,⟨Z1262,Z4920,Z1262,Z1262⟩,⟨Z2248,Z5826,Z2248,Z2248⟩,⟨(R u63 Z3030 63),Z6835,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4128 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1490,Z5054,Z1490,Z1490⟩,⟨(R u102 Z2389 102),Z6084,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3212,Z6998,Z3212,Z3212⟩⟩,⟨⟨Z708,Z4412,Z708,Z708⟩,⟨Z1809,(R Z5340 u86 86),Z1809,Z1809⟩,⟨Z2594,(R Z6484 u92 92),Z2594,Z2594⟩,⟨Z3399,Z7353,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3420,Z7392,(R u1 Z4 1)⟩,⟨Z716,Z4420,Z716,Z716⟩,⟨Z1817,(R Z5351 u86 86),Z1817,Z1817⟩,⟨(R u49 Z2610 49),(R (R Z6492 u92 92) u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z163,Z3658,(R Z7643 u92 92),Z163⟩,⟨(R u20 (R u18 Z972 18) 20),Z4763,(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5561,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z2814 63),Z6715,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z390,Z3855,(R Z7768 u122 122),Z390⟩,⟨Z1285,(R (R Z4942 u86 86) u100 100),Z1285,Z1285⟩,⟨Z2259,Z5835,Z2259,Z2259⟩,⟨(R u127 Z3049 127),Z6844,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z562,Z4140,Z562,Z562⟩,⟨(R Z1496 u95 95),(R Z5076 u86 86),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2401,Z6096,Z2401,Z2401⟩,⟨(R Z3225 u122 122),(R Z7008 u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3464,Z7439,(R u65 Z30 65)⟩,⟨(R u15 Z741 15),Z4504,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1893 u38 38),(R Z5403 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u20 Z2665 20),Z6563,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3704,(R Z7663 u92 92),(R u65 Z232 65)⟩,⟨(R Z1044 u17 17),Z4807,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R u106 Z2116 106),Z5583,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2880 u40 40),Z6738,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z441 65),Z3879,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u18 Z1306 18),(R Z4969 u100 100),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2287,Z5869,Z2287,Z2287⟩,⟨Z3085,(R Z6882 u122 122),Z3085,Z3085⟩⟩,⟨⟨Z600,(R Z4262 u86 86),Z600,Z600⟩,⟨(R u96 Z1530 96),Z5111,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2478 u40 40),Z6160,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3251 127),Z7097,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3539,Z7486,(R u65 Z63 65)⟩,⟨(R u15 Z763 15),Z4648,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1956 102),(R Z5421 u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2717 49),Z6611,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3747,(R Z7685 u92 92),(R u102 Z288 102)⟩,⟨(R u18 Z1093 18),(R Z4864 u100 100),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z5669 u100 100),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z2912,Z6783,Z2912,Z2912⟩⟩,⟨⟨(R Z485 u42 42),Z4002,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1383,Z4996,Z1383,Z1383⟩,⟨Z2342,Z5996,Z2342,Z2342⟩,⟨(R Z3122 u92 92),Z6941,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4302 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5179,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2529 113),Z6311,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3293 127),Z7134,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,Z7595,(R u65 Z117 65)⟩,⟨(R u20 (R u18 Z876 18) 20),Z4733,(R u20 (R u18 Z876 18) 20),(R u20 (R u18 Z876 18) 20)⟩,⟨Z1977,Z5518,Z1977,Z1977⟩,⟨Z2766,Z6676,Z2766,Z2766⟩⟩,⟨⟨(R u79 Z344 79),Z3813,Z7727,(R u79 Z344 79)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4906,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2225,(R Z5779 u100 100),Z2225,Z2225⟩,⟨Z2972,(R Z6820 u92 92),Z2972,Z2972⟩⟩,⟨⟨Z512,Z4074,Z512,Z512⟩,⟨(R u20 Z1414 20),Z5043,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2378,Z6052,Z2378,Z2378⟩,⟨Z3177,(R Z6979 u92 92),Z3177,Z3177⟩⟩,⟨⟨Z691,Z4356,Z691,Z691⟩,⟨Z1770,(R Z5326 u86 86),Z1770,Z1770⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6448 u122 122),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3352,(R Z7334 u92 92),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3436,Z7417,(R (R u1 Z18 1) u17 17)⟩,⟨Z720,Z4450,Z720,Z720⟩,⟨Z1826,(R (R Z5374 u86 86) u100 100),Z1826,Z1826⟩,⟨(R u113 Z2624 113),Z6524,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3666,(R Z7648 u92 92),(R (R Z191 u84 84) u100 100)⟩,⟨(R u20 Z979 20),(R Z4785 u86 86),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5565,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z2834 127),Z6721,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3861,Z7791,(R u104 (R u88 Z395 88) 104)⟩,⟨(R u18 Z1290 18),(R Z4948 u86 86),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R Z2263 u42 42),Z5857,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3057 127),Z6852,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z579,Z4168,Z579,Z579⟩,⟨Z1505,(R Z5083 u86 86),Z1505,Z1505⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6112,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3229 u122 122),Z7031,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩⟩,⟨⟨⟨Z35,Z3491,Z7444,Z35⟩,⟨(R u79 Z746 79),(R Z4560 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1899 102),(R Z5407 u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2678,Z6571,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z239 65),Z3722,(R Z7673 u92 92),(R u65 Z239 65)⟩,⟨Z1063,Z4818,Z1063,Z1063⟩,⟨(R u106 Z2164 106),(R Z5611 u100 100),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6746,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z450 65),Z3884,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u122 122),Z4975,(R (R (R Z1336 u82 82) u92 92) u122 122),(R (R (R Z1336 u82 82) u92 92) u122 122)⟩,⟨Z2301,Z5882,Z2301,Z2301⟩,⟨Z3092,Z6896,Z3092,Z3092⟩⟩,⟨⟨Z609,(R Z4268 u86 86),Z609,Z609⟩,⟨(R u96 Z1538 96),(R Z5128 u100 100),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u104 Z2498 104),Z6244,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3257 127),(R Z7107 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3553,(R Z7572 u92 92),(R u65 Z70 65)⟩,⟨(R u79 Z786 79),Z4692,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1960 102),Z5429,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2732 113),Z6620,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3759,Z7692,(R u15 Z302 15)⟩,⟨Z1129,Z4881,Z1129,Z1129⟩,⟨Z2191,Z5703,Z2191,Z2191⟩,⟨(R u49 Z2927 49),Z6790,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u106 Z492 106),Z4020,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5013 u100 100),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2347,Z6016,Z2347,Z2347⟩,⟨(R u63 Z3128 63),(R Z6959 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4308 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5183,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2533 113),Z6340,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7170,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R Z7604 u122 122),(R u65 Z128 65)⟩,⟨Z917,Z4739,Z917,Z917⟩,⟨(R Z1998 u40 40),Z5528,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2777 u38 38),(R Z6687 u122 122),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z354,Z3823,(R Z7731 u122 122),Z354⟩,⟨Z1235,(R Z4911 u100 100),Z1235,Z1235⟩,⟨Z2236,(R Z5783 u100 100),Z2236,Z2236⟩,⟨(R Z2988 u42 42),(R Z6825 u92 92),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z519 15),Z4098,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1471,Z5047,Z1471,Z1471⟩,⟨(R u102 Z2382 102),Z6064,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3195,Z6987,Z3195,Z3195⟩⟩,⟨⟨Z695,Z4374,Z695,Z695⟩,⟨Z1783,(R Z5332 u86 86),Z1783,Z1783⟩,⟨(R u49 Z2549 49),(R Z6456 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3378,(R Z7339 u92 92),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R Z7425 u92 92),(R u65 Z22 65)⟩,⟨(R u15 Z726 15),Z4466,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1833,(R (R Z5379 u86 86) u100 100),Z1833,Z1833⟩,⟨(R u113 Z2635 113),Z6540,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3682,(R Z7652 u92 92),(R u1 Z200 1)⟩,⟨(R u20 (R u18 Z986 18) 20),(R Z4791 u86 86),(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z2095,Z5575,Z2095,Z2095⟩,⟨(R u127 Z2846 127),Z6726,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3866,(R Z7795 u122 122),(R u1 Z408 1)⟩,⟨(R u18 Z1296 18),Z4952,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u106 Z2271 106),Z5861,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3068,Z6872,Z3068,Z3068⟩⟩,⟨⟨Z586,Z4178,Z586,Z586⟩,⟨Z1509,(R Z5087 u86 86),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6132,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),(R Z7056 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3510,Z7457,(R u1 Z39 1)⟩,⟨(R u79 Z751 79),(R Z4579 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1906 102),(R Z5411 u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6588,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨Z258,Z3733,(R (R Z7677 u92 92) u122 122),Z258⟩,⟨(R Z1072 u86 86),Z4823,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2171 106),(R Z5616 u100 100),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u88 Z2892 88),Z6768,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z470,Z3974,Z470,Z470⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),Z4979,(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨Z2313,Z5942,Z2313,Z2313⟩,⟨Z3096,Z6921,Z3096,Z3096⟩⟩,⟨⟨(R Z615 u92 92),(R Z4282 u86 86),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5153 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),Z6264,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R Z7113 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R Z7576 u92 92),(R u1 Z91 1)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4710,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5471 u100 100),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2743 113),(R Z6628 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3763,Z7702,(R u15 Z315 15)⟩,⟨(R u88 Z1158 88),Z4894,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2198,(R Z5765 u100 100),Z2198,Z2198⟩,⟨(R u113 Z2952 113),Z6809,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u106 Z498 106),Z4040,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1397,(R Z5018 u100 100),Z1397,Z1397⟩,⟨Z2358,(R Z6027 u122 122),Z2358,Z2358⟩,⟨(R u127 Z3153 127),(R Z6970 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z671,Z4318,Z671,Z671⟩,⟨(R (R Z1733 u38 38) u42 42),Z5188,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2537 113),Z6411,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,Z7304,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3639,(R Z7631 u122 122),Z141⟩,⟨Z960,Z4746,Z960,Z960⟩,⟨(R u104 Z2006 104),(R Z5543 u100 100),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u102 Z2787 102),(R Z6700 u122 122),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3829,(R Z7758 u122 122),(R (R Z376 u24 24) u40 40)⟩,⟨Z1248,Z4917,Z1248,Z1248⟩,⟨Z2241,(R Z5787 u100 100),Z2241,Z2241⟩,⟨Z3018,Z6829,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z543 79),Z4116,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1481,Z5051,Z1481,Z1481⟩,⟨(R u106 Z2386 106),Z6079,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3199,(R Z6991 u122 122),Z3199,Z3199⟩⟩,⟨⟨Z703,Z4406,Z703,Z703⟩,⟨Z1789,(R Z5337 u86 86),Z1789,Z1789⟩,⟨(R u113 Z2570 113),(R Z6472 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3394,Z7349,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,(R Z7430 u92 92),(R u65 Z26 65)⟩,⟨(R u15 Z731 15),Z4494,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1844 u40 40),(R Z5393 u86 86),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2652,Z6555,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z221 65),Z3688,(R Z7658 u92 92),(R u65 Z221 65)⟩,⟨Z1025,(R Z4796 u86 86),Z1025,Z1025⟩,⟨(R Z2108 u42 42),Z5579,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2855,Z6732,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z426 1),Z3875,Z7843,(R u1 Z426 1)⟩,⟨(R u18 Z1302 18),Z4963,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2278,Z5865,Z2278,Z2278⟩,⟨Z3075,Z6878,Z3075,Z3075⟩⟩,⟨⟨Z590,(R Z4254 u86 86),Z590,Z590⟩,⟨Z1519,(R Z5105 u100 100),Z1519,Z1519⟩,⟨Z2470,Z6148,Z2470,Z2470⟩,⟨(R u63 Z3247 63),(R Z7070 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3524,Z7465,(R u18 (R u1 Z43 1) 18)⟩,⟨Z758,(R Z4588 u100 100),Z758,Z758⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5415 u86 86),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2700,(R Z6599 u122 122),Z2700,Z2700⟩⟩,⟨⟨(R Z271 u38 38),Z3741,(R (R Z7681 u92 92) u122 122),(R Z271 u38 38)⟩,⟨(R u18 Z1083 18),(R Z4839 u100 100),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u106 Z2180 106),Z5649,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6777,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R Z481 u42 42),(R Z3988 u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1364,Z4989,Z1364,Z1364⟩,⟨Z2331,Z5972,Z2331,Z2331⟩,⟨(R Z3118 u122 122),(R Z6934 u92 92),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4294 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z5166,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2525 113),Z6287,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),(R (R Z7117 u92 92) u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3579,(R Z7587 u122 122),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4720,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1968 102),Z5504,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2753,Z6664,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z331 79),Z3773,(R Z7722 u122 122),(R u79 Z331 79)⟩,⟨(R u88 Z1165 88),Z4900,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2214,(R Z5775 u100 100),Z2214,Z2214⟩,⟨(R u113 Z2958 113),Z6816,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u106 Z503 106),Z4052,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1404,Z5033,Z1404,Z1404⟩,⟨(R (R Z2373 u38 38) u42 42),Z6040,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3164 127),(R Z6974 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z686,Z4346,Z686,Z686⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5313 u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2541,Z6435,Z2541,Z2541⟩,⟨Z3324,Z7326,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3647,(R Z7639 u92 92),(R u20 Z158 20)⟩,⟨(R Z965 u84 84),Z4750,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2013 104),(R Z5548 u100 100),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2801 u86 86),(R Z6708 u122 122),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z380,Z3842,Z7764,Z380⟩,⟨Z1264,(R Z4937 u86 86),Z1264,Z1264⟩,⟨Z2249,Z5828,Z2249,Z2249⟩,⟨(R u63 Z3036 63),Z6836,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4130,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1491,Z5056,Z1491,Z1491⟩,⟨Z2390,Z6087,Z2390,Z2390⟩,⟨Z3213,Z6999,Z3213,Z3213⟩⟩,⟨⟨Z709,Z4414,Z709,Z709⟩,⟨(R Z1812 u100 100),(R (R Z5342 u86 86) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2595 49),(R Z6487 u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3412,Z7359,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3432,Z7395,(R u1 Z5 1)⟩,⟨Z717,Z4422,Z717,Z717⟩,⟨Z1820,(R (R Z5353 u86 86) u100 100),Z1820,Z1820⟩,⟨(R u113 Z2621 113),Z6495,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3661,(R Z7644 u92 92),(R Z188 u84 84)⟩,⟨(R u20 (R u18 Z973 18) 20),Z4764,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R u104 Z2064 104),Z5562,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z2815 63),Z6716,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u88 Z391 88),Z3858,(R Z7775 u122 122),(R u88 Z391 88)⟩,⟨Z1286,(R Z4944 u86 86),Z1286,Z1286⟩,⟨Z2260,Z5853,Z2260,Z2260⟩,⟨(R u127 Z3050 127),Z6845,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z565,Z4142,Z565,Z565⟩,⟨(R Z1497 u95 95),(R (R Z5078 u86 86) u100 100),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6099 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3226 u122 122),(R Z7026 u122 122),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,Z7440,(R u65 Z31 65)⟩,⟨(R u79 Z742 79),Z4508,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1894 u38 38),(R Z5404 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u20 Z2666 20),Z6564,(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3706,(R Z7664 u92 92),(R u65 Z233 65)⟩,⟨(R Z1046 u17 17),Z4813,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2125,Z5584,Z2125,Z2125⟩,⟨(R Z2881 u24 24),Z6739,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z446 65),Z3880,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u18 Z1308 18),Z4971,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R Z2293 u100 100),Z5870,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3086,(R Z6883 u122 122),Z3086,Z3086⟩⟩,⟨⟨Z602,(R Z4263 u86 86),Z602,Z602⟩,⟨Z1532,Z5112,Z1532,Z1532⟩,⟨(R Z2479 u40 40),Z6163,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3253 127),Z7104,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,(R Z7567 u92 92),(R u65 Z65 65)⟩,⟨(R u15 Z765 15),Z4676,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1957 102),Z5426,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2719 49),Z6612,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3749,(R (R Z7686 u92 92) u122 122),(R u102 Z291 102)⟩,⟨(R u18 Z1094 18),(R Z4865 u100 100),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z5670 u100 100),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u49 Z2920 49),Z6784,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z486,Z4004,Z486,Z486⟩,⟨Z1387,Z4998,Z1387,Z1387⟩,⟨Z2343,Z6000,Z2343,Z2343⟩,⟨(R (R Z3123 u92 92) u122 122),Z6942,(R (R Z3123 u92 92) u122 122),(R (R Z3123 u92 92) u122 122)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4303 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5180,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2530 113),Z6312,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7136 u122 122),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,(R Z7596 u122 122),(R u65 Z118 65)⟩,⟨(R u20 (R u18 Z877 18) 20),(R Z4735 u86 86),(R u20 (R u18 Z877 18) 20),(R u20 (R u18 Z877 18) 20)⟩,⟨Z1989,Z5519,Z1989,Z1989⟩,⟨Z2768,Z6680,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z346 79),Z3814,Z7728,(R u79 Z346 79)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4907,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2229,(R Z5780 u100 100),Z2229,Z2229⟩,⟨Z2976,(R Z6821 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z513 15),(R Z4082 u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1447,Z5044,Z1447,Z1447⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6056 u92 92),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3183,(R Z6980 u92 92),Z3183,Z3183⟩⟩,⟨⟨Z692,Z4358,Z692,Z692⟩,⟨Z1771,(R Z5327 u86 86),Z1771,Z1771⟩,⟨(R u49 Z2546 49),(R Z6452 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3372,(R Z7335 u92 92),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3437,(R Z7422 u122 122),(R u65 Z19 65)⟩,⟨Z721,Z4456,Z721,Z721⟩,⟨Z1827,(R (R Z5376 u86 86) u100 100),Z1827,Z1827⟩,⟨(R u113 Z2632 113),Z6528,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3668,(R Z7649 u92 92),(R (R Z192 u84 84) u100 100)⟩,⟨(R u20 Z980 20),(R Z4786 u86 86),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5572,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z2837 127),Z6722,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u88 Z396 88),Z3862,Z7792,(R u88 Z396 88)⟩,⟨Z1291,(R Z4949 u86 86),Z1291,Z1291⟩,⟨(R Z2264 u42 42),Z5858,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u127 Z3061 127),Z6854,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z580,Z4172,Z580,Z580⟩,⟨Z1506,(R Z5084 u86 86),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6120,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3232 63),Z7032,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3493,Z7449,(R u1 Z36 1)⟩,⟨(R u79 Z747 79),(R Z4568 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1900 102),(R Z5408 u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2684,Z6572,Z2684,Z2684⟩⟩,⟨⟨Z244,Z3724,(R Z7674 u92 92),Z244⟩,⟨Z1069,Z4820,Z1069,Z1069⟩,⟨(R u106 Z2166 106),(R Z5613 u100 100),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6747 u122 122),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z452 65),Z3885,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1337 u92 92) u122 122),Z4976,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2302,(R Z5906 u92 92),Z2302,Z2302⟩,⟨Z3093,Z6899,Z3093,Z3093⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4274 u86 86) u100 100),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u96 Z1539 96),(R Z5149 u100 100),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2503,(R Z6248 u92 92),Z2503,Z2503⟩,⟨(R u127 Z3258 127),(R Z7108 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3559,(R Z7573 u92 92),(R Z87 u82 82)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4696,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5465 u100 100),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2733 113),Z6623,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3760,Z7694,(R u15 Z305 15)⟩,⟨(R Z1153 u24 24),Z4890,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2192,Z5705,Z2192,Z2192⟩,⟨(R u49 Z2929 49),Z6791,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u106 Z495 106),Z4028,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5015 u100 100),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2348,Z6020,Z2348,Z2348⟩,⟨(R u63 Z3140 63),Z6961,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4310 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5184,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),Z6344,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7171 u122 122),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,(R Z7611 u122 122),(R u65 Z129 65)⟩,⟨(R u20 Z922 20),(R Z4741 u100 100),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z2001 u40 40),Z5529,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2778 u38 38),(R Z6688 u122 122),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z364,Z3826,Z7737,Z364⟩,⟨Z1236,Z4913,Z1236,Z1236⟩,⟨Z2237,(R Z5784 u100 100),Z2237,Z2237⟩,⟨(R Z2989 u42 42),(R Z6826 u92 92),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z525 15),Z4100,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1478,Z5048,Z1478,Z1478⟩,⟨(R u102 Z2383 102),Z6068,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3196,Z6988,Z3196,Z3196⟩⟩,⟨⟨Z696,(R Z4384 u100 100),Z696,Z696⟩,⟨Z1785,(R Z5334 u86 86),Z1785,Z1785⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6460 u92 92),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3380,(R Z7340 u92 92),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R Z7426 u92 92),(R u65 Z23 65)⟩,⟨(R u15 Z727 15),(R Z4474 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1834,(R (R Z5380 u86 86) u100 100),Z1834,Z1834⟩,⟨(R u113 Z2636 113),Z6547,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3683,(R Z7655 u92 92),(R u1 Z201 1)⟩,⟨(R u20 Z990 20),(R Z4793 u86 86),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2096,Z5576,Z2096,Z2096⟩,⟨(R u127 Z2849 127),Z6727,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3868,(R Z7807 u122 122),(R u1 Z414 1)⟩,⟨(R u18 Z1297 18),(R Z4956 u100 100),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u106 Z2272 106),Z5862,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3071,Z6875,Z3071,Z3071⟩⟩,⟨⟨Z587,Z4180,Z587,Z587⟩,⟨Z1510,Z5088,Z1510,Z1510⟩,⟨Z2454,Z6136,Z2454,Z2454⟩,⟨(R u63 Z3238 63),Z7057,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3515,Z7458,(R u1 Z40 1)⟩,⟨(R u79 Z753 79),(R Z4584 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1912,(R Z5412 u86 86),Z1912,Z1912⟩,⟨(R (R Z2697 u84 84) u100 100),Z6592,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨Z261,Z3735,(R Z7678 u92 92),Z261⟩,⟨(R Z1074 u86 86),Z4824,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2173 106),Z5641,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6769,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z471,Z3978,Z471,Z471⟩,⟨Z1341,(R Z4981 u100 100),Z1341,Z1341⟩,⟨Z2318,Z5956,Z2318,Z2318⟩,⟨Z3097,Z6929,Z3097,Z3097⟩⟩,⟨⟨(R Z616 u92 92),(R Z4284 u86 86),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5154 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),Z6272,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R Z7114 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R (R Z7577 u92 92) u122 122),(R u1 Z92 1)⟩,⟨(R u79 Z791 79),Z4712,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5472 u100 100),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2744 113),Z6656,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3764,(R Z7704 u122 122),(R u15 Z318 15)⟩,⟨(R u88 Z1159 88),Z4897,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2210,(R Z5766 u100 100),Z2210,Z2210⟩,⟨(R u113 Z2953 113),Z6813,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z499,Z4044,Z499,Z499⟩,⟨Z1398,(R Z5019 u100 100),Z1398,Z1398⟩,⟨Z2364,(R Z6028 u122 122),Z2364,Z2364⟩,⟨(R u127 Z3154 127),(R Z6971 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z676,Z4322,Z676,Z676⟩,⟨(R (R Z1734 u38 38) u42 42),Z5190,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2538 113),Z6412,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,Z7305,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3641,(R Z7632 u122 122),(R u20 Z147 20)⟩,⟨Z961,Z4747,Z961,Z961⟩,⟨(R u104 Z2007 104),(R Z5545 u100 100),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2790,Z6703,Z2790,Z2790⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3830,Z7759,(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1259 u17 17),Z4918,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2242,(R Z5788 u100 100),Z2242,Z2242⟩,⟨(R u63 Z3024 63),Z6830,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4126 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1482,Z5052,Z1482,Z1482⟩,⟨(R u106 Z2387 106),Z6080,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3200,Z6992,Z3200,Z3200⟩⟩,⟨⟨Z705,Z4407,Z705,Z705⟩,⟨Z1791,(R Z5338 u86 86),Z1791,Z1791⟩,⟨(R u113 Z2573 113),(R Z6476 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3395,Z7350,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R Z7431 u92 92),(R u65 Z27 65)⟩,⟨(R u15 Z732 15),Z4498,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,(R Z5394 u86 86),Z1871,Z1871⟩,⟨(R u20 Z2654 20),Z6556,(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨(R u65 Z225 65),Z3697,(R (R Z7659 u92 92) u122 122),(R u65 Z225 65)⟩,⟨Z1031,(R Z4797 u86 86),Z1031,Z1031⟩,⟨(R u106 Z2110 106),Z5580,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2859,Z6735,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),Z3876,Z7846,(R u65 Z434 65)⟩,⟨(R u18 Z1303 18),Z4964,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u106 Z2280 106),Z5866,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3079,Z6879,Z3079,Z3079⟩⟩,⟨⟨Z591,(R Z4258 u86 86),Z591,Z591⟩,⟨Z1520,Z5107,Z1520,Z1520⟩,⟨(R Z2475 u40 40),Z6152,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3248 127),(R Z7081 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,(R Z7478 u122 122),(R u1 Z44 1)⟩,⟨(R u15 Z759 15),Z4636,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5416 u86 86),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u49 Z2706 49),(R Z6600 u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3742,(R Z7682 u92 92),(R Z272 u38 38)⟩,⟨Z1084,Z4847,Z1084,Z1084⟩,⟨(R (R u106 Z2183 106) u122 122),Z5650,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u88 Z2903 88),(R Z6778 u122 122),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z482 u42 42),Z3990,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1366,Z4990,Z1366,Z1366⟩,⟨Z2338,Z5980,Z2338,Z2338⟩,⟨(R (R Z3119 u92 92) u122 122),Z6935,(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4296 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),Z5167,(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,⟨(R u113 Z2526 113),(R Z6291 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),Z7125,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,Z7588,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4726,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1969 102),Z5506,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2755,Z6667,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z340 79),Z3774,Z7724,(R u79 Z340 79)⟩,⟨Z1167,Z4901,Z1167,Z1167⟩,⟨Z2217,(R Z5776 u100 100),Z2217,Z2217⟩,⟨(R Z2961 u122 122),(R Z6817 u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4058 u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u20 Z1408 20),Z5034,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6043,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3165 127),(R Z6976 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z688,Z4348,Z688,Z688⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5317 u86 86) u100 100),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u49 Z2542 49),Z6436,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,(R Z7331 u122 122),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z159,Z3652,(R Z7640 u92 92),Z159⟩,⟨(R Z966 u84 84),(R Z4752 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2029,(R Z5549 u100 100),Z2029,Z2029⟩,⟨Z2806,(R Z6711 u122 122),Z2806,Z2806⟩⟩,⟨⟨(R u88 Z382 88),Z3847,(R Z7765 u122 122),(R u88 Z382 88)⟩,⟨Z1265,(R Z4938 u86 86),Z1265,Z1265⟩,⟨Z2250,Z5831,Z2250,Z2250⟩,⟨(R u63 Z3037 63),Z6837,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4134,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1492,(R Z5073 u86 86),Z1492,Z1492⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6091,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3218,Z7004,Z3218,Z3218⟩⟩,⟨⟨Z711,Z4416,Z711,Z711⟩,⟨(R Z1813 u100 100),(R Z5348 u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2596 49),(R Z6488 u92 92),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3415,Z7368,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3433,(R Z7396 u122 122),(R u1 Z7 1)⟩,⟨Z718,(R Z4432 u100 100),Z718,Z718⟩,⟨Z1821,(R Z5359 u86 86),Z1821,Z1821⟩,⟨(R u113 Z2622 113),Z6519,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3663,(R Z7646 u92 92),(R Z189 u100 100)⟩,⟨(R u20 (R u18 Z974 18) 20),Z4766,(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R u104 Z2065 104),Z5563,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z2824 63),(R Z6719 u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u104 Z392 104),Z3859,Z7787,(R u104 Z392 104)⟩,⟨Z1287,(R Z4946 u86 86),Z1287,Z1287⟩,⟨Z2261,Z5855,Z2261,Z2261⟩,⟨(R u127 Z3051 127),Z6846,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z567,(R Z4152 u100 100),Z567,Z567⟩,⟨(R Z1499 u95 95),(R Z5080 u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6100 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3227,Z7028,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,Z7441,(R u65 Z32 65)⟩,⟨(R u79 Z743 79),Z4510,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1896 u38 38),(R Z5405 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u20 Z2667 20),(R Z6567 u122 122),(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R u65 Z237 65),Z3716,(R Z7665 u92 92),(R u65 Z237 65)⟩,⟨(R Z1048 u17 17),Z4814,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2135,Z5585,Z2135,Z2135⟩,⟨(R (R Z2882 u24 24) u40 40),Z6744,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3881,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1320,Z4973,Z1320,Z1320⟩,⟨Z2295,Z5871,Z2295,Z2295⟩,⟨Z3087,(R Z6889 u92 92),Z3087,Z3087⟩⟩,⟨⟨Z604,(R Z4264 u86 86),Z604,Z604⟩,⟨Z1533,Z5113,Z1533,Z1533⟩,⟨(R u104 Z2491 104),Z6164,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3254 127),Z7105,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3542,(R Z7568 u92 92),(R u65 Z66 65)⟩,⟨(R u15 Z767 15),Z4680,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1958 102),Z5427,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2727 113),Z6615,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3756,(R (R Z7687 u92 92) u122 122),(R Z294 u86 86)⟩,⟨(R u18 Z1095 18),(R Z4866 u100 100),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z5671 u100 100),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u49 Z2921 49),Z6788,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z488,(R Z4010 u100 100),Z488,Z488⟩,⟨(R (R Z1388 u92 92) u95 95),Z4999,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2344,Z6008,Z2344,Z2344⟩,⟨Z3124,Z6943,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z648 79),(R Z4304 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5181,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2531 113),Z6332,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),Z7142,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,Z7599,(R u65 Z126 65)⟩,⟨(R u20 (R u18 Z878 18) 20),Z4737,(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨Z1990,(R Z5522 u100 100),Z1990,Z1990⟩,⟨(R Z2774 u38 38),Z6683,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z349,Z3816,(R Z7729 u122 122),Z349⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4908,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2230,(R Z5781 u100 100),Z2230,Z2230⟩,⟨Z2978,(R Z6823 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z517 15),(R Z4084 u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1452,Z5045,Z1452,Z1452⟩,⟨(R u106 Z2380 106),Z6059,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3189,(R (R Z6981 u92 92) u122 122),Z3189,Z3189⟩⟩,⟨⟨Z693,Z4362,Z693,Z693⟩,⟨Z1773,(R Z5328 u86 86),Z1773,Z1773⟩,⟨(R u49 Z2547 49),(R Z6453 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3375,(R Z7337 u92 92),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3439,(R Z7423 u92 92),(R u65 Z20 65)⟩,⟨Z722,Z4458,Z722,Z722⟩,⟨Z1828,(R (R Z5377 u86 86) u100 100),Z1828,Z1828⟩,⟨(R u113 Z2633 113),Z6536,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3670,(R Z7650 u92 92),(R (R Z193 u84 84) u100 100)⟩,⟨(R u20 (R u18 Z984 18) 20),(R Z4787 u86 86),(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5573,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z2840 127),Z6723,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3863,(R Z7793 u122 122),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1292,(R Z4950 u86 86),Z1292,Z1292⟩,⟨(R Z2268 u42 42),Z5859,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u127 Z3062 127),(R Z6855 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z581,Z4174,Z581,Z581⟩,⟨Z1507,(R Z5085 u86 86),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6124 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3233 63),Z7034,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,Z7450,(R u1 Z37 1)⟩,⟨(R u79 Z748 79),(R Z4572 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1901 102),(R Z5409 u86 86),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2694 u100 100),Z6580,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z247,Z3726,(R Z7675 u92 92),Z247⟩,⟨(R Z1070 u86 86),Z4821,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2167 106),(R Z5614 u100 100),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2886,Z6764,Z2886,Z2886⟩⟩,⟨⟨Z459,Z3886,Z459,Z459⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),Z4977,(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,⟨Z2303,Z5914,Z2303,Z2303⟩,⟨Z3094,Z6917,Z3094,Z3094⟩⟩,⟨⟨Z613,(R (R Z4275 u86 86) u100 100),Z613,Z613⟩,⟨(R u96 Z1542 96),(R Z5151 u100 100),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 Z2510 49),Z6256,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7109 u92 92),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3560,(R Z7574 u92 92),Z88⟩,⟨(R u79 Z788 79),Z4700,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5469 u100 100),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2738 113),Z6624,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3761,Z7695,(R u15 Z308 15)⟩,⟨(R Z1154 u24 24),Z4891,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2193,(R Z5763 u100 100),Z2193,Z2193⟩,⟨(R u49 Z2930 49),(R Z6806 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z496,Z4032,Z496,Z496⟩,⟨(R Z1393 u95 95),(R Z5016 u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2351,Z6023,Z2351,Z2351⟩,⟨(R u127 Z3151 127),Z6962,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4312 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5185,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2535 113),(R Z6348 u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7295 u92 92),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,Z7621,(R u65 Z130 65)⟩,⟨(R u20 Z925 20),Z4743,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R Z2002 u40 40),Z5530,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2779 u38 38),Z6692,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z374 u24 24),Z3827,Z7739,(R Z374 u24 24)⟩,⟨Z1242,Z4915,Z1242,Z1242⟩,⟨Z2238,(R Z5785 u100 100),Z2238,Z2238⟩,⟨(R Z2990 u42 42),(R Z6827 u92 92),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z531 15),Z4108,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1479,Z5049,Z1479,Z1479⟩,⟨Z2384,Z6071,Z2384,Z2384⟩,⟨Z3197,Z6989,Z3197,Z3197⟩⟩,⟨⟨Z697,Z4400,Z697,Z697⟩,⟨Z1787,(R Z5335 u86 86),Z1787,Z1787⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6463 u92 92),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3392,(R Z7341 u92 92),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3455,(R Z7428 u92 92),(R u65 Z24 65)⟩,⟨(R u15 Z728 15),Z4484,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1838,(R (R Z5381 u86 86) u100 100),Z1838,Z1838⟩,⟨Z2645,Z6548,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z206 1),Z3684,(R Z7656 u92 92),(R u1 Z206 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4794 u86 86),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z2104 u42 42),Z5577,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z2850 127),Z6728,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3873,Z7813,(R u1 Z415 1)⟩,⟨Z1298,Z4958,Z1298,Z1298⟩,⟨Z2274,Z5863,Z2274,Z2274⟩,⟨Z3073,Z6876,Z3073,Z3073⟩⟩,⟨⟨Z588,Z4184,Z588,Z588⟩,⟨Z1517,Z5096,Z1517,Z1517⟩,⟨Z2466,Z6139,Z2466,Z2466⟩,⟨(R u63 Z3241 63),Z7065,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3517,Z7459,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u79 Z755 79),(R Z4586 u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1923,(R Z5413 u86 86),Z1923,Z1923⟩,⟨(R (R Z2698 u84 84) u100 100),Z6595,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R Z269 u38 38),Z3737,(R Z7679 u92 92),(R Z269 u38 38)⟩,⟨(R u18 Z1081 18),Z4825,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u106 Z2175 106),Z5647,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u104 Z2897 104),Z6774,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z476,Z3980,Z476,Z476⟩,⟨Z1343,Z4987,Z1343,Z1343⟩,⟨Z2319,Z5960,Z2319,Z2319⟩,⟨Z3105,Z6930,Z3105,Z3105⟩⟩,⟨⟨(R Z617 u92 92),(R Z4290 u86 86),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5155 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2521 49),Z6276,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3267 63),(R Z7115 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3577,Z7585,(R u1 Z100 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4716,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5486,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2745 113),Z6659,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3765,Z7708,(R u15 Z320 15)⟩,⟨(R u88 Z1161 88),Z4898,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2211,(R Z5767 u100 100),Z2211,Z2211⟩,⟨(R u113 Z2955 113),Z6814,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u106 Z500 106),Z4046,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u20 Z1402 20),(R Z5020 u100 100),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6031,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3162 127),(R Z6972 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z678,(R Z4330 u100 100),Z678,Z678⟩,⟨(R Z1735 u38 38),Z5191,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2539 113),Z6416,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3322,(R Z7320 u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z150,Z3642,(R Z7633 u92 92),Z150⟩,⟨Z962,Z4748,Z962,Z962⟩,⟨(R u104 Z2009 104),(R Z5546 u100 100),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u102 Z2793 102),Z6704,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3831,Z7761,(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1260 u17 17),Z4919,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2247,Z5824,Z2247,Z2247⟩,⟨(R u63 Z3025 63),Z6834,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4127 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1483,Z5053,Z1483,Z1483⟩,⟨(R u102 Z2388 102),Z6083,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3201,Z6996,Z3201,Z3201⟩⟩,⟨⟨Z707,Z4408,Z707,Z707⟩,⟨Z1808,(R Z5339 u86 86),Z1808,Z1808⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6480 u92 92),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3397,Z7351,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3462,(R Z7432 u92 92),(R u65 Z28 65)⟩,⟨(R u15 Z735 15),Z4500,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1885,(R Z5395 u86 86),Z1885,Z1885⟩,⟨(R u20 Z2660 20),Z6559,(R u20 Z2660 20),(R u20 Z2660 20)⟩⟩,⟨⟨(R u65 Z226 65),Z3701,(R Z7661 u92 92),(R u65 Z226 65)⟩,⟨Z1032,(R Z4798 u86 86),Z1032,Z1032⟩,⟨(R u106 Z2113 106),Z5581,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2860,(R Z6736 u92 92),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z437 65),Z3877,Z7849,(R u65 Z437 65)⟩,⟨Z1304,Z4966,Z1304,Z1304⟩,⟨(R u106 Z2281 106),Z5867,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3082,(R Z6880 u122 122),Z3082,Z3082⟩⟩,⟨⟨Z593,(R Z4259 u86 86),Z593,Z593⟩,⟨(R u96 Z1527 96),Z5109,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2476 u40 40),Z6155,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3249 127),(R Z7095 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3536,Z7481,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u15 Z760 15),Z4640,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5417 u86 86),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u49 Z2707 49),Z6607,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3745,(R Z7683 u92 92),(R Z273 u38 38)⟩,⟨Z1085,(R Z4862 u100 100),Z1085,Z1085⟩,⟨(R u106 Z2184 106),Z5652,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6781 u92 92),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R Z483 u42 42),Z3996,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1381,(R Z4992 u100 100),Z1381,Z1381⟩,⟨Z2340,(R Z5984 u92 92),Z2340,Z2340⟩,⟨(R (R Z3120 u92 92) u122 122),Z6936,(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4298 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1659,Z5170,Z1659,Z1659⟩,⟨(R u113 Z2527 113),(R Z6292 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3291 127),(R Z7127 u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,Z7591,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4728,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1970 102),(R Z5511 u100 100),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2757,Z6668,Z2757,Z2757⟩⟩,⟨⟨(R u79 Z341 79),Z3794,Z7725,(R u79 Z341 79)⟩,⟨Z1174,Z4903,Z1174,Z1174⟩,⟨Z2223,(R Z5777 u100 100),Z2223,Z2223⟩,⟨Z2966,(R Z6818 u92 92),Z2966,Z2966⟩⟩,⟨⟨(R u106 Z505 106),(R Z4060 u86 86),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u20 Z1409 20),Z5035,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u106 Z2375 106),Z6044,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3166 127),(R Z6977 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z689,Z4350,Z689,Z689⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5319 u86 86),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u49 Z2543 49),Z6440,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,(R Z7332 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3654,(R Z7641 u92 92),(R u20 Z160 20)⟩,⟨(R Z967 u84 84),Z4754,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5550 u100 100),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u63 Z2808 63),(R Z6712 u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u88 Z385 88),Z3848,Z7766,(R u88 Z385 88)⟩,⟨Z1282,(R Z4939 u86 86),Z1282,Z1282⟩,⟨Z2251,Z5833,Z2251,Z2251⟩,⟨Z3042,(R Z6838 u122 122),Z3042,Z3042⟩⟩,⟨⟨(R u79 Z556 79),Z4136,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1494 u95 95),(R Z5074 u86 86),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6092,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3223,Z7006,Z3223,Z3223⟩⟩,⟨⟨Z714,Z4418,Z714,Z714⟩,⟨(R Z1814 u100 100),(R Z5349 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2597 49),(R (R Z6489 u92 92) u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3417,Z7374,Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36879 ok36879)
