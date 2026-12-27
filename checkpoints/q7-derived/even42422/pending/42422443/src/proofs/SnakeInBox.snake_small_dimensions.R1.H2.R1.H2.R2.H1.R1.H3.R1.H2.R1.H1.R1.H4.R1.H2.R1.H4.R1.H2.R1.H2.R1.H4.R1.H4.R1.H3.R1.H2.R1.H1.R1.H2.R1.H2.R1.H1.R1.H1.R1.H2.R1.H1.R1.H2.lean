import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s31255 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 13960151096) (lf 57349)) (node (lf 6509830173) (lf 6420169578360718196752) (lf 6509830173) (lf 6509830173)) (node (lf 59928551710789) (lf 7822284274044454305838) (lf 59928551710789) (lf 59928551710789)) (node (lf 16980484331) (lf 990907379560972370) (lf 16980484331) (lf 16980484331))) (node (node (lf 40134926082057) (lf 3162467) (lf 1062963874825601098) (lf 40134926082057)) (node (lf 11745452171) (lf 4832165912) (lf 11745452171) (lf 11745452171)) (node (lf 64327135043605) (lf 1135012667535753280) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147507) (lf 8560117987306438590472) (lf 8121147507) (lf 8121147507))) (node (node (lf 114909770817677) (lf 13086818328) (lf 114909770817677) (lf 114909770817677)) (node (lf 101717107957927) (lf 7084333436405832597532) (lf 101717107957927) (lf 101717107957927)) (node (lf 105180088500219139439820828) (lf 74773166522376) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 139105067245805) (lf 945870280353005580) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107144219) (lf 1135014320964337722) (lf 6107144219) (lf 6107144219)) (node (lf 140750441922720) (lf 1135007169977434152) (lf 140750441922720) (lf 140750441922720)) (node (lf 7852630117) (lf 114360618573866) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 1098986069003108388) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3293511) (lf 13556596796) (lf 1204363)) (node (lf 417827) (lf 6715398548333900709904) (lf 417827) (lf 417827)) (node (lf 12322920488879339913230) (lf 9298167915131978907694) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449976937) (lf 1099005865245966440) (lf 7449976937) (lf 7449976937))) (node (node (lf 5033517067) (lf 3178869) (lf 1062970472298020956) (lf 5033517067)) (node (lf 96218744414351) (lf 837769590141796376) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269653250196) (lf 1008922871206674504) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528440393833) (lf 9002893888271801679880) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10403094675) (lf 954870333855924252) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 9150449837458353291292) (lf 66524279136297) (lf 66524279136297)) (node (lf 1135030266232471708) (lf 666609717040283660) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1007735) (lf 9002758786880050085908) (lf 1007735) (lf 1007735))) (node (node (lf 33537319477261) (lf 1135012667535679552) (lf 33537319477261) (lf 33537319477261)) (node (lf 97926681079912863791333380) (lf 1008911876090232872) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 12819300408) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 936849888703348774) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3539279) (lf 8707773037675025088580) (lf 4630814725)) (node (lf 100617059360903) (lf 864770298393133072) (lf 100617059360903) (lf 100617059360903)) (node (lf 123159329751184) (lf 9298167919530025418806) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846315731) (lf 81372987424776) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887797112474035109892) (lf 3506557) (lf 8707908158857985982556) (lf 9887797112474035109892)) (node (lf 335889) (lf 1008911876090232856) (lf 335889) (lf 335889)) (node (lf 138003542139091) (lf 1135026961187029068) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302812360888) (lf 9002956938666584981512) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 117108525670547) (lf 117658683621416) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124557991190806554) (lf 8043735265026314502172) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1153045214564942032) (lf 860280997248581652) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2023615) (lf 115458653700116) (lf 2023615) (lf 2023615))) (node (node (lf 121506840682637) (lf 123158389325900) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217821735768159698950) (lf 136347495530536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047028777) (lf 114362363404356) (lf 7047028777) (lf 7047028777)) (node (lf 3211559) (lf 9002956955159259398182) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134560903) (lf 3473755) (lf 111063962566726) (lf 10134560903)) (node (lf 3825541157) (lf 9298122862643030704144) (lf 3825541157) (lf 3825541157)) (node (lf 120410953375891) (lf 1135009369000869946) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641320661) (lf 7231871349203642138632) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11745222795) (lf 878301992559493136) (lf 11745222795) (lf 11745222795)) (node (lf 16443187379) (lf 1135030259721961496) (lf 16443187379) (lf 16443187379)) (node (lf 51133398294605) (lf 9298276023513268551766) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846250203) (lf 8560036924712169029644) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642899) (lf 981880387217866798) (lf 14429642899) (lf 14429642899)) (node (lf 1423205656265465884) (lf 95662612267048) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1925351) (lf 107764957872164) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 11945787428) (lf 17249050849) (lf 17249050849))) (node (node (lf 86441664369572614215221262) (lf 1135030264486920288) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081294923) (lf 1135024762163740712) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846266603) (lf 114362766057546) (lf 16846266603) (lf 16846266603)) (node (lf 3309875) (lf 891813885987225656) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155655) (lf 3522881) (lf 1098992670636671032) (lf 155655)) (node (lf 4362346513) (lf 783705503087001616) (lf 4362346513) (lf 4362346513)) (node (lf 59928551710733) (lf 95662612480046) (lf 59928551710733) (lf 59928551710733)) (node (lf 909419) (lf 1062964968028889170) (lf 909419) (lf 909419))) (node (node (lf 79791760605869320014209028) (lf 3211625) (lf 129755928952906) (lf 79791760605869320014209028)) (node (lf 129204361715851) (lf 117653515862040) (lf 129204361715851) (lf 129204361715851)) (node (lf 134704470319301) (lf 7896161332227578953792) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986798679) (lf 114358336585736) (lf 7986798679) (lf 7986798679))) (node (node (lf 936828446616682632) (lf 116561319460888) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135802102669479) (lf 819740899189112860) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890977949) (lf 114358336872456) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719069) (lf 1098992667683880972) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550643867) (lf 105564055633984) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 927843783054671912) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 11409285162) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 1044946171204288548) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3490121) (lf 14764703804) (lf 1597587)) (node (lf 1315073083908046852) (lf 783705505100316688) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 114912858300559) (lf 9150422830154240180278) (lf 114912858300559) (lf 114912858300559)) (node (lf 1657395038999380072) (lf 7231754255613330292744) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 13624254603) (lf 3252619) (lf 120960372670546) (lf 13624254603)) (node (lf 1071961176664260774) (lf 954863182198259736) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116164807) (lf 1008923970718318664) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259515448) (lf 8707754990291166740488) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161207443) (lf 95668450738216) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023577) (lf 954848888547246108) (lf 66524816023577) (lf 66524816023577)) (node (lf 778319) (lf 860288693293219852) (lf 778319) (lf 778319)) (node (lf 909407) (lf 7305793440084505690132) (lf 909407) (lf 909407))) (node (node (lf 51131384569869) (lf 116559171977288) (lf 51131384569869) (lf 51131384569869)) (node (lf 116561454579844) (lf 113254932742184) (lf 116561454579844) (lf 116561454579844)) (node (lf 15638257831) (lf 107764957872188) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 11140562982) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3277139) (lf 1062963874422947908) (lf 10000375941)) (node (lf 1035923583015338118) (lf 9298023783451228373008) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033618231379) (lf 7822284280641524072506) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 9002677715489687502856) (lf 2007157) (lf 2007157))) (node (node (lf 10537279629) (lf 3408255) (lf 10537279629) (lf 10537279629)) (node (lf 11289668611578869858322) (lf 136347495497752) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 138003542139035) (lf 8265096221399022469198) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153058410180968632) (lf 134149546344456) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14295474325) (lf 123156241842216) (lf 14295474325) (lf 14295474325)) (node (lf 855786745484361882) (lf 8265105201110486532124) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1153045214564843680) (lf 909832138022010900) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2105473) (lf 129752305074196) (lf 2105473) (lf 2105473))) (node (node (lf 990879889489084564) (lf 1008919579315667022) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 963883583311200390) (lf 981897974504865832) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355080093924) (lf 990899676537126980) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162411) (lf 107763548586026) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355835527) (lf 3244381) (lf 13960265798) (lf 13355835527)) (node (lf 57728185999397) (lf 864776894657298456) (lf 57728185999397) (lf 57728185999397)) (node (lf 8929206032956583854226) (lf 9298276008120105762874) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662549) (lf 8560036922513145774088) (lf 16443662549) (lf 16443662549))) (node (node (lf 13892968591) (lf 107212047974416) (lf 13892968591) (lf 13892968591)) (node (lf 16376070322) (lf 837755296490520604) (lf 16376070322) (lf 16376070322)) (node (lf 68725718605853) (lf 105012756471820) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 936856484028383244) (lf 2072701) (lf 2072701))) (node (node (lf 963870385950048390) (lf 878307492667850806) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516151) (lf 1008901980485435432) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 115455096930340) (lf 1990891) (lf 1990891)) (node (lf 17248821441) (lf 1044936275599491108) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564833) (lf 837748699420622864) (lf 1564833) (lf 1564833)) (node (lf 50032947060747) (lf 1117015860944044072) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040943787) (lf 13556768842) (lf 16040943787) (lf 16040943787)) (node (lf 3506487) (lf 1044936275599523896) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 129754720993336) (lf 1138821)) (node (lf 12953329821) (lf 79169669365776) (lf 12953329821) (lf 12953329821)) (node (lf 59929625468941) (lf 1008901980485681198) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449927727) (lf 15570821224) (lf 7449927727) (lf 7449927727))) (node (node (lf 9195012228) (lf 3260781) (lf 1044950576230367314) (lf 9195012228)) (node (lf 1933482) (lf 138546786926616) (lf 1933482) (lf 1933482)) (node (lf 121510330671253) (lf 9298113881832055013440) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130775) (lf 1062924286098374664) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 123158389325848) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 837755297430192156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218709) (lf 12818907144) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153060609606975724) (lf 127552744914956) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12550627467) (lf 954868679756480547) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 1116994970222805032) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 114361155444786) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 129756331606052) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 7453376426261984362564) (lf 1409359877)) (node (lf 1315106069256880132) (lf 9150368766067990708240) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8191291231262545068174) (lf 7822284278442500816950) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679219) (lf 6272559592575707807752) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624369291) (lf 3506553) (lf 8707908153360427843666) (lf 13624369291)) (node (lf 4362461225) (lf 864793387331960856) (lf 4362461225) (lf 4362461225)) (node (lf 1108007568553853078) (lf 963886874261880908) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775554793) (lf 8560199052099731406856) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7748434236364146507923) (lf 105564055535656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 1134992876326420508) (lf 16711622839) (lf 16711622839)) (node (lf 1827023) (lf 114358605045772) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 108861583835156) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280076) (lf 123156241842248) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834058006599) (lf 123151745351720) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 13959422012) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 8117450189224807006246) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3408215) (lf 127556503011396) (lf 1105927)) (node (lf 31338833174565) (lf 1116971880478736400) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438020456222141603906) (lf 954865381221662778) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867093) (lf 74770817515528) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3154255887) (lf 3539327) (lf 3154255887) (lf 3154255887)) (node (lf 12550856883) (lf 136347495530520) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029675162) (lf 8265123242996786741326) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 9003074032256896827400) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677910035) (lf 819750800632234030) (lf 1677910035) (lf 1677910035)) (node (lf 9224227823600260169882) (lf 9298140883638609985564) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 12819005460) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 882796790993436708) (lf 8658067521) (lf 8658067521))) (node (node (lf 270363) (lf 1008922877850550356) (lf 270363) (lf 270363)) (node (lf 57729259987013) (lf 963886874261880872) (lf 57729259987013) (lf 57729259987013)) (node (lf 16644907236) (lf 1098986074036666436) (lf 16644907236) (lf 16644907236)) (node (lf 3309867) (lf 882803388063383602) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 120959567364166) (lf 7305658333200028598407)) (node (lf 7046766601) (lf 981870486713761816) (lf 7046766601) (lf 7046766601)) (node (lf 64327672045651) (lf 1116998268757803072) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641205973) (lf 8707628889501600137224) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1140973577) (lf 981891930814890000) (lf 1140973577) (lf 1140973577)) (node (lf 1499191) (lf 927827290380107804) (lf 1499191) (lf 1499191)) (node (lf 68725987057741) (lf 860264503768612872) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727329366077) (lf 8707745985290935238668) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330428900450345598996) (lf 878307492936286266) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564855) (lf 864791188308672552) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 127556167467044) (lf 1990819) (lf 1990819)) (node (lf 3252619) (lf 491556) (lf 3252619) (lf 3252619))) (node (node (lf 1826971) (lf 927820693310210064) (lf 1826971) (lf 1826971)) (node (lf 99740291233316286277107722) (lf 819750794525327406) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9224444023324234301610) (lf 1704127) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391803) (lf 107764488110136) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 13153894460) (lf 1138823)) (node (lf 15101075617) (lf 981863889644093456) (lf 15101075617) (lf 15101075617)) (node (lf 12249124504285601103884) (lf 8265096203806836424750) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040911055) (lf 16376127604) (lf 16040911055) (lf 16040911055))) (node (node (lf 1006739467) (lf 3441009) (lf 15570960488) (lf 1006739467)) (node (lf 1933452) (lf 95662612267032) (lf 1933452) (lf 1933452)) (node (lf 990909030104334484) (lf 116553870311496) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781975) (lf 7748515291257270468616) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422773267) (lf 878307490923020316) (lf 3422773267) (lf 3422773267)) (node (lf 35737953558569) (lf 864776895194464284) (lf 35737953558569) (lf 35737953558569)) (node (lf 1135030266232520916) (lf 1044940126038065160) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1153060609204256988) (lf 114359141695508) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1286173) (lf 981891934036115520) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 927847081589604392) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099008067021611204) (lf 882806688410271800) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3408153) (lf 15838576676) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483134469) (lf 3408207) (lf 936859786321412164) (lf 2483134469)) (node (lf 56628540203047) (lf 819734302119346192) (lf 56628540203047) (lf 56628540203047)) (node (lf 123709085573265) (lf 1008906378532192310) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662547) (lf 7305577260705321746440) (lf 16443662547) (lf 16443662547))) (node (node (lf 42333143965709) (lf 3391869) (lf 134155183489116) (lf 42333143965709)) (node (lf 532527) (lf 1135009369000722456) (lf 532527) (lf 532527)) (node (lf 50033349713947) (lf 981902372551442508) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956283577) (lf 1044949471886901256) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 46731190542357) (lf 5100822568) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 1008892084881031196) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695200) (lf 1044912086343999500) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 13959856148) (lf 2056431) (lf 2056431))) (node (node (lf 121506572230805) (lf 113262784528460) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821735768226848834) (lf 116553870311464) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274569) (lf 891820491177246788) (lf 7047274569) (lf 7047274569)) (node (lf 3260709) (lf 111061815083046) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764852231) (lf 3539287) (lf 8707908145663846449220) (lf 4764852231)) (node (lf 2751782921) (lf 1116971880478769168) (lf 2751782921) (lf 2751782921)) (node (lf 102158438020456222074355730) (lf 963872580610654266) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724918087124272316500) (lf 9127100424) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9731956875) (lf 89619861667856) (lf 9731956875) (lf 9731956875)) (node (lf 16308986035) (lf 981901273039798296) (lf 16308986035) (lf 16308986035)) (node (lf 53332555817045) (lf 9298167936022699835476) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599003) (lf 9002677717688710758412) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838659603) (lf 107214061240366) (lf 5838659603) (lf 5838659603)) (node (lf 68723839311901) (lf 819750793317302312) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 1062954525352886292) (lf 1925349) (lf 1925349)) (node (lf 1056865) (lf 990883183660941348) (lf 1056865) (lf 1056865))) (node (node (lf 221207) (lf 1135024766928781398) (lf 221207) (lf 221207)) (node (lf 1477220814650114056) (lf 1135023662652096552) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7449960491) (lf 13289119814) (lf 7449960491) (lf 7449960491)) (node (lf 3244337) (lf 13960101938) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40133852209157) (lf 3473761) (lf 8707854103567829532742) (lf 40133852209157)) (node (lf 10994736881380318601250) (lf 95660598951960) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 64327135158293) (lf 963875879145537600) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549845) (lf 7231952413996934955016) (lf 16980549845) (lf 16980549845))) (node (node (lf 114908697059469) (lf 13086556184) (lf 114908697059469) (lf 114908697059469)) (node (lf 93694038668630720082395158) (lf 1008892084880736284) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51132995575837) (lf 860280996443275272) (lf 51132995575837) (lf 51132995575837)) (node (lf 114852675792889672658419772) (lf 936859782563315724) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269787) (lf 954870335869190202) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268288241696) (lf 954863182198259752) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315726437) (lf 882810541734133802) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 114362363183140) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140627507527822) (lf 1008885487810838544) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 981897982089117834) (lf 7084387489496965791790) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8389501029) (lf 127557308317791) (lf 8389501029) (lf 8389501029)) (node (lf 3178813) (lf 108863999754296) (lf 3178813) (lf 3178813)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 990906279579582520) (lf 90117)) (node (lf 2214797329) (lf 6862891436130552741904) (lf 2214797329) (lf 2214797329)) (node (lf 42336231399437) (lf 8265006131814288850990) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484325) (lf 990907373118521426) (lf 16980484325) (lf 16980484325))) (node (node (lf 79790579942186610048679940) (lf 3309923) (lf 115462277578826) (lf 79790579942186610048679940)) (node (lf 15772016811) (lf 5100601368) (lf 15772016811) (lf 15772016811)) (node (lf 121510330785989) (lf 7822347334334842257472) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147495) (lf 8707691939896383438856) (lf 8121147495) (lf 8121147495))) (node (node (lf 114909770817673) (lf 10939367448) (lf 114909770817673) (lf 114909770817673)) (node (lf 101717107957911) (lf 783712102170083356) (lf 101717107957911) (lf 101717107957911)) (node (lf 105181121531399715726983196) (lf 882810539452432392) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 139105067245789) (lf 13959790604) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107389979) (lf 105564055601216) (lf 6107389979) (lf 6107389979)) (node (lf 1153027620231119008) (lf 864793387331960872) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315693637) (lf 945860936517435434) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 13288128548) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3342663) (lf 1703996) (lf 1335435)) (node (lf 1368227) (lf 6862972500923845558288) (lf 1368227) (lf 1368227)) (node (lf 100949364644899552838074382) (lf 7084387493895012302902) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 909417) (lf 1099008064269221996) (lf 909417) (lf 909417))) (node (node (lf 9597722763) (lf 3277173) (lf 1098999269317050460) (lf 9597722763)) (node (lf 131403384971431) (lf 864791188308672536) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 1117009263874179144) (lf 1761367) (lf 1761367)) (node (lf 70926621122665) (lf 7453376393276635529224) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013707411) (lf 981891931620196380) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 9298023790048298139676) (lf 66524279136281) (lf 66524279136281)) (node (lf 794719) (lf 76972189581324) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 101165002326036) (lf 1007727) (lf 1007727))) (node (node (lf 33537050976269) (lf 1135014321366990912) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926681115941660810297348) (lf 1116998268757737512) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 12348809272) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 101166210285606) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3162451) (lf 13960249412) (lf 9463472261)) (node (lf 127005875364007) (lf 7822284257551779889168) (lf 127005875364007) (lf 127005875364007)) (node (lf 123159329751184) (lf 9298276005921082507318) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846315699) (lf 8117233999950018412552) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940491) (lf 3539325) (lf 9003056064037875679324) (lf 9731940491)) (node (lf 532497) (lf 1116998268757737496) (lf 532497) (lf 532497)) (node (lf 121510733439131) (lf 1117015860944044108) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315284664) (lf 120955406614536) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14295408787) (lf 117660831105064) (lf 14295408787) (lf 14295408787)) (node (lf 102816351084699) (lf 8265096193911231774748) (lf 102816351084699) (lf 102816351084699)) (node (lf 1013431976714698912) (lf 828743701672427540) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1958111) (lf 8560235087493820203028) (lf 1958111) (lf 1958111))) (node (node (lf 121506572181645) (lf 136352529055820) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023109831) (lf 138546787221544) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500509225) (lf 945863680263340100) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227943) (lf 120957419880486) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 8117477228414757322822) (lf 11208302727)) (node (lf 2751766537) (lf 85764591550488) (lf 2751766537) (lf 2751766537)) (node (lf 8929206034056162730178) (lf 9150548933142830039098) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114419) (lf 936839991085285384) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892706443) (lf 878304191582781456) (lf 13892706443) (lf 13892706443)) (node (lf 16443138197) (lf 1135043453861691416) (lf 16443138197) (lf 16443138197)) (node (lf 51133398294557) (lf 9150593986731289870426) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250171) (lf 101164465455116) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159239) (lf 1008901984982138926) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 927837185984806952) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 107758515421220) (lf 1990887) (lf 1990887)) (node (lf 17249050817) (lf 101159096746020) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319067) (lf 702640708586242064) (lf 1319067) (lf 1319067)) (node (lf 58829174317131) (lf 1008926169741606952) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906726091) (lf 945866985240674378) (lf 15906726091) (lf 15906726091)) (node (lf 3326259) (lf 909828284765143096) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 115461069619256) (lf 155659)) (node (lf 6509830161) (lf 819734300642836496) (lf 6509830161) (lf 6509830161)) (node (lf 59929625468997) (lf 1008901980485648430) (lf 59929625468997) (lf 59929625468997)) (node (lf 909415) (lf 1098993770618060882) (lf 909415) (lf 909415))) (node (node (lf 79174032212100) (lf 3342697) (lf 8707908148962381332554) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 119852807553048) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 117112149942421) (lf 8043735284817523802176) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 9127297032) (lf 7986667575) (lf 7986667575))) (node (node (lf 936836693155233932) (lf 117658683621400) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 135801968418967) (lf 8264961085922410414108) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103053766869) (lf 945860934235734024) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224653533) (lf 115458116829196) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698127515) (lf 105558217089088) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 954865381221548072) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1098983323848310826) (lf 6778560549) (lf 6778560549)) (node (lf 3326221) (lf 1703972) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 15570108476) (lf 7158066364012550996100)) (node (lf 1315106069458231330) (lf 7822203192758487072784) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 131405666967751) (lf 9297996782744185028662) (lf 131405666967751) (lf 131405666967751)) (node (lf 1990771) (lf 76974940848136) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 3375481) (lf 127557442535506) (lf 11476787339)) (node (lf 1071961176664260750) (lf 1008906378532012056) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108007568553951430) (lf 1008926169741606984) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872496543863466164280) (lf 936859782294880264) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013756563) (lf 107214061027368) (lf 12013756563) (lf 12013756563)) (node (lf 66524279021593) (lf 963856087936204828) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843423) (lf 882810539720867852) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 936856484565254164) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85835946946058649289785356) (lf 116561319460936) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 125357547602052) (lf 116553870278696) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911047) (lf 107758515421244) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 936856485773213734) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3293523) (lf 115461874925636) (lf 13221601413)) (node (lf 1035927981061849222) (lf 79169938063376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 47834460741651) (lf 8265006138411358617658) (lf 47834460741651) (lf 47834460741651)) (node (lf 68727597867123) (lf 747672307484622856) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537246853) (lf 3441023) (lf 10537246853) (lf 10537246853)) (node (lf 11289920815357227327522) (lf 116553870311448) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 138003407855771) (lf 9150539936938691559502) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056315) (lf 8560280116893024223240) (lf 2056315) (lf 2056315))) (node (node (lf 14295408773) (lf 123158389325864) (lf 14295408773) (lf 14295408773)) (node (lf 1126004372998078634) (lf 9150548916650155622428) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 843877) (lf 909808494965243924) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 134150351650836) (lf 8658067577) (lf 8658067577))) (node (node (lf 990879889489084556) (lf 1135020368882270286) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1035941177349128326) (lf 1008919572671741992) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638249700) (lf 1044942878508122180) (lf 15638249700) (lf 15638249700)) (node (lf 3195179) (lf 8117450191423830261802) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208417415) (lf 3277149) (lf 990906280519106630) (lf 11208417415)) (node (lf 57727112224777) (lf 85766739034136) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929206034056095482002) (lf 105558217130048) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 9002758780282980319240) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7600842263877932630150) (lf 927848735286345744) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134152768077972) (lf 864776894657396764) (lf 134152768077972) (lf 134152768077972)) (node (lf 53332555767885) (lf 108864469721158) (lf 53332555767885) (lf 53332555767885)) (node (lf 68727732084845) (lf 7748515293456293724172) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 31337759285257) (lf 107214598144054) (lf 31337759285257) (lf 31337759285257)) (node (lf 516143) (lf 1116988373152940072) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 1564708) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 107756703416356) (lf 3162371) (lf 3162371))) (node (node (lf 1269911) (lf 864770297587499024) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385855918146) (lf 1135030259721961512) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250187) (lf 990902975072010314) (lf 16846250187) (lf 16846250187)) (node (lf 3522871) (lf 1062950674377441336) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 134152767569976) (lf 1204357)) (node (lf 15100813469) (lf 79169937801232) (lf 15100813469) (lf 15100813469)) (node (lf 12249124504285601153092) (lf 1116988373153185838) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449731119) (lf 15570108511) (lf 7449731119) (lf 7449731119))) (node (node (lf 9664798854) (lf 3342701) (lf 1062964974739882066) (lf 9664798854)) (node (lf 15839084684) (lf 819750793317302296) (lf 15839084684) (lf 15839084684)) (node (lf 134705007206549) (lf 9150593972437638709312) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130743) (lf 1098953083654209544) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 138551552344088) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 837755297698627612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890928797) (lf 9127583752) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153060609606975708) (lf 129751768203276) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111115) (lf 954868679756505152) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 1135009369000722472) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 12819251250) (lf 16443613413) (lf 16443613413)) (node (lf 3293461) (lf 14093533220) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483101701) (lf 3391821) (lf 936857587298123844) (lf 2483101701)) (node (lf 1368103) (lf 9297942718657935556624) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297806) (lf 8265006136212335362102) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7718199347) (lf 6567707497755597504520) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624500363) (lf 3187075) (lf 9003056058540317540434) (lf 13624500363)) (node (lf 3154452497) (lf 102259682131992) (lf 3154452497) (lf 3154452497)) (node (lf 9076798001593970114710) (lf 981901273039798348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554745) (lf 8707773004689676255240) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220629) (lf 107215269134376) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 954848888547278876) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 945860934504169484) (lf 1843297) (lf 1843297)) (node (lf 2105567) (lf 8560181044298291658772) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663780156267462668) (lf 123158389325896) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 56630151028807) (lf 136347495497768) (lf 56630151028807) (lf 56630151028807)) (node (lf 15503777959) (lf 1564732) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 8560172046994641551398) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543577607) (lf 3424599) (lf 129755526299716) (lf 1543577607)) (node (lf 22542605918217) (lf 1134986279256653840) (lf 22542605918217) (lf 22542605918217)) (node (lf 102157552558725185994768402) (lf 1008908577555415098) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528306045013) (lf 882780298319003656) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5301739535) (lf 107215269134371) (lf 5301739535) (lf 5301739535)) (node (lf 12282388627) (lf 138546787221528) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029609626) (lf 9150593980134220103758) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 7231790286609372577804) (lf 8255135803) (lf 8255135803))) (node (node (lf 1677910023) (lf 837765199141748782) (lf 1677910023) (lf 1677910023)) (node (lf 35738222026781) (lf 9150593952646429409308) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 9932890132) (lf 942187) (lf 942187)) (node (lf 1056889) (lf 909818389160312868) (lf 1056889) (lf 1056889))) (node (node (lf 270359) (lf 1117009268907638868) (lf 270359) (lf 270359)) (node (lf 40136939708425) (lf 981901273039798312) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 909835989198389318) (lf 1925227) (lf 1925227)) (node (lf 3326251) (lf 936856486578520114) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3375457) (lf 127556637229126) (lf 1122313)) (node (lf 57728185999369) (lf 1008892084880637976) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132995624981) (lf 1135012667535720512) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114405) (lf 97865662087176) (lf 16712114405) (lf 16712114405))) (node (node (lf 1140957193) (lf 1008913528579162128) (lf 1140957193) (lf 1140957193)) (node (lf 31339772796967) (lf 954848888546983964) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555702301) (lf 630578720997998600) (lf 53332555702301) (lf 53332555702301)) (node (lf 68727329235005) (lf 9002893890470824935436) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10330428896601853558792) (lf 107214866546746) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564847) (lf 100060390408232) (lf 1564847) (lf 1564847)) (node (lf 1597603) (lf 945847187588923430) (lf 1597603) (lf 1597603)) (node (lf 3260675) (lf 127550328635428) (lf 3260675) (lf 3260675))) (node (node (lf 1237135) (lf 954842291477086224) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 819750794793762862) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 1704031) (lf 1941613) (lf 1941613)) (node (lf 3440955) (lf 8560172056890246201400) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1044942872669356092) (lf 1204359)) (node (lf 303139) (lf 1008885487810969616) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 9150539919346505515054) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 16375513183) (lf 16040911023) (lf 16040911023))) (node (node (lf 2885787659) (lf 3457393) (lf 15839395948) (lf 2885787659)) (node (lf 1433647) (lf 954858784151683096) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364884) (lf 136347495530568) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781943) (lf 107761266884616) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570256915) (lf 107212853280796) (lf 5570256915) (lf 5570256915)) (node (lf 35737953558553) (lf 864776895462899740) (lf 35737953558553) (lf 35737953558553)) (node (lf 1008927827197329564) (lf 1062954524547579912) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1056891) (lf 9932406804) (lf 1056891) (lf 1056891))) (node (node (lf 15944730714125) (lf 1008913531800387648) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 954868679756480552) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 114362028589112) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 16375513124) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3440975) (lf 7748542345840383574084) (lf 4630618117)) (node (lf 56628003266567) (lf 7084387473004291375120) (lf 56628003266567) (lf 56628003266567)) (node (lf 15034097870) (lf 1116992771199696950) (lf 15034097870) (lf 15034097870)) (node (lf 16443662515) (lf 7453151213295266594824) (lf 16443662515) (lf 16443662515))) (node (node (lf 42333143932933) (lf 3416479) (lf 129757942218856) (lf 42333143932933)) (node (lf 385041) (lf 105557948629016) (lf 385041) (lf 385041)) (node (lf 104576584825608357357961242) (lf 1008923970718318668) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641238713) (lf 1062963870396416008) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10182981044251920580612) (lf 13086851112) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33539064487979) (lf 1116978477548535836) (lf 33539064487979) (lf 33539064487979)) (node (lf 1585337444088922144) (lf 1098983321835044876) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056383) (lf 990906277163663380) (lf 2056383) (lf 2056383))) (node (node (lf 121506572230797) (lf 116561319460940) (lf 121506572230797) (lf 121506572230797)) (node (lf 98530627489893313900199942) (lf 117653516156968) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121032805) (lf 909834889686761540) (lf 8121032805) (lf 8121032805)) (node (lf 3309861) (lf 8560199068592405823526) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 9003056050843736145988) (lf 4765048839)) (node (lf 7046766631) (lf 1134986279256686608) (lf 7046766631) (lf 7046766631)) (node (lf 120410953392339) (lf 981886979388571706) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724936101522781798484) (lf 990866690986508296) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9731956871) (lf 79169333821456) (lf 9731956871) (lf 9731956871)) (node (lf 16308920467) (lf 1117009263874179096) (lf 16308920467) (lf 16308920467)) (node (lf 53332555817037) (lf 8265123247394833252438) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980598971) (lf 747674506507878412) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838659591) (lf 95668450983982) (lf 5838659591) (lf 5838659591)) (node (lf 1423172670715281436) (lf 837765192095219752) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1990885) (lf 93464864047140) (lf 1990885) (lf 1990885)) (node (lf 1056833) (lf 1044926379994693668) (lf 1056833) (lf 1056833))) (node (node (lf 221199) (lf 1008926176385433690) (lf 221199) (lf 221199)) (node (lf 1477237857281687560) (lf 981902372551442472) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 8255266859) (lf 13288333382) (lf 8255266859) (lf 8255266859)) (node (lf 3162419) (lf 120958225186866) (lf 3162419) (lf 3162419)))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 945870284513755210) (lf 22541666230281)) (node (lf 10994736874783047434250) (lf 100059182333976) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327672045637) (lf 981890277923455040) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443547861) (lf 7305739390291907379208) (lf 16443547861) (lf 16443547861))) (node (node (lf 114908697059465) (lf 95668450738200) (lf 114908697059465) (lf 114908697059465)) (node (lf 93696104730989123407855654) (lf 1116978477548240924) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718556701) (lf 860285394489851912) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658288700) (lf 111060070252556) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946378259) (lf 981891933633462330) (lf 1946378259) (lf 1946378259)) (node (lf 106115624272032) (lf 963870381587218472) (lf 106115624272032) (lf 106115624272032)) (node (lf 7852597349) (lf 882798991828877354) (lf 7852597349) (lf 7852597349)) (node (lf 3457287) (lf 13153894436) (lf 3457287) (lf 3457287))) (node (node (lf 2214830105) (lf 1116971880478343184) (lf 2214830105) (lf 2214830105)) (node (lf 1053955576127045770) (lf 9297996778346138517550) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315693645) (lf 134154378797172) (lf 7315693645) (lf 7315693645)) (node (lf 3277117) (lf 8560181064089500958776) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 1044949475108126776) (lf 155653)) (node (lf 4362346521) (lf 7084252365015470014480) (lf 4362346521) (lf 4362346521)) (node (lf 59929625469003) (lf 9150449847353957941294) (lf 59929625469003) (lf 59929625469003)) (node (lf 138554371817700) (lf 1044950575089516626) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 79791760605864921497911300) (lf 3342691) (lf 120959835799626) (lf 79791760605864921497911300)) (node (lf 12550758539) (lf 113254932480024) (lf 12550758539) (lf 12550758539)) (node (lf 134705007206611) (lf 8043708263219759530048) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147479) (lf 882780298319200264) (lf 8121147479) (lf 8121147479))) (node (node (lf 720655664502898824) (lf 13086851096) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669491) (lf 9297942725255005323292) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890978005) (lf 891817738707189768) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067180253) (lf 990906276626792460) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361555) (lf 107215269199936) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 102259413696552) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 945849386612178986) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 114362765885476) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3424585) (lf 120960238452796) (lf 1597579)) (node (lf 1400995) (lf 7084333429808762830864) (lf 1400995) (lf 1400995)) (node (lf 114912858300615) (lf 837769591349788726) (lf 114912858300615) (lf 114912858300615)) (node (lf 8657936489) (lf 5460866824533992112136) (lf 8657936489) (lf 8657936489))) (node (node (lf 10403029131) (lf 3309941) (lf 1099005866386817128) (lf 10403029131)) (node (lf 131403384938639) (lf 100060390408216) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672278) (lf 1135023662652096584) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528306077753) (lf 936857583271591944) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161191059) (lf 1008895937198424092) (lf 14161191059) (lf 14161191059)) (node (lf 35737953443865) (lf 85767007830044) (lf 35737953443865) (lf 35737953443865)) (node (lf 778331) (lf 747674510333100044) (lf 778331) (lf 778331)) (node (lf 974959) (lf 8560117993903508357140) (lf 974959) (lf 974959))) (node (node (lf 51129237020685) (lf 13086851144) (lf 51129237020685) (lf 51129237020685)) (node (lf 97926681115943859833552900) (lf 1135012667535654952) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 14966784056) (lf 16577798375) (lf 16577798375)) (node (lf 3440925) (lf 8560118003799113007142) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3195219) (lf 990906280384888900) (lf 10000343173)) (node (lf 819750800901554310) (lf 8265006115321614434320) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15034097808) (lf 864793387868880954) (lf 15034097808) (lf 15034097808)) (node (lf 16309182643) (lf 8559955857719852957704) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537246859) (lf 3359103) (lf 10537246859) (lf 10537246859)) (node (lf 1369129474180055056) (lf 1135012667535654936) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 138003542139083) (lf 1135030259721961548) (lf 138003542139083) (lf 138003542139083)) (node (lf 1121531563521933496) (lf 127552476479496) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10537312389) (lf 119859854393384) (lf 10537312389) (lf 10537312389)) (node (lf 138001260109995) (lf 9298113862040845713436) (lf 138001260109995) (lf 138001260109995)) (node (lf 1153045214564941984) (lf 891817739512496148) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958079) (lf 120956211920916) (lf 1958079) (lf 1958079))) (node (node (lf 720662262378037388) (lf 138551552344140) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 118211393151111) (lf 954876376337989672) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751456828358694338600) (lf 13154902084) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260711) (lf 127554489745446) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355786375) (lf 3539291) (lf 8707773038774536716358) (lf 13355786375)) (node (lf 7046766629) (lf 819740897712504856) (lf 7046766629) (lf 7046766629)) (node (lf 8043744303020015894674) (lf 9150593969139103825978) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664576213) (lf 91268592222216) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11745222791) (lf 864780748316999696) (lf 11745222791) (lf 11745222791)) (node (lf 16443187349) (lf 783712100156768284) (lf 16443187349) (lf 16443187349)) (node (lf 68725718605901) (lf 9298167939321234718810) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846119099) (lf 9395732492) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642887) (lf 1116988376039227438) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 954858784151683112) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 111057050353700) (lf 1892547) (lf 1892547)) (node (lf 17249018081) (lf 114361557778468) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319063) (lf 79167521751056) (lf 1319063) (lf 1319063)) (node (lf 43435877294091) (lf 1117012562409111592) (lf 43435877294091) (lf 43435877294091)) (node (lf 15906726059) (lf 945866978798223434) (lf 15906726059) (lf 15906726059)) (node (lf 3359031) (lf 114361557811256) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 120958627840056) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 837748699420753936) (lf 6510092321) (lf 6510092321)) (node (lf 51132458639373) (lf 1116988373153153070) (lf 51132458639373) (lf 51132458639373)) (node (lf 909391) (lf 14765514844) (lf 909391) (lf 909391))) (node (node (lf 79174032212100) (lf 3178861) (lf 9003056054142271029322) (lf 79174032212100)) (node (lf 15906201741) (lf 123151745089560) (lf 15906201741) (lf 15906201741)) (node (lf 134704470319253) (lf 8265096213702441074752) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130803) (lf 990866690986704904) (lf 16712130803) (lf 16712130803))) (node (node (lf 936836693155233928) (lf 117660831105048) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 7010591510958326464662) (lf 9150404801462079504412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733455517) (lf 945830694914506760) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104664527069) (lf 9002956940865608237068) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550627475) (lf 107215269232704) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 963872580610506792) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 891817741525762098) (lf 15906709733) (lf 15906709733)) (node (lf 3457297) (lf 120960238452772) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3244363) (lf 16375513148) (lf 1089541)) (node (lf 10773348921001831055364) (lf 7895990169053459496976) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912858267791) (lf 864791188845625398) (lf 114912858267791) (lf 114912858267791)) (node (lf 8255348851) (lf 8117197971152999383048) (lf 8255348851) (lf 8255348851))) (node (node (lf 13624270987) (lf 3424633) (lf 129756465823826) (lf 13624270987)) (node (lf 1071961176664227982) (lf 1116992771199516696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 999917328870719638) (lf 1135030259721961544) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13872528070710259417144) (lf 111059801817096) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161240211) (lf 107214597963816) (lf 14161240211) (lf 14161240211)) (node (lf 11511308769138242404392) (lf 981870486714122268) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1827035) (lf 891817738975625228) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 107762072190996) (lf 2105595) (lf 2105595))) (node (node (lf 85837127537679366701088780) (lf 117660831105096) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1026937276495052932) (lf 117653516124200) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 108864469516348) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 7748515307749944885286) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3342675) (lf 8560235113882099269700) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 954842291477479440) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 63228026200147) (lf 9150449853951027707962) (lf 63228026200147) (lf 63228026200147)) (node (lf 66528306159701) (lf 765686706262540296) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 702640716170477700) (lf 3473791) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289920813158002606098) (lf 119852807847960) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029675210) (lf 8043744299713359953998) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615723) (lf 8707854069482969071624) (lf 8389615723) (lf 8389615723))) (node (node (lf 954848892909928580) (lf 136350381572136) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1126004372998078618) (lf 9298122869240100470812) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 876645) (lf 114359142178836) (lf 876645) (lf 876645)) (node (lf 1056893) (lf 8707908119275567382548) (lf 1056893) (lf 1056893))) (node (node (lf 990878240020267148) (lf 963886881576763476) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1035945575395639430) (lf 1117005965339246632) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355080093924) (lf 1044942872669577284) (lf 136355080093924) (lf 136355080093924)) (node (lf 3244331) (lf 127554758180906) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355901063) (lf 3293533) (lf 1044949476047650886) (lf 13355901063)) (node (lf 3825541129) (lf 85767007469592) (lf 3825541129) (lf 3825541129)) (node (lf 1744981) (lf 954868679756546112) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 93467615510536) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1187857) (lf 954870333050617872) (lf 1187857) (lf 1187857)) (node (lf 16376021140) (lf 85766739132444) (lf 16376021140) (lf 16376021140)) (node (lf 68725987057749) (lf 1564767) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889558077) (lf 107761535320076) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 84626873552489231146975240) (lf 954870335600754742) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1581247) (lf 1135002771930857512) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 778276) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 111055640952868) (lf 3187075) (lf 3187075))) (node (node (lf 1269903) (lf 79169669234704) (lf 1269903) (lf 1269903)) (node (lf 99739700883462732043010058) (lf 1135043453861691432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250155) (lf 1098989372571549770) (lf 16846250155) (lf 16846250155)) (node (lf 3277113) (lf 7305793459875714990136) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 8707908139066776682552) (lf 1335429)) (node (lf 12953329809) (lf 954842291477217296) (lf 12953329809) (lf 12953329809)) (node (lf 12249052438445024641036) (lf 1135002771931103278) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040943823) (lf 15839256684) (lf 16040943823) (lf 16040943823))) (node (node (lf 9664798852) (lf 3285391) (lf 1098993771758911570) (lf 9664798852)) (node (lf 15839084684) (lf 864786790262095896) (lf 15839084684) (lf 15839084684)) (node (lf 134704470204565) (lf 9298167925027583557696) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880279) (lf 7305793433487435923464) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570207763) (lf 107212853018652) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 8264979100320919928860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218653) (lf 990896930509520904) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606910172) (lf 134149814779916) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14698373275) (lf 954870336271843392) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 105557948629032) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 11946156082) (lf 15906676933) (lf 15906676933)) (node (lf 3326229) (lf 14764703780) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3490125) (lf 108864805060676) (lf 4630585349)) (node (lf 30239724216359) (lf 7084369458605781860368) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125265038) (lf 9150449851752004452406) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577896691) (lf 666607515668217864) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 3219847) (lf 127558113624156) (lf 1155085)) (node (lf 385065) (lf 1008908577555300376) (lf 385065) (lf 385065)) (node (lf 1794139) (lf 1008922871206674508) (lf 1794139) (lf 1794139)) (node (lf 136905775456441) (lf 13959757832) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15944596496403) (lf 10939334696) (lf 15944596496403) (lf 15944596496403)) (node (lf 16711688377) (lf 963856087936237596) (lf 16711688377) (lf 16711688377)) (node (lf 1585337444088922204) (lf 12818939916) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105535) (lf 936859783100186644) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736230924) (lf 136350381572168) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 43435608825863) (lf 138546787188776) (lf 43435608825863) (lf 43435608825863)) (node (lf 9076870068535266164902) (lf 778300) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195173) (lf 9002893904764476096550) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3473751) (lf 134153572876356) (lf 2617319431)) (node (lf 57727112241189) (lf 963849490866470928) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438002440724053245970) (lf 1135009369000837178) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936103172250681444) (lf 891787497707962376) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3154239495) (lf 13086818339) (lf 3154239495) (lf 3154239495)) (node (lf 16308953267) (lf 981897974504865816) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956382669815962) (lf 8265105231896812109908) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 7748299120674179547148) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691192343) (lf 864786796906020910) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311931) (lf 9298167905236374257692) (lf 68723839311931) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 990873288258060308) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034785) (lf 114360349671460) (lf 8658034785) (lf 8658034785))) (node (node (lf 270351) (lf 1135023667417153620) (lf 270351) (lf 270351)) (node (lf 57729259986953) (lf 1008922871206674472) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742795) (lf 114362498408518) (lf 7315742795) (lf 7315742795)) (node (lf 3178801) (lf 107764085456946) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40133852209159) (lf 3408225) (lf 129755660517446) (lf 40133852209159)) (node (lf 1400875) (lf 1116978477548142616) (lf 1400875) (lf 1400875)) (node (lf 64327135158341) (lf 927847081589702720) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114389) (lf 8560090965708674318344) (lf 16712114389) (lf 16712114389))) (node (node (lf 10035172900632860393480) (lf 1116999919636250640) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 30239992635415) (lf 963856087935942684) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057693) (lf 666607515869544456) (lf 68725987057693) (lf 68725987057693)) (node (lf 68726792364093) (lf 936857583540027404) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10330428900450345598984) (lf 107214866579514) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1581121) (lf 100060658843688) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 12819152934) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 129749620326436) (lf 3285391) (lf 3285391))) (node (node (lf 1564823) (lf 963849490866044944) (lf 1564823) (lf 1564823)) (node (lf 129207314800843) (lf 8264961095818015064110) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389501035) (lf 1827024) (lf 8389501035) (lf 8389501035)) (node (lf 3506491) (lf 8707746009480191049784) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 1098986069003108412) (lf 1335431)) (node (lf 319523) (lf 1116971880478474256) (lf 319523) (lf 319523)) (node (lf 61028197556295) (lf 9298113871936450363438) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 1062970465587028060) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033271307) (lf 3482023) (lf 16376266868) (lf 5033271307)) (node (lf 3154468903) (lf 1008901980485435416) (lf 3154468903) (lf 3154468903)) (node (lf 1098995421161226388) (lf 138546787221576) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577650871) (lf 8560172030501967134728) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570453523) (lf 107212853313564) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023607) (lf 7822284264148849655836) (lf 66524816023607) (lf 66524816023607)) (node (lf 1135030266232520860) (lf 1098983321566609416) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056887) (lf 7231871355800711905300) (lf 1056887) (lf 1056887))) (node (node (lf 33537051025421) (lf 1116998271643877440) (lf 33537051025421) (lf 33537051025421)) (node (lf 42336097181701) (lf 963875879145439272) (lf 42336097181701) (lf 42336097181701)) (node (lf 7047274567) (lf 114361558097976) (lf 7047274567) (lf 7047274567)) (node (lf 3490073) (lf 1062977062656868388) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 111063828348996) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 837748700360425488) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 123159329751184) (lf 1135007169977614390) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577880275) (lf 936830095480487944) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887580933094851559428) (lf 3441021) (lf 134155988795496) (lf 9887580933094851559428)) (node (lf 4362412049) (lf 105558217064472) (lf 4362412049) (lf 4362412049)) (node (lf 104576584825608357357895706) (lf 1135024762163740748) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956185273) (lf 115457848393736) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182981046450943836164) (lf 113262784528424) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 94905178124558541550665754) (lf 1134992876326453276) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345474257) (lf 81370236092436) (lf 141302345474257) (lf 141302345474257)) (node (lf 2023663) (lf 1062963871201722388) (lf 2023663) (lf 2023663))) (node (node (lf 88521223348365) (lf 117660831105100) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217785703672605851654) (lf 119852807847976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032777) (lf 909834883244310596) (lf 8121032777) (lf 8121032777)) (node (lf 3326245) (lf 13960003622) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79187223900077411688054791) (lf 3391835) (lf 9003074065242245660740) (lf 79187223900077411688054791)) (node (lf 31338833174537) (lf 8043744265628499492880) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410819158163) (lf 1008908577555447866) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724936103172250566740) (lf 1044909887320260616) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11745239183) (lf 783715955024183312) (lf 11745239183) (lf 11745239183)) (node (lf 8929061901273685835922) (lf 1008926169741606936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 9298140915524447191126) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 76969840771084) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 954858789453594670) (lf 5838921751) (lf 5838921751)) (node (lf 1423205656265465914) (lf 864786790262095912) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1876163) (lf 105015708942372) (lf 1876163) (lf 1876163)) (node (lf 8657838145) (lf 11408850980) (lf 8657838145) (lf 8657838145))) (node (node (lf 188431) (lf 1135026965952036954) (lf 188431) (lf 188431)) (node (lf 1477237857281671176) (lf 1008923970718318632) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7181262891) (lf 990900782491205702) (lf 7181262891) (lf 7181262891)) (node (lf 3227955) (lf 127555295051826) (lf 3227955) (lf 3227955)))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 13960298570) (lf 40133852274697)) (node (lf 10994736881380117200906) (lf 102258474024984) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51132995510293) (lf 1008911876090331200) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298276040563618513108) (lf 936849886690082824) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88520417976457) (lf 107214597963800) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855638) (lf 1134992876326158364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718491165) (lf 860288693024784392) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792889672121417788) (lf 8117477196528920117260) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1946378251) (lf 1008913531397734458) (lf 1946378251) (lf 1946378251)) (node (lf 140750441922744) (lf 1008906378532012072) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047258181) (lf 891817740988891178) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 1044942872669356068) (lf 3178761) (lf 3178761))) (node (node (lf 2214830097) (lf 1134986279256260624) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173196812426) (lf 864786790799114286) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389501005) (lf 14094426194) (lf 8389501005) (lf 8389501005)) (node (lf 3350935) (lf 111063023042616) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3506497) (lf 1062963873617641528) (lf 90119)) (node (lf 6509830169) (lf 702640711539064848) (lf 6509830169) (lf 6509830169)) (node (lf 51132458688525) (lf 9298023799943902789678) (lf 51132458688525) (lf 51132458688525)) (node (lf 1957999) (lf 1062964973599031378) (lf 1957999) (lf 1957999))) (node (node (lf 79791760605869319544422404) (lf 3178857) (lf 127556905664586) (lf 79791760605869319544422404)) (node (lf 15772115115) (lf 116553870016536) (lf 15772115115) (lf 15772115115)) (node (lf 121510330785941) (lf 9150512907644345892928) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147447) (lf 909801896486076424) (lf 8121147447) (lf 8121147447))) (node (node (lf 7674566190327676371080) (lf 113262784528408) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 101717107859607) (lf 6863008536317934354460) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218715) (lf 909832137216704520) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719085) (lf 1062963870664851468) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361547) (lf 105558217064483) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 102259682132008) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 12819185706) (lf 7852564549) (lf 7852564549)) (node (lf 3260685) (lf 13556596772) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3457353) (lf 14093533244) (lf 1335443)) (node (lf 1466531) (lf 783705504831881232) (lf 1466531) (lf 1466531)) (node (lf 131405666967755) (lf 8264979114614571089974) (lf 131405666967755) (lf 131405666967755)) (node (lf 893033) (lf 630578718649188360) (lf 893033) (lf 893033))) (node (node (lf 11476770955) (lf 3342709) (lf 1099008065410072684) (lf 11476770955)) (node (lf 855780147877691534) (lf 100060658843672) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248573974) (lf 981902372551442504) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 113643749955258445950943288) (lf 108860778528776) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013723795) (lf 1008913529384468508) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023593) (lf 927827290380369948) (lf 66524816023593) (lf 66524816023593)) (node (lf 778327) (lf 765688908842614796) (lf 778327) (lf 778327)) (node (lf 974943) (lf 9932603412) (lf 974943) (lf 974943))) (node (node (lf 51131384569877) (lf 113262784528456) (lf 51131384569877) (lf 51131384569877)) (node (lf 125358554259650) (lf 5100863528) (lf 125358554259650) (lf 125358554259650)) (node (lf 15638257863) (lf 1044940129259290680) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 882796790993616934) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3227987) (lf 1044949475913433156) (lf 13221568645)) (node (lf 1035927981531652258) (lf 9150449830861283524624) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728595) (lf 864793388137316410) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 8707529810309797806088) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731940485) (lf 3383707) (lf 9731940485) (lf 9731940485)) (node (lf 1466419) (lf 5100863512) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 1135043453861691468) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315186360) (lf 129751499767816) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 117108525670533) (lf 123151745089571) (lf 117108525670533) (lf 117108525670533)) (node (lf 138001260044443) (lf 8043744272225569259548) (lf 138001260044443) (lf 138001260044443)) (node (lf 9445746397716005126304) (lf 891794096455729172) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 9445859000902036996286) (lf 127553281785876) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117288054694580748428) (lf 954876383787122766) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1035945575865442498) (lf 963883575726948392) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136355080093924) (lf 13154115652) (lf 136355080093924) (lf 136355080093924)) (node (lf 3309863) (lf 101166478721066) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3178845) (lf 945870284245319750) (lf 11208351879)) (node (lf 31338833158153) (lf 837755296490422296) (lf 31338833158153) (lf 31338833158153)) (node (lf 8929188018558074372242) (lf 9298167921729048674362) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549875) (lf 8117315064743311228936) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892706439) (lf 878307490117713936) (lf 13892706439) (lf 13892706439)) (node (lf 12349489300) (lf 819740897712603164) (lf 12349489300) (lf 12349489300)) (node (lf 51133398229021) (lf 9298276029010826690656) (lf 51133398229021) (lf 51133398229021)) (node (lf 9298289549712696230074) (lf 7453367388276404027404) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429905047) (lf 1135002774548742190) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 963865983540641832) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 13959421988) (lf 1892515) (lf 1892515)) (node (lf 17249018049) (lf 12348489764) (lf 17249018049) (lf 17249018049))) (node (node (lf 1319055) (lf 783705503086870544) (lf 1319055) (lf 1319055)) (node (lf 58829979623499) (lf 1135026961187029032) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943819) (lf 13557555274) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 12348522552) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 127555697705016) (lf 1106053)) (node (lf 10805813393) (lf 864770297587630096) (lf 10805813393) (lf 10805813393)) (node (lf 59928551661581) (lf 954858784151928878) (lf 59928551661581) (lf 59928551661581)) (node (lf 909359) (lf 14764728412) (lf 909359) (lf 909359))) (node (node (lf 79174032212100) (lf 3244397) (lf 14094565458) (lf 79174032212100)) (node (lf 1392780) (lf 136347495235608) (lf 1392780) (lf 1392780)) (node (lf 134705007206597) (lf 9150539929242110165056) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130791) (lf 1044909887320457224) (lf 16712130791) (lf 16712130791))) (node (node (lf 936836693155217544) (lf 119859854393368) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9076653869361651925158) (lf 9297978754052024352796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766813) (lf 9127321608) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131228) (lf 120955675049996) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698111123) (lf 927848738507571264) (lf 14698111123) (lf 14698111123)) (node (lf 1614019) (lf 1008908577555300392) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 114362028539954) (lf 16443580645) (lf 16443580645)) (node (lf 3178773) (lf 127557308317732) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3293515) (lf 1062977062656868412) (lf 872488965)) (node (lf 10773348921001831055364) (lf 8264925050528321617936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532717255) (lf 864791189114060854) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 666607514057605128) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476885643) (lf 3449251) (lf 134154512400466) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 1135007169977434136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951382) (lf 1008919572671742028) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872528070710125199416) (lf 8117477194329896861704) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14161436819) (lf 107214866432040) (lf 14161436819) (lf 14161436819)) (node (lf 12953526455) (lf 1008892084880998428) (lf 12953526455) (lf 12953526455)) (node (lf 1827031) (lf 891789698409218060) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 8560172037099036901396) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280084) (lf 119859854393416) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 119852807815208) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 111057050353724) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 107763280150566) (lf 3490079) (lf 3490079)))) (node (node (node (lf 882786900221427845) (lf 3359063) (lf 120959433146436) (lf 882786900221427845)) (node (lf 2751782949) (lf 1008885487811231760) (lf 2751782949) (lf 2751782949)) (node (lf 50033483997203) (lf 102259682246714) (lf 50033483997203) (lf 50033483997203)) (node (lf 68727597867109) (lf 828737101985251336) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 11289920815357025861650) (lf 123151745384472) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8191345281055680184474) (lf 8265105228598277226574) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615707) (lf 8707908112678497615880) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237015) (lf 136352529055784) (lf 1237015) (lf 1237015)) (node (lf 1126004372998013082) (lf 8265123215508996046876) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942181) (lf 945837291984273428) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 9003056024455457079316) (lf 8658067553) (lf 8658067553))) (node (node (lf 990879889489035404) (lf 981901280086278228) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8486466157489704943750) (lf 1135020364117164072) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16644907238) (lf 1062957277017636932) (lf 16644907238) (lf 16644907238)) (node (lf 3260715) (lf 101167015591986) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13356032135) (lf 3342685) (lf 1062963874557165638) (lf 13356032135)) (node (lf 7046897705) (lf 927827290380009496) (lf 7046897705) (lf 7046897705)) (node (lf 51132995625029) (lf 1008911876090298432) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980582645) (lf 8560054936911655288840) (lf 16980582645) (lf 16980582645))) (node (node (lf 1140973581) (lf 963877532305375248) (lf 1140973581) (lf 1140973581)) (node (lf 16376070292) (lf 85767007567900) (lf 16376070292) (lf 16376070292)) (node (lf 53332555767837) (lf 127556167467103) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329366109) (lf 8117450174931155845132) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330320810210796666888) (lf 1135014320695902262) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1564859) (lf 837769590141796392) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 120952655151140) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 13959135268) (lf 3219847) (lf 3219847))) (node (node (lf 1564827) (lf 79169937670160) (lf 1564827) (lf 1564827)) (node (lf 99740291179273090748661770) (lf 7084369475098456277038) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772246187) (lf 115462680338514) (lf 15772246187) (lf 15772246187)) (node (lf 3359035) (lf 936856486981173304) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 114362363183164) (lf 1597573)) (node (lf 15100813457) (lf 963849490866176016) (lf 15100813457) (lf 15100813457)) (node (lf 12249124504285601153036) (lf 8265069182209072152622) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943791) (lf 15838576735) (lf 16040943791) (lf 16040943791))) (node (node (lf 1138699) (lf 3375473) (lf 14765654108) (lf 1138699)) (node (lf 15839084684) (lf 95662343831576) (lf 15839084684) (lf 15839084684)) (node (lf 1098999269653364932) (lf 9298276011418640646208) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880247) (lf 936856483759947784) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422740499) (lf 783715955829489692) (lf 3422740499) (lf 3422740499)) (node (lf 1515577) (lf 9150422815860589019164) (lf 1515577) (lf 1515577)) (node (lf 139103053717661) (lf 990866691188293640) (lf 139103053717661) (lf 139103053717661)) (node (lf 1139548161054703836) (lf 8707854071681992327180) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8043618171440365453450) (lf 963877535526600768) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 105558217064488) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 882810542673657912) (lf 16443547845) (lf 16443547845)) (node (lf 3375385) (lf 15570108452) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409392645) (lf 3359055) (lf 8707755023276515573828) (lf 1409392645)) (node (lf 30239724199943) (lf 819734301850910736) (lf 30239724199943) (lf 30239724199943)) (node (lf 8781650092016033906830) (lf 9298023804341949300790) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 7231790284410349322248) (lf 16846332147) (lf 16846332147))) (node (node (lf 42333143932939) (lf 3375485) (lf 129757136912476) (lf 42333143932939)) (node (lf 4362461201) (lf 1116994970222805016) (lf 4362461201) (lf 4362461201)) (node (lf 51133398278219) (lf 1135023662652096588) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283625) (lf 990906276358357000) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15944596496389) (lf 13086818344) (lf 15944596496389) (lf 15944596496389)) (node (lf 136352328261814) (lf 981870486714155036) (lf 136352328261814) (lf 136352328261814)) (node (lf 12987084341976450695200) (lf 9396019212) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056439) (lf 945870280889876500) (lf 2056439) (lf 2056439))) (node (node (lf 86322065875085) (lf 138551552344136) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687883271) (lf 113254932774952) (lf 56630687883271) (lf 56630687883271)) (node (lf 1908841) (lf 120952655151164) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 108862791794726) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3490135) (lf 8707854102468317904964) (lf 4764803079)) (node (lf 3825541159) (lf 1008885487811264528) (lf 3825541159) (lf 3825541159)) (node (lf 102158438020455122562727954) (lf 954865381221695546) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936103172250681428) (lf 114358336389128) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5301985295) (lf 878287698908119056) (lf 5301985295) (lf 5301985295)) (node (lf 12550824083) (lf 1008919572671741976) (lf 12550824083) (lf 12550824083)) (node (lf 1810525) (lf 8265123246295321624660) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 81373255860236) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838675991) (lf 878307492130979886) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860061) (lf 9298275991627431346204) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 1044940126843371540) (lf 1892581) (lf 1892581)) (node (lf 8658034753) (lf 11140382756) (lf 8658034753) (lf 8658034753))) (node (node (lf 778273) (lf 1008923977362178134) (lf 778273) (lf 778273)) (node (lf 57729259970569) (lf 1117009263874179112) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 945864786217418822) (lf 7315742763) (lf 7315742763)) (node (lf 3211569) (lf 108863597101106) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13745036271621) (lf 3440993) (lf 134153707094086) (lf 13745036271621)) (node (lf 10994520702000933650442) (lf 1134992876326060056) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 46734814781461) (lf 954868679756578880) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549861) (lf 828737102253850632) (lf 16980549861) (lf 16980549861))) (node (node (lf 79724190736521) (lf 1135014318145765392) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633258023) (lf 981870486713860124) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718556749) (lf 666607518017028104) (lf 68725718556749) (lf 68725718556749)) (node (lf 114852675792889672658419804) (lf 108861046964236) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10330428900450345582600) (lf 927848738104918074) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4362575929) (lf 927841584031383592) (lf 4362575929) (lf 4362575929)) (node (lf 1876069) (lf 11140849702) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 134148203708452) (lf 3293443) (lf 3293443))) (node (node (lf 1564815) (lf 981863889643962384) (lf 1564815) (lf 1564815)) (node (lf 1053962173398212802) (lf 9297978763947629002798) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742797) (lf 120960238477404) (lf 7315742797) (lf 7315742797)) (node (lf 3522875) (lf 936857586492817464) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3260743) (lf 13288128572) (lf 1597575)) (node (lf 352291) (lf 1134986279256391696) (lf 352291) (lf 352291)) (node (lf 12322920488879339945998) (lf 9150593962542034059310) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1076488969238724782) (lf 1098999268176199772) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5033287691) (lf 3506545) (lf 1044956073788506204) (lf 5033287691)) (node (lf 25841409253391) (lf 1116988373152940056) (lf 25841409253391) (lf 25841409253391)) (node (lf 9003002017000365523092) (lf 1008919572671742024) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2039929) (lf 8707745983091911983112) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 927848736091652124) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 8265006121918684200988) (lf 31339772715033) (lf 31339772715033)) (node (lf 1135028616763703452) (lf 860268902083624972) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056863) (lf 7748380189865518874644) (lf 1056863) (lf 1056863))) (node (node (lf 18143888187405) (lf 1135012667535654947) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681115943860034904130) (lf 981890277923356712) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274535) (lf 945860937456959544) (lf 7047274535) (lf 7047274535)) (node (lf 3522841) (lf 1099008059235991588) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630683653) (lf 3490127) (lf 8117477227315245695044) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 864770298124697616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027440272) (lf 8265123229802647207990) (lf 14027440272) (lf 14027440272)) (node (lf 16577880243) (lf 7748299118475156291592) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887797105876965343236) (lf 3473789) (lf 134156257230956) (lf 9887797105876965343236)) (node (lf 532521) (lf 954868679756480536) (lf 532521) (lf 532521)) (node (lf 121510733439179) (lf 1008926169741606988) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315284712) (lf 8707809033486695284744) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537312403) (lf 116561319460904) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550600218) (lf 8265069172313467502620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890896033) (lf 747678908379611156) (lf 123709890896033) (lf 123709890896033)) (node (lf 2023647) (lf 1098992668220751892) (lf 2023647) (lf 2023647))) (node (node (lf 121506840682645) (lf 119859854393420) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821732469624815622) (lf 123151745384488) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121032745) (lf 114362364190788) (lf 8121032745) (lf 8121032745)) (node (lf 3162407) (lf 1044949473900167206) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3440987) (lf 936859786455629894) (lf 9597689991)) (node (lf 57727112241161) (lf 8265105194513416765456) (lf 57727112241161) (lf 57727112241161)) (node (lf 133604958691475) (lf 1116994970222952506) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104933028083) (lf 1062924286098178056) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892722831) (lf 878297594512916496) (lf 13892722831) (lf 13892722831)) (node (lf 12416606357) (lf 1117015860944044056) (lf 12416606357) (lf 12416606357)) (node (lf 53332555816989) (lf 9298167937122211463254) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 1044912086343516172) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159251) (lf 954870335063883822) (lf 12282159251) (lf 12282159251)) (node (lf 1423205656064114716) (lf 95662343831592) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1876131) (lf 6375833636) (lf 1876131) (lf 1876131)) (node (lf 17249050873) (lf 97860561813540) (lf 17249050873) (lf 17249050873))) (node (node (lf 778263) (lf 1117015865977405536) (lf 778263) (lf 778263)) (node (lf 1663051) (lf 1117010363385823272) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1098987173548294214) (lf 16040960235) (lf 16040960235)) (node (lf 3277107) (lf 882806686598266936) (lf 3277107) (lf 3277107)))) (node (node (node (lf 40134926016521) (lf 3539297) (lf 990906280787542090) (lf 40134926016521)) (node (lf 12550791339) (lf 105557411561496) (lf 12550791339) (lf 12550791339)) (node (lf 64327672045589) (lf 1116998268757835840) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 101164197019656) (lf 2023543) (lf 2023543))) (node (node (lf 114908697043081) (lf 107214866432024) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407757334) (lf 6862972507520915324956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 105181121531399715726983244) (lf 105012487749640) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 114852675792886373586534460) (lf 8707773006888699510796) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3959660571) (lf 1135009369000796218) (lf 3959660571) (lf 3959660571)) (node (lf 1153027620231119008) (lf 1116992771199516712) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047258149) (lf 114362028474410) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 1062957271447273508) (lf 3211529) (lf 3211529))) (node (node (lf 4362346525) (lf 702640709391581200) (lf 4362346525) (lf 4362346525)) (node (lf 51132458688581) (lf 864786791067549742) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788191944845590604) (lf 14093639762) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3375425) (lf 945870283305795640) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p31255 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8b631390110aee10b48098fcf0b2a3fc4116839f102a1de43dd8f670436454c8a3439f870e0e7c2369126a21f15742ab83ca911b223445988809f9f10b480991490abe157488b8ff1008e00ac887862f0c62402c0978fcea21f3d9c8878f23222e3fc4023912aa2b3165414c512b8b2a404421690130aee15748ac912aa21f3d9c21690132292157c2ae91171fe2011c01581231f9e18c42bb85952022452c115910f22b311b41d4422b843608aa8a5c2651ecd44c610d9130a22f456421690130aba15648a587b30eda210c8ae8043008a3b8c7918403081a12047fe900d222e0ff28aed14b0f761de440a91591ece01041c39149085a404c2bb855f0aba155c01591571e4612041d183d120023fe404683cb01fe109477184031ff9455e08887bb0ef220543d9876d10860e1c21690130aee048c0928fcf201618c423a84550746128c8ab514ba2963d9a8accf6700820e1c10d842d202615dc8ac80451e46457489151599ece010410d9149085a404c2bb855f0aba00ac8ac915d902a1de43dd9146a2b7066409e5159870e448c1d28f2308ea049480551578aba155c1e883cd1ff1455607f9000a2a716547b380411fe145268a48f6700823fc48a7c5950c4e40428a4d149229e3d9a8a8c8a9111d453e0318fa3043a15dc12a822ea2933d9c02880651ff21ecc3b687bf00c63e8c10e859d04aa08f48a4914d853a3f1a8a4c0651ff216743d9876d00a21eec3bc881510320e242bb8627202216541468ff11dc60f441de83a10836100c87b8ffca28b1bc432d442d8aee164c2cb90111ece3fc41c38041228a45248a687bb085a1de440a85f7074145367b385971fe2452e0208577228545268a28f670b2e3fc4020821b0b2640442bb855d0aae0f441eb90011ff239fc03283cb084a3ff42ea842d228f099411751459ece165c7f88041070e164c80885772282451411683a0a28b3d9c2cb8ff1008215dc40a87790f76450e13290d2a2831004207882b9ffa02a4771442d8f761de440a87b30eda20647b385971fe201041c3858f201e15dc2ae855910563c8c21683a10802102c2078ffd201a3b8c80081c30092033407f8e7f07f644ee20d84251ff2167402b83bc885b165c7f8858f201e157c2ae85571b4236941e883d720023fe473f806507960114216802b21e6040c046482b8f761de440a87b30eda20ac7b385971fe201041c3858f201e15dc2ae855722763ff420083a107a20f5c8008ff91cfe01941e5841b07de02747718043225144ee2cb8ff10aba15648a0913b07f945067b385971fe201041c3858f201e15dc2ae855707460f441eb90011ff239fc2128065079544ee23b847d201a12fc805512b807a086c88e910f9fce1ee437887751146196a408c69d02ce0c42116d10f1ffa44ec40a87790f7620443b8878501523b8c8958577012e08b405f510fa25615dc88788150ef21eec8a0512b80823d9a887c3870aee155c04b80250032443c80985930b1e40448078f670baa0f447fc83cb08360fbc415876d0f661704869510f870e15dc1d2846d0ab600940108475201611a48a18ff907a6443c8008e7f22563b8a8a1c0250ab6008423484b5070e15dc2ab809700320f2c20d83ed10561db43d991419ece44b610d8230a21f12d41c3809707a20f4c8078e7f225a163407690110baa02fc88783f0a2770e1c2bb855b004a00840548ee300760e94236913b1ff20f44807858f202611ec23a900d227f402c89ec4bf08d144ee2ab802500320f2c89cc425200144de41588b3101944ce0798e7e845b02a4771803b01663f1c10f9133045a3d9a89acff9084a0f2a899c0ed0032004403f808f1cfd44c601c8230a25f189c807512d80320044046512b80320044894c0ff0119449e1c391231e460084008839f074211ec01d900d1dc644960e1814ca247161c01f8481074944862b7855b0759447e23c8115027944762c48230a2371a740b384aea23308040f085370f56231c4395117896a12fc805838d0c5e045422b5115827a444e3dc8791912a1e42888c43f2001443e41588b30f05443635886b70e8d442e02583aaa213055c342910782ea441635691038f3a21f4458510186d2055434382ff0d5a43fe3f288c71155025636c84d0812702540078092a1fb14ac2a450f7872643da87dc5a9060e01ac12550f98baa10142ff50f78bde02cc1fd50f58aea187c31b8746a1e7048408f81f88867187421942ab86e60aaa865c5310c3a10da38cc1b7037a03140fc811f21951c5e38b872d0e31432e11180cd005606dc0de90ca90431f1c4388820a1e322cc41550ef8eda2062443c8191166221a24ac38f09291f2645987c8a1db1dd442450eb8b3a0ef2444c76f111143a62c890e48fbf1dd43ef481b8ede206a873c5ff105622cc44647c1916a1f02872c38f075512562cb849507590a9e1b982a6905f1de441747cb8f8222d43e550e38ea61aa23eec8b30f7d1f363ee88a90f991e3643c889d0f1943860b081650055437e0b1815f00550e061b68380a1bb1b640c584d0a1b701bc12550d98fde231c45b50d7837206fc0fc50d587a20f5c75350d3843608b2868c7350e5a0a141a750cf8e6a1cb40c4834c91bf237c47382bb12ad237e15c82c311bd433603390cb80d607e2864c04b0759431e8638f13081a42da863c40f08163c3a862c20d06f1) (ReplayFast.packedGroup 6 0x47361088380a3971e4c45251c98b2a0eb28e3c747054a07e28e2c2270db61b5416e51c381ca038401543a3870e0e8a8e0c565003e09228dfc5230eba14da8dec5110a8943460c890d09e831d7427781391c6a45248dd4f1f9e3e11e423a8f2c9e3f3d04240904a954b3c7c5528a8106362dca552c32515493eb636c850f0e253c7e55d8c2d063e2e52233c39508cd3c7678e8f1f09023eb278ec47908ea3c728ddc1ff06a646e60bf81aea09b120423c904ca36f16342e651b58eaa13bc71a91b3840221fc0d787a990161ea27e0c6db069514ee291853a9d1b41447a3847d2169390e43b88ad915e22b271ac523040213bc29b4e2d9c5a38d453f831d14f538d6194832316e138b61958321064e2a8a712c0c903992b0e5618e2d034e06a47124e2d9c86068c7164e278b521722561ce351c4e069474644678c8a119a556cac315593ed60c380c503893c867908fc108ee3ed2233c12f08cd46c68d88b5309d62cea8d8c4ef09f2330a8d7c3930bde15d261ac565003e092a1a6c36f06991f4e2eb809b0aaa09ec44287fd0fa52b0e561832506362dfa561cba3063e30d2556caad151e0c6456151ad824a11a28d5c017003e022a8d4d1a32349469e00d808aa34b018c12551a38b6216b43a351a184fe0d2a166c2210599467e23b8e9aa33b0e540928466a3371b6c1a6519998fe2cec1a98c5e86ff1d8c1bf50d7872a119a552caa506322aea3c0c8710f011cfe3a0873f21ad465e18981630121465611185a9048d0d3e1b7834ea3270dbc36d834ea32306240e5518f841e032408542ad86e60ab28c6c36d04220dea8c5c57d0b89462610f809b04ed3c5e1548eff8c36185c2ba4efd843e026c13e4ef19de241441ea90349de30f5c1e990729ddf3bf47788eef08023c5a778cefd1dfe0ffc778518787ae15f41d14eff880a3bf677f8efd08163b9a8c2c7370e5a1b1a8c1c74d0df54606203840320ad45fe01d917aa2fb087c050827ca2f7160c1d2481590e22052424c115007a11e488e911302751e4e4388792845f162410d88491086225445987b9114208bc8bcc32b0cb145de40b87958ffa1e528bac5610ac61b9a86dc5b321b545ce2c685a9228d22361b68769111945c63b18714a2df1da410c8380a2db1d8c1c0516b8ea20de229cc5230eb214e28b4c21507011c6606480c50e32019c01551678b0a175c10f809b226209ec3e487b2a2cb451c3af8746a283085c8a045498ed215228b1c6b50d7a1d1a8b0c0a104f51f6e140828307f9043e45987da8213043c0f38108944b0ad415f8a248a9314ac10c8548820f037c083505da2c216242c2905ca2c33dfc2c08f80a2bf098c12c8f50901f15d432f860485fb0da417e439f873e203a8aec0350741455e821840b212d454e05483f8a29f148c29c81ad229321d43d1c8bb0f45451e36b86d50ae9450606e810c8493088c124513b81520fea86dc22321b53c1e7839049227640e2783d141080610047835141a102103c77c4eab9d2e3aec2008eaa87070db41c1513f8b1e1aec2e4513d830212f289dc40908023ba2219c53101d210ca89cc0a907f944d6403887b90fa21ea895c04921e600aa894c52b0a2615121d5c04d0755223e3368712911b08641c1482b81ba073e10a8104839b07340f181ce8f7f155444685fe8eff0c9418f8c2e8ef315fc117477584a61dc6869876f810a1db63da839f916a1dfa116c577045a403c2c88f671fe2086c02082311fce1eec3bc88150f721dd445187b70ee2223c116900f0b223fc41c38f670082163c809858d202215dc378839f074a17fc41585d51ff90e7e116900f0b1e404c2c88ff10b1a40442bb855d0ab210048a0840b1ffa403441583fd228a12fc317900a845b15dc1168e7f22523d9c10d826b073e3e8c8a78ff122221db43df822f07ae1ed43b7877f22550e7e8a7839e9033066428f442d833212d4374851e873f08b473f8f6704d6086c8948577045e08b473f8ff107ae10b4894839f1ffa0e2c80985770f761de440a83a10746100c1ff846d09022064771900d1e4601bc02481c322ae053240cc22d1cfe3fc41eb8f6704d6086c89485771ff2015c888876d103203b4042877f0ede1ed4117511184361ecc1174819845a39fc7fc80571fe20f5c894839f1ffa0e2c40c90eb08364442895c21d0b3e097c02a823d0d930aec04246c58d921cbc362512980663d9a1cfc39f0aba156489483891ff244e41fd5129873e08b473f85770aba15647b3826b07f6434c3d9876d1032400489d842507aa3fe288bd1510f6d20ae240847b08ea3c8c806900b024a445a1cfc22d1cfe10b48098577004202a4771802f22523fc41c383d722560e7c1d1882b222e4032895c22d1cfe02a4771802f0aee20543bc87bb1ece09ac8695129845a39fc0548ee3005e02cc7e3821f0042006421690130aee15742ab85951ece404413585d721a61ecc3db876d0ee222044479001224e4034894900b071a18bc2aa859d226944a62ae855b090644f2893c6ef082217fa7e7d0ef101908b67e78627202216547f8822d1056449c806482b881a0ffc41551278aee189c80891531ece450c3dd8779102a16547f883871f9e008400c842d202615742ab91271ffa445c1d183d1226a4002893c627202208b42ca8ff11f9e006400884031dc644a480051178aba156c2368475227d)) (q (ReplayFast.packedGroup 6 0x18fe31f8746a4cb1714931c8890f69498639882aca4bf201c43d853aa49b062492647ad87de20bc3d6525d8bda0a2a92dc6e3069d496636c85070e29495e3d9912ca4ab09fc91081ed2325494e0bf83530361494641283daa49f09fc3968731069e07b4910524d84fe492e91092498e720d3a923c17f248b1b4419f52438b2e0eb2413c82710f1480606781db24014906105807d247f14ec8eb8174a47b012c1d4523b8f7a205a91cc5070a8948de36983e1097948d614185f0a3db0de48f68174a467437c189523181ae1082917c6e509a948b609c8170a457031c061802aa4531354269845b0a41489e345815d094d489602480cca4470374910c27f055548262fe874d09fa060436783e10dfa482425e521f8dfa1ea63d488c2a43b060c25e521b85160a4a8c7c0dd231d48660318248a38f471c8ef52178b52092290ac595074d484e10985150a8d48460c584d2a41f116c266520d8c1a107a905c5b30799482641488c0a40f44c488b85fea40b04e40d7520382de21963cf8864a4030cfc13a82aaa3ff08048ef51fd81ba0aaa8fdc51523d547e60d891f7a292477a8fac6d909a547ce30683b1084147c610b85448f331e8c3cc51ef842e43f28f6c79d100d47ae1098544a3d30ec41ed51e7889212ea8f2c61d0555478e2c883a6a3a343b440951c78dfa46f64518874a35320543d651a18eee21ca8cbc2110705461e02f806103f1460600687aca2ff07844414f218b0e3c828bdc58d1c4d45ce36788a8a2d71d3c8b0c4f523bd45763fb887ea29f1bec2c086fc8e33012438c514386e6471a3e9c21f0fa5203e2c9880ea233148c88c513d86e2465a78bc3731e2d449e11191a8a23b08048a7477580661dd229bc7550a6d44062c49144a1d7160489350c586464402556c36f23a1289629591bc91a310248c048cf881e45fa466c035230d232e1b991a0919338b455648c78582289245dc22322e522e61b2916a9093086c42448b5870e45ea459c38722b922be2ee91608fb70e4c3ed48a98a4a44f244ec38921d5223e01e911c90fb1624896477984361de2438c75f111d218e2bf9142859308841644229843608a213cc21f04f109f610f827c84f7087c13d43f387160fca1dcc38907710efe1c483be85ff0da417f423f843a08fa11ec21d04790fbe1c583ee85f70da417d42f986d20be213bc21f04ed0b3e11082ce85970884165480b86ca43121bcc36506f10e861c383a0874b0e1c1d24455871a11521ddc38907750ef61c483bc87830e241e04451871a114222cc38d08b1114e1c68452897b149425e441f8a52107a3d5c80b0f55202640588088fef202c3fb47eb90161faa3cfc80b0f3d078643e81e08f4f21f43d3483590fa20d241fc87d107d20a643e88628ffb21f4414479d90fa1e723dec7fd0f791e2e3fe878a8fc71ff43f1400d90e20032436c87110d91e264388788909721c4425405d913a017244dc89d113520f644e883c904f22744134853915e214a412c8af1049228e45d88b890bb22ec42e4833917620ca3f8c8bb0fe11ec646387b08eef231c3bb485b918e216a427c8c7109d20de46388368fdf231c3f747e5918e1f9244ac895114521ae44a886a8ff722543fd47ed912a1fb2434c8a910d120b6454882c8fb322a43ec478591521e123ebc8b50fad155645985548ed722cc3b548439166210a395c8cd0e552316468872a910b23243954883919e1caa440c8cb0e551ec6462872a8aab22042aa47af910a15523d6c8830aa907863d781e08f571ec40f0477b8f5a07823bbc7ab03c101763bd805c801b1ddc00647738ee600323b5c76b001908c610d858104614786026849107590d061b38340867b0d9c19e433f86ce0cfa25dc5250975129629384a4894f149c25344238a52108a210c52908410fb61c583ec87e30e2c1f843eb87160faa22bc38d08ad477e29185368a6b148c29a51c9871e47228dfc20d237d3f061b78fc0812b14b404a437f86da0dfa8d2c223234943261c790c8a35f08948d7519b86de466a8d6c395235945f61058538a2a717748be513b8726454a89cc3932271448e1c39122a26316148985129842644a2887c065221d44861c9913aa217012c89043ab871e0eaa86ec38f221530d628790dc85530dcc15442af86e60aba21bc531086d133629684cc87530e3c1d443ad871e0eb21d3c38f074d0fe61c983f887ef0e4c1fb44318a6210c221ac53108690c3e1b8830e86270dc4189431586e20c52231c39508c50d461b7835086970dbc1a5434986de0d22125c2230495091e1118246849b088c126446b872a11aa232c39508c909161118244879b0e441e644b38a5e12ca258c52f096112be29784ae861b0dc4186431186e20c4216ec22705b90a2e112828a879f0e441e743cb87220f2a1e3c391078d0f261c883c887f70e4c1fd43fd87260ff2234c39508d112ae29784aa895b14bc256437d86da0df21bdc36d06f51516295854489ab14b426a44d18a5a1342267c52d099d134e29684d28a8714ac2a145418a5615022a3c52b0a8d15ce2b98c34a3bb08448b6511b8a5e446a408c3711021476e02590e8a1f7088c87d4495809a12528ecc17123af21dc3cdc8af0f35475615380e501ba022a8e9c03f0745215e43e88568fcf22bc3f351d184fe0d228e7c18903893c8632c83a3102a229278ecf1d1e41) (ReplayFast.packedGroup 6 0x330a399c7330bfa2ce462e8c39159e0d5c92392d10fce1fca399cae114ca2faa2b9c2fb042a2c3c06e812d2256089405a927906da0324146928322de0e041bd87490e5a1ccc197857321b629b455a80ff00c6469453792cd2456314c2d487db1dde04a42df90b1205e2adc7a6908b096e069c5a74ab5a4f204b405a82fb01924a0c8b7821507021d241bd8a6d01ba44ac197828d161e08cc6138ab518c60d5c5708a6519cd2ad655a8c6498c72c2c53992e516a5309e7ba82631d2129b65f58a6d15192c3627e921e94db2be45c781fb243e13f45df4a658b7e309a17dc215161e0374096912b054602d493c8b0d14ca080417d8a910e9e13d42e8921f244229f2353c7bd0f5d17462fe8a8285f729b43ac8a65040206645a5832f062e08545878b0d01ba04b4895823304ea02d493c928315a617445718aaf157216fc343817f23be447443b81330fce22b417d86a718530b1c32482ec8ba317f42e88ab294db29941008199042a0374096912b16960cbc86d8573161e2c3429980b524f20db43ac83810e5a1ccc9418ad314da16fc55b8e2721f616a489f855b03f2092c0bc801b05ba0bb4099911c956f0a34860851d18be29be11280dd01fe018c966922b21ee04a40c784d494db2b8c90f8ab694cb2d2c1978215161e2c3406e812d225649e4614838114ca032453b4a658e92436c0648a7514ca0da43438a6d14ea16fc291828d2506299c3688c630c1a29bc96680ff0b9e317a631c62911361caa536c5fd14d9317e76782631f3930a610a8b0f161a04b40648a62969708541bd46ffa37a1bfa587c3350ece0e0a586d2b91ed22c3c3a78207042a037409680a7225608cc13a8225016a0324063928316760e041bd872f065e15cc86d8c29161a05548ef88770fce0bfc3458c2b169530a659d8207185217f462f85d182fe0d5c2e84c298e9e081c90f8c2922d6055443b87e705fe1a2c6158c62a43f0d5c90f45d18ba2491a95cc215062e0dea7b4c21525720dea727ce4f04e2098c7b44e4f9d02099472752b9a5d62c3c3a78207042a0374096912b046609d405a8317065e4bbc95c821501ba44ac1519220a5df081c97752b98e9e4bcc5b78b7515ce13c41ab92b8a5e74bcc97c85bf25ed4be6612835716114bde3a784f10bfa477c97ac87710f222b444d92f1a5e21ab2979c5bf25e62c2458384f10bfa1b448e352f38e9e13d48ef887710e621d445687ef11461ab49238721184a17f437e515da2ba477a978c7250c514bae064812c961f04b497580c9161d4bbe29d92d125db1fac43f52eb842a1d241c04b0f842a03748958233161e4ba6197837aa5c7437c01582d3062144ae1568ce18e620e02663c2d70699310e0aa923e961f037410a83810e620ab486d857306f60c5c3b3872f040e04b40538275044a02d493c80c725062c3c5ab8c43198e055427991df10ee1f9c17f868b19c230ae87084b0961f081c29d887710e61f9c45687ef25a22e046158b0f187a05fc2df84f30d5e1ab488e86490e4204cc17682c70681314e05382252255309e8628c4090570c8c4154ab598a62ad49718c26a5a30c8c0aa90c78d0e0bfa777cc6519ce2d4c1ab92d091a33bbc46890c720794b9e2e190c4a5cb16fc86252e38b7a431276bc1a703523b5a970c5bd17d94b7e0b384b2a5bb1b3c8e352d3840e05d2967c6850d5120ae0aa92d2825b20ac8b480dd0e620ab410a92cf24f20a0c1bd832f234a155c3028298825304b409481f89e274224789840320a54b6e2e083da96a313c427984db16a14b660238090a5af116c2554ad395a613c427a8a6c95a72b4c2798a76a5ab10dc21d4b4589e213cc2758b449d1b16fc74652d38eaa48fe103923ea5a3334c6738ce316a6482466152cf85560a9c398861b07060cbc8d2527b80fa49ea966c61d01d210d2965c7ef067d4aae369921ca323145410991908ba34aac0d845cf8b9e155c2e852c983121dca963c27f069d4b16072824105594b0e22d84ae8ef7148c0ab91a10a7503c60bf836703fa03c40d580ef01e61dec3cd816c81e31e943d0879b0eee03c40b652c180aa08fa957c61d255d4afe3b48544a57b1da4894516b840245aa3f4c6cf0df91e760ba879d0fd14aee95581aea57317f490f4b3b89ea13c459d52b7907a21e295ac1670961471e3a791c6a567470c15652b1872a0e4c26752af81d20ab2420c1570f562102956c7690a8d1ea63d481b0a5571e9c3fa521f82fe1b4490f81b0a5531e6c3bd52a785020aaa952c3670fde1ddc19e814f25470b1c18852a1855a07cc189529f88b6446a8f2c0e923c94a7639d8714a537012c8e4526786de499a94cc045230e00aa94bd02d1e4e120480c529583da04323ccc1fb027205dc3cc81aca4df080409c926f1c694a4e1cc9042a52314b40c581f8a51f062c28481caa51b085c3b090fca517214c43b4e639d72395c12a8e62a51304e40d6485d90ba21d2943c7a7100d4a1691d83a2a4271d849095283a49e09fc1c0924b83c6079c92552818e72488293fc84f10e614ea8fdc76123f51dce13f919282a3054c0a882cd0fbe1dca93ec275248b05fc9224187830a061c015524586ae491293dc15502e949e610a916ca4ef062c0e5527590ba20e2939c189232549c629d926fa3ae05da936c72f0e6e1c5234ac6950e8d49ae1f092698c26107a933c6df069a))) (q (q (ReplayFast.packedGroup 6 0x21c10e87b31086155422b85d70bba12d471193171bd933ae0438255045634ac3d987c90fba33ac6819341118a35e4043859f04aa087414e8dbf047a22bc07f805b1b7636e4212843e99d71ecc3ee8d2b010e167c12a8055047a189c6e788c5053a35e2462c36f06e6179499e46c98f761e04364489d8bae43aa445c6f5222d215e1b78373022d1fae869923b0741021e6ba837106e6465404346a386de0dcc99a828b1a0e17942008d1a87c7070c70643bf8ad20a2a1cfc11506de0dc497d82dd0c76382a0eec03507460e7c042411785320a3c2f2828a810f4cb404381170afe15f46b041179b96162c6b840879c2235ac99b8117010d05662b08604822f35d499681590d3e4c741b8837324d2091c2cd81dd022e09ac68841178082045a0eec3731aea0dc4123855724d24cb498e8db91ba2340c337826b07aa215a0acc69f263a0dc41b99269048e166c0ac8db91a0609ac1ea888a82b34c74020889d022f434c9a587b51a0a22241eb918a810f35d46b5821b266e05640ee83870082227486987b30f761ed4877810f0f0220544448cfb07ae22cc466846d090211ec23a8dd71a5a462c35086a30c9a1554304811700ae021c1de83bf010a0f8c06982fb083e20f442a4117862e35d498e836319d6374c6a28d7d05be176c6c68dad118a0cec3f582cf0596045c17f4d2da63a0dc41b9859b0b3a09346a28ddd001e014400d814d010a03cc0e18d2c9baf192498e92cf0b3a375c97d82e8a59f0f5c3248ddfa632462a67dd2691a212276020838704360dbc1b8837304d609141239269268a4ce400c856119f60a2c3188cf9225a1ecc87785550bba22720accd75265a05646e2931d267505666b5933702b211b46ef80412611205e40b87bd2259377e9968d751ba2164c33c885704d649a468148579aea4cb410d837106e608ac3d987bb0f921e0430285610bc617941268dbb1af2014403188af1a0600cc36441599aea35ac42b81589a2b1ef4115485786e20db4134826b24d20cdc67e415982b20772252c5930cfa15a430241dda65a37120accd751ad64cdc98e804121a61eec3dc88150ff60e8c1d081591bbe374c6be81dd1a8a0b8c9a18d8d1b5a377419d84f909ee0d7a0eec59308ee11f46eb8ddd0c724d5a0accd751ad6010499b90d30f7620541d083a30f6643bc1c3821b06e20dcc2ce934b25fe04cc23b847d26ca0c5c934815900a2015c1268d1d1a2a155c2b0870d0c0905663a983bd077e183434292cf1162215c41f84a503ba056420f83e500194d966ba933706e20dcc12385570ac2181417782e70e1a4bec70052ff9aea4cdc6b5934b0b3a010486987bb102a0e841d187810f6643bc97f8d5126ca49a41728d1ca6cb4d941b8837300c609342b1936b05d24d0c98e93671c194dae1b7837126d3048c16e536788de07d43a084b1233a37f29b2cd1d268634541ff889ca5ff1d4c02b8087010a0efc10182bb26c60ca497f536382ae4b3c9b0d10302e14d7e16182bb18014d76379865aa6b7178c89053438b260dc41b9870d268619f29acc59326af1c3433e53558cf218129a9c1990a414d4625f8462a69701049a590d2810f015c043534f9a3a1a9467e4dd3851a4cd469684031ba54d3631c8125091a435a9a5c7b511124bca9a4c6271c214d1e94290d2a68b0dbc1b88373048a006c16e93438ac6091a9a0c6271b9d4cfe99a8290a66f4cdc708533d814e0a2a99dc3d11bb1227698e837106e60914123926900a200642b08d051a0e0fec1e8841b11394ce698e837106e6166c2ce824d00c6341299bc6271c294cd61b78373266717bc059828aa65b35d4996837306e2155c12353318f6608aa445c5c511161ef4992532da65a35d2997cad126534ca461d532d86e20dcc872800f04894cae2b083faa6530c6c1918c7ea64f43b440f52658afe49943bc532580661de2991c41b01da10fa990c7b321de2272425c84b0f754c7e00687baa63b0dc41b9931b8b6601bc12653199b4238643528e10a62f178c89c51178b0a44b488b90f8a62b16441d55313811a4c4600c80cca61f1ba4290530d8b224782985c42521ed4c26942912c877316741dc5307897e44e2982c06507994c0e04e80c0a5fb165c97e53018f72225432a52ff86e20dcc1b68bef06462a5297ec48f21914bee1b7837125f304bc32282dca397178c30251798b2243223f0c003000a09f43e682ce864318c40898321059a1f840878793114245e409d4321863e0c8409d91cb0cb11e163c287b6a5ef0f542ce8057077d444e01e813b2226434a979c3d10b3a462a975d12d0cb24b9644a87b8a59b011c87252b98c621962956c63923594a9e39a87410d7d49a61b88373248f018c12251bd86ce1b443d84643844a088c154463f8c8618fa858c6d10df9422e01591c3254d40be01e82289eeb165c86e4f698e6243f27a6c5e50c093bbe06b92689d231d54354476d8eda434a670c1950dca1342661c75f0cda1b0a632c7650d85318e103807d24e130e606c80db00552ade2898ab58eca47aa0bec0b702fa06c2537c17f0da20cf2536c2192559299634d83148fe71d3c26e91de8fb7136c1f0907e8e67082c29d412d842a03740968ce1055515ce27a81b085f7055c34284a4825b0854587812d24f2037413a912b04660bec2b980c9250645bc1c0837b0e920cbc3998ce70bfa) (ReplayFast.packedGroup 6 0x1332699c4b7196510b6016821b1a6610b402381a51d8510b610d802d111e162423c862f022a10b26a4c1a3222a44b26a2c5e307f535060238e58885b1ecc3dd87b910861e4c44a8457223e10b432d4d3b8436223a699d11f0f221ee44474d2d8bde0ff2695c0471d9134a63de91309a3f012c8ac4d1d87de4c8c68dc09d081202fa28cc5190316148268cc18b09a9342e3ab917e9a0b09ac99243ef813a17541f743bd8b3a0f5402b83bc911322240d188a50f26447a678c3d520e933be180824a99d71b6c3884ce98b3e4b022e2c59d07aa17121f7c40907dd309610d884d16131ef444748c58cee1c42458c69d25bd21962ac8557084a0f2c40bc01907f51f8604e85d50812439c1f747c1807200cc7144285850a06441a442cd823a0b3c40b912c80170b342a7822b0f661f24087800a859b0b2c3f087df0f7208a2164c03d0676044c13e87cf0f921f7c3d982cf0a9e44b213bc7c10f69002e16582c90aa6002c13e42379ad6027c13b8dc505da36cc020858b225a1eec3c987b30f7a364c6a8838708da044c09e81a71c1a19e4087837306da12146fe8633059e0b3419d835706a6361c11b8c06902f043c3d946c9902e0e92351c58b008244b22ffc5a70d4509de6d982771a6909e620085d50bfd08de043821d06de0dcc11c82370f5e1dac2e98097051509de6b5809f1b8a0b9c1768d930082162c89687b722a21ecc08787c910ca09dc6a09335118a1b246a48d590ba615642b484010bfe189c3748d570d7619f213bc33b116209e413b855300160b3a458c29d010d2196020858b225a1ecc08787c9010e044c432833b059e154c14e827890cb01042c5912d0f6e45446c39335118a1b242e985590ad2385443286e90cfa1aec9a448658bfe10046f347e3859e1f8c3d747818be60a42351c425078d18b65848c2f06a6309204fc09f1ad50f9e3ee823c813f027c2c58dc4813f4bec043836f06e20f9c3518dc500821e044328d331a3e045423b809f1a7618ec17082dd1a52004c00d825121a61eec3c9813b02d60234678409f9b8a1a8c1f3878110ca347c97d8d3308ee0454674804106de0dc41b6862f1162434c04f87bb0f721e4c44a813b027a196432d81fb0c59219697d80871aa221947028ceb049e11dc08a8cef0082434c04f87bb0f2604ec09e816b033233fc68c4ceba5f6381423b81150082021c1b783711c4218ec17082dd1b4e004c00d825121a61eec3c9813b02d6023468c4865810e33ac34f8d05049e4bec432839f00820dbc1b890d30f761e4c09e819919fa0b7431d8e189a0b01041b78371090222c486987bb0f721e4c44a86590c560b74088915b19f933ae02092fb010e33ac236847708fa12047058e010b1e18ec170867d1b3e1ba4386825121a6381c3db91511a0a17fc2e985d70d92360a682ce0708024cfc6f14ceb99d63414683c64905dd3416458804106de0dc41cf90d30f761e4c09e819919fa0b74681c5630ab6173267fc043262533f60098021019933ae1b8836d066d1e063518d5119fa37143c08d3490cb11dc6fe4781810e0104076825121a61eec3c08ceb10c90e7e088839e90cb2194688462d86460ca43168357184518b632492fb058e0dbc1b8836d06460ca46118c3102fe127c26b81b10f421fbc19e8a6f0c5a196a67ecdc50d460f9c4588d511b424bec17080411c3233b46fe809f813e434a458c24f010d027e3178479022a0e34043821d06c61ecc3dd87b910861e4c44a845508ae447c09d86590cb61a140ab86cf09d206040fd874b0d5a44244588055105207843b5809f097933ae02a816b0105222623c862f22891a8e1f3808705c64dac2b4855b05be1a8c6958d970092094411587b30f6e1f243ec86c91af236a4043888901da0a741bb82c491131b246bc8087043a1cd414e8291115e36ec98b80a90c0a3eb406646a3810e010435188a70f7a1de612790d28d471a8c69a46c986de0dcc99e46a380920b7c9b5855b0c56158c09182e325f61a8c364846d0ef211d423d91251c011de6364846d0092382c23791251c3d1b2639a87410cb2388436185cc8d471a7c16f936b0ab6158c2e6837106da38b46d343e7a5f6021c12a859f19d601041f382e326d618ac16f87790f661ee43da87dd112a222467e86a319fe01541eb86c904791a8e043859f0b6e1a8c6ef4cff9a1634749a784750cb133f66998d3b19fa34a2351c3d10d4533f623a8cfb8d4a1962351c6a310cb03fc6f846a3808a023c0328dd887cf35446758041070e021c2cf825525f608743bc87b30f761ee43c98815112a1a8c2409123119a37f442181150c5e447c09d855508aa115c32c865b03f6055c1f386cf09ce22a4352886502e91a8e020808704aa1de43dd8815070e4bec1b783710d4634cc69d84770c76233416e8cf119f3004c00d80908d47010404382550ef21eec40a8793070e4bec67d8cf9118a33f423b88cd0d4533f63138e068d470dbc1b88373014e0a2c2b482dd0036004c1d280910d4533e61c392fb06de0dc46c18d8b022a11dc31d813d119a0b740cc8cf90026008406680ff1afd33ee020808704aa1de497d8dfd0f7620543c98387010e167c1b78371022a11dc09e88cd033233ec16e80130042033467f82e119f933fe68e80ff1bf533f600d8013010e0dcc1b6809119fa33fc1bb829d16b933ee315863b070e)) (q (ReplayFast.packedGroup 6 0x1874702533b80020e8299cc26f04ae3d6a99bc06b049540567ce8e5f07ae3dfa7fad0151d060f5c7fa532d919208b2993c5051b9d4c96023808ca63b01bc1244e4b9c96096c72e525180d64942882ce5904b23d5a880c687220a4402947c0e1251d49c639c873124e1435676290d51d354c4e30e843aa6134264313909aa5ff085c21d45d386f2174c40152df8e621cf436352dd8022006404852cf9f2e096c7ab52c180c6018418a52bf8eaa4ad6103853a8f971004459423d8f9608f2928c307049520ee928883a9f0739647bd83d31f05209e413853aa3db08148f652ad9f2e189c7cc525f840a497a954c80906f14a3e05382a6a4ff476429d527b8762129a8dfc20d24bd44d60f98104901746fc89a880aa4bf1d7492f880aa4e31444387526b842a0e0a85fc6a5217d49a6094846aa4af1cc439e86bea4a71a1c35651a985be0712891d1a9224548de0328d7891331d4c44c520b885610ea44cc6870c521ab44568898a3930374153518b860607e28b3c879113618a28adc2a30c3d447e34387e5223d1df60f181ed0209021601a83d700aa35043be8084a2b3083c0e25145884e4482893c157247d44961078104a23f22ac3544cef8ab6155c1808cef00360b7238cc2230e311db6019876c859b18cc166508b8c86422a88bc20724e11dee103877a99f715ec67d4b098b062c226bec09b1af9352601c8d4880b31d2c02c48898b022222888c4dd25b915ce1008572a203080c93d50eba4d2449a703c5a31c0d1b262c586c8a1cf00e48694611807618426d3c57d1b4d356601b8d588b3b00ec2ce42798b0609e2836c0d724d5411e0c192368a6f148c29b50338eaa4312759c58b1d6533a612f8ce88f8301043e04a6f86ae29ba512c213251d233e3b08a24919b0e1c46748af870e233210fc21f115d202e3ae880a986b1234956452d8a5a30d2759c04107413aa62c5847d0d913a96727826104de3972751c09b0bae09ea74ac4bf07f93a1e26c91be9b1715f40208d8a9ce31a7495a4e558b4616943a34e478b224b3217ec68705f938ee13f815a9c67477c95b84208dff1d642fe86ff22d538c60108013020207040664e2f831613422a1c2130a85388e040831f25a538862b2855d0b8d387e03683c89c1707ac0f281c69c0f177c2c685749c0b16ac1e54e018e8a1cf42978165096237d603481f88847035c30984229bc73ad40798f029bbf37d46ef8de307aa411a6efcddf1d2d37d66fa8ddf1d2937d66f190329bdb0cc41234de387ae0f4c8364ddf9d720f447524ddd85be07223b6c25301071db404145318a62037c0fc490d84460e442d991469217242c48685749baf07fc104820513c5374e2778f449ba318542ba4dcf84324afa6e5c0b1098e0ff2364c0410d9136fe3af86be9b7719d43624db9840206c26d6c1ff24a536a63aa820724fe0bea6d3c3d123a5367e2958531087637d26cbc5972191363697290d29b1709a4869400584361f8c2aa800522211df63ee877c9b0701049a34d3388de0ffc6994d7f8b2a43726bec1a901811dd602a877490c700e44314d75821e0b2a6b0d0f107dd35062cf805504be08f2695d2a902dd34760228d0f80c6024267ac04d23912c2637a8278911f1c3428e4885840e21263aa91df1c861ab2395c157040e1d3c8ec91de8d1314bc298819e8cb316548f0461188060e922e9c8ad0d59167620683a481131db4044442d801e155c872438d853a08f211dc12508c9067e03283c88337129c1ea86ac82b71b940ca834e81ab0d641ab8ab080bb01bc90540598a4613b432885371c861aa2006cd4100ba34ac21680d51ac20034317846d008e00b400891310f66210c22b84b507fa44c43d990f10436056c756400d805a03546958589085a11b46b08d49043618bc023838d111e21243d987bb0f72210c3c9889508ae115488f865b0cb214940ab819f033606943a586cf0d0a1bf445e88c110a620a425384bd013a003402c8d0f03c1046e02d823c81ab013402380d480bb011c026805d01ab0454720405d885a34ac02e862f08da011c026802d001e03547178e3b0436162404e92570ac2174c1c688430aaa1dac22a84a3076e35d206acd2b085a011c06a811b1a822c246a08589008e035408d805d0ba618bc236802d071a213445387af08aa196434f823b0b3a0edc44785610f661dac04e8eb3236e3ac211dc00f0ac2128c1e680471d4d046e10d821f1cbe179472640d5808e035410d8e5881ab16042e9862f071a03542aa802d0b02222402e85610c5e11b4023800f071a43c4421845509460f3408d876b076e3954751815b911e1eec3c48d1d1d69046e04e8e8681ab1ecc4478d4080bb350406a82c7005a0134023846d0bde178c2e9862f071a086c2c4805d225a045408d87b30f7233dc67a8e471c621f242aa88952202459c77e865b0cb21844368874b0d0622143f8833c81ab011c0268d4100ba047408a8e3280bb11b42c4800f005a011c31785e30bde44b43dc88950cb2196c3a5821b0ba60e343d985551086158422b84550a4a128c36783cd1afa39b4344821b0136459c3b5836b0c22056c06a823b076e01743954d7d9ce23aa404d83b70ed535e62d383ca8f1f04f422b88430f1d35d61e68e38885b10b46b04d71a64e11426b0c047009a3902216c42d1a5535660d1911e885b10b46a04d578db2) (ReplayFast.packedGroup 6 0x2ff2a3dc0a7019951e609284968047005401180cca8ef3a2c0798ee4a87b3ad4a1e9000a623003c9885475844a0a3aa39c13f03894f3639c873d279951c607f8298a8df1d2c64a52cf80724b3aa36cff9201e0f447f8546b8e1a47c2142c2d1050951a613a828ea8cf1c3425251a9831246a41a654658b261812a31c66705aa0ba29bcc7450e86049c9bc5461842e037c21c810a904f209c1ed4ebb8bfa3aea796c041007a3cb24cec99d05722592a2fc5670ada187aa28c39128a1312e58f8c4b06ae3252a2ec4df18f52c4e1aa8b12a8b71ce4398945b0e2619e43338462a8b71c3428d848705d95166092814ca8af1ce4398850b28ab19e438950219dca4084201901885f3055417c4b1186aa2c42674c7dd19d144462fe911088bb117426a54538bfa471aa28c39327f2513e06f84308ba71d5c2e9445d89a61174290544d81b601c2a25c057289300cc3b8476f80661dbc1144fb780ae01547db50699d6a41a41ea9098998f1ce41488cc72885511e1068201040e29a2a22d02b20320f5c74554438bd20a2aa20c53108754dd69ba8eb4a87f3ad482183d7213150f60b58f38a877083c0648104a7e31d649f85433a3e210ea89ac5ab078d3cf60f2913482c7036c0b180709e6b155ca194f2b9e6a3cf42008f2aa87305341764c2ba7b630aaa02c1e5280950de56081fb163d4f5e31d93d6a86b08941494d33a0fa410c8478d33212d4fb62c693eca867156430f543189fa13a465f445f8e721cf42b7864708be00aa9fcc56527f150be2f383faa85b037c21d40a5814a028c0fc542b80d20f2a954c4f3177121669548858a52b078c94a542983d60c429ebd3d7093938ae1eb8e2aa84f00840a65425a7ae0bb2a0fc323283d500e0f2940283370ca40cd540986525022a05d40b0f2d508e86c90b0a3ef13bc9da457389ea47dc2b953618d0a055c9b086aca8430c8c44c541f8e9607ec09c8651277150762888dcea8370cbc446541989e644728dace3503b246d2a0bc6670c8d46d609c91b4a82b089c18a54139f16093c7de54118b46172a87fc01d079543ae87f92528e3b43ac138871ca81f042494d8ddea81b098c732540b83021dda8f6c5630ad2187a0cdc1570d0a08143ab8359117247b44018853115a066a9a2c1fb268a0de2a04c139040a0d6427d88b9268b200c403879b0f4e4d129dcc1550d0e4ee2a03c311061e058c124540583e60432a01c1f3021550060f18380a7ff055471a53fd8cde1b0a9fdc13907323cb29fcc56b0c3d01661038058a7ef06249fac2d1069949c633c9270a7e7088c113830e9c87390c35553f183f6477c43b88750f361e8c9a2d34502e14fbe39c87310e214fb62d185c69ba318646e853eb85b20d320b7c4ef027214e48eb816ea7d33cb479883d31c814f9e3a2874321e605329f2cf490c4e3d1a9f1c62720a54e363138418909f213c9c653e1a0223fc42078ee2a3e716f48f953df809205329eec4af095605941e553db872a0e4425553d982ce0c5488d93d7844e0e543228574a78f0b5418851d9808602428a5c207276e05d443b4e35840e04e48ec8e349157452c807484f8d0a213c45586aca59f161486950eba7821c72752c2250446472238ec7390e861cc49e390eb0d5f4b3c132824f1f891aae357871d0d55393e752826d1c9d4f563a784f10a694eb69d6853890ab12c442a84aaa7a7426482183d120d14f4682393cfa4ea41b29e6c4d503d612ca711c1551c454f2e103815527694f262c986bea4bf0ca492f53c79cb2099476253c582aa4f12734c265049e39a29e2c74f247d4f0e3529098a783098c7cb4f5b84e209641318f5aa77f13dc9dec39908314eee09c81b2a423143c90853b9a6c21aa29dbc7550a754ed68ec8538a767059c18a417582aa1e6c456817504e2494a8d9d1b323bd4ec60aa815716f54ebe103820314354eb68a48db8a75710ec08548998b7a22629d4c2d105d94e9e0f184d0a74b0ffc77453a389ea0d6440553a18a2212829cfc7530b7a18a43fe91e8a703081c9c051f3863a494a42ac16108d11e7e0aa83b10d16129c42a8859107a1e7c8f981d502e94e360ab938ca73b0b448cd539b83b244729ccc0811d894e5e168939723354e4e9c9827104ca395a9cbc1eb06290bf60aa82fca72b134c266818f21ad4e4e7c782631d714e462de820d27014e3e1cc84f908314bbe3aa92eea71b0ec434284a6a7171d6429d53898eb214d286ac50709a53bc677890d4a6af16f49ab4ebb8b7a4e023c6c78d1d754e1e8798168a70b10e48f753838d0e0c8c35653818eb2459c29d537f8cf616629becec50c4e3b1a044c03301114dee3ae923ea6f304ac0fc53778eb248fa375c6eb0f614dd683483d320854dce2d083c0a6e3100445a536f832a0634234536d88d212ba678cec719e242ea9b3c0331a0a0f5402b876ea20705d488186a8a6cb059c18953578ea643129a7c04121a50f9e1f387b28ffb1ff444f534b8cee1662998c7390e621c523f5c0410fd541be3e493308f1b41241e9906e81eb1e3407a411b8b42046a9a4c5bd21314d1e0ff92ff86b222e27b4c10525fe0422632c67318c923160c087a90fd10746763905307a641d20dac2171ed106ce0d981d10369074e39c8731118905de26b8dce82e705dc0e98172a68b07640d7534389021b229a0c3cb01ca0a9a99fd31d00de)))) (q (q (q (ReplayFast.packedGroup 6 0x10494250599e3e3e6a7cec241066d3a7674e83369f23098c3b74f85856a0afc4aa4f2195062f041948b969d671a8c91d8eb29d8316b414882a3238243d2758c2ef299a0ba23e7c8950f9d3a861778e9d86020bb2634cea518d13a662c1857d1f3939762bf85850b164162724c5ad049138fe7c884011f09380601a8f2084bf180c0e9408584be0212663ccc71c6e38fc23a8e48998f331c24084771d81331e75084791d31300e318865a933b012424394588b9b18bc32d41b58cde1732038c071036a168c0e985ca836b01c40e992790e721cc486e81b50202267438886671de2300c30b861b1d4a15d449b82bf1309300e03881b50202267439c873124f2074c22f90dd1de2534c3a2874321ea468c35741b580e24a540da80c91806185c30e8ea522425252601c07103a65144663945f180651440e985ab21e9331e30c90f498075144061807103a6501494a87450e721d0c39890f5198e468ca26922a933b1ce439883910b5610ac21d8e0524e20074634871523da3802038c92b00e1260e10093ac9257168c217c58d0b9501c62ef85f324f21ce439886071d3a01c407c81010876451430e842b051a180c06380c921ba117c21787130cce19bc6e8899d1256534c15f89829257088c2de892b1c9e3d6c1728e5c925725249c88930885f49e430e845f0e7a1c342178ef129a6393c6df9457066e1abc738822306023744a2d941692370ad454a4901856a300a38ec2b916d1117e22f82bf056a255a22fc92b057224ca217c61d0a36056c2178ef129a6393c9b6890127ce0cdc6e882d505d910be39e8dbe825f15fc135944880e3177c93c87450e721d0c398807128ae180c14690dd025e10bc6ef845f1d62187a22fc60321ba177c146842f1bbe4c5c33c92790e7a0a6c75291c91236117c1208dbf0e3926d65ca8aed170a0d4c4da491ba72624da38ec33711921c74837412f80e219e4a2b940524f21cf430e8e8d28a236fc30c933f0c06177c39e812f044e15d416a833705b72324800412f85d20c5419b4071a80a4a5474e85df24f21ce4398873d2536180c14680c7018603248c9937903ce0b6c6a2842f281e2404038871309a6199c25884631a6501c62ef87450e721d0c398870d025e50949b6802b234601c2217c5ab267e532216dce9d2536031c06180c9252a4de40f394050e721cc430e861928a210bca0784311d1a0b6c38984d10cce19bca2c891b29390b6e30c861d0c06177c386930726da374416d941705aa091c038536d804e089ca1c442f8c32180c2ef87390e621cf421794250e26134c333949d003a009c9b683cca84b1c3428d812f09aa0534a125379a80a4a542ef92790e8a1ce43a18731021a14c406d80dd1c0a187ca078eb1a34626a4a69412f8e1a146c26a8125025e0bb274ec73128d64de272ece5d1d963a747588e4507fe3aa23b6c0550ed94de639e8dbf26f1534e5af82b917294de639c87310e26145428394a3042e49e40da80f9018e030c9bc54c9a392187a9bcc7450e864f9c17682ef26f20cdca5fc2d106065322129ce7f1ece094c7d1549797422be41a98b8e9f7f3ad47c582531f793a3630a9139289d398e7f78e7d07ae40124dacb95237e2ec24d9c5110a8d26a67df8e6292e719bc6df491b926a26d474689a8920325cc48089b3135626147a0891a9c030f1c70293dd286e130c7004fbf9f7e097c1358f549f7f3e3c1298fbea927089ca4b54379c0a4f7400d84688c8b1914a4952b78b064172633cc67286d3bbe95b8eee9967137c65954478e721cc438882e70cce52fa9dcc323277150dea23943688cb04a423253dd8e7a16ac9ee913494d708140ff8a6aa9a319e424b54178e721cf4a0b47eb8b161faaa67c31d06522a9a837cffd1ece3fc47e3821f0b1641baa66c1230299374e09c8dd2a51307ec94454cb8e621cf433786c0a993065c0fc54c7a05a1a9481554c58502030c1494c67a88e08140ff8a72962b319c1aa83591629319e633835316a9530e097849c85b309fc16c8fc0a9831b3c0c084e9097552fe9bc82dca97b0b7417654bb84fe0a42a5cc61b18d2199ca4e54958e721cc4388871518d219e41ca949485b71ce439e802b293a199c16d82ed024a191aa5bc417296b20cc43a4c698e721cc438881d30cce3bfa5abd2c30a3911760c7845c88bf030c0638eff24560b6c22f4b1796ae0d541ac8b1696af2d5c1a98c68a9671c342a254b18bce109c1fb54af8a161c3a8fcc20b23f152b6100924522bb13d43a7915ca3f302e427991f8a9570f8477c52a5a54a21caa54c1490399481627d9204a2c31d2c8b0527d826605c251dc7ef24f9280e5018a0506ae28eaa53c5fd2161508ea1192449fd714443894fe38cce0bb27efcfdf1fd610047f1546f8eae51baa52c0430199280e1aa83591405528e39c87310a225152a50c20503f62812515ca2b14854f0e80093c3213928ae15c8a2aa93f177c30253b784164edaa4ec5df2937180c2ba549991461bdaa4bd3790055525626a851a81eb03d48ef5493825e11a2a48c5070e1d51eea3d8290a91f1ce439e942985a250a41a6537380b64dcaa46c0430119522e3a78e32a913078c2a354878572239287ac7450e721d0c398873d05221c4411286671ba217a487a5485878a01c2a41c3d320ed520651f82b9144d51fe821909b080241f2a3ec2c30576) (ReplayFast.packedGroup 6 0x1ecc2a98d74a9eb0dc4349874685ff19fc39e82ff04660ab2696c0b31a5953c603794f0a9e71a4436050cda19a093277bceed1dee0f4478854f18b660f2aa77c69909614bae2c492eaa57705fc95d9244a9db080c03d91088c7b190431e8746a9d7165487240e181c20aaaa74c483242943662d4824a958f1b4492290d90df5292e5638a4b00f62e9a31ac6370c6a1d1a6d2c13f028a470a6d0cda51b4207e2a73c68f0d1a15d2a4dc601293553963b38335232d538e805901308ea3fc2a70c5110a81537e34886bea9bb1d9c93554db857e2e1aa6cc08126ed535e3368dbe8e671d64399470f8ebe1c3aa6ac65f1b7d09560438d6b04aa38429afc691096141a69ba917920d128ae9af8a2aa9a70f1c89a94cd8b5e1d1aa41ce550b8d520682a94831d9151f6a3e9480a997532c16182b91411532e5ae82bb141d532602e82ad0c3a44d2a5fc7650a8952e6321802b2386018c15650c397460b0c50e4fa5849e09847d250b384460aba034c0690791423684690c3096e42caa50c73d0625527631c84629083210482d50ff8ace43fa9cfc60d273d52562b1942a949b29341618c6ca8df023c02f8065086951ae0f381ed01924564a3981451871347e1d38d1f0751516e02683a8a88f17ac1fb54178a2e1c5aa01c72d0e6e1afa9f3c66f0e2d4f1e3b290fca63f162c23b81152225227e2d385ca90534c7c11441db87c218343a685fd09ca1b3c314889f105220fc25e81db083d4d9657282b915d541de85e83d520ed4c761aa8ae88a3314648ac8520a56f16543024f2187223c82724cb8515da0d4c5ca4aab864a0c645554c4b95d62e941ab8b82962b2c5462549018546392238ec9010e3948c6240906ea42332b46378359165d482e5b582b91745222601b8888a2b717a48ad4e998b163a624cec1c3133926ce3b089b2a3df17cc95b51ed8eaa51ba8a2c2032941435636c90d4a27b1a5c9e342fd86460bf2760c613246124d636c92108fc71a749b247438b664c720e9c5e7228906d611087e282a305540a8407180e206d4a38873123de1ce40da87110cf21c540e9893500e21d143a1873d05323b0402180f701fa032489e809123da146ca238195230d06d603889351eb61cc49f380fb01fe040c0da91f123f6528c8f6945a836b10ec905861d0c064b3496e81b529960a3ca21948f119251b45fe53e780e224d47ad81b529961cc48f7873d27ce0244031913d05b54f9e30192cd27f206d400b804505de199ca5c8dd117fa4f9ca0b41b58e721cc42d1892b0e2219dc0da533f8b5a4cfa89ed13d0626010ca01545f88563812a2dc70d05dd2b6e192832715b5515e15f82b916c13c862d5857498d33c84a2b8c6918fd515e193832b157951468278f0f08064212a20c2170a8d31a61928ad0926b1ce439889350e220b8433781d324f201c439e92dd066e4b040488ec1002e031c9cb8c6928860a5aa1cc5a30b22172aa1bc4c3032d50965778b8706a62e5a9ecc5e707ed462e23b906e926b462c03889350c3a392430192790e7a24ac4b985df25ba0cdc9cb828b27b2501607f828ea7b301c430c873d0c3a39249ec9305259a4f4a8c5c9350c3a49e45fe49358c0601c4966927912564f9c49a91fb0876463ca0b8bfc926b01c49f38603259a49e439e892b12e61cc449a9417042e528c8f791f101f603fc38685070e8a1d0c19b91ed05da50148c5541788764f4aa02c28f05da02bc1a1812b032d24d693c873d125625cc03887450e861cc496e8337126a085ca5191ef23e203ec386850723da0bb416994be926b01c493c89349edb410c2068f02926b0c5c39e892b12e6180c49a83370d5e347418080631fc6024411185ad1ed924d649b8935136a2ff416cc2d91dfd4fe600a801d01213ea680c8fa90fd63dc29f3c0651c093ef67c58fbd04aa426283ecf0320fa100c8214fa9a0563ea412a8f7097fb534c15a82bf17f947b602293e69edb005ca4e4f4f8b2a4b32724c0631c913bae0f584d09dbb139c2798cd694d711e47754841a16611dc7a7445f9eda3b72083c32715bd01c6038829908be01c40838731042e31748f68f35282221049fc945f0e8a1ce43a1949d2346392a420c07108be085c62e810723da3cd4a5192790e621cf48f891fb28220e9c283943710aa3bc45d38b9516be2a045d48aed175e2eb41b28a6b01ae14a483681811081041e10b8439020d317606e810492670d4c62e445fa80a24cc495845f1c9d503e807825b1f45117e39e892b12e6177c93c8071066e04243be8f3d28ea10ec9ce861d0c32117ca4e82d5062a392400c828b051d50160388298a76b16b41234c3398660c7c5604901857e2402499c07112660a629bccb9517660ca4540528582121df479e94409267181c93c85f3250a24aca6589330c0601c4076810928ea482c21d8dd128c623249bc471d8e3a2e829d6ca7f057229e29c8cb7105722d629bcd00f1ece39fc9b38ff8a50b01c49428298926724dc4a789332722252a9b6c2d11f814a1649586030bbe49e4038873d02121df4147843b241625cc30e8337273a0a2c00894d321ca3bc28b3c75922ce477a8adc5ad22b549c65418b9706362dd28fbc201027247da91dc5ab0856187a8e0c20727693db67b584031ed93d6e10a837e9cd308941484085853a0212725cf5b1cd2392a87acb6505722e6a837c6a30b16)) (q (ReplayFast.packedGroup 6 0x1ecc08787c901360cec13e82cd22a6154c6fe8de7059e18e424284bf022211a2005cd6b03ba364c6d980851c2a04640208397010e07d40fb81e903de34d411b828d1b0e0cec00582e51b4106867068d6b023201042c5873b03de1034896928b1d521eec6fe8d510f1230d46be84d3266a361a08ccd6b03ba364c020858b010a3854676808706de0d8c1b98e190c6209e46d982ed10fa1ecc3dd87b90f92043c3c488950ff60d6c374865b0caa11b41cf863106760b2c77e9189059e0d7c1ae82f505ee17642ed829f02320684685435b808221f43dd88150f661f240ee8d930b16021c1ad86111bce4cd4a7b8d8686b7010443e87bb0f12021470a836f06e611b41ad839f9b0e4ccc2f2828b1bce025c20180c10332509a1adc46d0b16010443e87bb102a0e7c70687b90ff61e243d9810f0f9207746c9863119da021c1b1809b06760b2c77e918922a60b3c17a82f70bb2176c14f8de702320d6c41e881887c71634302439f88f6167213ccd6b1a6a36cc0428e15051a361c0ee8d930c6201042c5887d06761ecc3dc82cd0f9222546fe91531bce178c98b9307107a4d7470641dda5f637f413c8e190c5e11d402080851c2a1cd43a081dd26d60b7c2b186c325d646dc98c41dda5f637f413c8e1908ea0e5c04f858b1aa204540ee4279a5f637f41cb809f0b1619241718d51073e11dc0eecd491b6502161cb80851c3207746c992fb013e0b8c6b58dfd081e354423b86c883bb07743c04231897e30d20eec0851c32160c1cb836f03d207bc1b993331bce10046d9823103ba0f8c69a827903890f8e1b9836f2666379c05a8d6b046e222c1f14231808235aa0eecdb306e60dbc9998de70802021470c858303ba08c469a82799ad608e604e85d52262481c3d987bb21e21e241f880c1096a0d5c61a82cd1bf908c61b9836f267a15842ac86270b9638420eecdb306e60dbc9998de7072e354408981dd016a08da0eec4010baa34d404e81a301821e0c3c3878b21e21e4444983f1027a09e458484b508da1ba428f8e0c810b36cc6b58041010a11d46fe92fb1b2618c432485830be60e1c043821d0e760dbc39a83730de208c438887b30f6e043c8a882791bce4cd46c385d706760b2c2aa823917f502161b78373010a361c9998de708022182042c583010e07d43a095431b5a12bc430840f0802102c69a8df11bce383402480a90386033407680ff1a22015412c81dd010a0f4c70885ff1bb1550eaa1840f10c1550e1cb82369b5b0494430840f0802102c69a8de71c1a12fc24393070ad211a2430c6c91ad520f623a847b1bfa12fc70644bd897a36b234acd9f0c6914be2978694897b4b2c3d0441f8c7e0b7216cc55b0c09097e12f82d883ab0f843698183208e12f443081d5107a107aaa0c1f3095954fe2508e950939490e2479242aa7b0a6405a8dac8f1f04546a4854f0f1d54ee1b481550f5554e60f5834caa6f136c1f084bc90bb1a5c16a8314897b477c42e84bcaa6b1d9c19a837c95372a1c54d82c113e54fae36f93eaaa67085458754a78e9a529a2bec57d07ae077254dc12d15360ad454342cb8c620cec16555318cde1b12a97c6930d8d4b9e2608462931308d49734905931a26240154903920a240c01553878afe08aa846c5e307f9270e9c381f8937f15742b7893b138626ec4e289bf0b7e194433e908ca8af515c5cb82b517fd50d62b69434aa5b4f6c25781f9024a30e23c2c039225a1e1405e552b8afa161c85e55299fe2402c23b8f22aa4f159c2af85c88adb15b42af8604aa4b15ac2ae8604a2ff15842ac85c6a167089485946ed8d260c421adc35f017a0d6c376820922fd2c1e043836f06e22ba411a8b06aa4708d46175521806e068c060526386ae311a856cf4920a611dc8564d8da9361c422a8cb33196e13d465a454b8b1236342e64457822a11e4317845684f716548e5418f831e04c211ec5510a9a152c11e827a8aa3434c1f387b30aa21f2413d45c58afe09ac68292630b890f9e1f390d2aa3f062c1098509039154760f28382aa371a44255540ba81605c2330c6710cc215d2a8cc3730c361d1aa8bc20f0192072aa8ac5a7078d5426247950a8f531d8428385408327064ca8446fb8f521beaa89c5bd1c25544636e857507ea134a393c5c30e4d18de31b86391c5d543e0ca86e5069954362af85710cf9542e2cb83a6aa13063c015550788fe383aa70cdc708ea11ec6ff84bf1c1d44061919100a50f4a1c1bc54898ec25382917c6d909a943560ca922e8dc31d84283948921a91b7636e86e10ae954162c484710de61732393c0810e4d540e06f8434aa0301341d6472786561c9a8e8c58723a1441e3de92ce8e4f1c9c0eb81df0e3e441a013c015004e0532a13c011284d000e2948525000511fe23f8d52a9ff212c22840a18a52149405085dd07e5537e3b0854087db1d94a6f43a180360532001c81d21de20b440683ed00060e82a7ec47b1c1d13fe292852309fd474623a83a323a2114629285270c5e114245ac5250a4e11d431794fd116913fe37784fea9fb474422843eb8a5214942ea83ea877314a429383b8a9f747442294501834a1402229c5250a4e0454229486787da43c443354f98ec60df2a7bc33b053a4622945c46f0d911de62c587789aeb1094a784771806603340768770894f4e2c94584a68017094417982290016) (ReplayFast.packedGroup 6 0x13ac5a0410381b201942d391b723b20a6206cc103113e1634a3880d882070364081823e84ef13d410091c68207040c587423f84ee0c5c11f8ea901b203fc1e7828f00ca024402292d90d12515c11b84031b890f3e03993ad0eca1c743a48317079e48fa13bcea91dc21d0c03983af29ba4eb413b819f0fc64e440aa86c70e921d9438e820726ee385429d423f847e5374754823f1dc21d0c03983af275a09dc0cf87e32722108c38e87650d8d108e0aa820726ee0c6c9c58b5d173221cc41b842284ef3aa49d68bfd01b21d0c03983af0872515c38e820704ee1f8c9c8815526ee0c6c9c58877104a0f646dd8b9a84ef3b8403283cd0aae158461a860528e108fe13b823f04ee036407f8efa84ef036403284250796158476d423f9d52421c76f831701b203fc3a1807325ba35f434487670eca4eb438e8fb926ee167c0aa81531f0e08fc13b88629afb0dbc08b4689a5ba089477080d901fe03ec081806528be1a2403987470bda0a2c14c8381068e35f49d681f9029e4ddc38e8439221e1812770c5af0d224c1276fd40501b118463089339281d3b6e96e83fa9d531d0c3574e9984b61e1c20187819d32093c3c04e999dc2099476d4e1989e213ac5ec43d987320f6270ac873063620dc708cb5d1d822e621e7c15506624e4206cd53301b203f41e7889f1c1b163414c43cf80ca03640488045041e03f43a18fbd26ca3c0c79c81a32045036634480651c1a042c06f9237079e0f2c70285570ac207dca2b80d9259a3c1c302875f1b7e1c043a34e0d80ca47626fec217278d37c616e82e69bcf285c1618b9c9bb32db415c8ba49b67286c15d8b689b5b177c2f087469b43055419192d29b272e5c15b8b609b0f13b45e14d8394f20aec4f24d7d8db60e4493387470b5e526a6b8c659070135460f281f3225505662ab81589a6b2bfc1618a12947728ec16082bf13d5345633384a49a2309fc1474a43857e290a685ceff0aea17941554ced8e021c142504ceb8e0e1c2c2504c358ebe1b1a5fdc5df0bca47f2584d02b04ca3dc2583c6730b31150e0e1854295374abca178a9a95ff29041608b9685130a2430b91fc957f079c39882aa953743dc1544a499ef63e4c23b8f1a947727941618a7e92ff18e423448e59cba3a647bf85791ef919ae32f866b0ae9231639684d4914f42fc85d48a58e5e12ba449c2170215222e86182c1057e291a444d0db055921f695790f690cb0b04430c2c3173520f65b582bb143920663b18cea8f6f3c2c23a8f14879f16bc34883ce8f5f0afc15a8c008f23148428e84bf0939096e3c88f5104b63df23c8c265049e3eca3c3c78704ca093c7dd47879f12096c7a942cb8ad20b2a3c0c25b1dbd1cee16088e4857b0af41588a288cb3079c15640d981be03641fd4655a29a3e8a308c2651f4917fe3f58f668bb70314a1345d98532029c14845d795362afa2cec58b1b051316386946488e71d9434886c687e31d7c38887371b7d0e7e06e82ac86c71a44257435f845a1724807435ba71621dc41292da85ef1a749d942cb85063c5a164cd7125ed0876242821c853f17ac26283fc852f34b48f283f8815b02b421483f884fb1314a2342798922516a12ac865084a4394007801126560f2a11cc4250795087631c81f5897e11a20eec6e527e9068627e921f023217cc3d08a3b052104660bf83570361044627488c4821f0e6427591df10ee21d44128833271a0f72060c26b26cd002e0058a1f017f0b0c5d24085a16a189c85b400b857e0b045244005810e07d40fb81e903de00146c992fb1bfa002c7068db3010a354416f82e31ad6368470c82512a0a162404bcd15114d02166b580051b264bec6fe800b1c1a11cc6d981a7022a021c0fa81f703d207bc01e813d0f221e4c3dc88a52a0a38641708da104a240ba005cdb3012e38640028d9325f637f40058dc50182385437880bf1aa235ac317847901090306060800b1afe3712060c0971c3200146c992fb1bfa002c6e28d350182385432c8d51006e35643c887b910fa35aa060c0971c3200146c992fb1bfa002c6e288891aa202fe9b5855b23c1025e0028d93001637141b783710c760b740099242810b162401e865b25ca44b2002cd6b1b660b1c0058dc5010a361c04b80051aa20bb401e92fd1a6a026c087854d059100166d98d870676002c6e2838f010e1cec1b787350cb2124470a82972192442c2c285d725fa155c2af85911b1a386470882550c621bc42cf897f0009025e04b8e0d03d236cc0428d8706760dbc0f783731aa207240d38b0715fd025e0058dc5092a383439a8db3010a361c19d80870e760dbc1b98e190e261bcc14e8bfa810b36cc0058dc5010e0dbc1b993331bce021401e80391aa234d4146933d1c2a15642c2824f04561edc8a891e11c1a1bd487c408586e60dbc9998de7012e38542ea8084812f0dcc1b793331bce36cc163800b1b8a021c14685e51a6a0a2c008824f04521eec3c480971c1a196492182ec812f02740d48407018102161c58db3058e002c6e28087043a1614445912d1c1a1eec3de8789010a386417686310f5e167c9868e10810b16140058dc525fa34d404e84092a4208e46a8400b823235ac0ee8d930082162c0428e1506de0dcc6d9800b034244b43dd8789021e361c99985e50516379c00880970032100c05f80ed01e6023c688410fa25a))) (q (q (ReplayFast.packedGroup 6 0xe441ca928311c60d9c39588830d0e1a1447088b111dd1cae1c983950d961b4436988f711e21d8ca0084d48a6b078c1c142ff921223ac29484d7030623841b494e511ea1d54343860d088621cc3d882ff2506238a221c7550a690bfe1c983950d961b4c68c88f083070844974408f811a060c484808f11ea38846e788e90b7a110c84c408f9212023c6e788ed11e6110c84b84ef09b2235c17f88f0811f242447588e907220e4c1ca872b11de0ec404788d7123a29b4835905f20ce23cc25b84f511e2355c47b491d9b9e110a047c909003e15741c78565002e0e4455b8443011e172c6ef4183811a060c48e49cd8ea61d644ef49bf9296277c48889d70b7e53b20c1c183071e0e540a48498856f08441bf4183a39a1d9c8ee8199030645bc17f8909071e0e4c1ca8e21137e549422082b7214241144e3c40120fd24760468025002e033448e49c587260e5495884cd03da1ce4155491f8e5a0e0248ec29912120e3c1c9891d2a4a248c8b78441123e02e477c93a51e09248e1c983951aad247614c85f3123a248c4e2928322de25d44e089278da20d5c13b4923923a24ec014801f004a0e3c00b83952356240c03d8ac329a2053248fc393123e247449387db124526ee3b19401233522a69069275115125e613a94ac8f1b0b44174408d91ce24244c7860d01a60e3c1c9898d011a266c220820b0eb21e344b689a32a4a17f4278948b1e0e412405a86e101e925b6484898f072a14b4964899912e2257e26d81d48f1b1d64473820b131a18340698025071e005c48c80cd09e602e407a8e331dd21b861e98984811b26344c7801f071e005c1c8843f130a1b844d195250bfa02343c646e1931a239c01280170726484c3708919019a266405c94aa927f142417f492186ae42c2484c61d07220e4c07484368e571a449ed4431a152413c23a90b885ff062c95842b789ee13844ee41839242060c4e882ff23f6549439541838306062c4e78525031225e41b381ed02f210c4476820b056e24fc4ca91dd13aa13744848d07234245f249fc4311b251cae1c7839311a226ea218c2ff0306062c4e7818912f21b4c0f68179071e0e441c989bb11a210c44ca820d0eba54dc4e384370c3a0ae44af4431a4f2549217fc18303da0bfc4e8818b139e0e441c9872b0862271c3ed89ba8e57060c0f680c911da0bfc1c8839308820aec5ab42ff819223b48b782c313290ade1c8839301a2034c60b418383062744754916f1329060e4848e05056e060c4bc939d233625b417f89951c2a24fc3ae872a927f49cc14687168e57192433789d3223e1caa17fc76304220bfa0c1c909040e341c0c1899529ca289c49f89d302660cac3aa927e83074ac44e7818309b626ea0c1c75d2562273c369818306ce242415b82071a0e381429289cd23be21cc42d8777243a3b6c39880710e2a23b414680d101a6257c8f289c69a0f0e441ca815502ae341a4e6c6d303060d9c103852507220e5439b873923be21cc42d921d1db61ddc0a781570966273276dc3910726033c21b89c707c226ea15bc2b713a653944ca8ea9aa2e364a15bd2b1139e275426e8909040e14dc439885b056e25e495889cf13aa13747028391072603244dd88ed208e0aec4e3895f1bbb03a486542b7a562273c4ea84dd1212081c15b899529ca274c29b88770fce1cac3f9d0cf23991cae16382d105fa25b217fcddd232d0ade4ea89092a2e23b495889cf1c2a0bfc09981c903ce0adc926895e85ff13741c883950e562734aa08391072a137439589cd116225b40aa820d0fe621dc15b87e727b60bfc4af4e158a66381495889cf07220e4c18b83290636274c4b693f705a21ce437681f3086e03244e389bb08821f6a702c1cb0422083c4ca8d93858623b26bec2d10dd9341e4b688b11399305e4e38b57a196257a199c33306f92a763208462944f08440e44787840e458497682fc84b7096c5df45b386560c9c5624047808e01941c88093012247649fc80dd008a532443185b321b60a647508787223522661618ba090c74abc70282ac904f1c2c38287468ffb2d5c29047878c721e062c98d0a8d130d5ca1146118ffe1c849654047808e024a211c2b5144d0af68b78444856710946a2419f857a2ffc1598a40820718f423440d99b26284a023c74300ca01cc1d780d90206476496e8047033e0854357875907020dec08b872d065e0c5c8d4842318862a04547886314c5108e5b98b7f10c62b9a1edd3a315d9096e57793a31785067e02380d90846482c9d6820717fa01cc1d7882682170b4418a404780ca024402292dd23b203643a18073075e011c085842307b6067c6be87e311924eb4905939117fa184412d8b988c23055434382050eae341a1edd4610e39042e02380d900e60ebc93c916f02162fac5f48bb10e962efc2de860f0bfa0f6c3fe862884b716f4344410b856a011e0328091008e476408180d90e86385410a916f16d2307c54e878104b60cac30880df0216304421284030f0d18466058c1f0c22305c197829917ea17cc30688989c2b0194048804525ba476406c874300e6108c5b48b6b14f22d74a308757065208140cf8d7d0fc62d6434381551a0f341c8814d7d866e0bdc5a0c2d1022d218e10088278eb216f4413483ba08642742408f388d1320ec760442382063aa21e7cf3f08ee425211fc4db09e6) (ReplayFast.packedGroup 6 0x3bc42ae85650b950bd6168830f061a1cdca9c42c98b061f2a13bd105049e5032126ce9b1d5a100476341d5a4f200a2087c7370e5a1b0a077c75f27f9035e78f90551e9611dc857408f8e6e1c42014c39103aa00a44c78393021e268c06f8071086d00a6014808f083610ea014c985011e266c0ea810f13460e3c1c88393289e263c4c68029123224d44cc83e10fb640e428b8399132900a64c6808f133626141c881d50726513c4c7808d12ae035c3098523021e268c1b5856f0052007c1c78565072a0804279853910e620dc210906d076226644cb90d51246142c13b88b105ba26540bc824d12d20e643bb8fab05ea3f4a047c985021e268c1d9899903aa263410b8391072603bc047810f13460ecc4cc81d5131a02344ab8391072610e44c7860f01ae0f848368839106e20cc44b82c91232139c17f88a90be61c6c209862907320f444ca851120c50b26047810f13460ecc4cc898d011a255c28a919112e20b249e8408f83aa02d4064810f13460ecc4cc898d1232139c4c2810f13460ecc4cc81d5131a085c1c88393011e03bea2789b3131e03bc4ca408f821e268c1d9899903aa26343b0808d12ae10e44c7906d07c220e44198417082a17cc1cc808f0a222652164c4e12952265213bc393072a48ba0edc6790e2d043e37495250532075408780c91231075604688de81df0f84077410f8dd25494087899b04021d3c4c684fd03321ba40468957071e0e441c983950c1e17f429c916710ea228c4c2892112e2435428e907907a2415a087c08d12ae0e441c98395021e0d5c4b890d503b6263c15d81d511cd076e4cc898d09fa02344ab83e1279e45ca087c98d011a255c1c883930576239c087898f03ab10e4a27410f811a255c2fe860f0e9a13f41c78393072a48244cc90d512e2529c46088bf107e226c7608629130a0f44829408d871e0e441c98395121202340ed810f025a263c48c89a30e9a0b240ea89710da22634a9284fd0bfa4824a11899904ee09d44cd89c523fa261428293cd132a265c1cc83b1206d0756164810f011a076c09689a31212263c48c8029003e009400b8393072a43540ea8998859302340ed810f025a268c48c855d06ae25c4911949f297507569048904821f023409681d513321b641c9839509aa078c08783b5011a0374484807123fa0a349d541d59212263c4c683b503b624644cd84df011a18343ac81d5059225c21dac08d0ec2085c2a28909131e26341d9899907c20ed2087c1db123224244c7808d021e1d844c683b313320f84273808f076b14444ca80ef931a0e3c1c980ef1309023e1c783910726023ca20903f20c603fc3708eae8767141c49142ff91a60e141c7839107260e5404785110a0e26544cc839907c240c4820903b1dce0ed41d985f70bf6113422780bb016e4602087c029003e009400b8905011a0b244b881db1232266c1008909131e0e3c1c9839509e6261429c887310b6411c4cc89230db2142c26a89950876043c05a8f06821f1d6421d929500e6043a164c0712445076e046812d03b60b248fd899a85932424046812d131e076c306898d0eb225b20edd525011a04b41648999134624244c7838f07220e4c4c685fd07c2076c832904107a22612164c08d231e242449f843a81df0e6481e408f871e0e4c468898c811b023404780ef05920bfc2b9841d05fe135ca72815504060da41788909003e15941c88393072a45bc8c691cd139a0c5c397872d0e62092c68c8d51055a12cc06789bf0a46477c43988370eee0b0449e8943128a253c90684b91b5115ce17f82c111f10b26077808d011e0bfc164832f0582463448a441d85822452164c2c112590576184824a81df023404782ff09ae0b240ae80ef250624241c8839522de10744e5898112de2784069836702fe22c44ec87590ef5107620e916f0ae60b044a5457386ae1b440fe827722d615aea5685f310ea09d43d18295016a046220ed283058224ba077c15d25060bfc0fe84d71212007c2b28393072a0bc41b4815522de1074077897712fa14a4069916b10e61ddc0bc818112f6135439687390702092c32c40ef82aa0da40fe84d7121205fc1ab856b13921d3c88c80ef0ae515ae0bf815506d207f429480d30eee07843d087f50232491405a9468883b07f44e5898113c214a4069817f2a7621fc8be415d85fe24240ae80d3120d0576484841d25060bfc0fe84d702ba244c47e88ff0da20d5c0bf916f065e0df4488872f254a45f20aec909083a4a0c0ae817f11fd1076294890682bb057443f891322de45ac488415d86d20bc494181fd0ade007c2ae856b0aca0e441ca87f70f56053c0ae824b122623fc4859245096609d439e82a8859306640128017019a023404787630702078c941916f05fe135c484838f07220e4c1ca84410d1602e47838ef51a623ba477c8f010be61c343828f0909aa18bc23a82c9058224f2164c0b903fa034c1f0841d13b625ec487875901ea459c0bf877b05911a2e0fe8029003e009400b8391072a26e44e0897512061d6429480d322fa0d9c0bf877b10fe26f4a9d88b112d50bfe17f916f11e50bfe17f88d70402242447584d70c1a1d648ef887b0f6223d43b3890911d614a41c883952506238c1b3872b110619fc199838111c2079434584b311dd1ec63ac84d705fe235c100890911d6477c43d860d0a52)) (q (ReplayFast.packedGroup 6 0x1043bc4767866235f2199c76706651cee32092e68e371a34a6a46ff802e0a6c00e91c282eb0c7c0ba46fd840246ca07ac20b01e91bee2b193d682df07ec0b742218646452a0a8c22102a11be674695028d9f07ec90245678eae47ca2afc75523690d4627886fe867713e476e420383f645820c2c18528e5009e39b83148047009c101802323ba007415d94870039009e0138202861b4afc12ec3230ef621da10cc55f0ace172a104c76124b1080e011820324f21c6a101c01d0536080c7c2893084070ae400e41af842249da045c74f0a75007600e8223044a4724045409184ba3d5a045c1af003a02440458440835f06bc00e82031d4a2362101c2c3035e007411182250c860a9c39881e7070224c20d7c01d044a088c15381e71f7a549c587801d1d4a0afc39d416d83e60aba048c0e90c3a42ca045c01d1d4a190c38d873123d61454011c56d1cd1007600e89550046022c48b402381221f2c4a98023003a25543ad822703fe05fc1a982ed05d204cc18b8379100e1e9c0b640f18db21c4a048c967003a2554048891706b207fc011822701e24bfc40387a705da04cc101895306a2258427481ae840700744aa835903fe05fc0b6c1ab016a51d2078c01d12aa089c111831711f60ca418d816d12c90246011822701220c5c174409192ce02444a986d1003a25541aa80230eb6089c18682ed029223ec4ae82051172200445186fd09ee256a011c01d12aa008c4b380f106b20d5448b809112a503c601189670c9200744aa875b044a03c448b809112a60c3436886f91186202410188b904122374064828e840700744aa822704460c5c173814911f6543418d816d83aa2542078c02312ce192400e89550eb607fc0b68961030213a436780f082db00744aa81ff0046259c324875b06a2254c0bf86d10fee03c637d80b52869024611382250121008e0788917044e08947e0895302fe05b400e89550eb60a3c05a88fb003a25540ff802303561e8c4008379065219bc4b2416d803a255411382251f82254c1a9891701e300744aa808b804e0b0c46e4027819251d2011c139004d007600e80f10eb208644b1401d8f9a254c045891702fe008c4b3927911ba0074078821912c647e44ad40f1804645b44b3408b8fb6008e00e8023122e1d3407887cd12a61b4418686f9117a23ec41c88dd040605b4045895129ca1dec4b2430d8bfa256a0b6c08b12a223ec18f892880470664112883900460a3a045c32f044e088c187830d0e5e5472013c67912b90076013892911f60cd44b287cd12a6089c00e8225002a20e446e808b2a4e01ec2df8e6f067639d2013c7cd12a6089c17482e7004e259c1ab891729ca0524a8640278cf20adc01340f1844e1924174831701e2192411382ed066a0cbc099895111f605544b289290f9a254c00e8225002a20e446e808b00f605b43cb87e505fa4b4419d824f1c9920e611292790ada0a420b6c20300f605b2078c0f1122e192411394e512ca0bb40a4895d0ca21f6e8ee896681e3192411387db12ce23ec17482ed062e0cbc099895102aa49e449488fb0f9a254c00e801511ba022c03d8d0101e11f6e32482270fb60cd417447db8c9223ec3ed87f789fa256a3edc92912ca0cac0fd874b0f9a254c11382e905da0cbc099895107661dec3d247cd844e08941a481e3123e0d2a1a8c19506a11f2e11382251f811ede10b88ce8f63084c28981c68f5707ec8ae8a6e8a6b1cdc39785350699097e00b825e8f1f21f48e447838eaa494a3bdc68702aa1e6c3f388ad02e20bf4354813318511dc60e180a924491cae34785b486a3089c11286e506a11c6e01194748dc3231ca6546a789aa133c36c85208d17068c3c7465990ca290c50a464f95fe0afc69a464b8eb21082309c3d51fd917ee73d83d11d0115ce1e983d71ff515bea4792228acb1ce4389455d8c5e11d497544b98d260c4a25bc5250272502a22cc64f0c96448a02cc68700b10c76343831d0d51113639b871280b30c8c02c444b8ea616f4880443d80e20e7a210c20724fd10768eb8536876b083c0648c5c87670d5c8dc4395a93221d205ec63301790e4e21d84450723037c21b438f87c245ca0d7c1ff030206ba0f8c1f10e8d0e163db8eec85ff162c9a741d58d260c3a05ec11d06760b3c3e69152812306241a4408d8a4e149422c4029843616142ea86a72259007e789801f207a10247764025a8a212e481e84071dd9007e200841c802f009400f8017012100961c780291d3600941318f7a804b24ec1c8838f05fe00a41c7808d208600944d7843b076626dca9285fd20a502364848959056a24da012c08d004a23a41ca838f0052412c1c9903d072212d41f084b7134e413c484944f12b210e415c81d50a39023601288e911aa0e3c0148e9b072240d402b839520960e4c81e838503320324a1d8eed1e7a037c0178407013a12b44d3904f017a26b41f08783135e1dac286844b135500961c780291d360e4c81e8025002e03b407990431dda0334046890905762562046c9a7087a0f8449f89ae80530ed4226808d12b200a415d88e8805310841da844d011a25640148025071e005c1c8839324f226dca9282b50bfa3e6483a8ec71e26162c02b80c90ee112e61ff840d1df5113e03891fc889b0ed415f893688430ed44d2441d881e3bea20ac76706f90ed61c8838f05ff) (q (ReplayFast.packedGroup 6 0xf6c5d84c638ebe254a61ccc3913c9314e57794ad170d30e618d8a0a985f0c6c5c04c179286092a36fc7372792178436f8574938b003c4e2452f8a5e1a642ba4c07a3fa1cc49354c0388ee12047864bdf8252435a5edced31db211d476a498d931a0c8c6174bd19b7614825e3c5ab07952d5e5ab8f2f1c8a0f4c7994b5796ae0f5c1e88e3896af38dc1ea8f2896a339f480283d51fed1a5e34d86970ae9198614d801d0c36185c330925696631d7c14d801d0d66256c3354b118bd61d1a57fcf750d890bae48282ea95871acc35c8746956f39647cb83d71ef52a762f28574951300840b44995932a4062536d42b1de1299e01188651395290e0f481f70219289e41c8e1e942f39b47e683d71f91278600281f893bf239c36049dd9e2238ac77649db86f60df40f3926093b3531c7f349d78efa45624e7c9cf202127564e587371869274e34986c093a3008c2d8c1ed03ce238c0e2415d8b6205724e7c16b1e9127367f38e8b02d63c9a4aac233010e07e441f8954939719bc4e4c75f0e21271600d88ea938707b40f381c893831cdc39686c0937f07040dd81f88c7f1a5431f82ec93730dcc15185a9137126f613282631d1d26e62e389b791ce225a4d9c7631ae126be3838694935b048c01549aba9ba173a2f8c2870be1133636e84cc934f12e418985a50b8d1bd637a86f3214d173697285cc934b0afc4d1c2b5180d266e7b2824f1f41266612b82611ea9265e1a3828a832306440c6c18d0055265674583d3203d263e244950a931b0c6c1948c3a930b3bbc8b5498182b619121adc20701020d6a4bed50328dd25ee1b481551a5514d6168853492ef163444f49758a0a4b0c397854492e31d8491c496f89521304261874706fe517a4b6c06b00ce07e24b5c3d704d616724b4c7e308cd259e2c391d292cb02bc0fc437f9b3e0dfa31acd9f0c6916ae6cf85aa92c7367c6d641039b3e040a413cd9f104d25866cf89c292bb367ca96441f9b3e107a4adcd9f2a3111966cf846492b3367ca4140a59b3e029231ecd9f0c79255e6cf94d292ab367c86649539b3e53d24a8cd9f1ca918fe6cf863e91a3367c46841299b3e04a245fcd9f117d253e6cf92669297367c8c349459b3e450a4a1cd9f23451c666cf87189283367c8b148979b3e225a49fcd9f221924f66cf90f28e8f367c3a341f99b3e07e249dc139277124de0ff8353250e46ea49acd9f0c7a49a2497c8e70d8524b66cf837f0795244e5a889129253158c2ad85ca924700cc932491f8b12300a48ec5bd0b822bea485c90b16612466a2e8b1a922f052451344dd978613745de491582ae1082489c52b167a137459b452b89be13d466044d989b213bc65944d9966e1364599436f86de14ac3b086db0b55244639e87310c32185448286c2921f1d3c920490b96222c6206ac0d514ce0d545344909918623c229ac32f0a6a50a4188872d2a39241e278880a920b19cc33185748d531d0c7384567891633d2296c6910d85145622d84ac86ff01b46fa42978eb247fa0eec19503b9054e3b19454804f4fdc168883f004d053e8ee8b9d1776145c0a9870d2a16143c0a78de70572083c0648b671f6a0a5c00f41538a2a2f748ee8b9d0a1e2f6c28b8bd1029e3a1c43b88ad02a62e3436d927303120dfc5ef875f0e224b1c14691590dc1054e2878bdb0a2e2f448ee8b9d0a2a2f74743887310b62eec26b8941208e4aac5e383df1bce0ae447480710ace2d9a0a7d1dd173a04cc54482050d522eec0a985150a1e06e40df8bdd17b61d748ef887710e61e6c42d852d02e2053c0aa8b7b06e24e745c69047178e14c46f3452d95120c5c194831b17be2dec34980ee82a7052429681531f5a1c4c54e871719ea2f44354843082a747745ce875b0d522a24099875f0ec22f7c5ee8329120e0b0c210911702a61dbc7ca46a9920a1aa2483ca8923ba2e74194875d0266318c50b8941222e01cc0a2813f11aa50ea482c90502922f42482c4eb177514b629686a9a3f62f72296c66f17be47745ce820d0eba4d342968bdb0c9204cc544832927722dec1728bbb09b614dc43b879b115a05c4354814f0cfe0b8c188490381ce00aa2b3d4c9086d0dfe5d6837f0ace2dea1bfc6db05a20dfc4658b9d05722d9a1bfd39d065e078c1bf48ff8196031441c48fda6de466a47dc743086653c209dc58904d2025c67d40018002002409d48f98db21c423f4c74d0bfa1fa247bc73d0e621b02414c21b105123d6282854503ca4b0a31ac5a90446163c35b910d0c6a17b42ba48218b52172a2d5c5ab2999046e2d0805b053a0f04410811a802f005c6854781802e1e02335c0170cd523ce00b949a91e3005c95942cb802e0b2a330c0170cc123be00b8d8c91db005ca8846dd802e1b720c9c017032523ae00b94b8830f005c0c348e9802e51aa473c01729cd238e00b8da491c3005c91948df802e524a46ec0171ba1236600b8e0691af005c84548d5802e30e2469c01725c5234600b8c529187005c77f48bf802e4a6245dc017245522e600b8f168e33005c38c48a9802e22ea44bc01722c9203e00b880e90cb005c8a3483f802e437a41cc01721c100ae00b802a8aeb005c2ba40e1a1ee0a5c9ec80e08fef055c9bd47e58c624baa0dac1130c6206d23edc2f7066d07c60f781f08df7156c37d42218eaa08821c7c4e5071d1f3636c94ae8ef3) (ReplayFast.packedGroup 6 0x3dc280fc071293d35763af8d5ca00f19bc7dd50038bca0f8a7fdc66f0c023b863018ee0910f198c3c046b38d721aca415c88725e51fde3fb809310562d2a518d0b5209e0f44838482b8b9e1fdc049916f025a0cbc9238073105520f6518883c9fef0aec5ac4a33856a0b045194fed95f62fa45f694ad172128c615a82c1146110d646e84349fd3230c1564fe18db6045a64dcba70b7e326a7e9cbfb23fa01c43024fcd99f220fc68794a111d5133e26793789f834b1446b4b018b8216f45d1434da6ca0ad4580410b85a20d3439b810a9277090c49d47f78b9e3d3c3fb48ab848615d23fbc7f718d23d9c7f888ab008e51b43f548938d2e23823fbc5cf01260cdc3fb889301f6518496e8cf927f217cc039804728ae39c45fd8fc10d5e0c04121899b28ca199c3c04fc197822e9c5db939f1775266e17680451a3a38e44cd489391260374a2b4fbba8ca179414742d98ad20b627dcc013234d3ed6250849d0a0a11aa3fbc33706e2008c3fb8593051e179434b85e528ca1c1c380874700e2193a773cc4b20452b2e011869725ba33e4565804505be4b040154acb80461a5c75082ed05a20b5408b85750c3616d23fbc7f7066e024c0388aca9d1b46642df94249597515c06e82ad144f347475047f780460cdc18b8073051e1794302855b0b2a011ca2b8e7105021fdc02282df1c7233e468e899b91d61cf418a47f79d420bb435782d31246096c77387f692770a843c0492388da3a323fbcc77196a32c43fb8aca90571abc41548f183f624ea3f4c26b1245005e01180168f03008c3c047cba1fe289a295c4f30a551d5e27287e8863b1d5c18e425f8f96097a321c64311e10b2e2ac82ca8df715a437d48b9804622e212bc25713353ece25f84830ab20ff4010855b08d1250e1198942896f07ec25b4fad8ea64bd27d5c5e32a7d1a2e01e868a9f4b0d5c95d48d3a7e6234a276c4ed1cda2faa11ac23518212ffe5ff9523172d33662768cd91685067e16a82e681b3067c06c4a478656291a075c0eb03f13b9e24e84a10a1a11aa629cc53177d18ee31d8ee6954f476467c819712951dfe3bf8aa6937b0cc43764271937a39441388f729f43098c75a4eb79d6e098c7c64f99990213d458d4f5586224fcc41f4107820e3d527c4d3c11d893e1620994b523bd260e40589829eff39f41318f649edb0ca45754f6398d2096a7accbd717360ca45434f57864e0c9454f4107820e0c941958c929eab2e845f4832915193d4e7b2859d1fdd3d46290851d09861272470d3f311c13d2e8038fef0816400a7a4d06f208539de7b182631ced3cfe09581f89e67298c18d8ae698a7314c5e14b7996f22a1a794d0f705252a9e55e8319154d095e12b808695530c9418c8aa89e3f2efc8df8b969337266c0434f1b8046235278bcaed176a0d645ca4c4b98963c5a6f8d1a50ac633e468780451be13a3e7478ac4985f30bc5484c4b98960d641a98b929e2f2bf498e8aea99b313e427e8cd89e2b40ac7b88e8b0182407a789cf6d212d3c3638b88f90a353c2686d8ef0895f20e42574f01a16a3e5483880c11d853bfe0118ef498ab0d4c62a4efd840e2af24c1c98315d52d16057828a89db14cc5a284ec960b04a408144ed8aa213b42778b3c856313c477c84f3160a0ac457e4efba5f20bb277cc4f109e62c8a77ac8e928753bbe2f68eed800a25021cac74f072a477a297c52f0e8d3ba647394d69dcf18e40984ee191ce36fa6aec8e71a561c043a3499b849e3572058c0b107f126664cc899a849325b41244e5b9d86098c7ca4dad9b5a399c1278e5a9dbf09c41328e589dbb008c4824edb9cfe098c7b34ed989ae076a76ac005127d3b4e0fd922c9c5704fc0a2802a829b011467c814c84a3099c1288e6494cb08cc1238943810e250a4b0ce1f0e8629941e34029871600a2354c6a905ed133e7158abb064e2b220c9c193099d061e0c389609d83136c2798af69cdb13c47364eaf85da3a3623380d68d671acc7464ead9fc239dc7b180c11fd13aa61b8883f005607e4095831495132a240fc4df1866e37c2752c2ed239e0b72747cba5063e30da746c96312093a1e5468ba106362df25bccb9b06362de273dc93d0299136611f8cbf196a138c59c423f847e136273ace7515de13ac5794e7589de4aa2737cbe309ce2be2736c4fd15f139a634c85b484b7096c5cb482b97822a0c5ba882b177d3956011866b0e21020e01980829c9b24f4094849c9c7320fc19b4e378aae158c33e4e3386560c945904e2b86560c946384107820e2b02710c019048927064e094f312ad385633a950a9c0f0bdca788e709c0b3b1c85d8f99018241d2216c247085a091253bc0d514ed0d161a2841e9beb19ac92b4de791aa44924c6d32f131a533c55e498d931a4ca26e9c1f321f60ab26e8ca1d00fa2eca6d6c26304b23d626d4cb8f0da22faa6d2c0050e8d367e3a986ac9b2708541b692848b0f161c2c591ef1f3d363634a863d093935f63b291f09ae305ac98f4d5787fe42226a8c73d0e621b0a69ac143005524b6002892c9a632a045d88aed1ba62eaa695c8e70d7d3466094846a99f7001467d4a8980322a220fbc81100b907a60f481f70209342e4b682449a0f340405281969a03040407c81f899f71a5c3a34cf586e60aa41558067182d3306033824a938b00644e24cb386fe0f221edcb95176a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c8ec806500c24d7c07e894b01fe010c6878cf90f1e03dc4d584b920021dfc4da9293193526d633a893a81ef024c37c89851252009c8ec806500c24d7c07e894b01ee33e418b86bd0d7624ec5ef80d7161e024c01391d901fe010c68793f90f5e271468e861b0e7223bca0990629277128449d849c8f1f1be44c2802723b2018404980ff0086343c3c789ab09722a94800478f81261be401380fd161e1be44c286bb0d7a024c494802723b20194030935f019203f44a580431a1e4b749fc8bfd20ca34743c7861b0e722a9c4778f5109424e524c2c02723b2019404980ff27a626d418b8984936b024c013804329ba4b7c8324985804e024c07f91d900ca4f4c07e8b0f0126009c06480431a1e2ff43578d1d13691be637c80271afe3a6404946f99be2009c04980ff0a9237c40498ea516950f8604980270192476403280ff0086343c68e819513be1be47de8ba917622ed45768b5f175e0f844c24ea58126009c8ec8065062e03242e780ff0086343c03993d30d5e2ecc5408bb115da3e2c3a9926f1e912eb65d98a8117622eb43a991269be3024c0138df11afe3a6607f85cf261137c604980270192173c8ec872b80ca03fc0218d0f0e56271468e80711f7a3b9a698c5e31b953476013804304fe475264dc31709722aa2604c00512792de649e88ba96070ad45814a27944e4eb25a0c1271e7d2c4633c82ee959719841cf4a318eca54ba513c2bf12351f663ec82c48d831d0439a86c093bf2e9c15a8c0883eb3a542b481f493373eb495f4945993617042de8bc09277130c23549238bce0ff22d6c5ad1ab924063af86c091d719b4a3245e78bce2c42230c46106c50f961f2876a90af09fc8e4479f92b649444a2472ba7a62ff238dcf4d051d177e38d88c31ab9144e93c8604868b048ca61419b8bda17a4561402785323d3c01340fb8a2652a2013c299004e024c07d8345008e4fe42ef819b21ea1cac36290b31f751e4630189de8dbf2e0c15c8b5a868b0a6404980dd01f6009c2ef893b055903ee14c8093004e2d2c2e7804725ba03ec5fe819b022e0bd4464946c8337009c9fc80931a1e486492380450ac2422417740fb804e33e496e93f901262fec07d839f239201c480f827f28ca156c17482ef05ba01147e640fb851e343c022809317f6009c5a593f904fe0bbc8448df0804f0a64013833125ba4fe4049900701f601c43af819b1dc2215c08b86db1281066e67c92dd01260dcc475839f23fa011448082ec81f70d140139007066a0cc496e93f9012601cc07d821728c21d946a2819b248e2ff42768e99051e045c2f286050aae0cd419883170dbe1afc8d486910f3e40845bc834c89db41b41f1419ba00e0cc40cd40fb868a009c80383350be64b7404984ed17fa1c743ac828f022e17941f180fb1a5a0f7c870819522b20d3463384f31f0a0e647d587ae81f70cd45fe804701264f4c92b80fb25a913b601390070662024c0cdcbfb01ba18141f18557234a495c15640278b9e011c67c92dd01260d1401385e31a8a51840cd832f025a085493c924723965194870855b1d4a1abc7d587911a6213b4518419ba5ba009c6a28337033643845a04027808e024c83e80fb004e0cbc8b790df08761cc421b4027804e066e9fc809321e618047dd4027868a011c19b89230b9e4b7468e8e9917fa39c49fc828f022e17941688acb05da180c02280271dee43e4580834d05722dac53c8b6703362db2491c047066e39c41a2809325ba41f407d85cf19f24fe45fd8ddd21e610ec5138e99055a4724038901f04fe156c4cd82df12463ed482b9020944f024c9fc833717f643cc51350f9a10e100c8284d1da7f2024c68e92190ac243cc750507da0fa0d12867c75f13bd177e2ef90cea1eb41b42c690bf07c543cea3287072112437a870c2df1a3a26ec14750dfa2d20cda86ac7650d7d433e495807128ca23da866c75f0e25432e0f38436955f0c9418c8aaea17f19bc61ac75f125d2a6e4738c3493772a6c5cc47f3aa1e26ec3f9851ca1671c6c47950af8c0635727a2cf0f03463d1284ac6010d2e422a1a6c34d057e4d92845c071104d42261b885931f761c1c380869700e21d1a5a0cea105da4abc5a0507fa85e0a7c3a34c2f985e3a3a83cc343077f0efc16e48ab850622aa838c69311a541b62b085590b95419e87b91fc948b0b0452247af8f5e43d2832d2dd19f223ac5fe4c3183122d125cccd2d2a1e4cca1a2c34505312dde23790ae8fef0ae45ac831b14f10d163fb8345082a4fe4049828f0bca24eca2b839f125623dc30d8904927733e496e80931a1e011417382ef0cc624ea542ca8516ee0c6c5cc43458fee401c3fb833519f24b741a2804518621634a0888eb28ad30c61a280931a3a30c43fb5063a0ae2e6c8df8bd4a0bf2e9c15f8c6a98630cd4a2b9257073d2de61ac82b916d91e7e5ce8a7f17321e7c5b843458fee0cc467c92dd05da215c1478b790b1a1af4a08834512812de6176828f0fee0cd467c93f916f209fca2b4b79851e179419882dd0ab63b8430249019202491c911841e95532de45548c31063e175a49dc28f120224ec923922305b924ee14782d11276045a82bcb8b17360d545ec504197362f641ac8af2a07f0b7c2504ee1851e1794770503b86b2311281bc5e528c91dfe3bf9270a06b0afc63e4a45857e2912817d0191d66) (ReplayFast.packedGroup 6 0x39447bb8f5f0c623802135d06f04d63a127b9cf7320de406a7b5c97726e938067008f6b1fa21f043f24e979cae41bc74b50058cea500c802815b0696147481f50059c96312a7ffc743048a4ed4033843688bf117c3e0845f20de40743f28fd09107183c44149038de6152a071c0e312053e9e2ce904299d3434c2ce87b320363e9c6748e849f1b41142ce8f8c8acb1cc42b24fcd8a221d8446793a1092e3fac7ae81e502861b6436a846b29de0f0c7cd46fb85be1bea7e4cb41083d39be7608e6e9f7b1cc42da444d8e5e11327cdd433087d39a61e18e6896c7183c3068b629f27250c4794aa19b962a820dfcf9308ea3e6a0dcc1bf037207e27d5ca1105762d7a7d4c5a5104d3e1e1b8860321293e1630186010e0a1d7c0388eed1a553d862c4930122593d0e7a190289ebb008c30188650e253d6641f83149ea354ac2c4857f20b53d267b7906f202d33e667c84fb09f22f0a67ccafd09ee2bba26ccb73176a2bb467c8a80886313642184c559e923d0c1428c549e9340a414290b498ab42f423d905097b731546394b77a19a22a46df44d989b211ec5ed44d996ee415219dc23f067613627a1d02d08f64062320c15b0c8a0d2c1a4864126dd3cfe26c84e109f22d3a66cc5bf1f59154666c85508743003c1d04f2f90661062779cbed06ae2e42770c96309892936526843f27a5361e3968544817b3e4c7ae8f87017a3d826b5c1a31239300e39b873d0e8214ba5edc471209526064c092f8864f0c9c53a493398fa24cc59c45eb8bd64482420c841209a3d0c23a8f2e81b30e6406c4b8597622e145da94ad15d9135636e84d4973b2efc6c38bb894d72f6c6018a6b1de5253e7f784751ffd205e4a78d6b102d2cf62ec92249643489c5ce49658156259240bc94f1641184e1e383c90ac2205a2fdd1331dc515ce30985730bf5291e5238b3c984739fc7708ff0954310a40fc47e98b361fa218cc319064a0c7c611431995620c645504355943e283c1aa8a0c987330e45074f338bce44e2073c16501cd3bde03e8a7e9377081c18640b3816626ea773c1c324493b861e98ff8910b1a1c44240e781ce521273cca0f13fe0d6450f46139fe6184c73c4ea583fa27e274cc20b0402278a747cfef0fd63d9273ecc4b2889387e46484cf0b5e3bc26fdc51103b537c606580c511c1375605280cc98af2ccc63b835318ad2b6e7ac8adb0bae0cac6474a479baa0c945234dd593d60c9c4fd4d9b8bde0a4a6c7d02d203211d48134d6b850e15d269ac3ab05dd3476174936905dd34668ed82988e3304fc38c4b1784c209b472b4ab980de23822ffc5ff1fe129de06a8a77158a0d4c55c40fd962e03f268ac595075530be13c8544954f006c55346f98b2a1be2557ce8f155e30ba687ca1105862e5267cd41f17652ebe5da9209175d09264a182488b5f53c42d74c9d80aa0f9a64dd0d901211ae676d86b904da3b6a638cf671d663fc2129c9510ae90246048825298c31a5c18945af8fc60f1c70f85af06252eb630e8bac964b2c945404c4d880242125d6c0e9055d2cf64f28a1d0652283a592cb7306462eca590d25b0ae92b2600c801b286e0dfa553c019032e25b24efc697061d2716a039194936b16fc56445c98b1e17224d5c9cb0e6e03ba4ccc1ed055d26165a082dc8cbb0d0c0cb4657927a4f7a2a7c65d0a9e195a0a5c14b1a6909468028e7d04d63d92048c2510121260e4b692168df3123c1d346b984c23962048c0911cb1127e28e8d19093d0a1662586f90b7e03f607e8c4d06ae325a0c6c285031a0d22265cd1509950fc633783f085e71ae434a82f292fb327463583591649252e2df8c708f1f3184640835316791d165d582bf18d91cae6368ca506b22ca237ccc4b0b7e2c5a265c593118619f4300809e87c3258c1f1433b86762d0a179c6e71585095e30090ae846f3f54825903d017a3f220a6d0211f5103f658b8b2081ef0b547f1409f8e0e1c0467d4027804e4764032809301fe010c07b874512fa021c1b8874106e60db40308bfd013e095c6ea8d9b150a1fdc1d88b71173a0bcc25992fb1b1d027e04980f706e60db4013945717fa03fc1b880b5066e1a7c04f8e471eea4a9a04fc0871b8a027c11b8d6b0b161de41cc82e50f7222546c792b91bf503de049802701ee03fc7238d7f261103de049814d1696053407b8027012603f48ec894b036e0184021813302f203fc68780b50f1e12e46fe899920021dfc743875928323ccc575414d81ee009c04980fd23b2252c0db814d00c2010c03280ff1a1e33e417283e1161e4d7c39589290d7a1ad481186f9092e11ac265819510e2260a37cc027012603fc07e90fd23b2010c07b8b0f129606dc0a68d0f25ba1be414889850f9a272c1a38aa6930b14740ca8983a826312a395c093004e476407b80fd07c22c3c39543e1804e4764049831700ca03fc2e7878f22de49e49e98093004e010c8ec806525ba173c07b80fd129606dc0a680611a1e01cc1f08aa70a2a1abc5d6478f8126173c07b802723b203f4395c94b036e1caa37cd08b09d903de01386f901ee391c57f8027012603f437c80f723b2252c587831702f2009c723809301fe37f491e846d1eea03246bf80431a1e02d4565871d069a515c2798fbd212e260c7c58f39213a426c24186f1007a152c84740f78df2009c04980ff1bfa024c37c89851252)) (q (ReplayFast.packedGroup 6 0x1294269823f156e42d485c87c10b7a3d82359ca3316da0aec50f44a185ee258200bc017000e3dac00b84450b1a24ac8b788210c821b82235c497094211aa00bc0170d661d768b786e088bf001412b43c9a3ca1d7200bc017030f50fc003412fa992039407483c8802f1acc43e821309960dcc011815905b210fc8f292af01d20a3413f9251002e1e040c38cef00de0174176845f025d132e4b984ca90fb001c359895910fa25ce0118ffa92b3001c35984cb10fb45bc21f91e504fe280ca2244cba2de008c30186010ec210fc26591e50c3a0cdc45586d519f51d766f394f10aae4d02359c007088a50fa003c6b309da001a359c6b30ec2001c2c685cb125616943ae86b322de16b23aed1f10e57001441345478ec20dcc7f4882703ce151a359c0070d6613b22d8ccc509ce339212cc259049e395a22fc2810b62117a359c0070d660cd42e746b38e561acc14680070b9e1aec35a856516ee0aa45fe474581f24b52395c6b3051a001c382870b0b9e24ac6318cf517f91ace2d680070b1a07a435986db0e561cfe35e85ce8e5725442e546b38b5a0424003858d12ee24ac410826b0875191e2c687010e0e2562250d479094115b60028bde89ab3b2423a8ebc84d74abc1478117061a09aa22fc145107206e2186c87d266509ae0558436800f001c8b7826a860f2bf45748e6d294d0bc60f584d4854f1bfc15342dd97da2fa427a8afa84d7001c13591690e621d2493c81592a66364c14691fd065e091c7258a8117662ec44dd8b7284d7001c19a8445000e0cbc9c98a8117662ec45b993af04d50b2e6f3874284d71d64186423ba1ee0a3a0c3c0e925220c220c2c145030d053623180d6817b2bec05c8a1c800f001c05e823b029a0a342c982d911722ff20a6c26b000f2ff405e8007051a08ec2b6928f054e0aa40f681f301ca1ce41a79257066e217445c85770e7a392c92b833705e20c5416f82d3005600b40658c4b252e33a47b8400785ba001c0c68bfc800f001c5fe40fb85be543a003c23b05b202f42b682dd059618142bb828f05024abc87b827f029a084c51280fb030a11a41838199000e1962183c2df028a190c39e9257066e38e418a414d9c96312c0a6426b84763eea05ec0bd17f908de3b28d2a817b02f411b85931fa616b211bc0bd047640da0c6c21718b902f616e80bd031a1d948f885ac831b02f416e823b0ada0cdc18082411d42063414782370e3231544858f730e8a3dc4359826b0186343a0c6c2810c8e1acc7a18f73194616fc5d540bd85ba08cc043823b0ada02f434f87650662500c35f92571286305c3468cf524a2006400d8067051a09fc20f801705da15f439f846d0a0a242c696845f0e562e9a05ec23b0ada0cdc18082411d420c1c8f2828f29e21c64024818d12161d7423680bd1ee609ac7b8475d8bb648940768f14860f0b7411d8337060e3a841808233010e0a3413f82a10372242c3ae8e0728c216b23aec05d28ee3c52097c28d054604ba05ec28d23ca4d6c05e4647851a09fc151812f121508de927924b0a8902f623682df090e02f42ce8237203102f605e8f708c834abc1cf843e84bf097c92a45ad9a1e0b0415f8a3e89974abc21e843e861347946968ddc8477008c16e86010c0608ec26585df06124a342d645df91ce25ca184c2dd09961d8419b8309270a16b67258faa89971d84300860306e64abc2ef83370d2e0c242a090fd104e079442e88c2861310fc7c38f9a8477008c16e85ad066e0c241808bfd0996008c42087610c02180c12188651eba191c67d85071f0e4cfc30e8a4d1ce210fc11d883a8997522401188411f990b765fe82dd062e08941468eb709960504320897d04fe0a042f2831712160f6ca3286050e5733bc236872b1ee61a7c1358e008e5733bc359464185020a3408485e5044a10ec95786031dd20cdc42083010d65132e2658bfc89d7336429d44cb85ba09fc75b83b504ea132c5c2890b1611132e16e827f1d6e0ed4146810903d2179411283170c06177c21d8337255e3e1c2658ea1026619047a18e4920be13ac72d41418efa05048ac44eb89f213ac59746fba1161c2c60146b385da3e740a544a58df6052c7f1412f894a0732003d05914d6331c079812f000e1e122bec1b90741129609f814511ad0b7618b828f00463adc06482dd1e92290c3598521094a15f2359ceb70c063f4c5fe4641993232846368b2918a21d7427989368afb190464c8ca5194231b4395890685bb0a3c75b8f49019211b4359828f1d6e3d2494a919300e219e430086031486008c2be8ced19d636341768cfb068a0b722bec46d01da050c45d80511d2e3e449c98f8f0afa3de27a4c43b23ca2ff24bece4b07b51ace4be8f488c833d0c2188641121512960ac86b309493ade22293931a1d25f6485921112fa056c7af851d1d6e3e3279fcc0927bd210638087070cce3e4a38cc233010e1c622d6c233010e180430185ac825f2104663812f20b116b62d690b28677017488d931a847f08fc79f833a9f33015c9904f77974a42c45c14ef99df23e6236fc34d06a60afc36f4f5f89b613cc59640eb92da0c1c0754a039896002c1608a029bcf4794a7888b9292a0a9a323c8f310ca191a0e2c5170399051e0f681e7038905060a081471bcd2f6e37f82aa850b29dc14293991895242e4858bdb20760ce41ab890a9c03) (ReplayFast.packedGroup 6 0x43267dd093080241ea676c405207907e62ca800682d301b40b4406b84462d0414881f900d622ea675c6271f2d1dbe702937d255a189c3b7805720e533a62e7906d0432163449584ed11ce209a0dccf1b037106fe0df8f7a99cb34b41484ccf8db633163b08710996716ac1e64ca5857e2c6a651ce3f1ef1265e3ac8be88263527409845eda84a3c7a295cd2d0a8d07c6386852a815f02bc0f885ed132d1aae2de86aa8b0f161c82e4ca1a89a315264ccf35282112ce38984b298c704bc1844c55a82a3aa2619d3e320a11cd639a929c9807102c6ab44c7951215d2058c4c701610abe02e82af175a44d200bc1e90efa005a5d7cbaf02112fee76f8f8897bf0d34a2b84f30e3915e62bf857b0af23e7a32ec0af0cb91db67e18ec30eda3e525d7d42d0209252e580894a975322ec79e41f983f22d045124b7997522bb45d78ba696ef3cbc43a46eb91760412310c6210dd52d6e5df85fd17d52d660fd8ea496ab2d6c15d8a0c969f0a1c14840eb804620fc075831490931f044244b45a2be394c1278e608c7f001431f4389948617fa1c3c387071240c258bcdd714d12c5629185270a52333a584c0050d292afe58b8f7e955707cc89e463d800a18f254ed29b051d2a263978fbc94db1d2c37b426b9e7209ac8218477211d244e7368a6d15f9134e269891316722d542728b4e81570a2c5a280ab151129e689e88aa94db13cc5f54a6baa6a03da526c5db1dcd042e085902284e718044db4269955630ca128c25104e63ae41348e5684e709cc1338f8e94874034771840d1fe11e4633287010e0e3e4a295c6010e161e42269c52b09a521061118840944b02bc83c4a17866241c24eec7611fd527060118fe88a63019c29846198c3239a2230c16108c126b611389ac9373089454e477b86461dea4cdc46d1d5d25f60808d0692e7088c4dc4459870e1162360c6c113812556111895491df008c47749618ebe39520b6c2d50d2e0c4c461816c92b30df455f837a929f0c8c6c1453b8f8214ea49ad283107924367b28eb31fdd21f65f48b7d06462a32275c75509d51f061038e9881e31d8428380f08f033d4c4a790088e8b4b14120873d11c11c4e3978c028aa333e42a846e59eae301236fca7916d60ca45ae46bd9c9e389c04845b18ea618a2269d4310b61042e0858f388937004c02694bc84af1414907410ba11e04547c58f03021642620e2c595030f0eac0e240f7800e03dc12b84ed0d6a1af419884d30b2a1b7c24d8d7f21ca00440c346df8e0a03dc12b892b1dd9095e01180f7254e495c12b84cb800e1654265449b8b2a15945bb82a9074e1b7c24d406380c64c9236fc27f1df5151e86d8ddd1ffd03de2e780070b2a03dc265c6050bca35fc14740f7800e165419b80230c021a5c1b880270bbe134c370864f04be132c6bf85ad1d4203dc14781c51c96230c7f4830d0a8e209c0f691f51cde40947828f3b1ad6427a354c8c305a6190a265c4cb0889177e90a80068a630a8412244d39a2a001a238d097213a11c484744a5800a2542003c027000d117e7a8952b1f0215ec7be43c5800a04a20a3c2a9055a0a340a3433b81660a3a153c281054d09ae7d38f8a830f3f84389410b8afe3522032c0652919005e2988cb2800f001c00b8f6b030e005e08584ed002e042c2c6882104d60a348e4810101920cec4bb86bd0d7649e401185f312560d3451383c51f0a15121e2c1fb28ae1c7427984a484d7042c19d89770d6a1af400b858d104207a4495882712823e6c36d826a8677173c08542b19ce63f541e98fd6850b1d848f8410b802e042ca99810b002e001c14281010562056419d8439078a0f1c77843c58eca1a4400285451dc21afa19dc2850562056400b80c9051a02d408580070be610ec8f2871d28ae0d343ac820109e6477c43a8833271e1ebc6f6900528890ac600b82850202008c08586030c020ac43af94b31a550ac60038ef1050a0a3421d91e50216008c300923b08bd0a1600b8007050a0ac410b8439020a056453642b18216005c0118ef518ce1df4142833b144e001c38e87590a7621d4451834d066217cc18b81590876515c6f682b11c960f147788425288a0c5c012851d0dca277491481a3276247021e2cc4b237e3dda19dc10b000e0cc421d8f09255d0a16011810b051e179430185de8217001c085916f050a005c8b48731051a47f493c815901920c5c19782471c960f1450b829d06750f165b08b6d16d629e45ac8b691cda16f4442433b9f8a3ebc1eb8e64850b005c085916f1b25042e01183c5002e001c269810b051a032406180c7020203e419b8e3906e2511414281dd05a20d2c35487370e5a1ce449a831506763bc2085c3c509a6008c00b8007066e3bd43be8f3d288a0a1408587431de1134e011801706e603745fd833709a60a3408091c928ca09045bc8ea089a7005c1da80070be60c5c3be818d0c56134ca22462ba44609fc92444d381fa29dc58a85bd1335129605a94570e8a1c741ef94b70a710f160038ef1078a001ca2280170e86129401186010c060cdc7c3936d0d2e008c725828f0192030c063834d0dbe38e45d185bd062a42d416f81a71e8d12961e2828d2616005ca2b8023066e3e1c01243c5800e001401186010c061ba400b80dd076a379c097828d26160a043be818d1ed24abc1e183c5121a23cc42086fb0c56))) (q (q (ReplayFast.packedGroup 6 0xb6c3c78c6b0e6e2af46619425062e0cc40408759188618b2185c9330eaa1a7c4c38b1b188e262c16d878f284a3a341858649157a31a495f8cd910ee21cc2f98581115a216c38b8d9f09ae1a0c34087bf0baa4aac63d850b18ae49bc0408c6a86171a7c74689330d3e2af4634869485b70b6c5898b1a85b70d6493142cb8902259a15bc2632891099e1338d7084a71de43d987dd0b160f5c6a082bb0ee909463a1820f851a0f220a7c4bf1a59051636b92348167313485b402b80560b9c059802b028a0bbc38481f1038a036472e850f0a2e19144ea82b70332083c6348adb215a09441cc840f0802107428b850f0c8a232488d8adb138e07140a7826b04a611245458be506522e7a129d0831e163ccc056830b137d09460e28f2d225a1ee43fd86e9033240641bb8360841f54a47918ff120163cb43518115222905167b380b30a1e145c01580d903e2275415b81c515b6191452440b3805638948fd84450056073406280cb03e2389493680d913aa0adc0e280b300363ee446988c91e96398c63840b38056073406581f11c4a4cc406c89d5056e0714013841d0166291c4648fc105761b7a059ce6304a500ae06c81f113aa0adc0e2802323f6051409f820f0e2e49b4998873505c6094406480c50e3206f40db8df1005622fc1bf80b3119211047a58b51121909460f88298841f192c0f8c0270046180c30081f1018a071406c800701960adc10791fb088a0a34165889304a219bc16d42518046180c30081f1018a071406c800701960adc10791fb088a0a34165889304a2433c17782e91192052438d8e630f010b2e1658ddf0b5907c68fd820f038a036400386010c06008c0f88a9b088a3c4c4a2909883e347ec1078445038a036400382b7004607c4800943f099d083e8fd820f01922eba0a0c023028107160e287f30532165c33c876c90ab230ca2147f38fe60a6241dc64505d91fcea0b923c8d87009ca1d46959c864afa129cf4b1d1d07be0028252838b071490a4187804630d206cc18701b203240f78603000e0a3415b941110420aa437040b38046038c21b80b3052107be0f7866f0b9d023e397808e83df036438b81c3282e03240c391fb23ba111441d865883974e7419b40d99c1a036428b94a881b3173c0c38299000e072ca08898101b237120e5c023053218044738187000e1d7c10786c30ebe008c3868701101e072c0f78950830f478c8ed8591030d094e38487030d2a094a0e2cd7f03891db606583ac829b21540a646c9a2720a52325c1c3053114de03e8a1289a71644410445f8a4e149465c44319cce0f5c7d8442d823e340220ec0271c9d0db623690d70861073e71c8d00821b06048f340fb8b6e1b12055c0270219005e18b8133065e005c0558dcf0c9502ae5128023015604fc0e188d5039e1aa414c40aba2de0cd416680ab05be03ec57c841d0fe62e3a07dc33505be02ac26b832f085a04cc18b80fb14c62b9c0aa817081f7009c07d8a250046050c46a84d706da05e409981cf016a4472216cafb24f21fcc779436d865e03ec2438491025a0b7c10a836d1a1649e48b48007052202cc462851c883b0d5c93c8bea82e3081c20e81708673097429b40fb866a0cbc18b930f01f60b363a9899681f749e45f58a9117b22bf49ff8b8081570c5c00b84d702662a045d893f115d9005e00b846d004e02ac00395330b9e0b7c172845f156e08ac3dc889526fa30cc1eb86c9217a42ec7ee85fd123d02ae00b84911b9e122c512821500460e04397895d0192030c6bf84af05220eac2ac85771b9e009c93c821506da03b419782df025a02ac216833901f6134c3b68ec321523f6c7ca8079059925760138d92802f28941d48027042a0db401195330702173c3978ef1287e2c8479e877d12ba005a590c21506da03e406486568c972a045b98bb102aa192a512ca2500920a62512c04d000d271e1b68371119108361068c7d040a2b3a106c20d1df926ee8249039080a41124cdc40b138d26062e786030b9616943af87470e021b0a4b4d157213523d62c689b7236d08e62d38238843b04a410e476f8a0a116c47a85450e6e4e9a38dc969130103661b9836d01b251f2354cf4f000d0af615e86a91eea001a36ec3c309611aa615e86a9000d036606c8a2a8d53164ca8586790e3519768b78336898f0c2471083fc877f186436e43439afe001a182cbb115022ecc5b982d58eaa26ea15ec2bd01ed06b60fe80b90359095e5908b7082bb25b40ae406b80d603244eb406b8532095c1a180f902020b5419783810186008c176859905222d0403588bb144a0efc1bf8b4f27d6131a16ac0c3018e095c1a180231c7234040638023018638e419b810101f20bb41488ea127520b5416983051c96315432e86a901ce10ec1048c4b288a2ff2354c99b12761eba1a1c12d066e0a64063802305da166475082d50d51095e12b829905da008c07680c701f2040406190dd05222d042ab85770ab24cf41a188bb06724ea44aa837f066e392c1ba8e051e2a33ac11587b90ff60d74378876f20ee4df212bc2ed01ba52eca62812d05220a6419b80c7020248f475082d306060c14186839f255e25f465087390876095c09744a18e8612823ecc5110e2d06e610781cb027e05140dc47c38f863b5c7a247c39e4e3b940d29028871b0e3414e87d90f85341e10b80df0872) (ReplayFast.packedGroup 6 0x120c91e40299f2e421c22b847907d218bc08a803d04360e2c69d80290f66166c421876b08aa014425183b7079a41ca041d087080a42d2004d1130012020a2a5c5170a1e1912271c0ff00bd1376378854e885b04842168cfc88af309422b44db844a21520aec74102b9136611187908977001446843898ec20e221c3c20116b1089e1c5838682db089c0b644b79eba1c5a24dc2251155027e2c9809e8893085c28294be879703241dfc29901b60a3a0b9d1fb02e50e2636c949082e7032414c8173051d07a627a81cba2d615ac493410583f607f40ff89ea81b70e242f281cb0c0a07e41778389004e05cc2f281cb0c0a07e41f18e4f051a518410b810501b605641e592b718ba07a479e8965051645bc11288e902961b143c688c90f5e51b426c41cb8bca009c0b98217051a31740f48f3d12ca0a2c08280db03961df4a30916f044a180c3b088cf0db63e6c5e383a7203e422c40b85a507233bc45fe4173804e05cc0e5c28d021105ce1c485e5051a072c30283e303f21b145a58027265a07a45a5841d04ea05cc362839113b21e347f643918f1a312a0e5c0710c060a342f28225004e07a40e5875f1aba26dc47389510b4e209c36c8f9b1a5a0e420e5c28d004e1df493c8603071217941df86bd000e072c224828b002243a45fd43bf851a009c3be81f124f2180c37483890bca08941df8007066e072c2248f8705162f7ca2b834d1e1e42e47ca87c3284e02ec2b3846d0a9642a21dfc603051a009c79e82cd03d207c493c83890bca08941df8bdf0e3a289c24d82ef18c204cc46489150bca08949e5900d0df62dea24dc0ed0e8645ec78087050e163e1c53243bf851a009c79e92790c060a6c06e827f055a0efc8bd8fe7059a0a3401381e903e249e4301838901da5094a4b82ef026612dc24d8a7f058a445c3eb8f67201e1ed468244b7859a298c8098e7f1ece403c2108589123a014ca24449b8bca0894279893714fa245480686fb1719112619b822501ba0a0415692c51d3a052ca804437a1d60bf21dfc22514f223221c4c0270712179411283bf0e021c1c14681e912a219ac32343bfa0060e261df8b4b086e40dc2c983a70e0e1c04386841d051a3cf40f485e5044a199c420866f137231842d588c90ae60e2221bc5930bca4d521dfc5930bca001ca328679074d0e96019803d1c790dce3ad874d190104a698384bf0ad202b42348e3102510dc6212935a86cf178c25f8e952962008423481030ab61c2c8e543618786546a19cc3bf0a5d01862c693ed0b8e3ea40ac405fa91a33fc02f8061137d0abe0f98311198101a602e8bad00d20aba185c1c30e2d051630b814485b73db457d41b99fee282a0c2c1a708fa00fc09e9177074905ce4eb877d1e7a06e2055c0dd0155043e0878beb09ca2efa087c4db09b904360c28e7a81334a044654093a6220a62043c36101260d4c0438abc81272acc043c09306c2026419b808706a6313c0498099021a24cc31681550891043616d878f0126026419b866f021a001c07b87b724290436a1283610126026419b808706a60b6c3c78c4f010219bc0788c5b0302009c18b89c927ce37ec36584d718ae04e40b9810d0f2e316442d83ed09763b248f184751d3502661b0809906a6024c1989199284a313c2e180cf8102033a04cc093066246643a98371004e509418b836103f60b6c3c78c4702fe3a3404c833900e231ac2e78081221231e434e830b0ec208246fd874718f6315c27181391d961e647228703016a509c0c6810e867350940498331148201ec74680cf804e173c762409985b61e3c00380cf01ee19e490a409386ce466404c8339019e2904635807d0b7a31a42e780931d0102661b391990ea60d8416d878f0132192433c8c5711e218b4a1282bf06ce31a41b082db0f1e19e462b81390cee19248cc81fb1d1a1d4c9b18c7910221f8c1718e271e4902661b38437284a02641b9841c81330afc04c443785de2cf414c437385b61e3c047829918d2031c06188e1045a389a1b3c2db0f1e008c1b386030c0242fa1b3c2db13561e3a1b0cb1b06730afca1242bd8cde1d7c786410f998a1b5c90d40998c5a055404391990d0e263458d8c4706ce261c4c582db0f1e1d4c08782bd041231ec6fd8c5711e2194c3268ed3096e1e6c27186d30a4a05fc1b387a510be220494492ab0c1a182430580990f590af6316810f010e46643a98155131a2c6c0fd82db0f1e24cc71a8c5703b6135c19c410f810e46640678a41089631aa067c0cf004e021c16d878f284a180c35e40cf810e0b6c3c78023066e3e1c142808706164662043c2db0f1e008c337810f1266033c4e590cd0c06180447380ef066203dc845837317fe021a087cc6b05b61e3c58d866f01e2043c66287d90daa315c15e91e3284a009c55e808102723a6c72091ad09a90af616d83f10f1d043e16d878f0cde008c3018601046e0b6c3c7875f0cde043c63c852d0662001c494849b29d5043e6359425157a311c16d878f163619bc0788c7b0da602040868c57119e1f644ee9489021e085c15e410d82ae07ec271810d0272480a067c2db0f1e1b6463d85250e722c6c623817f06ce080448c8c6b06c231e455e81570a7221cc42d87772556033c1ef942506b60ebc1d8843718e9112618b94d928490d8616d878f0a661d7c33783611e1a4854003852c86c3)) (q (ReplayFast.packedGroup 6 0x96635c8c52848f08340c080930d3e31a47f2423f81261a7c634820d004e06c40c08e7718d217b2106c0270302048410682470c9e08fc94a862a848f04840c0895904ea4a0c8c694f9041a009c0d88abf18a50836013820c847f048406e8b4b2876021a106c1b10302048421d844501be47945a5943b04fe021a0d8c181111a024c34f85cf128a31a480741818362048432780dd004e50ec049869f066e0604011820d0602090c1208099010e08fc0028027077e22ec080893d1d4244fc138423f8242024c34f81b10c9e0cdc10680dd004e50ec1808099010e060474482631edd0836049869f0302173c35741b183020484096832f0362009c8b7820d04664abc2208258841b024c16085bf13de40cc52b41b1858228e20c0c3170242009c54181b10c9e2e5c06e943b06d6060419f825b04be113ca6d808701b63d044058ed91771060600281b1004e048432780dd28760dac5cb80930d3e2a0c3a983170046085c683818d176e02d406380c3128a417c4278e39177606045e187b704be2ee432b808702723c9a0c0c09328124d1c5dc880712ea1e9c5de84e9030106c6049916f08aa2efa0d5cedb0bfd024e049864f2a6a091a049c121025a001411f80270242037404982470b6e008c1b9943b06d60ccc10680b5018e030c0d584d707c2450410b8d070eca33a482f81b1172e2af463a81fb01020e9408c94bb188d0e9600287a50f42209442d91e918f21a4441c84af0962111c4b7864a8363008c1ac81ff057e06043d087a30fde20041d28379107e1dfa0c0c1ff06b2048408c81b129b6060413f815b17790f860d584d7041a030c06380930666009c09080dd28760dac1b98247067e167c1f041ab841a030c06380930666009c09080dd28760dac1b98247086e12f419f81ab0b3f07fc1ac802322d6202c439887f0efe1fbc404883f074912f66be8246886f091c6be83e1847e009c09080dd28760dac55e81fb01260ccc1b9829b067e06ac21b80050242488c39e873107c252ea106c0930666009c09080dd28760dac1b98247053606343be8f3d041a0cfc0d591df10e621fc3f78809074a2af43158437a3be21d445187a310e61fbc0438c470da205fc49394ad14de04648a791830d9e3a8c3e792b8874b0d641bc83170efe1bb43b382c714de536a199c333190106ae19f836b035613d4199436b994a2bba19fd035177d0cce15f8bc283573be463e4093847e024c19980d906d62c6c55e81fb172e009c1238121089e097c337843d04ea036c4e58087188e1b2c63584d302fe0cfc04082990fea3a4c7288e85016a1e9c9a181aa86d708fc049833301b2091c09082bf15de0dac8fe925504ea036c0438b8702fe0e9426b89cb05321b2c05a84bc874b024c090836b23fa091c1d0c0db27cd0dae0388092866749e4049c64f23ba091c11f812129f21aec049861b085e4fba049c005066653e44a089b31152024c86c42479782048412383a0847f08fc5e0836b07430b0452c436b847e2f040908247857e04b463f423f847e091c0138bfa848f0e84013812101ba03b45e1943b15de091c683836b0cc22b2c91094f1170e0d5c78a436b800a2e9c0138121031a085c06e943b15de2a0c5dc8657247a04e45ab83c901b64f92123c3a11506009c09080dd28762bbc0fd8bc3177e13d41b58247177245ac09c88750f460ecc5c3928304b60c5ca47877e86d7009c09080dd287647f4910827518a5091e3308120847f08fc123836b074354d4327436b824247f406d83f0847f08fc123cbc1057e0b0463f927914b108fe09086170c36008c6fa414184ba080a090c121028228a41608b608283048415d82b5142504861b58121004e091c0a0823e86d70daca2b92790cd60e84a9a8b4b062e0cbc1d282b51822304c5f984f50b7e22121d0c36b28ae49e43358b61178624e45df953516962f0419781b516e90dae8b79456836b45ac43b88ad0c1e21ec43984f50a461d4c19187870d0e05549779383237a438c1b581710b3e16ec36681b482430efc0908247819208fe5818aee8243515c0cc864d018e54cc5a5916922de1d2439685210ca60cbc3358121047e38dc89f82470d5e2f0c5e08b7500b22efa11fd457169619ac013832f062e45bc10a82ed058e0e8411f8bc317822dd43c38bbe874300140138247232a342c0ac806b252908fe0cc86af1b5a16dc8d884fb086e30f2090c02707424f7c0909459002e0914268823f1b5919ae54c82b51505194e60782b51771193693c94568c97530463d4613884a184a211c2c1084518b6002858f0e1a1314a4f85e1127e0182305c99b21020ffc8504609925217564e086e08b8735843d945ab87a6512a2b5c591113d159e05c84f316ee14e2251cc770bfa32421b5c36b11050d2613f834903da026223cc0050096375222bc5d9294a0a6222ac32f16ea0b545414409a09e3f0c7618f9504a642d2082c105228a2c5a004c16b001110162d489c487d3254436343cd949601fc04089ee830b102c0c243b78b9e01aa1d6d2e1176900de01b8031007e38a21d2c2b5057e0b0460a8c81025a296a0ecc1d910ea1e8c94441f5874a3c640188e56822b0cc425c40838aea21944b1871480273ecc24183ad0022004c0fa4029a10e10247889087080200a4828403d885a4f7a014c083005209e47a3402981064bf485e80292156) (ReplayFast.packedGroup 6 0x11b40a78dff0906383a0a7c09d0a521494228884d108e1e543de882d07e615340a78d3d04c6439a0a7cd591a76357a09dcdf30df604ec04984031bd2001c6d18db5030e0ddc70985e31c360d9c09d8187000e09bc35283b91bb610941fb86c50a52148c6658cd3264e321a09dce1b0df6001c6cc81871b9a0d9c0ad85290a4a36ac2818dc91ac60a3c327813b0f66154c31790f11b86053c6de809d07e5140e29285230de606a4329886f0a05061e37d81870126018436f8dc6830f17942c68007030e181239ac02311cd179637d80071c36178c2f287351b3236f46bd80a10ca620c239ac0930bc61bec38dc4031bd10a7638992d6844b0894111801d1a4e0a7469246fb82b634da1dcc3d110560ee236fc40d1c1d0d9e0ad8e1b06ce371a329c7bd1ac6193e2c4826121cd0d9ea7e8d3708ea37cc2368093080637a41b38dfe8c7f3f3c1dc454f8f7a21ba289c0f12395056e146852302b635fc00385131b02359c6e08d9d0d4609843d990f1014237849ad91e50eba36ca289c445087e45bc8f286e083431d94296415b851a148c289815b1afe10ec00391e516961c720adc51301fe153c04980c9051a02d4294852503ae1c7c21c8d7f000e393c5e48af102b603c45c481a1179d153e289828d0a52149429191db000e2d2c2a7863f190a0afc5e4463f8a460a34289854f087603c4276454fa3b6001c5a580ff0c7d144e14685231b02359c2a78df9004e16346848263006608a43d990f1014237842f1935b0a2618fe8f28d070e39153e6b38e1b1b620a346c080c7019209949c387b30f761ee4878884310da22540508de10bc6153c54e80071d61153e292852308da11446f793071bee1bcc281854f123e069c3528d911a9a0b7c6ce463587a20ee230bc5290a4e015c1e983ba87d710041f5411b8a52149c127811a8baf300c6769052816702cc827451f887e4abc51544eb8f5e196414d8078866b0cd4a7c44a3800e0a6222ac317231910f61bf8d7882c3058445d43e5889e036c21e807104be0374013943b042e06343b082091e7e18fc32988bb0c6a0b9c17686770cde0ed624d83368743135c142407987420afc03c43a180f200745b28a8701ba1d6c102802728762bcc1da83a117aa341c0c68bb9178a02d41f28bd90bfa13f4904921f17a638ec5c543e5804e2eac06e943b031a48f41da8d07087a53c44ca43a1977214cc06e802728760ed45798a87040a1d6c1ba84f30a7221d443f88a310120de456d8aa907422f642fe8757124e2f4c0ee8b8a87430e847c382bc876b2bcc1ba904106a6097c5c5438f8e9a2c32162c5fd03a1033e1d2845481570374a7883c9073e218c13f864f27b901e606786df2a6630041c780ab087201e2055c217015501e606786df0bae54cc600801d071e31b41e58b1d19060ed464482c5076204bc63b8765042e264c4c8807887430e84227407980f23e6a162c5d702ae037433f87370e7a49ec91182ab10a2312413a80db0fe249144e58c9080f30f2c01380dd01da317475380c31e7e020403c80750c2e3cc41629061026a0f943ea43b58eca085c3488dfd004e0ed47cd438f819e1b7ca998c8d18020f2c58e838f0c3a479491182751892128ca568c908947128c8f2438f819e1b7ca998c0107960e3c22784a381b60af21c7c0cf0dbe54cc1e58b1d191a324427a85d7019e1b7ca998c8d040e4e2c439885b033232446418c8d087631dc2518521071e249c8508c8b1892036c0ad43b581ba3da41da80c7018620e42578c2b13c2130ca78843d0a3d033e2eb80cf025a1bec275916f18311bee0969279183a17f460744eb840e2d9419584ea819f1a7c63685bd18da175c0678b9a8ddb009c76246df991e04b460d46d3a4da16d4041412982fe0cf2002c0050251138e00284e2876f00141db43e9800a0fa2041c005010510b6002842c8d9b00144c24367800a0d9a19cc00506710436002810c8c8f0014323405f800a017a030c00500c1073e00281ce8d97001447a46c3800a32ca10ec005043901ae002806a8d7b001467440eb800a03aa139c00504e515f6002857c8d4300147e4466b800a2a82330c005137d092600282488caf00144c1449f800a127a179c00505e5194e0028aa68c9f0014564464d800a248a325c0051c9918d60028b40833700140cd45e7800a179a315c0052115185e002907e8bdb0014582452f800a14ba2cfc0051b1912f6002897c896300146804465800a2f1a22ac005182d10de0028ac2883f00144d743e1800a26da1d2c00512d90dfe002837e820700140814395800a107a1b9c00508c9029600280a486d700144ab435f800a22fa19fc005112d0cce961845b1dd501ee03d8aba863b00140db8e2b037a0dfa151c005054618d200bc027002e275a180c6a10729046627a820122d6452408c42a7934a3762138d43f113e4dd212cc94b16022e5201ec0050079091e06e86c282430044090423f85fa30a418e420d8cce06c633b8574830322ec1df412180420a9a049c0270302024c34f8121047e06c413f92830c9e31a410691fd172e186c2df835e847f060409083b5231a193a0d8c24704ea009c0d88181047e53e412c420d81261a7c63481b1067e08348df4247848e009c0d881810242479422080dd2876301c11f4247830204841238959004e0484123818129f24a0c8c681b104ea)))) (q (q (q (ReplayFast.packedGroup 6 0x56c2c98b430426519426c8338835306a404980571a6e10346db41cd838e077c02b8d370a52148c59f8caf15ae073420681391aa906a60ef8d37034606a46aa41cd83be015c1cb85290a46089424c8cc8838f077c0e6800d038e1c342c980571a6e1494291827b197e100c8e58de884f700340e381df1be6143438685190889071e0498057038e34da137c0571a6e149429181c7197d08ee1cc8cbe8463015c69b8403081a37aa0efc1df045f015c69b871b0125077e11781df023a024a09dc76f0e5e04ea0efc1df001a178ca3286790019077e00685e303be084e2c987070c09077e02b8df3001a08ec21381df0426178c2c982310e0208e6011852e8427149c2918212846308e400641df8bc600342c981df28ca008c3b08701083e15d44a1833a845f077c0068231045e385c38682398bc65192117cd371bfe35b46ca808d1a522132109c213195102c6058827d0a7e14f41bf84648427149c2918cbb073233520efc2e30019071e2078e16823b015c69b840f081a387202bc1c71b8e047469b8df3001a165c1d3848f08da4b3424a8d531a26383c709805707aa37a412a8dda83af1494291951319c5071e0068dc7038e075c6cd800d1b8e165c0e381d7074e263c24790e900220ff46708293061a16a433491ae83af165c2f183a704f623ac32341c7801a371c2cb84951a6e54241d3898f08da071c0eb84070125075e2928d4b1b5e35943458de4838f14946b78d551b6e1a2c701415b8b1e178c08191cb0d6e203c38084a4829f16a4217413b8e5a0cca08ecdc71be6047400685290a4a149c29185970276053c26b815b03ae32ac64f8ca9136218dc0c588ed11ba071c1e190ca83af04ec7058213038e062c00685970a4a149c65383a7131e2294894415b8276135c705800d0a4a149c12a815b0426071c0c58ca7131e12b20adc2550276135c705800d0b2e14942938523074e32ac28a8ca8829f0034a848e0e827734dc00685972a120e9c872898f002a04ec6a981a51c1d04ee00695090b2e14a429285270a462c9c5978b2b165a08bc1e182550999047600684951b8d0236319811d0119040e2f1864707c500ee1e8863f1b4d004e2f08ed4801b004c69b803b001a189c70b403b8076476c709403b8076371c0a78e0f01e7102c049403b9b8e00ec6f98e1b0276344c01a80f31aa6040c0ad91d1059637fc40684bf21de44ec30b84251bb5056e1e983d71bb6056c70940f39a2600d40068e171be6386c0ef83d307ae376c70985a7133a37fc23a80f31bd21dc4212810103ad077e0068e171be6386c8e88dff090e00146f48d6d08023aca01fc035007e33da0ebc0b11259056e2128239016210ec29f837e827700ec2718df28207003470d8e171aa637a401f848101e70fac89b9370807734dc009cdf3029e004c01cc40f0125004e01c8dc70076053c70d801301e6040c69e8d55027634a443741039c36053c01d81031b8e00e400980f303ae383c01d814f001a386c29385230dde104409d886f10d61ef44488d3b113a356c696826f0712056a0ebcd651bd6352c09d854f1a7503ce245945a8073371c081803b029e386c01c8de508a2213442387bd10d204ec6f582791a9634ec6b240399b8e040c01d814f1c36149c291825501e600e468f81d703be32ec2088e0f0a4e148c285829c83bf37fc25684ab03be07ac39b84d104f2354a0ebc25503ae08be96b872f0edd075e00683890076053c05a8e1b1e52149c21c81d7045e29542fe8a60845f149c1178cbd19621bbc28282c11c0635bca7f92ce845f02e42fe8b4c83af14241098d871c5d00e629485250a4e148c01c845f19b6333421c8a5d0bfa02e466e81c5168d00e612a85290a4a075c01c8ad50a4a09540eb822f016a10e41b38279095a07ac56c8acd13ee1ec405c8a7086cf14947018d6f08a227dc42682c1220d08be2088acc807337fc3178451095a12ac0f2872f0d32151413c81df1a7a351c01c822f030e350c9288d3e83bf114442687bd1a7635b2079c823103e1ef4876886b08a204ec0798e031a7609e46a741d7916214942918cab187e546c6718add0e4e376c0eb8823103e1ef487692cf08a235a20ebc32303ae077c38f8527030e431496892f70f390a762fe8cde84df32dc22d8cbc82b7056c65a42258a52148c58a845b1991040e081814e82b7149429385231976116c65f41038a520fbc41887bd226235b201dce1b08da056c01d94fd2a0e516c6e4403b829e386c112803b002714a46e38279002635b46a98de90b8634ea01dc46d0902354c092840f00760e5c2c0852904de14f414e87e11bd212fca588102853b1bc46da426f88da160429485250a4632fca708de907de20c43c587e126061ba49a94225844a371c01d8dff081e22d2112c46d1a3d061e294852726e5056e70d847b08da11fca2d8dc680af02742948525080e219c02b414f801a385a09dc41109fd03ce6b28d6f002635a202bc5250a46101c280400d9c36056c09d8df3001a178c12a94eb0022423400a921500ae165496683bf053a144c293852314be03cc68940579be608942ca92cd19e6095469780570bc614a429394eb1a2a00446908d231a8a34ec21387b321de4bdc1e08d390b361b2c1f1400d82b634dc6f4813b1c364854a7580930b2a4b34203814f001a34342418d16829f024c2038d15242a) (ReplayFast.packedGroup 6 0x57c5d440cd809603346bf85d88353174454841a58c4e00a20d1c0130cca0b620cdc32f29f104e62fe8092801b04e4277800c830f3e847c5417d898e151a0bdd0a10de2428a0bcc5b315220ca45d24173862e4634464416584d23a1a0adc7030e123692094c2c70251053e06d91fc826f39048cf8ebc8163056c08080270162053c2e78b0f1252086449580f903a602d4038943901561ce406480c7018610ec633861d0856089c0498bfd0e3a289c1a68bdf0eb24ad443a87a302ca36e49dd817d036605e40bd84eb026604dc2588839093e117445d80511f0609dc4144165804e0744a4082770de237620b0ca7d06362dba0adc07102b618541f1829882b702ac21d414f81564c4c2e785a31bda088c83689110c3d02aea1c82170872168c398815b019210bc0a78c99015615120a7c0b1029e35442e7414f82b603e421c80c90162085c39880270b9e08644948c990d3e053c14d8161007a0e049f7829129760b7c236844922b605cc04982bf02c905ce625899516f105960b28b4502e6242c53b8f83056202041ce824f0fca39aa0b9c995184e17f46394165989626545ca4161842e058403c864b1f690586236856d01ad056e10b8439004e317464c40b18e721cc4058414fa6be3cf40b281608263006455c411d8eca10ea08dc4f117c5040e24b863d08d503ce1208a1681d747b435640e3a1ee0a42070c60b137502cea5d86e08163163c25285ca803b0a6c00e88c28007000c31040a1800625ea046c0032379019e001888080af000c0f040398cce19dc46e402b805600e403387030e12145c28781c5000e05cc01191dd0532176406581c30376015c04685570ac2158c3708b3112b6242471c82e10d3204c2046c067038a001c14c81bb0386032c14885d900721c0c01191dd014238e433080b10506023437f40b1a3ba05cc37040a183362582046c63b0361019e01c817323ba199c33b82e51386175402bc1c5000e00e4148817323ba1b8433b866f0cce0ed2023c9ad1ea900fe8f280e080770e941254039805605cc8ee80f70532032c01f82ed0072152c0e08517005600ec0b991dd23f603dc9f7808f038a036406282910b0e4d2c02b806713921b6c366925d0a62011a033d1dd007600ac01f82ed007205cc07b91fb0a2e0a440e280d92696015c2c380c5011e4fbc2a580231c72198429886e1008f1abc011829b05064abc2ba84410b3616d432c80471e3a416466381f51939015e2b18a67066d00fe0f8830a8077008c01d80cb007e0bbc05181c31c56113403388e0807f032c01d80a303ce07b40b98023007e070c09f82df11c6113407180ea807f032c01d817323ba0bb416986ff0dc100ee01181f1018a032c38b883f0cc100e60f88716806b062c48b400d8eb24e6c8fb40058bae02ca001c03f01e637cc0018e17012610046f4930b0521000e0028e0f000618b4006400581e637cc01c80928007000c6ed8df30162015c039800d007e00146d18d6d1c9e37fc1338d5305c6365417f884b011900166b6800d0c72015c01f8035016201cc72781031c26383c1eb8485000a00ec70b859326b21a7c17f92650f66166c87889b901423622081c03f00ae384c1eb87eb007300e41ff840b1bd20dc470b40b1807e37cc02b800d1c2635b40818dff0162046a081c00d0206046e1728d5282070f5c1cb896b08da11f4002803b000e385a079c0031bb500fe0068dc70b2e00fa058c47729f622ba01fc03921ba371a01dc2c9226e0faa001c003029e00fc0068e131aa618d44118d6d0f7a0b946c58da28007053c01f80b1007237fc6f98e1307a218d401d881d08da11f441680050006028470b828d1b1100fe00680f30c7200fc009c02311b2004c2b085a502b2084c3808da4802723642c791b7002615d201fc03f1c2d03ce01f80b11c1202c4006858f00720a344108d851ad2046c6b9403f804e040c6f9815b1b8e160c079846d023a02c40068187007e0e8c40690ef0c2e34342428d16830f0034249848d1c05056e0818dc71a26047400185830c2e43bc40688b3081602c46ff80058072383c0028de8829f040c6e3411d8206371c1e98d12800714a4293858308020fac00190f10776203499d4103801a165c0588039219212246ff40b1807200347ba8dc7007202c4236847708de37cc6a98e0f038600f2058c0b108a602340068d5305c63652058c8451036185c02bc0271a2500e669b805703be02c46ed80391aa611dc229803b108a43b4709881b1026061c4668d77029e385a01cc00d1be608bc01c81030a7e04746ff40b19be6040c1178425016200e208ec4bf015a087201cc1df1aa634dc02b80391c2e383c081800d045e178c10991eb023a015c69b85250a4e10340d28b33166e04ec59a411d80ae047423e8e0e823b077c6a9410380ae1494291811d195608ec2928523023a335c2928523023a32ac02b8d37197e103408181a302b5040e6f985250a4614a408e8cd1084a149c66d800d1c1e1214a8d81d7020609ba0d1c11d038e00342928523197e223c118415b84de047608e81df1a6e354c0d18db4823b04740e38df300ae34dc00687290a52149c2918b3916922cfc492840f14e62cbc1cc8b43090a4a7c585942116a619c4a8d836306c21094178411d838e37cc02b800d0a4e148c0e681a916722d245978925046204741cc83f5084e)) (q (ReplayFast.packedGroup 6 0x155c34d82430c36034c2da4219885e393c0b78219111a3bc45c242199de216b20b7d46311e5058629a8d110dc1034e2e78821134e54d410c40a18092004408b402d944a012410d95350dc23444000821b005a0b0ca9a8a3b06360c94505402d843654d40168a3513d60c7c61c402d808a086ca9a869f005a0b040508aa3065a30b403e80d281430b040998045001e0054008814b1c56289410d95350dc2058402680a102dd034e3f687b904523962050c10521b216b451d8aeb255e01f40bf8a8501a602820b7c2c10b5a28ec2758aeb00fa05540b7816508e604bc7784161aa6a0c640b08b828437289400780150022052c022804d0b9e084c10d821d0b5a1b8446492af087e398a10ec9db000206e44a7883c8437092c86d82450ac6086ca7c92831c6e347210dc5cf0b5a23242b9421983e6182210ad31b0721084e64d8e4e83eb09fc5fe41f1850e0d2a0f0c5a90b920a8c5fe41d78d76173a0ddd16f022211120d5c693291e0b4417a9429244610148c241a9804e232418b8dbb154a1b148c2950b08763bc4239876506d5058e963827f1331057e0b184b881df03bc3af866f0e6e169447741398d26238202ac00700a904460328b4a818316f40dd406580ca45bc060812d17620ad460540c1a2de54d4088874d0182019493c832f025a173c0d485bd02be04e486285fd046a2d6a0d4cbe9056a307a0afc13926ae5084119860f0d5e2da209ccb7d056a2fd209ac7250b610446a9a80c100ca49e410a916f070232b46738749065e04b45f58c4113123082060d53500ca49e410a80270b9e45bc5678adf151a2b845d785fd0b7e0d0c62f406580ca54d493c8317065e04b41df80c901822a0415a8a9681832b4c0608a7515c62b445478a9f040217f42e0860f22cd03062218877115a16f47d6878303520ad45494065aa6a0194197812d01822ecc15a8c0c81830b545b982b517e1019610395350eb20304032832f025a0efc01385cf016a032459d91df10ee1e6c0888c3b1c462f02088c759040e477c43a8833062e17f49de8419072e001c80a8ef1075e0d6c5b58b7f0c1e4f144b5938080cb030418b809327aa16f403240c1a4f254d43ac8317022248fc04080c105aa2fb2088d27902aa0306197812d17020ad45fb409da7aa01962fe8fac80b743dc2f7866a808301042ae405580023d6c011870b0e1a1804301892f0c561a5c464402f8e9a02d409c811080270a9439e822304820c440f2815e800300041df80128003000473f9155005e000467f8e7e805f0324009c0011cfe08b402a92cd1fe2400421f8093002651b42128ffd080601947714013802608b40008e7f00aa4b347f88093005e40441ce839b0732400421f882112ee3e8c7fc805b0b422234957851f118e3d9c1f38655051a3d342888a4280ab024c0008e7f045a01549668ff080ab004c1168397005e404402a8ee31486100c8008ffd087e14fc29e85e32396109c698842912e20e0c262870523f6144469685ed29c60d3c6288b291fce0d4c6364055851a3d9c4468fc70d462ff43d9829b23ca1f2410f935b1ff900be1cb80011cfe17cc205900127c2138c8064013888a4002000c093045a015480785cf0002227c7fc40019ece02747f88001202240042c580730d720f4c2d580ed0181000602a900f0002004c681865f05b100060398001202600bc04e8ff11ece01cc35c82ff0f7620542ce82cb08f6538c791899d2019027602a809d201d03060178055201e10042058ffd201a02a40e98771053e3c8c76a9231202500be02a900f018210bc77181351f8e026c03986b91ece00bc02a900f0b4e16a47db8fa30caa08f209ac055201e173c06080db00e6105400085ac81830154807809d27c201cc00081aa80ab16dc02a912f2021015680085f30b6e01cc116805521ba04d477140559fe20f5c2db80731c9e3d9c02a8fa31a0a17fc3d990ef03ae3ff46ba8ff901824c8c1de41d79ece34143d987c900aa3e8c2018ee3051a09447e38ff9043e0aec06040558c4e404403980011ece01cc02a857f056e094c2fd8d7f1fe104d680780011cfe08b480890e5026a00447b38ffd056635146828ff908363e6209ac22d2022024c203900d0df234d204ec1a3200100060008213200100060f081f103ea3b8c73f900f20020f547fc82551ffa0e2c04e81d7202615ec89790111a2a48545fd85fb1ece3c8c23689e5000204d43c241d783c207c40fa8ee3200239fc80783d51ff209547fe9509201a101c0eb4213834607860f08e7e83eb39fc0fa81e183c23fc20fac22d21b907c611681f121ba3b8a0f8c0b5021239fc01780ed1ece068c80783d51a0a3fe43dd82550f123ff468d901101b63f1c7b3822d21ca003c73f81a3201e0f546828ff90f660954a2f87c91ffa053c10f87430ca9078611683d307ae3fe444f900e82bf057c37541df803a0aaa09dc5050275075e52583cd0a6e2a0a0e6c4670fc64be20e3c4a50b8d07163af87cc838319045ef41a39a3213b40d185cf0b22439400a81c111b200448ed875f0d6a3bb419f872b0db61b642d38f9b0612045a0d1c591074e068c69a41c18b22439400a85630ad2340c16c943907c1046e38c88e30559043e0878bbd02362f9a0ddc029218106ce5ce80319c322fac27b8bd48003086c018912d0f661eec3b5879300ea00020b1c1630363) (ReplayFast.packedGroup 6 0xebc2f98a27021a2d74498860f017e2e843ac92b5270221cc12c88371c22037c03a84b9008a0794036810e80eb036c1e4810d075e02fc5d087590be6289c95a8873106e38440138b5d01be50ec3a1842b03822e5c43b8853104a183c9c082590b7224c44bb80ed04ae0f0c11a80a51736485429083d9073210c403a838d1f9502fe5138439017e16bc5b8410d875e036c1e48a27040a009c3a18023057204342d787e301be10e45b3871d02ae129c33f831302620c3c0f2810f824e1baa086c0db07921fdc00040bf92ee17cc21c8b63284203442398765078e1b041b5870102b102966dd8048806b07f405c816080630294015810d006200d427b800a806b00c401a84ea806300d40bb8030806b135c05f8dcf014a02fc26b8035021d02fe05f84f1021a049444c8a1a824b02fc272810d014a054c0928b9e82a70524161951f143104960a4951e817f04340528a1f024a4af405f4125821a029426b810f0316245c005411f8422062c0d78033039104361e580a5812a244c092811f044e029427284fd15ee04345318aeb15da1124102891d01a21a14194834d0ba638ec62540a5812a244c092811f044e2bf45488ba509ce1d6c0fd8be7014a1124068868502f20eb42e981a726c1049604a8cf915e613f45ec411f812a244c26b811f1b9e089208fc095122645bc04a84fd0015025626b811f024a13e40b48e6f17aa054c5d080950586286a0a9c125023e05a473784f902a62f5204ac153151a07ec36c819310e2036c2f98ba10eb62a340688107012a0654a4b837910062014456889b176216f49784095974202548c981b7292e21620c9c1c5032506de223845b05f62f720c9c10701a22e843ad8a8d03f62ec42e785bd0e3a4c2421d91e504ea09fc5c7949702fe0de430885d282d30e8426b8dcf024a13e40b48861142905a609284f909ce05a433c80f082d32f4c50c82c3283a2e7a092c11f15f2049457984e115ee05a433780f082d32bb408f8af909ae298c14289ff01a20b0c2258aeb28362b9a09fc2c315d5049608f8af9283a2bac3db821c823f135c2798ec11cea076c2f98a63040e1b64576938b10e2034448e8fad062e0ca4a7c8aea821b2bd409d8af6814b2f9c09d8be08093232419b80008067032405280c50046070c0de80490066373c2a283370e5e0b7c38c8f588067111401940a58066070c55a84448067052401994e50066008c0c980a505ca070c086811f23b624a41b684ea821b06f40db89e10046012409f88e311aa1b82052c2e50066012401181b7037a04942ab85611a56092c08680a5063a06f40db802304622a22086c1f3023e0cc40868169074a2a22125c023032723fc01181bd04964d7a092c0c90dc20b940199257037a06dc01188e313c2494415640338bb600cc0928543004606dc0de8e2b063a0d7c1d2906903260cbc2e78e4b0609064e0de81b7009200cc0118e2b074a0b7c19b8e3910ba0bdc8ce403385ca008c0e18049006600640548193049d00ce09f8023038606dc0de8e2b06be0e947df8f8b20463ad484b909d08e2423c0198902849f02a41d48d328497029418e424989aa3a6a11dc8a7000105760ae823a848f1b8c2f84245801e1d1211ec68f07d107c637181f0838b19b40e24131801e04c20a2c60102890536236814c80071894001423b8f3e09220f7c58f03dd08d6301827283ff008c48441d9a3ca14ac95740f593ca02e453140d1802e2fa48b78ba305722dac445801717d20764017894d017b01c41f2814f1bf5005e00b8afb046a2fb405e8b910da20d5c10081fe817b08f45e0823b151e2dac11a8bed0e9e005c29982dd143a02f40688dd101e908f611e8235002e0194017423d847608d400b823d143a2d2c017423d85762daa11dc235002e4a0c0174235846a08ec49a888a847708d493c8ba30572097c5b542359782005c57d823517ae13bc5c8817f040214e443a87a3047602f49448a8e847708d45eb8b91002e2bec93c8a8f1e822e8a11acb91178208d45d19279143a005c57d82bb09e62dac14b887329f2216c197815317ca4aac82383df179a151c9574235802e2bec0bf8533059a0d4c5e084f30dfa202c09983171621054e36c850b02a508c61d28e2a802f00ac5f681d9231a0c5c00b8a1d065e2a3c5bf8155121e2eca00bd18d0192005a0ffcbc103bb13c4a2941d99746222c15c824716d5063627791f703b214e2017cbed17462bec1ac81ff0ea2077486182b9004e2dac0c68093016a00bc27e85fd243e08c20eecafb17462fb45f481dd0bfa31a49d141dd95f62e8c5f68be906b207fc7b19111120e249c5f288c903ba2e42118cb911c762f92117ca8f0b7a2a02116c5c1136908a617780151d61089e3b4916884370ec483541f783ee164470a8d3483ef385436241bb8b12161485341618bfa0e3a069c06523922ff2050c0c311760f14257408781720e12026c087205d01160fb81d4805b17a4777401580920efc512800f002a0044715814b008a01340248133005a058406980a10b5e04bc1e492af02ce1a741e18275227a126c14c8603085e024c7278105111a06ec3fe8f12820b0414275821b0015034e0248045001e004400a8a25005a38ac02680d28437086410d822595d6087616189fe843713ec7d24219941a0b0c5c141178eca274a069c16105320a3c08b82750432))) (q (q (ReplayFast.packedGroup 6 0x24c00380ff076e09e45fd803101820342028c03b21ba155c00982271eea48f406380c3019203e41cf922124a212c409281971f82112419b403b8052031c06182270046024c009800701f2085c21c8051096220fc71c876500de02bc87b80d3073e488405e83a50076033c45d84bb22ea0f1422480ab09d5034e02884b101fe00a40638227018610e43e58390815f01bc11380c70186014425884390f9600a407f91fd072101be06382270046004c0618051096238e43b284390f96024c003821701fe1ce4038815d015e472403780d2815f031c113801301860144258807108721f2c049800701fe02bc0fa827f00dd02be02884b10052031c11380230026030c71c873d000e2c1c26d866321a9014601480c30192089c0118013000e03e410b843903d6014460482e505be00f49bf829121ee02bc19b80e30e7a04ba071c013044e001c01180c9018600a410b80f900a23024172803d26fe10e414890f7015e0cdc16f80c701fe3f0409b40af889208dc92b8247032d01460f5802901f2085c02880e3027202bc3b283ed0b3e192c49d413983d6014407180130052001c113843901fe19d419b866905c219ec1488131026f2ff42508ef08263126c1cf40e38052089c0098217087203fc06d80e3026252fc24293dd072104c639e8007066e0b84148812fa2b60c52071c6690cf6007206dc7310e7a00a435f80af8026001c07f83b680a3004c003843900a215a406d80e3015d036e11384eb0052004c00380f9042e03fc06b856d07da0eda028c43922420144057c22709d600a40498013000e03e410b80ab078a25fc26180048157069485640518052004c00385990052008c009800701fe08dc1db40298026001c10b80ab03ae1cfc83689290b9e151477686b5005201442584029834602ac06480930026089c6e98bfd144e0d34014846d007a4fea014c1a301fe10e411382170026001c055873f0b9e1ad40148dd317fa024c27587b700df0b14153405189920a44022c347015e1b9c1cf805112e500a621e94f10c8205ea009c029042e004c2e786bd297d004e0148227083a004c107804517f9004e014841d019235fc06d822701fe03b4009857317fa3ab42278f168027089c21c81a90052031c06182271afe03e410b80ff0722036c0a791c9048a237c0094029844e03fc0c580290b6e2bfc01180c3018e01bc0978ef117fa2a94079815e825f01bc06482270046062c01485b715fe1d9407c821701fe15cc5fe918525be1b14518823d244247f409886a105060baa037c18b005216dc57f8473044e10e407f85af025e2ff40d486271fe900a60c5818701f2089c21c8093019200a405581a300de04e409b8bfd244219048fe882103c201444858fde827310e40c5806f0156031c061822702722ff455280f30c8101bea8a806f034104e606380c30316056409c869318ca20820acc1a31252024c0c5822701fe0b140ac4029812600a485d41878eca089c21c80ff03a602a42f583fb07f2061c2f389530ab241b422486912192184c5fe81a90ae5062e21c80e30b9e085c0c5923d1eea024c20e88cf00da17f41d680288317173c113843901fe387c00041878872074c833417b815e0a4204bd04302d6125404b9315030d025e24a800728b61244236848b20464c5484e817b012e15e47c5908f0b9a08aa04bcf8f031606ec04b418ba14a427ca82909082f71bd40bd41878d8a4f0c0684177a87a28ea0b8c6b10cc60a8c15781de82d7061c8218f8b1c8e099484c4169802a26b20b3ca0f1dee2e520acc0ef155d055e102815524fa08fa0a8c67d0e121c0c36140ff81fe0efa0a0c201039504de0138c22819b033414c41318cea00f206cd3e9184605ac09b4089800e0a62037c58f113d017687b8053888201d2028c0510b1a1c5c14c82910ab201bc99e82a10bb2023c9f7855b01b2014c87d8cef05da00542168ee711ae12f4285857c80a73474962813080a305042c6871709ae017403785910ab215dc2d480d905320a442ec8027267a0a6c17482ed062e04cc4ce8ee701da49e48a0804d00a21b64285896100f2363c12481bf1f22098c02980d1011205c4a4b40519dce03b41118d2d0a363aac0a58051056e328a0a0c58d011e01bc2ad855919de347414c82910bb24cf412081319d420054469406f8b1a52ec037881917f901be2d4855b026243442c687170ab24fbc667822300ba493c14c8445020203e406389551b960644037839282631b6c477412b8d26465202ec4d3004e4dd402e90db11f6059c83685cf0e2e04ac1b19307094504ae2e7875f0a59042e34383231d2103de003800080c705441a040078256001c26585df00c6507407b4063899619e42ef40078256055c0038063028211149c9834303f248541d5809308da04c4a74810a82af04ac22286a902ae05044d48093000e00c437c909682af05044d4812b01ee54d419780d126920c120a9c9ff143613d450f41418256173c0eb8a6a826300c484b412b86860efa093c547266e19aa092c1ed03c6302409582ec80fb01f4040807f13e501f650a807d150d043e534832714c5031606580c5142d043634382fd064630a474840e18e9607ec0a040bf90824aba052c68d0ae2156c2b18901067e24ac533400f801e006412088e080eb0384049406d84761b1406840459696009c06d83c90e86) (ReplayFast.packedGroup 6 0x23c04280130a1612f49cb8743072500b600b80070522004408080f9004a023c0118071010a0024009875f057a272c6df81c5005a192c1c986d5008a0dfc45d40258022005c0038717077e02a493c829f139602a4080800700460a440638e3900b5005e0128011014a03bc00b4025810a08a40088071001203fc07685cf083a024c04a8025029e0154780800901fe1d0c204402585221c5c285806d1a5a069200bd5310023021400b9533004a0d3400b8037010a00440129533001203fc03294bb1cfa2bb2008c085006e009453180172a6600443ac8013069a02c495a922310ea312c45183070125009601284ed005d009601b8025002e54cc042800901fe010462594451769010600b9533004a0a9c03294ba805f005ca998037004a2e94042802f062e0a9ca5d8c4b008100be00b9533006e0094042802f189652ec153402f806e009400b9533174a004407f82b916da00bc55791be805f008c349800f036226f41698180804b024c008802527460c5c1ac916b10f2226c0428013002e54cc63387590bfa0d440ee86490e4603ec3144025806e005ca99801122d621dc4298013172e10ec2fe8927170600bc0128331035500be30e9222804b037c00b9533006e2e5c0088a7f010a008c00480ff16ba183c9c085b7042a0e441d7842504ae1a4407380250202031c05040258012004c07f80251e7a1ff200bc0110eb200dc0428013002e013c017811118ce2bac5ca8f630bfa3aec49386070c1e2e0c9118b5c805f2e9457e8a91005e080495f825d1701013e01b8011002e02141ba804f152205e492f92bf054e312c43b83490f361f9c45682d102ae2e02027c375006e004400b8085009e312c1ac8a6306524afc1a6887706921e6c3f388ad05a2055c573404f86ea00dc0088017010a497c53193a3062e38b451380510ade013a028c011010a00dc1ba801318ce005c92f81e914c5013e53e925f002d010601b8011101613cc5e14037806e04b40088085057e010431385c1002610ec6398b190c3a249c9118c4480830afc01b812d00a2010464b80130876004401b812d0eb202140098c671df2477c43b88250f36320456280230536002407f92af23ca31cc14080811c460f7461b8399048203cc03c814b018e013a028c2bf008202140098037025a319c008805701263be42fe91670e46181c8e3814f24460354485805101f9015e130826d057e02140098037025a319c00880ff01263be42fe91670c0e053c72f4041802200dc0968759010a1a7c2df804100ae0afc1958a6922d621e444d8c690bfa249c3148ab10c0e488a02bc0110b7e015c020c5bf006e04b414d8011010a004c2d982bf158a267c4d08b23257e1a547d6887710e616043cd88ad0fde03ac39086810d0632042fb85550ff2228432d855f001a3b4c1ae80bb016e06743e98062806f004401b804102220afc4d182b5180a16fc02bc09d0125010601b831716960afc48d832b056a1b9201bc2bf00820c5c04280132a66319c008800901fe0ad41538a27069a015c18f916b17de21d43d188a303562fe41ab892702321b440bf87ab0766460c2fc80b50d9e00dc1904041810a004ca998c6700221d64020805723be21dc3cd82bf17fa0ad454a8e2317dd015e15384f5069901061988000805f0cbc5a540118222021400980ff005e00445d08b1f192a2b0463e8c6f0bfa13f42e0808100820c5c02b84ed17a23b2a02bcac118de020476340418d3e0214004801301fe015c7668e9f1d9e3a0c28e81d70e7e1ad40588ed11b4a397c02084c11d7d015e00384ed1d01014606e800901fe17040408ecf1d0602c4198888903a100460098011057e2faa008c08500260afc57c8011268e1ffc3f788030fce201c1ac836518ce1c7415c8051000e52ec5c7924504ea0a4c05a8161177d0146009871d01ba1e9c546808515f200bc633806b16fa055403782c7013236a45c7817f0d9e015c03c92010cea0142037ca8d05f229bc1198857171d01ae009871d1292021457c802f01fe1a4c00781b10ece26f46d48129171d004600982bf129200bc00480ff062e0594349871d001e06c408a89bd04860b4c45d806f00220a247e0890500a100be009802f151a0afc560402f805e004c5d08c930b7e03fc2e7939918dd00be04280ab0026041c15f8af9128e00bc9a38803100a22b444d85cf176200a43558d9f026a4d1c40188ad1b3e1a0c32483590e9a002407f86ef0be617f42fa9345026611640358ff28157004c5f582bf1929021607f8efe80df285c0b4804e80cb001c06e814f11ee186c4434051816223da01dd279066d002601d8e15077e00ec004833100ca001c18b80130876068c1cb90dd0aae156407f8bfb0192040405a801300a2135c09392af07e2024c38e82a7271217f45bb4051a8061c3c12d8031010900ee0048065000e0c5c0d1801301fe00ec035945b04f2052438b8bfb01260f6c0188029216900ee00480071eea0a62004c1f7012600ec23680ff0346393c00080311696068c07f80ed099e00a476290b51f2e542413c90bd1e8e1624004403ba8b6542c17740298b7a17040684013877e085c01d8f75002601443988c2f01b5004e01d8013247a1edc1138f750052024c003843901fe2ff4037876507da500c1b582a70bfa33c2037c22717fa10e401d90dd0ab244840098f750052)) (q (ReplayFast.packedGroup 6 0x54d400581010ebe19bc1f889cb011e4fbc47c86d505da01740a6804723890056005800f000e0054010405da1b6169c957942b055900860ab84a28017003c198800b001e001c68c400baa6a003c010800707e2002c34f8027000e4df495680930bfa41d42e290ba8043436c957856b008a003c00dc0072611003e013801b1c9e01d4349805d0cc619cc00e800f0042024400d8a3112a654d406f9531004e493c4e6810101f603140048de280eb024402e86630ce6007433a9535003654c405380270c92436c06a8121255e1abc45c89c102c61d243b2827501ca01d4097811d02a5035696f86c719ea0a0c39a40a78036009c0af8e1500b9024600d918480eb040400581390aa22b1c026405d80361b12020c2e902d20bba00dc01b00820054091805d17b624ac148405d80360104171828104fe05a412289291a39010600d953500820174141827f05de19d41518edd09d607340129179004e037c2d380d880bb54d4020802723b60f240ae4051913201e2020c2ef1a2254d42c786630cde007414c8821004e051c08089cd01bd006e173805d2a6a005402882e90b1e198c020801d03fe22e41a481d5023609d4013801a80bb19bc17440519a2254d40288298803704cc00d814304260412028c0150266163449588210262190c01382a9012203740a182750209013609f80ba808f0d142754021802a235c0108046800b001c02e91fb026a01748fd80d30ec2001c10486791b2e0b8433786670cee01440eb80050a9243f4a1f854103c6079c0a8919b01e6013489d947e800b001c02e867923f601146cb81d700a219dc333866f01a6057c2128151000a024a02ec05d0012012433c8d97000e25a4049405d80a219e46cb82e10cce0b940eb8009000e2394a1f902327263f6479c909b20863e2c08981850fd6425c135935128fd014601580070522014433c8d970cde199c33b81d7014e044426d805d0e061c240ad82390d3a0a0c2f7865d0a36036c8b681e30d4e12a40af405d814e014433c8d9705c219bc333867703ae001c03a872d24ba1b6402e916f076a1f6a041c3c31bb9017693680a70c9a19dc33384db0cf2365c041805d0936076203ac00705c219bc333867722e21c543b0805d01aa01d41da8b9880eb002403a40d5a55e036a028c6791b2e0b84333867703ae001c8cd86db11fa543c1a588cb03e207ac0938d2d0046041c3a180d50c320dbc0ad805081072c240ad813701060f0c7ba805082cb50fc0124161808a410a0afcef1004905760ae93750049057602291e501b5005e00b8a4c82b3005c0b340cd802e03320abc01728f5054e00b817681eb005c07a407d802e01f202ec01700b9053e00b81528047008c106414b804605ba09cc0170431041600b81048237008c08d40b3802e02ca09bc0230da500e60118038826b005c22b4131802e1822097c0231c5504b600b84788107008c041412b802e06e2005c017001504a601181ee824f008c2594125802e0e1a08fc0171091046600b8b54822f005c29d41158046277a088c0172949043e00b8d82821b005c3594109802e36ca083c0230e25040600b8a0281ff005c3e040fd802e39e207dc01706a903e600b8a4681e7008c21a40ef802e2912076c017146503ae00b883c81cf005c91240e3802e222a06fc0171475037601188e281b7005c37040d580463c82069c0172621033e00b93ae8193005c67e40c7802e27ca061c0171445030600b88da817b005c50440bb802e27fa05bc017141d02c600b8a0c815f005c4f440ab802e2802054c0171441029600b8a2e8143005c4f8409f802e27f204cc017147d025600b8a10810b005c4f64079802e286a039c01713c901c600b8a2c80df005c4f3406d802e27e2035c01713e9019600b89fa80c7005c50f405f802e281202dc01713c5015e00b89ea80ab005c2204053802e27da028c01700a5013e286811e8093005c02f4045802e10fa020c0410b5205c2020c12b0809002600484448077133c08b8aa4806f0f3c23a84811e6d00be0878e3305b500b6a449214804b005c2d6802514220aec5af9283005a45bc0cd832f231a256413a8b84805b54d401280d10ea62dcc5088a8122de2c940aa8bb108421ccc09988770fce22b40864025aa6a0b042e78a510d5e16fc1198025146e27b4819916f149d009619782c108464a0c51e888d29f246345278a53140e25e44ac40178012005c039810900123e2c00b82630012408c0888009002e01cc94a80c9018e00b4012802f006e476c84c4037852203240048111012600dc625827f054e17f484d40378222024c0648009002e01cc94a802d20860e64275829103b6142c696947e805f002400b80c900e64a54088802d1afe00bc3018270805f13b4a1f40259a0a1ee444a83d7004a35fc821402d97fa39243b98f16804b0f5c2de90431eea0ea484e909b08da137200bc02700123ad2009c0d7002312742754009802201c400b866f004a002401180490c02027a004c085002600946338011002e199c33786790cee01c40048317066e0a441df8131016a1c741a68a27031a13aa012d279002100260088f5b002e19bc33c80090b9e00042678adb005241441cc8092802f0efc00b8007010a03fc07c8101005a009479f83b6804b031c0088017005a00ec03892790046030c0e781251f8238e40038717004a) (q (ReplayFast.packedGroup 6 0x161618020800300ac00080070ec60034021801b000a53e2006c04700030084004800b01a20ca400080070016002401080d1065200ac04480b5008613ac028800d0099005657c82d515cd002606f8015151a008c0048335152200a453181e914fa00b6941800e8053037ca7280099502037c0048015151a03442e7805d276e21dc456802914c646340158317152240ac7d686f10d5500a606f8015021e4a0c53e8a8d00124edc43b88ad0eb2008c0f48a9129f20c5c929832f14f500963a786d106020232001c0590005008e105820700110086011802100e201ec04c40238016009c2e782591d890086012869f04b2173c0ac86ec802f1a7c0144009802e01b43ac8011012600840298009005a00fc21980a10c1a257ca5d80ae8013002400bc007013e45bc04985fd005e0084029801700b6015c1ac9209144e008c050402f8042014c00b805b09be13a40368007013d0086010802d80de0ad403940218126008404f8007002238ec057802d00ae1d8c1be8047000a23e2016c01700b6001c092806d09e614e443a87a3002254f2010c02d010a005c02d809309fa17f4010806d0e9a0a6c25a868904ea00bc09d850500d601a48f280a1008a086a017c01700b60d5c27e94a7118220d43a685fd0d1209d404280c707324efc20980b50136177410f87d1105e0fcc20d8161242a0a4a016ce3b015d008e30e80e90e9a005c02d91e5244209d434480ae8043005c07f805b1c7607a40574017802e00ac04f401781be115406f94e500ca024c00a806d00e616fc04e4015a2de037a009c189258e1ce455682d704fe49345ed80cb13a1000e977868706d245f443a88a310ee22b43f3879b10e61d6419182fd1b424f2c08593830c62044c03b85bb1a821f1c3e28793112a1f7c09e865b059e000c4904007802a00840038033002e0a62003c021005a0054283853f006647ec00380f70e1a004c68a800b002e31a44648adb01f200bc01b80868043008402a8015005a008c01080070a7e1d848fd82ed199e4fbc01c80c9025a0c0c1ca403981120082011c021000e00b400a85070a7e1d848fd80930046506c40c82ed0e224fbc8e286a1019202b400f4023804600cc2754023802a141c0198022806f191440883731556118a010c02105dd008e41d80d6804300548fd870d019a19dc00a8703005a012c337870d111a1d848fd8045038e00e404980210472051406d40218002007c06980490d863bc42674015801e00b400a820901e202fc0224015805a00dc00a8601008a4abc01f8c630042020c0a54015806e00cc016876123f61c5c38a86d70cee008c01d8061019200f417391c504860052030c29500771c5c33b87610e2a49b4998803723f60a6414086d50192039c17391c509364a8201bc0070e2e001414c40338cf21f64019802d008a14443b080f1096e11342b285450206079436e40338c06001c69a402d806e002c0038033005a537c288946701ee018401d8adb252631a202ac005011100de04991fb00aa01f4066803680fb1d8438886d70f5234b436440378ec2015438886d529be14443d491fb1e0e03242348ca3002e009c82180811d5600dc03e4055a9be1ea402a807f28fd02068218f2b231633ea03fd1fb0199017e0188bc2807f34b401f40559a5a1c34148404b80be0154212802b00961c340668291026a17bc094815e80bf1c342838ce48097109ca58850700a9010e03f804b0086017c00585cf0012059203fc05f002200ac0ab405fa3f637ec146805f01ce028ca5182ab001d017e0038b10809b013416082bf00bd01d600585ce80e301c403f815880e302dc040805680bb08b4117405181de0142023c013053100b60168010803300641224033911a0042012c00b01c5008686d817c803b07f42b3401b80223c3200ac16d0229004e00880071119004600580250b9e001c0138009287e0e5c6bf80971e0605ac0a9943d231a03d4049400f8026003c15a8011000e036c0eb800b22fe0a442ec828b10320434197916f01d600540078109021e04ac15d80e10175005606d800b042245fc00885b7000e0a446188657004e00ac086809301b645bc00580eb00220c5c13b809d0211004e06d916f0012006c008c00f0576003c005801301a2030406d837522de0df4a7c918d002204240a7872f0e5a02ec08781b5025650a40a0811880270ad4007401180c653e405b400f801e036c8b7801105820292008c00f0582002c07580db001e01bc11080a90306003c00580eb00de088405480db0022066c0764011815601bc103800b01d6003c19585bf0eaa036c10184f510ee21cc08f81750fde1c8434280a900e20cbc29a881101860b1c0bf83570679003e0078b69017a002c06880db021e4afc43987ef05aa3fdc197819b0a6a0df48c6837b021a04643978ae503ca1b440bf835725460cf2007d16f01b5002e005953501b5002e00780070022002c01982988017007400a95350016003c19882ed25f2004a00ed535001e001c0594015aa6a003c00380b3001e075c008802b0016001c198802705320b9458386630cea0b840af80cb0522007486d8283086e0bcc156864303e6270c230873b031d004600a80212a6a003c00394bb004e0cc4005869f05223a2c008828303ae3b747b8902b288a1fa2008c2ed252e4be40084021801e001ca5d8331002a) (ReplayFast.packedGroup 4 0x3a802717f600040028183001100060008005000e000c00980090e9a004408b88751146003c9418ae90da2024c3a680310bfa1bdc3248291065e0a0400c80408013002c000800901a200340098003000e033c00a817305aa022c5b78b7510e600c42fe809d0c460092000c003000e001457c94e5000a000c0038af90306001c0048001000a004c0018af9002e2f54068887d005a2efc0188b5b02922df4343815506d21d345c78da9003629b432482ed058e0bf43f380670c1a003c5e5918d009e076200dc6870e9a22f445b87e7011a431c3068233001e4abc5e5401781a21d34067846d0ca200b46d4918d065e06cc5ad8b7d0dee1dec45e4013800200140038beb0012000c57e94e5231a034419782d51701000e000800300be0004001800d172605fc003806317d60044002800922fa21d43d18bc3017206b4944800f02662f64a9a829101a20b545c0832f13b60bbc0cf867b0935003601680048007024c2fe8005000e002400682bb001e00d405c803103320044941800b004e2e3c068916b000621d400e8b6f10660e5c197841705220f7c140824d003e039c4e7400d8bfa01e4493802d0161001e8b78005801600040688005001e173c04a8017000e004c07d902a800f03440008005012a005c2e780fd2055)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31255 : (runProg 6 (evenMask 217) (s31255,get4 s31255 0) p31255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h40 h44 h56 h76 h82 h84 h86 h88 h90 h94 h100 h102 h108 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31255 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R (R (R Z7668 u40 40) u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u15 Z762 15),Z4753,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1930,Z5457,Z1930,Z1930⟩,⟨(R u86 Z2788 86),Z6658,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z161,Z3765,(R Z7801 u40 40),Z161⟩,⟨(R u86 Z1052 86),(R (R (R Z4927 u76 76) u84 84) u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2156,(R Z5724 u102 102),Z2156,Z2156⟩,⟨(R u63 Z3019 63),Z6826,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z394,(R (R Z4084 u76 76) u100 100),Z394,Z394⟩,⟨Z1369,Z5091,Z1369,Z1369⟩,⟨Z2370,(R Z5987 u94 94),Z2370,Z2370⟩,⟨Z3208,(R Z7016 u40 40),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z622 15),Z4512,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5246 u84 84),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2546 49),(R Z6323 u40 40),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,(R Z7256 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,(R (R (R Z7707 u44 44) u94 94) u108 108),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4800,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2002 u40 40),Z5505,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u56 Z2860 56),Z6706,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u1 Z213 1),Z3842,(R Z7828 u40 40),(R u1 Z213 1)⟩,⟨Z1167,(R Z4979 u76 76),Z1167,Z1167⟩,⟨(R Z2188 u108 108),(R Z5770 u100 100),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3073,Z6847,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z437 65),Z4164,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,Z5146,Z1403,Z1403⟩,⟨(R Z2400 u102 102),Z6031,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3237 63),Z7067,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z685,Z4551,Z685,Z685⟩,⟨Z1735,(R Z5264 u84 84),Z1735,Z1735⟩,⟨(R u49 Z2610 49),(R (R Z6474 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3451,(R Z7336 u40 40),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3688,Z7746,(R u1 Z45 1)⟩,⟨Z960,(R Z4850 u102 102),Z960,Z960⟩,⟨(R (R Z2080 u102 102) u120 120),Z5649,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u113 Z2955 113),(R (R Z6743 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3878,Z7849,(R Z272 u22 22)⟩,⟨(R u56 (R u24 Z1201 24) 56),(R Z5008 u76 76),(R u56 (R u24 Z1201 24) 56),(R u56 (R u24 Z1201 24) 56)⟩,⟨Z2327,(R Z5810 u102 102),Z2327,Z2327⟩,⟨Z3119,Z6873,Z3119,Z3119⟩⟩,⟨⟨Z492,(R Z4230 u84 84),Z492,Z492⟩,⟨Z1473,Z5173,Z1473,Z1473⟩,⟨(R Z2501 u108 108),Z6110,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3259 127),(R (R Z7158 u44 44) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z712,(R Z4608 u102 102),Z712,Z712⟩,⟨Z1791,(R (R Z5283 u84 84) u102 102),Z1791,Z1791⟩,⟨(R u56 Z2666 56),(R Z6543 u40 40),(R u56 Z2666 56),(R u56 Z2666 56)⟩,⟨Z3500,Z7387,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3738,(R (R Z7771 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u24 Z981 24),Z4893,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2122,(R Z5679 u102 102),Z2122,Z2122⟩,⟨Z2994,Z6769,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z340 79),Z4000,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1318 90),(R Z5053 u76 76),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2353,Z5862,Z2353,Z2353⟩,⟨(R u127 Z3164 127),Z6929,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4350,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5213 u84 84) u102 102),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2530 113),(R Z6194 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4720,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1873,(R Z5302 u84 84),Z1873,Z1873⟩,⟨(R u113 Z2731 113),(R Z6603 u40 40),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3560,(R Z7634 u94 94),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R Z7672 u40 40),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),(R Z4769 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1934,(R (R Z5464 u100 100) u102 102),Z1934,Z1934⟩,⟨(R u63 (R u56 Z2808 56) 63),Z6667,(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩⟩,⟨⟨Z167,Z3794,(R (R Z7810 u44 44) u108 108),Z167⟩,⟨Z1065,(R (R Z4931 u76 76) u84 84),Z1065,Z1065⟩,⟨Z2170,Z5732,Z2170,Z2170⟩,⟨(R u63 Z3035 63),(R (R Z6832 u40 40) u94 94),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4096 u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1376,(R Z5118 u102 102),Z1376,Z1376⟩,⟨Z2378,(R Z6003 u40 40),Z2378,Z2378⟩,⟨Z3215,(R Z7021 u40 40),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z647 79),(R Z4518 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5250 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2550 49),(R (R Z6331 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3378,(R Z7269 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3658,(R (R (R Z7723 u44 44) u94 94) u108 108),(R u65 Z32 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4804 u102 102),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2007,Z5596,Z2007,Z2007⟩,⟨(R u56 (R Z2880 u40 40) 56),Z6721,(R u56 (R Z2880 u40 40) 56),(R u56 (R Z2880 u40 40) 56)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R (R Z7833 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R Z1177 u88 88),(R Z4984 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2229,(R Z5775 u100 100),Z2229,Z2229⟩,⟨(R Z3094 u44 44),Z6854,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4194 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,(R Z5150 u100 100),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6054,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),Z7128,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z691,(R Z4562 u100 100),Z691,Z691⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5269 u84 84) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2624 113),(R Z6494 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,(R (R (R Z7348 u44 44) u94 94) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3703,(R Z7752 u40 40),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),Z4858,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2084,Z5656,Z2084,Z2084⟩,⟨Z2965,Z6747,Z2965,Z2965⟩⟩,⟨⟨(R u86 Z287 86),Z3882,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1256 u26 26),(R (R Z5019 u76 76) u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2331,Z5819,Z2331,Z2331⟩,⟨(R Z3123 u108 108),(R (R Z6877 u44 44) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4238 u84 84),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R Z1494 u94 94),Z5179,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2505 u108 108),Z6138,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3264,(R (R Z7165 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R Z720 u94 94),Z4636,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1813 u100 100),(R Z5287 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2695 u84 84) u120 120),Z6555,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3517,(R (R Z7448 u44 44) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3745,(R (R (R Z7777 u40 40) u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z985,(R Z4910 u76 76),Z985,Z985⟩,⟨Z2134,Z5707,Z2134,Z2134⟩,⟨(R u90 Z3001 90),Z6776,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4012 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z5061 u84 84),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2358,Z5879,Z2358,Z2358⟩,⟨Z3177,(R Z6994 u40 40),Z3177,Z3177⟩⟩,⟨⟨(R Z562 u76 76),Z4428,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5218 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6211 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3300 127),(R Z7235 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4739 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1880,(R Z5308 u84 84),Z1880,Z1880⟩,⟨(R u113 Z2739 113),(R (R Z6611 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3578,(R Z7640 u94 94),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R (R Z7680 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u79 Z787 79),(R (R Z4774 u84 84) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1944,(R Z5477 u102 102),Z1944,Z1944⟩,⟨(R u63 Z2824 63),(R (R Z6678 u44 44) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3814,(R Z7820 u40 40),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R Z4936 u76 76) u84 84),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2180,Z5737,Z2180,Z2180⟩,⟨(R u127 Z3050 127),(R Z6837 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z406,(R Z4108 u76 76),Z406,Z406⟩,⟨Z1390,(R Z5128 u100 100),Z1390,Z1390⟩,⟨Z2386,(R (R Z6010 u44 44) u108 108),Z2386,Z2386⟩,⟨(R Z3225 u94 94),(R (R Z7028 u44 44) u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z658 79),Z4525,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5256 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),(R Z6423 u40 40),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3417,(R (R Z7276 u40 40) u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,Z7733,(R u1 Z37 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4811,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2025,Z5601,Z2025,Z2025⟩,⟨(R u49 Z2921 49),Z6733,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3863,Z7840,(R u65 Z238 65)⟩,⟨(R u24 Z1187 24),(R Z4991 u76 76),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2240 u108 108),(R Z5796 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3099,Z6860,Z3099,Z3099⟩⟩,⟨⟨Z455,(R Z4210 u84 84),Z455,Z455⟩,⟨(R u90 Z1424 90),(R Z5156 u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6073 u40 40),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),(R (R Z7140 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z695,(R Z4574 u100 100),Z695,Z695⟩,⟨Z1770,(R (R Z5273 u84 84) u100 100),Z1770,Z1770⟩,⟨(R u113 Z2635 113),(R (R Z6507 u40 40) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3467,Z7358,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3718,(R (R Z7760 u44 44) u108 108),Z88⟩,⟨Z972,(R Z4866 u100 100),Z972,Z972⟩,⟨Z2104,(R Z5665 u100 100),Z2104,Z2104⟩,⟨Z2977,(R (R Z6753 u82 82) u94 94),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z308 15),Z3886,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1262 90),(R (R Z5027 u76 76) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2344,Z5828,Z2344,Z2344⟩,⟨(R u63 Z3128 63),Z6883,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4318,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1499,Z5186,Z1499,Z1499⟩,⟨(R u49 Z2514 49),(R (R Z6150 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),(R Z7178 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4660,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1821,(R Z5292 u84 84),Z1821,Z1821⟩,⟨(R (R (R Z2699 u84 84) u100 100) u120 120),Z6566,(R (R (R Z2699 u84 84) u100 100) u120 120),(R (R (R Z2699 u84 84) u100 100) u120 120)⟩,⟨Z3524,(R Z7578 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z139,Z3756,(R (R Z7787 u44 44) u108 108),Z139⟩,⟨(R u24 Z989 24),(R Z4916 u76 76),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2142,(R Z5715 u100 100),Z2142,Z2142⟩,⟨Z3005,Z6791,Z3005,Z3005⟩⟩,⟨⟨(R u24 Z359 24),Z4032,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1341,(R Z5065 u84 84),Z1341,Z1341⟩,⟨Z2362,Z5954,Z2362,Z2362⟩,⟨Z3195,Z6999,Z3195,Z3195⟩⟩,⟨⟨(R Z588 u44 44),Z4472,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5236 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),(R Z6222 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3322,(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z750 79),(R Z4743 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1896,(R Z5433 u100 100),Z1896,Z1896⟩,⟨Z2750,(R (R (R Z6634 u40 40) u44 44) u108 108),Z2750,Z2750⟩,⟨Z3591,(R (R Z7647 u44 44) u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R (R (R Z7692 u44 44) u94 94) u108 108),(R u65 Z24 65)⟩,⟨(R u79 Z794 79),(R Z4779 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1950 u40 40),Z5490,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2849 127),(R (R Z6686 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3828,(R (R (R Z7824 u40 40) u44 44) u108 108),(R u1 Z195 1)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R Z4957 u76 76) u102 102),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨(R Z2184 u108 108),(R (R Z5754 u100 100) u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3061 127),Z6842,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4148,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1399,(R Z5138 u100 100),Z1399,Z1399⟩,⟨(R Z2395 u102 102),Z6018,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R Z3229 u94 94),(R (R Z7046 u40 40) u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z671,Z4536,Z671,Z671⟩,⟨Z1723,(R Z5260 u84 84),Z1723,Z1723⟩,⟨(R Z2593 u82 82),Z6455,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3433,(R (R (R Z7285 u44 44) u82 82) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3682,(R Z7741 u40 40),(R u1 Z41 1)⟩,⟨Z935,(R Z4829 u102 102),Z935,Z935⟩,⟨Z2065,(R Z5621 u102 102),Z2065,Z2065⟩,⟨(R u113 Z2946 113),Z6739,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z262,Z3874,(R (R Z7845 u44 44) u108 108),Z262⟩,⟨(R u56 (R u24 Z1191 24) 56),(R Z5001 u76 76),(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨Z2313,(R Z5802 u102 102),Z2313,Z2313⟩,⟨Z3110,(R Z6866 u40 40),Z3110,Z3110⟩⟩,⟨⟨Z472,(R (R Z4219 u84 84) u102 102),Z472,Z472⟩,⟨Z1447,(R Z5161 u102 102),Z1447,Z1447⟩,⟨(R Z2478 u40 40),Z6091,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3254 127),(R (R (R Z7153 u40 40) u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z704,(R Z4592 u102 102),Z704,Z704⟩,⟨Z1786,(R (R Z5278 u84 84) u102 102),Z1786,Z1786⟩,⟨(R u56 Z2653 56),Z6534,(R u56 Z2653 56),(R u56 Z2653 56)⟩,⟨Z3493,(R (R Z7372 u44 44) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3724,Z7766,(R u1 Z101 1)⟩,⟨(R u24 Z976 24),(R Z4874 u102 102),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2109,(R Z5674 u102 102),Z2109,Z2109⟩,⟨(R Z2989 u26 26),(R (R (R Z6759 u44 44) u82 82) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z328 79),(R Z3982 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1268 90),(R Z5037 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2349,Z5849,Z2349,Z2349⟩,⟨(R u127 Z3153 127),Z6900,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4332 u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1516,(R Z5209 u84 84),Z1516,Z1516⟩,⟨(R u113 Z2526 113),Z6162,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u56 Z3272 56) 63),(R Z7184 u82 82),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4692,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5297 u84 84),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u49 Z2713 49),(R (R Z6582 u44 44) u108 108),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3547,(R (R (R Z7613 u40 40) u44 44) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z156,Z3761,Z7792,Z156⟩,⟨(R Z1045 u22 22),(R (R Z4922 u76 76) u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2146,(R Z5719 u102 102),Z2146,Z2146⟩,⟨(R u90 Z3010 90),Z6819,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z383,(R (R Z4056 u76 76) u84 84),Z383,Z383⟩,⟨Z1362,(R Z5069 u84 84),Z1362,Z1362⟩,⟨Z2366,Z5970,Z2366,Z2366⟩,⟨Z3199,(R Z7009 u40 40),Z3199,Z3199⟩⟩,⟨⟨Z618,Z4488,Z618,Z618⟩,⟨Z1629,(R Z5240 u84 84),Z1629,Z1629⟩,⟨(R u49 Z2542 49),Z6310,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3326,(R (R Z7250 u40 40) u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z757 79),(R Z4747 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1919 u102 102),Z5443,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u56 Z2764 56),(R Z6643 u40 40),(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3598,(R (R Z7655 u44 44) u108 108),Z3598,Z3598⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R Z7669 u40 40),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),Z4756,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1931,Z5460,Z1931,Z1931⟩,⟨(R u86 Z2797 86),Z6659,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z162,Z3773,(R (R Z7803 u44 44) u108 108),Z162⟩,⟨(R u86 Z1053 86),(R (R (R Z4928 u76 76) u84 84) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2167,Z5725,Z2167,Z2167⟩,⟨(R u63 Z3023 63),Z6827,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z397,(R (R Z4086 u76 76) u102 102),Z397,Z397⟩,⟨Z1370,(R Z5093 u102 102),Z1370,Z1370⟩,⟨Z2371,Z5990,Z2371,Z2371⟩,⟨Z3209,(R (R (R Z7017 u40 40) u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z634 15),(R Z4514 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1657 u88 88),(R Z5247 u84 84),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2547 49),Z6326,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3372,(R (R (R Z7260 u44 44) u82 82) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R (R (R (R Z7713 u40 40) u44 44) u94 94) u108 108),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4801,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2003,Z5587,Z2003,Z2003⟩,⟨(R u56 (R u24 Z2866 24) 56),Z6710,(R u56 (R u24 Z2866 24) 56),(R u56 (R u24 Z2866 24) 56)⟩⟩,⟨⟨(R u65 Z221 65),Z3847,(R Z7829 u40 40),(R u65 Z221 65)⟩,⟨Z1168,(R Z4980 u76 76),Z1168,Z1168⟩,⟨Z2189,(R Z5772 u100 100),Z2189,Z2189⟩,⟨Z3082,Z6848,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z440 65),Z4172,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,Z5147,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6035 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),(R (R Z7113 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z688,Z4552,Z688,Z688⟩,⟨Z1736,(R Z5266 u84 84),Z1736,Z1736⟩,⟨(R u113 Z2621 113),(R (R Z6475 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3452,(R (R Z7338 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3697,(R (R (R Z7749 u40 40) u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z961,Z4852,Z961,Z961⟩,⟨(R (R Z2081 u100 100) u120 120),Z5652,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u113 Z2956 113),Z6744,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3879,Z7850,(R u86 Z276 86)⟩,⟨(R u56 (R u24 Z1202 24) 56),(R Z5010 u76 76),(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨Z2328,(R Z5812 u102 102),Z2328,Z2328⟩,⟨(R Z3120 u108 108),(R (R Z6874 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4232 u84 84),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1490,Z5174,Z1490,Z1490⟩,⟨(R Z2502 u108 108),Z6123,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3260 127),Z7160,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z715,(R Z4616 u102 102),Z715,Z715⟩,⟨Z1808,(R (R Z5284 u84 84) u102 102),Z1808,Z1808⟩,⟨Z2667,Z6547,Z2667,Z2667⟩,⟨Z3501,(R (R Z7388 u44 44) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,Z7772,(R u65 Z117 65)⟩,⟨(R u24 Z982 24),(R (R Z4904 u76 76) u84 84),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2130,Z5696,Z2130,Z2130⟩,⟨(R u90 Z2995 90),(R Z6772 u40 40),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z341 79),Z4004,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1324 90),(R Z5056 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2355,Z5864,Z2355,Z2355⟩,⟨(R u127 Z3165 127),(R (R Z6977 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4354,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1553,(R Z5214 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2531 113),(R Z6195 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3294 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4733 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1874,(R Z5303 u84 84),Z1874,Z1874⟩,⟨(R u113 Z2732 113),Z6606,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3561,(R Z7635 u94 94),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R (R Z7673 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u15 Z767 15),(R Z4771 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1941,(R Z5469 u100 100),Z1941,Z1941⟩,⟨(R u63 (R u56 Z2811 56) 63),Z6670,(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3800,Z7815,(R (R Z188 u76 76) u84 84)⟩,⟨Z1075,(R (R Z4932 u76 76) u84 84),Z1075,Z1075⟩,⟨Z2171,Z5733,Z2171,Z2171⟩,⟨(R u63 Z3037 63),(R (R (R Z6834 u44 44) u94 94) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4098 u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1383,Z5123,Z1383,Z1383⟩,⟨Z2380,Z6006,Z2380,Z2380⟩,⟨Z3217,(R (R Z7022 u44 44) u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z648 79),(R Z4519 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5251 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),Z6346,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3380,(R (R (R (R Z7273 u40 40) u44 44) u82 82) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,(R (R (R Z7724 u44 44) u94 94) u108 108),(R u65 Z34 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z4806,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2009,Z5597,Z2009,Z2009⟩,⟨Z2912,(R (R Z6726 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z232 65),Z3858,(R (R Z7834 u44 44) u108 108),(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),(R Z4987 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2236 u108 108),(R Z5779 u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3095 u44 44),(R Z6856 u40 40),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4196 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1414,(R Z5151 u100 100),Z1414,Z1414⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6062,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),(R Z7130 u40 40),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z692,(R Z4564 u100 100),Z692,Z692⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5270 u84 84) u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2632 113),(R Z6495 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R Z7355 u40 40),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3704,(R (R Z7754 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R Z967 u84 84),(R (R Z4859 u100 100) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2087,Z5659,Z2087,Z2087⟩,⟨Z2966,(R Z6748 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u86 Z290 86),Z3883,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1257 u26 26),(R (R Z5022 u76 76) u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2340,Z5821,Z2340,Z2340⟩,⟨Z3124,Z6878,Z3124,Z3124⟩⟩,⟨⟨(R u90 Z505 90),(R Z4240 u84 84),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1495 u94 94),Z5181,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2509 49),Z6139,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),(R (R Z7166 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4648,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1814 u100 100),(R Z5288 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u120 120),Z6558,(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R (R Z2696 u84 84) u100 100) u120 120)⟩,⟨Z3519,Z7449,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3746,(R Z7778 u40 40),(R u65 Z128 65)⟩,⟨Z986,(R (R Z4911 u76 76) u100 100),Z986,Z986⟩,⟨Z2135,(R (R Z5708 u100 100) u102 102),Z2135,Z2135⟩,⟨Z3002,Z6778,Z3002,Z3002⟩⟩,⟨⟨Z349,Z4020,Z349,Z349⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5062 u84 84),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2359,Z5919,Z2359,Z2359⟩,⟨Z3182,Z6995,Z3182,Z3182⟩⟩,⟨⟨Z579,(R Z4436 u102 102),Z579,Z579⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5220 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R (R Z7238 u82 82) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z747 79),(R Z4740 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1892,(R Z5309 u84 84),Z1892,Z1892⟩,⟨(R u113 Z2743 113),Z6615,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3579,(R Z7641 u94 94),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R (R Z7681 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u79 Z788 79),(R (R Z4775 u84 84) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1945 u40 40),(R Z5479 u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 Z2826 63),(R (R Z6679 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3817,(R Z7821 u40 40),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z4953 u76 76),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2181,Z5748,Z2181,Z2181⟩,⟨(R u127 Z3051 127),(R Z6838 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4120 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1392,(R Z5129 u102 102),Z1392,Z1392⟩,⟨Z2387,(R (R Z6011 u44 44) u108 108),Z2387,Z2387⟩,⟨(R Z3226 u94 94),(R (R Z7029 u44 44) u108 108),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z659 79),Z4527,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5257 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2572 113),(R (R Z6430 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3418,(R (R (R Z7278 u44 44) u82 82) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,(R Z7734 u40 40),(R u1 Z38 1)⟩,⟨Z917,Z4812,Z917,Z917⟩,⟨Z2027,Z5604,Z2027,Z2027⟩,⟨(R u49 Z2932 49),Z6735,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,Z7841,(R u65 Z239 65)⟩,⟨(R u24 Z1188 24),(R (R Z4993 u76 76) u102 102),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2241,(R Z5797 u102 102),Z2241,Z2241⟩,⟨Z3101,Z6861,Z3101,Z3101⟩⟩,⟨⟨Z459,(R Z4212 u84 84),Z459,Z459⟩,⟨Z1427,(R Z5158 u102 102),Z1427,Z1427⟩,⟨Z2454,Z6078,Z2454,Z2454⟩,⟨(R u127 Z3251 127),Z7142,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z696,(R Z4576 u100 100),Z696,Z696⟩,⟨Z1771,(R (R Z5275 u84 84) u100 100),Z1771,Z1771⟩,⟨(R u113 Z2636 113),(R (R (R Z6514 u44 44) u94 94) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3488,Z7359,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,(R (R Z7761 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z973,(R Z4867 u100 100),Z973,Z973⟩,⟨Z2105,(R Z5668 u100 100),Z2105,Z2105⟩,⟨Z2979,(R Z6754 u82 82),Z2979,Z2979⟩⟩,⟨⟨(R u15 Z309 15),Z3930,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1264 90),(R (R Z5028 u76 76) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2345,Z5833,Z2345,Z2345⟩,⟨(R u63 Z3140 63),Z6891,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4322,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1503,Z5188,Z1503,Z1503⟩,⟨(R u49 Z2518 49),(R (R Z6151 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R u56 Z3269 56) 63),(R Z7180 u82 82),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4668,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1822,(R Z5293 u84 84),Z1822,Z1822⟩,⟨Z2700,Z6570,Z2700,Z2700⟩,⟨Z3525,(R Z7590 u40 40),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3758,(R (R Z7788 u44 44) u108 108),Z141⟩,⟨Z990,(R Z4917 u76 76),Z990,Z990⟩,⟨Z2143,(R Z5716 u100 100),Z2143,Z2143⟩,⟨(R u90 Z3006 90),(R (R Z6813 u44 44) u108 108),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u24 Z365 24),Z4036,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1343,(R Z5066 u84 84),Z1343,Z1343⟩,⟨Z2363,Z5955,Z2363,Z2363⟩,⟨Z3196,Z7000,Z3196,Z3196⟩⟩,⟨⟨(R Z589 u44 44),(R Z4476 u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5237 u84 84) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2539 113),Z6271,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3323,(R (R Z7245 u82 82) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z751 79),(R Z4744 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1897,(R Z5434 u102 102),Z1897,Z1897⟩,⟨Z2753,(R (R (R Z6635 u40 40) u44 44) u108 108),Z2753,Z2753⟩,⟨Z3593,Z7649,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R Z7694 u94 94),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4780 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,Z5492,Z1977,Z1977⟩,⟨(R u127 Z2850 127),(R (R Z6687 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3829,(R (R (R Z7825 u40 40) u44 44) u108 108),(R u1 Z200 1)⟩,⟨Z1129,(R Z4959 u76 76),Z1129,Z1129⟩,⟨(R Z2185 u108 108),(R (R Z5759 u100 100) u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3062 127),(R (R Z6843 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4152 u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1400,(R Z5139 u102 102),Z1400,Z1400⟩,⟨(R Z2396 u102 102),Z6022,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3232 63),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z676,Z4540,Z676,Z676⟩,⟨Z1724,(R Z5261 u84 84),Z1724,Z1724⟩,⟨Z2594,(R Z6466 u40 40),Z2594,Z2594⟩,⟨Z3434,(R (R (R Z7286 u44 44) u82 82) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3683,Z7742,(R u1 Z42 1)⟩,⟨Z936,Z4838,Z936,Z936⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z5623 u102 102),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2947 113),Z6740,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z265,Z3875,(R (R Z7846 u44 44) u108 108),Z265⟩,⟨(R u56 (R u24 Z1192 24) 56),(R (R Z5002 u76 76) u100 100),(R u56 (R u24 Z1192 24) 56),(R u56 (R u24 Z1192 24) 56)⟩,⟨Z2318,(R Z5803 u102 102),Z2318,Z2318⟩,⟨Z3112,(R Z6867 u40 40),Z3112,Z3112⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4220 u84 84) u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1452,(R Z5163 u102 102),Z1452,Z1452⟩,⟨(R (R Z2479 u40 40) u44 44),Z6098,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3256 127),(R Z7154 u40 40),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z706,(R Z4596 u102 102),Z706,Z706⟩,⟨Z1787,(R (R Z5279 u84 84) u102 102),Z1787,Z1787⟩,⟨(R u56 Z2658 56),Z6538,(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3495,Z7374,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,Z7767,(R u1 Z104 1)⟩,⟨(R u24 Z977 24),(R Z4875 u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2110,(R Z5675 u102 102),Z2110,Z2110⟩,⟨(R Z2990 u26 26),(R Z6760 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3983 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1271 90),(R Z5040 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2350,Z5853,Z2350,Z2350⟩,⟨(R u127 Z3154 127),(R Z6901 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4334 u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5210 u84 84),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2527 113),(R Z6175 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R u56 Z3273 56) 63),(R Z7185 u82 82),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4696,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5298 u84 84),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2718 49),(R (R Z6583 u44 44) u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3553,(R (R Z7623 u44 44) u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z158,Z3762,(R Z7797 u40 40),Z158⟩,⟨(R Z1046 u22 22),(R (R Z4924 u76 76) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2153,(R Z5720 u102 102),Z2153,Z2153⟩,⟨(R u90 Z3011 90),Z6820,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z386,(R Z4062 u76 76),Z386,Z386⟩,⟨Z1363,(R Z5071 u84 84),Z1363,Z1363⟩,⟨Z2367,Z5978,Z2367,Z2367⟩,⟨Z3200,(R (R Z7011 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z619 15),Z4496,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5241 u84 84),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2543 49),Z6311,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3345,(R (R (R Z7252 u44 44) u82 82) u108 108),Z3345,Z3345⟩⟩,⟨⟨(R u15 Z759 15),(R Z4749 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1920 u102 102),Z5453,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u56 Z2765 56),(R Z6650 u40 40),(R u56 Z2765 56),(R u56 Z2765 56)⟩,⟨Z3602,Z7657,Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,(R Z7670 u40 40),(R u1 Z5 1)⟩,⟨(R u15 Z764 15),Z4757,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1932,Z5462,Z1932,Z1932⟩,⟨(R (R Z2800 u102 102) u120 120),Z6662,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z164,Z3774,(R (R Z7808 u44 44) u108 108),Z164⟩,⟨(R u86 Z1057 86),(R (R Z4929 u76 76) u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2168,Z5727,Z2168,Z2168⟩,⟨(R u63 Z3024 63),(R Z6829 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4088 u76 76) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1371,Z5101,Z1371,Z1371⟩,⟨Z2375,Z5994,Z2375,Z2375⟩,⟨Z3211,(R Z7018 u40 40),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z645 79),(R Z4516 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1659,(R (R Z5248 u84 84) u100 100),Z1659,Z1659⟩,⟨(R u49 Z2548 49),Z6327,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,(R (R Z7265 u40 40) u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3654,(R (R Z7714 u40 40) u94 94),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4802,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2004,(R Z5589 u102 102),Z2004,Z2004⟩,⟨(R u56 Z2870 56),Z6713,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u65 Z225 65),Z3848,(R Z7831 u40 40),(R u65 Z225 65)⟩,⟨Z1174,(R (R Z4981 u76 76) u100 100),Z1174,Z1174⟩,⟨(R Z2212 u44 44),(R Z5773 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3086,(R Z6849 u40 40),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z441 65),Z4174,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,(R (R Z5148 u100 100) u102 102),Z1411,Z1411⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6039,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),Z7115,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z689,(R (R Z4556 u100 100) u102 102),Z689,Z689⟩,⟨Z1737,(R Z5267 u84 84),Z1737,Z1737⟩,⟨(R u113 Z2622 113),(R (R Z6476 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3454,Z7340,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3699,(R Z7750 u40 40),(R u65 Z63 65)⟩,⟨(R Z964 u84 84),Z4855,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z5653 u100 100),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2958 113),Z6745,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3880,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R Z5011 u76 76),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2329,(R Z5813 u102 102),Z2329,Z2329⟩,⟨(R Z3121 u108 108),(R (R Z6875 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4236 u84 84),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1491,Z5177,Z1491,Z1491⟩,⟨(R Z2503 u108 108),Z6134,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3261 127),(R (R Z7163 u44 44) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4620 u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1809,(R Z5285 u84 84),Z1809,Z1809⟩,⟨Z2671,(R (R Z6550 u44 44) u108 108),Z2671,Z2671⟩,⟨Z3503,(R (R Z7389 u44 44) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,Z7774,(R u65 Z118 65)⟩,⟨(R u24 Z983 24),(R Z4908 u76 76),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2131,Z5703,Z2131,Z2131⟩,⟨Z2997,(R (R Z6774 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z343 79),Z4006,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1330 90),(R Z5058 u84 84),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2356,Z5865,Z2356,Z2356⟩,⟨(R u127 Z3166 127),(R (R (R Z6987 u44 44) u94 94) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4362,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5215 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6203 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3296 127),(R (R Z7231 u40 40) u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4734 u76 76) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1875,(R Z5305 u84 84),Z1875,Z1875⟩,⟨(R u113 Z2733 113),Z6607,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3572,(R (R Z7636 u40 40) u94 94),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R (R Z7678 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u15 Z768 15),(R Z4772 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1942,(R Z5471 u100 100),Z1942,Z1942⟩,⟨(R u63 (R u56 Z2814 56) 63),(R (R Z6674 u44 44) u108 108),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3810,Z7816,(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 Z1112 86),(R (R Z4933 u76 76) u84 84),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2172,Z5734,Z2172,Z2172⟩,⟨(R u127 Z3045 127),(R Z6835 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4100 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1388,Z5125,Z1388,Z1388⟩,⟨Z2381,Z6007,Z2381,Z2381⟩,⟨Z3220,Z7026,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z656 79),(R Z4520 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5252 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2568 113),Z6414,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3395,(R (R Z7274 u40 40) u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3665,(R (R (R Z7726 u44 44) u94 94) u108 108),Z35⟩,⟨(R Z887 u22 22),Z4807,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2010,(R Z5598 u100 100),Z2010,Z2010⟩,⟨(R u49 Z2917 49),Z6727,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R (R Z7835 u44 44) u108 108),(R u65 Z233 65)⟩,⟨(R Z1180 u88 88),(R Z4989 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2237 u108 108),(R Z5785 u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3096 u44 44),(R (R Z6858 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4204 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1416 u26 26),(R Z5152 u100 100),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6066,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),(R (R Z7132 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z693,(R Z4568 u100 100),Z693,Z693⟩,⟨(R Z1763 u102 102),(R (R Z5271 u84 84) u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2633 113),(R Z6498 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3463,Z7356,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3706,Z7756,(R u65 Z70 65)⟩,⟨Z969,(R Z4861 u100 100),Z969,Z969⟩,⟨Z2089,Z5661,Z2089,Z2089⟩,⟨Z2968,(R Z6749 u82 82),Z2968,Z2968⟩⟩,⟨⟨(R Z295 u102 102),Z3884,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1259 u26 26),(R (R Z5024 u76 76) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2342,Z5823,Z2342,Z2342⟩,⟨(R u63 Z3126 63),Z6879,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4246 u84 84),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1496 u94 94),Z5182,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2510 49),(R Z6143 u40 40),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 (R u56 Z3266 56) 63),Z7170,(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4652,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1815 u100 100),(R Z5290 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6559,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3521,(R (R Z7480 u44 44) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3747,(R Z7779 u40 40),(R u65 Z129 65)⟩,⟨(R u24 Z987 24),(R (R Z4912 u76 76) u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2136,(R Z5710 u100 100),Z2136,Z2136⟩,⟨Z3003,(R (R Z6788 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨Z353,Z4024,Z353,Z353⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R Z5063 u84 84) u100 100),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2360,(R (R Z5935 u44 44) u108 108),Z2360,Z2360⟩,⟨Z3190,(R (R Z6996 u44 44) u108 108),Z3190,Z3190⟩⟩,⟨⟨Z586,Z4444,Z586,Z586⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5221 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2536 113),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,(R (R Z7240 u82 82) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4741 u76 76) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1893,(R Z5312 u84 84),Z1893,Z1893⟩,⟨(R u113 Z2744 113),Z6626,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3585,Z7643,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,Z7685,(R u65 Z22 65)⟩,⟨(R u79 Z792 79),(R Z4777 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1946 u40 40),(R Z5480 u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u127 Z2846 127),(R (R Z6682 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3823,(R Z7822 u40 40),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R Z4955 u76 76),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2182,Z5749,Z2182,Z2182⟩,⟨(R u127 Z3056 127),Z6839,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4124 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1393,Z5134,Z1393,Z1393⟩,⟨Z2390,Z6014,Z2390,Z2390⟩,⟨(R Z3227 u94 94),(R (R Z7030 u44 44) u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z660 79),Z4528,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5258 u84 84) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2573 113),(R (R Z6431 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3420,(R (R (R Z7283 u44 44) u82 82) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,(R (R Z7736 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z922,Z4827,Z922,Z922⟩,⟨Z2028,Z5606,Z2028,Z2028⟩,⟨(R u113 Z2940 113),(R Z6737 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z247,Z3868,(R (R Z7843 u44 44) u108 108),Z247⟩,⟨(R u56 (R u24 Z1189 24) 56),(R Z4998 u76 76),(R u56 (R u24 Z1189 24) 56),(R u56 (R u24 Z1189 24) 56)⟩,⟨Z2295,(R Z5798 u102 102),Z2295,Z2295⟩,⟨Z3106,(R (R (R Z6864 u40 40) u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨Z460,(R (R Z4214 u84 84) u100 100),Z460,Z460⟩,⟨(R u90 Z1433 90),(R Z5159 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6082 u44 44) u108 108),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3252 127),(R Z7145 u40 40),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z697,(R Z4582 u100 100),Z697,Z697⟩,⟨Z1772,(R (R Z5276 u84 84) u100 100),Z1772,Z1772⟩,⟨Z2645,(R (R (R Z6515 u44 44) u94 94) u108 108),Z2645,Z2645⟩,⟨Z3489,Z7361,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3721,(R (R Z7762 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z974,(R Z4870 u102 102),Z974,Z974⟩,⟨Z2107,(R Z5671 u100 100),Z2107,Z2107⟩,⟨(R Z2987 u26 26),(R Z6755 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z317 15),(R Z3934 u100 100),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1265 90),(R Z5031 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2347,Z5839,Z2347,Z2347⟩,⟨(R u127 Z3151 127),Z6895,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4326,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1504,Z5189,Z1504,Z1504⟩,⟨(R u49 Z2524 49),Z6155,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3270 63),(R (R Z7181 u40 40) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4672,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1828,(R Z5294 u84 84),Z1828,Z1828⟩,⟨(R u49 Z2706 49),(R Z6574 u40 40),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3545,(R (R Z7592 u44 44) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z150,Z3759,(R (R Z7789 u44 44) u108 108),Z150⟩,⟨Z1023,(R Z4919 u76 76),Z1023,Z1023⟩,⟨Z2144,(R Z5717 u102 102),Z2144,Z2144⟩,⟨(R u90 Z3007 90),Z6815,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z375 u40 40),Z4044,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1355,(R Z5067 u84 84),Z1355,Z1355⟩,⟨Z2364,Z5957,Z2364,Z2364⟩,⟨Z3197,(R Z7002 u40 40),Z3197,Z3197⟩⟩,⟨⟨(R Z590 u44 44),(R Z4480 u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1606,(R (R Z5238 u84 84) u102 102),Z1606,Z1606⟩,⟨(R u113 Z2540 113),(R (R Z6274 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,(R (R Z7246 u82 82) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z752 79),(R Z4745 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1911,Z5439,Z1911,Z1911⟩,⟨(R u56 Z2755 56),(R (R (R Z6636 u40 40) u44 44) u108 108),(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3595,Z7650,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R Z7696 u94 94),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4782 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1989,Z5493,Z1989,Z1989⟩,⟨(R u127 Z2852 127),Z6695,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3830,(R (R (R Z7826 u40 40) u44 44) u108 108),(R u1 Z201 1)⟩,⟨(R u24 Z1130 24),(R Z4962 u76 76),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2186 u108 108),(R (R Z5760 u100 100) u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3063 127),Z6845,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4156 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1401,Z5141,Z1401,Z1401⟩,⟨(R Z2398 u102 102),Z6026,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3233 63),Z7058,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z679,Z4546,Z679,Z679⟩,⟨Z1725,(R Z5262 u84 84),Z1725,Z1725⟩,⟨(R u49 Z2597 49),(R Z6467 u40 40),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3437,(R Z7290 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R (R Z7743 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z940,(R Z4839 u100 100),Z940,Z940⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5624 u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u113 Z2952 113),(R Z6741 u40 40),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3876,(R (R Z7847 u44 44) u108 108),(R Z268 u22 22)⟩,⟨(R u24 Z1199 24),(R (R Z5003 u76 76) u102 102),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2319,(R Z5806 u102 102),Z2319,Z2319⟩,⟨Z3115,(R (R Z6869 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R Z484 u26 26),(R Z4224 u84 84),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1470,(R Z5164 u102 102),Z1470,Z1470⟩,⟨Z2494,(R Z6103 u82 82),Z2494,Z2494⟩,⟨(R u127 Z3257 127),(R Z7156 u40 40),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z708,(R Z4600 u102 102),Z708,Z708⟩,⟨Z1788,(R (R Z5280 u84 84) u102 102),Z1788,Z1788⟩,⟨(R u56 Z2664 56),Z6539,(R u56 Z2664 56),(R u56 Z2664 56)⟩,⟨Z3496,(R (R (R Z7378 u40 40) u44 44) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z113,Z3735,Z7768,Z113⟩,⟨Z978,Z4889,Z978,Z978⟩,⟨Z2116,(R Z5676 u102 102),Z2116,Z2116⟩,⟨(R Z2991 u26 26),(R Z6761 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z334 79),Z3990,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1287,(R Z5047 u76 76),Z1287,Z1287⟩,⟨Z2351,Z5856,Z2351,Z2351⟩,⟨(R u127 Z3162 127),(R (R Z6906 u82 82) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4342,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5211 u84 84),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2528 113),(R Z6186 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3274 63),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4708,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5299 u84 84),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2719 49),Z6586,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3557,(R (R Z7624 u44 44) u108 108),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z159,Z3763,(R (R (R Z7798 u40 40) u44 44) u108 108),Z159⟩,⟨(R Z1048 u22 22),(R (R Z4925 u76 76) u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2154,(R Z5721 u102 102),Z2154,Z2154⟩,⟨Z3012,(R Z6822 u40 40),Z3012,Z3012⟩⟩,⟨⟨Z390,(R Z4072 u76 76),Z390,Z390⟩,⟨Z1364,(R Z5072 u84 84),Z1364,Z1364⟩,⟨Z2368,Z5982,Z2368,Z2368⟩,⟨Z3201,Z7012,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z620 15),Z4500,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5243 u84 84),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2544 49),Z6314,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3351,(R Z7254 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z760 15),(R Z4750 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1922 u102 102),(R Z5454 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u56 Z2767 56),(R (R Z6654 u44 44) u108 108),(R u56 Z2767 56),(R u56 Z2767 56)⟩,⟨Z3613,(R (R Z7662 u44 44) u108 108),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,(R Z7671 u40 40),(R u1 Z8 1)⟩,⟨(R u15 Z765 15),(R Z4758 u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1933,Z5463,Z1933,Z1933⟩,⟨Z2806,Z6666,Z2806,Z2806⟩⟩,⟨⟨Z165,Z3793,(R (R Z7809 u44 44) u108 108),Z165⟩,⟨(R u86 Z1058 86),(R (R Z4930 u76 76) u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2169,Z5730,Z2169,Z2169⟩,⟨(R u63 Z3025 63),(R Z6831 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z401,(R Z4092 u76 76),Z401,Z401⟩,⟨Z1375,Z5115,Z1375,Z1375⟩,⟨Z2377,Z5998,Z2377,Z2377⟩,⟨Z3214,(R Z7020 u40 40),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z646 79),(R Z4517 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5249 u84 84) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),(R (R Z6330 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3376,(R (R (R Z7267 u44 44) u82 82) u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R (R (R Z7718 u44 44) u94 94) u108 108),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4803 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2006,Z5594,Z2006,Z2006⟩,⟨(R u56 (R u24 Z2872 24) 56),(R Z6720 u94 94),(R u56 (R u24 Z2872 24) 56),(R u56 (R u24 Z2872 24) 56)⟩⟩,⟨⟨(R u65 Z226 65),Z3849,(R Z7832 u40 40),(R u65 Z226 65)⟩,⟨(R Z1176 u88 88),(R (R Z4982 u76 76) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2214 u44 44),(R Z5774 u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3093,(R (R Z6851 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z446 65),Z4176,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,(R Z5149 u100 100),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6043,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3242 63),(R (R (R Z7123 u44 44) u94 94) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z690,(R Z4560 u100 100),Z690,Z690⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z5268 u84 84) u100 100) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2623 113),Z6482,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3456,(R Z7343 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3701,(R Z7751 u40 40),(R u65 Z65 65)⟩,⟨(R Z965 u84 84),Z4857,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2083,(R Z5654 u102 102),Z2083,Z2083⟩,⟨Z2961,Z6746,Z2961,Z2961⟩⟩,⟨⟨(R u86 Z285 86),Z3881,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1235,(R (R (R Z5012 u76 76) u100 100) u102 102),Z1235,Z1235⟩,⟨Z2330,(R Z5816 u102 102),Z2330,Z2330⟩,⟨(R Z3122 u108 108),(R (R Z6876 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z503,(R Z4237 u84 84),Z503,Z503⟩,⟨Z1493,Z5178,Z1493,Z1493⟩,⟨Z2504,Z6135,Z2504,Z2504⟩,⟨(R u127 Z3263 127),(R (R Z7164 u44 44) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z719,Z4624,Z719,Z719⟩,⟨(R Z1812 u100 100),(R Z5286 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z6551 u44 44) u108 108),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3505,(R (R Z7429 u44 44) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3742,(R Z7776 u40 40),(R u65 Z126 65)⟩,⟨Z984,(R Z4909 u76 76),Z984,Z984⟩,⟨Z2133,Z5704,Z2133,Z2133⟩,⟨(R u90 Z2998 90),Z6775,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z344 79),Z4008,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z5060 u84 84),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2357,Z5871,Z2357,Z2357⟩,⟨Z3175,Z6993,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z557 79),Z4366,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5216 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),(R (R Z6207 u40 40) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3297 127),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4736 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1879,(R Z5306 u84 84),Z1879,Z1879⟩,⟨(R u113 Z2738 113),(R (R Z6610 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3575,(R (R (R Z7638 u44 44) u94 94) u108 108),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R (R Z7679 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),(R Z4773 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1943,(R Z5474 u102 102),Z1943,Z1943⟩,⟨(R u63 (R u56 Z2815 56) 63),(R (R Z6675 u44 44) u108 108),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3813,(R (R (R Z7818 u40 40) u44 44) u108 108),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R Z4935 u76 76) u84 84),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨Z2179,Z5736,Z2179,Z2179⟩,⟨(R u127 Z3049 127),(R Z6836 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4104 u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1389,Z5126,Z1389,Z1389⟩,⟨Z2384,(R (R Z6009 u44 44) u108 108),Z2384,Z2384⟩,⟨Z3224,(R (R Z7027 u44 44) u108 108),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z657 79),Z4524,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5254 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2569 113),(R Z6422 u40 40),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3412,(R (R Z7275 u40 40) u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,(R Z7730 u94 94),(R u1 Z36 1)⟩,⟨(R Z888 u26 26),Z4809,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2015,(R Z5599 u102 102),Z2015,Z2015⟩,⟨(R u49 Z2920 49),(R Z6731 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3861,(R (R Z7836 u44 44) u108 108),(R u65 Z237 65)⟩,⟨Z1181,(R Z4990 u76 76),Z1181,Z1181⟩,⟨(R Z2238 u108 108),(R Z5792 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3097 u44 44),Z6859,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4208 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1421 90),(R Z5153 u100 100),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6067,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),Z7134,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z694,(R Z4572 u100 100),Z694,Z694⟩,⟨Z1765,(R (R Z5272 u84 84) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2634 113),(R Z6503 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3465,(R (R Z7357 u44 44) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3716,(R (R Z7759 u44 44) u108 108),(R Z87 u82 82)⟩,⟨(R u24 Z971 24),(R Z4864 u100 100),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2090,(R (R Z5663 u100 100) u102 102),Z2090,Z2090⟩,⟨Z2976,(R Z6752 u82 82),Z2976,Z2976⟩⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,⟨(R Z1260 u26 26),(R (R Z5025 u76 76) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2343,Z5824,Z2343,Z2343⟩,⟨(R u63 Z3127 63),Z6881,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z512,(R Z4248 u84 84),Z512,Z512⟩,⟨(R Z1497 u94 94),Z5183,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2511 49),Z6147,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),Z7171,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4656,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1817,(R Z5291 u84 84),Z1817,Z1817⟩,⟨(R (R (R Z2698 u84 84) u100 100) u120 120),Z6562,(R (R (R Z2698 u84 84) u100 100) u120 120),(R (R (R Z2698 u84 84) u100 100) u120 120)⟩,⟨Z3522,(R (R Z7573 u44 44) u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3749,(R Z7780 u40 40),(R u65 Z130 65)⟩,⟨(R u24 Z988 24),(R Z4913 u76 76),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2141,(R Z5713 u100 100),Z2141,Z2141⟩,⟨(R u90 Z3004 90),Z6790,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u24 Z356 24),Z4028,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R Z5064 u84 84) u102 102),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2361,Z5943,Z2361,Z2361⟩,⟨Z3194,Z6997,Z3194,Z3194⟩⟩,⟨⟨(R Z587 u44 44),Z4468,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5235 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6219 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,(R (R (R Z7241 u40 40) u82 82) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4742 u76 76) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1894,Z5432,Z1894,Z1894⟩,⟨(R u113 Z2745 113),(R Z6631 u40 40),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3589,(R Z7645 u40 40),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R (R Z7690 u40 40) u94 94),(R u65 Z23 65)⟩,⟨(R u79 Z793 79),(R Z4778 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1948 u40 40),Z5484,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2847 127),(R (R Z6683 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z194,Z3826,(R (R (R Z7823 u40 40) u44 44) u108 108),Z194⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z4956 u76 76) u100 100),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R Z2183 u108 108),Z5752,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3057 127),(R Z6841 u40 40),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4130,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1394,Z5136,Z1394,Z1394⟩,⟨Z2393,Z6015,Z2393,Z2393⟩,⟨(R Z3228 u94 94),Z7032,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z669,Z4532,Z669,Z669⟩,⟨Z1712,(R (R Z5259 u84 84) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2575 113),Z6454,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3432,(R (R (R Z7284 u44 44) u82 82) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,Z7739,(R u1 Z40 1)⟩,⟨Z934,(R Z4828 u100 100),Z934,Z934⟩,⟨Z2029,Z5607,Z2029,Z2029⟩,⟨(R u113 Z2943 113),Z6738,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z256,Z3873,(R (R Z7844 u44 44) u108 108),Z256⟩,⟨(R u24 Z1190 24),(R Z5000 u76 76),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2300,(R Z5801 u102 102),Z2300,Z2300⟩,⟨Z3108,(R Z6865 u40 40),Z3108,Z3108⟩⟩,⟨⟨Z470,(R (R Z4216 u84 84) u100 100),Z470,Z470⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5160 u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2477 u44 44),(R (R Z6083 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3253 127),(R Z7152 u40 40),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z702,(R Z4588 u100 100),Z702,Z702⟩,⟨Z1785,(R (R Z5277 u84 84) u102 102),Z1785,Z1785⟩,⟨Z2647,(R Z6519 u94 94),Z2647,Z2647⟩,⟨Z3491,(R (R Z7365 u44 44) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,Z7764,(R u1 Z92 1)⟩,⟨(R u24 Z975 24),(R Z4872 u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2108,(R Z5673 u102 102),Z2108,Z2108⟩,⟨(R Z2988 u26 26),(R (R Z6757 u40 40) u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),Z3980,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1267 90),(R Z5032 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2348,Z5843,Z2348,Z2348⟩,⟨(R u127 Z3152 127),(R (R Z6896 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4328,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1510,Z5192,Z1510,Z1510⟩,⟨(R u113 Z2525 113),Z6158,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4680,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1834,(R Z5296 u84 84),Z1834,Z1834⟩,⟨(R u49 Z2707 49),Z6578,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3546,(R (R Z7600 u44 44) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z152,Z3760,(R (R Z7790 u44 44) u108 108),Z152⟩,⟨(R Z1044 u22 22),(R Z4920 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2145,(R Z5718 u102 102),Z2145,Z2145⟩,⟨(R u90 Z3009 90),(R Z6818 u94 94),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z380,Z4048,Z380,Z380⟩,⟨Z1356,(R Z5068 u84 84),Z1356,Z1356⟩,⟨Z2365,Z5959,Z2365,Z2365⟩,⟨Z3198,(R (R Z7004 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R Z591 u44 44),Z4484,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u24 Z1617 24),(R Z5239 u84 84),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2541,(R (R Z6275 u44 44) u108 108),Z2541,Z2541⟩,⟨Z3325,(R (R Z7247 u82 82) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z754 79),(R Z4746 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1918 u102 102),Z5442,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u56 Z2756 56),(R Z6639 u40 40),(R u56 Z2756 56),(R u56 Z2756 56)⟩,⟨Z3596,(R Z7653 u40 40),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3647,(R (R (R Z7700 u44 44) u94 94) u108 108),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4783 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2001 u40 40),Z5504,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2855 u120 120),Z6698,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u1 Z207 1),Z3831,(R Z7827 u40 40),(R u1 Z207 1)⟩,⟨Z1141,(R Z4964 u76 76),Z1141,Z1141⟩,⟨Z2187,(R Z5764 u100 100),Z2187,Z2187⟩,⟨Z3071,Z6846,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z434 65),Z4160,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,Z5144,Z1402,Z1402⟩,⟨(R Z2399 u102 102),Z6030,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3235 63),Z7062,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z682,Z4549,Z682,Z682⟩,⟨Z1733,(R Z5263 u84 84),Z1733,Z1733⟩,⟨(R u49 Z2598 49),Z6470,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3439,(R Z7292 u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3686,Z7744,(R u1 Z44 1)⟩,⟨Z941,(R Z4849 u100 100),Z941,Z941⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z5643,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2953 113),Z6742,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3877,(R (R Z7848 u44 44) u108 108),(R Z270 u22 22)⟩,⟨(R u56 (R u24 Z1200 24) 56),(R Z5005 u76 76),(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨Z2326,(R Z5807 u102 102),Z2326,Z2326⟩,⟨(R Z3118 u108 108),Z6872,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4228 u84 84),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1471,Z5168,Z1471,Z1471⟩,⟨Z2495,Z6107,Z2495,Z2495⟩,⟨(R u127 Z3258 127),(R Z7157 u40 40),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z710,(R Z4604 u102 102),Z710,Z710⟩,⟨Z1789,(R (R Z5281 u84 84) u102 102),Z1789,Z1789⟩,⟨(R u56 Z2665 56),(R Z6542 u40 40),(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3498,(R Z7380 u40 40),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3737,(R Z7769 u40 40),(R u65 Z115 65)⟩,⟨Z980,Z4890,Z980,Z980⟩,⟨Z2119,(R Z5678 u102 102),Z2119,Z2119⟩,⟨Z2992,(R Z6762 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z335 79),Z3992,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1317 90),(R Z5052 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2352,Z5859,Z2352,Z2352⟩,⟨(R u127 Z3163 127),(R Z6914 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4344,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5212 u84 84) u100 100),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2529 113),(R (R Z6191 u82 82) u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3291 127),(R (R Z7216 u82 82) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4716,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1871,(R Z5301 u84 84),Z1871,Z1871⟩,⟨(R u113 Z2727 113),Z6598,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3559,(R Z7633 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z160,Z3764,(R Z7799 u40 40),Z160⟩,⟨(R u86 Z1051 86),(R (R Z4926 u76 76) u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2155,(R Z5723 u102 102),Z2155,Z2155⟩,⟨Z3018,(R (R Z6824 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z392,(R Z4076 u76 76),Z392,Z392⟩,⟨Z1366,Z5090,Z1366,Z1366⟩,⟨Z2369,(R Z5986 u94 94),Z2369,Z2369⟩,⟨Z3203,Z7014,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z621 15),Z4511,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1655 u94 94),(R Z5245 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2545 49),(R Z6322 u40 40),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3352,(R Z7255 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z761 15),(R Z4751 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1929,(R Z5455 u102 102),Z1929,Z1929⟩,⟨(R Z2778 u22 22),(R (R Z6655 u44 44) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3614,(R Z7667 u40 40),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31255 ok31255)
