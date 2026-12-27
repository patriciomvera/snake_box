import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s26422 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 8043708243428550230044) (lf 1368103) (lf 1368103)) (node (lf 62128917192721) (lf 860290893927120932) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980582645) (lf 990882084149461028) (lf 16980582645) (lf 16980582645))) (node (node (lf 9195012228) (lf 1080966176089964602) (lf 9195012228) (lf 9195012228)) (node (lf 1466419) (lf 8265006131814288850990) (lf 1466419) (lf 1466419)) (node (lf 6510288981) (lf 1098986069003329604) (lf 6510288981) (lf 6510288981)) (node (lf 141304224653501) (lf 14496235576) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10182728842672787832836) (lf 1135009369000722448) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7010609527555859234970) (lf 1135012667535818816) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827031) (lf 765686708812726280) (lf 1827031) (lf 1827031)) (node (lf 3408145) (lf 1098986069003206724) (lf 3408145) (lf 3408145))) (node (node (lf 103914654638229) (lf 864793387331960856) (lf 103914654638229) (lf 103914654638229)) (node (lf 1035941177349128326) (lf 105013293342740) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726059) (lf 115458116829196) (lf 15906726059) (lf 15906726059)) (lf 3227973))) (node (node (node (lf 1335443) (lf 95668450738200) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 8855446047466539712540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1089990970752647314) (lf 882810541734133802) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710259515480) (lf 93469628776486) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 7453250302387237781643) (lf 1008923975214694486) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12013838485) (lf 864791189650931766) (lf 12013838485) (lf 12013838485)) (node (lf 1794139) (lf 1062964968028889170) (lf 1794139) (lf 1794139)) (node (lf 1056831) (lf 120959433146436) (lf 1056831) (lf 1056831))) (node (node (lf 14429905047) (lf 123151745450000) (lf 14429905047) (lf 14429905047)) (node (lf 12953559227) (lf 1080977167783460942) (lf 12953559227) (lf 12953559227)) (node (lf 1153045214564909216) (lf 8117369107938839773192) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3375389)) (node (node (lf 778273) (lf 1117005965339246616) (lf 778273) (lf 778273)) (node (lf 12175328519692063694914) (lf 1004411577682149384) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211023) (lf 90169885884436) (lf 7584211023) (lf 7584211023)) (lf 3195219))) (node (node (node (lf 13221568645) (lf 981874339434151964) (lf 13221568645) (lf 13221568645)) (node (lf 32438747488267) (lf 9297996775047603634216) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327403610133) (lf 778320) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389615675) (lf 103365502009386) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892706443) (lf 119852807421968) (lf 13892706443) (lf 13892706443)) (node (lf 65424633258023) (lf 8855446061760190873654) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956382669815962) (lf 630578718380752904) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958079) (lf 129756465823826) (lf 1958079) (lf 1958079))) (node (node (lf 6107144219) (lf 1135043453861691408) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 9298276019115222040654) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 7969885227341442498568) (lf 7852630117) (lf 7852630117)) (lf 3326245)) (node (node (lf 1564823) (lf 1080987063388209176) (lf 1564823) (lf 1564823)) (node (lf 15906463885) (lf 882810539720867852) (lf 15906463885) (lf 15906463885)) (node (lf 1657386792662171728) (lf 945837291111645204) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3375457))) (node (node (node (lf 13355835527) (lf 95668451049518) (lf 13355835527) (lf 13355835527)) (node (lf 4093943821) (lf 8265105207707556298792) (lf 4093943821) (lf 4093943821)) (node (lf 118211661586583) (lf 129755190755384) (lf 118211661586583) (lf 118211661586583)) (node (lf 68726792364093) (lf 8707709972986590625834) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3422724115) (lf 1008898681950502928) (lf 3422724115) (lf 3422724115)) (node (lf 35737953443865) (lf 8265105217603160948794) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709890977949) (lf 738665109437841416) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050817) (lf 1062952873400696888) (lf 17249050817) (lf 17249050817))) (node (node (lf 33537050976269) (lf 1008898681950502936) (lf 33537050976269) (lf 33537050976269)) (node (lf 614467) (lf 8265123247394833252438) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 7231862344203410636812) (lf 15503777959) (lf 15503777959)) (lf 3506487)) (node (node (lf 123158188531868) (lf 8264961085922410414108) (lf 123158188531868) (lf 123158188531868)) (node (lf 131405532717199) (lf 860290892853379092) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880275) (lf 97867541135396) (lf 16577880275) (lf 16577880275)) (lf 3277173)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10938941456) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553314) (lf 9298086840443081441308) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 102158438020456222141603906) (lf 909832139095752740) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986667575) (lf 8117414159328276348964) (lf 7986667575) (lf 7986667575))) (node (node (lf 11275411588) (lf 1080969474624847936) (lf 11275411588) (lf 11275411588)) (node (lf 11289920813158002606098) (lf 963865983540953134) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5973385241) (lf 972886377539240006) (lf 5973385241) (lf 5973385241)) (node (lf 139104664395965) (lf 107764756545596) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10182981046451145187332) (lf 1008911876090232848) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 9224227823600260169882) (lf 8265123235300205346880) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471084095537232) (lf 97865662087176) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3522833) (lf 9002983993249698086980) (lf 3522833) (lf 3522833))) (node (node (lf 103914386137229) (lf 105558753935384) (lf 103914386137229) (lf 103914386137229)) (node (lf 4765294601) (lf 115461539487826) (lf 4765294601) (lf 4765294601)) (node (lf 16846250155) (lf 134149814779916) (lf 16846250155) (lf 16846250155)) (lf 3424585))) (node (node (node (lf 1409359877) (lf 13086916632) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 8264925063722461151272) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933972369429) (lf 1098983323848310826) (lf 48933972369429) (lf 48933972369429)) (node (lf 13872528070710259286072) (lf 103365233573926) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1946296333) (lf 1008926176385433690) (lf 1946296333) (lf 1946296333)) (node (lf 16443220133) (lf 9150449851752004452406) (lf 16443220133) (lf 16443220133)) (node (lf 104576584825608357357961242) (lf 990910671653404760) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974943) (lf 115462009143366) (lf 974943) (lf 974943))) (node (node (lf 31337759301641) (lf 981902372551442448) (lf 31337759301641) (lf 31337759301641)) (node (lf 16980091067) (lf 8265105228598277226574) (lf 16980091067) (lf 16980091067)) (node (lf 942183) (lf 990866690986672136) (lf 942183) (lf 942183)) (lf 3490077)) (node (node (lf 188431) (lf 123151745450008) (lf 188431) (lf 188431)) (node (lf 14698537163) (lf 972852292678778888) (lf 14698537163) (lf 14698537163)) (node (lf 16175194343) (lf 93468420816916) (lf 16175194343) (lf 16175194343)) (lf 3342675))) (node (node (node (lf 11074183301) (lf 819747502097350696) (lf 11074183301) (lf 11074183301)) (node (lf 129204361715851) (lf 8265006128515753967656) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327135043605) (lf 14765514844) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599003) (lf 115460130095146) (lf 16980599003) (lf 16980599003))) (node (node (lf 9346855575561) (lf 138546786795536) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418983) (lf 9298239977124063477814) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555816989) (lf 6051198663690790535176) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067569) (lf 134154915053656) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361555) (lf 927827290380009496) (lf 10537361555) (lf 10537361555)) (node (lf 35738222010401) (lf 1117010363385823316) (lf 35738222010401) (lf 35738222010401)) (node (lf 7852564517) (lf 1062924286098538504) (lf 7852564517) (lf 7852564517)) (lf 3375405)) (node (node (lf 2214830097) (lf 1135039055815114776) (lf 2214830097) (lf 2214830097)) (node (lf 15906611341) (lf 945860934504169484) (lf 15906611341) (lf 15906611341)) (node (lf 16175194349) (lf 9002893894868871446548) (lf 16175194349) (lf 16175194349)) (lf 3490145))) (node (node (node (lf 1122313) (lf 1116988376039227438) (lf 1122313) (lf 1122313)) (node (lf 1351139265865924620) (lf 9150566937645734903848) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 9076798002144061472918) (lf 945860937725395004) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852565098911132447113276) (lf 103366038880306) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10403094675) (lf 95663149137936) (lf 10403094675) (lf 10403094675)) (node (lf 11511308765289750265880) (lf 927847081992372288) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16980386013) (lf 738665111048454152) (lf 16980386013) (lf 16980386013)) (node (lf 17248952545) (lf 1062957271447273528) (lf 17248952545) (lf 17248952545))) (node (node (lf 85835946946058649289785356) (lf 819750793317302296) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1663171) (lf 8855446079352376918102) (lf 1663171) (lf 1663171)) (node (lf 16712081577) (lf 8707610877302113878028) (lf 16712081577) (lf 16712081577)) (lf 3359035)) (node (node (lf 352291) (lf 8264979100320919928860) (lf 352291) (lf 352291)) (node (lf 1071978770998050958) (lf 945860935041040404) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16309182643) (lf 108862657576996) (lf 16309182643) (lf 16309182643)) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 102265520603152) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 1080949679992766492) (lf 127005338443943) (lf 127005338443943)) (node (lf 102158438020456222074355730) (lf 972867685841567780) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130743) (lf 9002893903664964468772) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403029131) (lf 981897979403911246) (lf 10403029131) (lf 10403029131)) (node (lf 16308953267) (lf 1116988373153251374) (lf 16308953267) (lf 16308953267)) (node (lf 66526963769369) (lf 972888576562495562) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445872513900345000124) (lf 118759872987196) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237015) (lf 113255335444496) (lf 1237015) (lf 1237015)) (node (lf 68723839311931) (lf 8855446067257749012544) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471083827036192) (lf 108860778528776) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3293461) (lf 1098993765584617552) (lf 3293461) (lf 3293461))) (node (node (lf 8117288054694580748428) (lf 1080969471201902616) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5973352517) (lf 666607518017028104) (lf 5973352517) (lf 5973352517)) (node (lf 8389533805) (lf 882782497342423052) (lf 8389533805) (lf 8389533805)) (lf 3260747))) (node (node (node (lf 2483134469) (lf 138549404860440) (lf 2483134469) (lf 2483134469)) (node (lf 11342766217) (lf 819747496795750440) (lf 11342766217) (lf 11342766217)) (node (lf 64327135158341) (lf 13154902084) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130777) (lf 118758396592166) (lf 16712130777) (lf 16712130777))) (node (node (lf 85771370446980) (lf 1135030262339436640) (lf 85771370446980) (lf 85771370446980)) (node (lf 134153036513444) (lf 1008906378532257846) (lf 134153036513444) (lf 134153036513444)) (node (lf 121510733439131) (lf 1062970465587028060) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105583) (lf 13556645962) (lf 2105583) (lf 2105583))) (node (node (lf 48932092846089) (lf 1008926169741606928) (lf 48932092846089) (lf 48932092846089)) (node (lf 139101174472861) (lf 8265123242996786741326) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990887) (lf 7453331357280361742344) (lf 1990887) (lf 1990887)) (lf 3473695)) (node (node (lf 1319063) (lf 981902372551442456) (lf 1319063) (lf 1319063)) (node (lf 14698504331) (lf 1098953083654496264) (lf 14698504331) (lf 14698504331)) (node (lf 16040943791) (lf 108861583835156) (lf 16040943791) (lf 16040943791)) (lf 3408215))) (node (node (node (lf 2617319431) (lf 981877088682983464) (lf 2617319431) (lf 2617319431)) (node (lf 1053944578863022218) (lf 8265069178910537269288) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 103367511432038939215151126) (lf 16376127604) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250203) (lf 134151828045866) (lf 16846250203) (lf 16846250203))) (node (node (lf 82209907356971112272592904) (lf 85767544340496) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1107989974220062870) (lf 8855301948771138011194) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725987057749) (lf 6936642379230459625480) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034785) (lf 7748515314347014651954) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627475) (lf 1116978477548142616) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705601568) (lf 1117012562409111636) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1958119) (lf 8117540244724680163336) (lf 1958119) (lf 1958119)) (lf 3408175)) (node (node (lf 4362346521) (lf 756690504942682140) (lf 4362346521) (lf 4362346521)) (node (lf 129757137682572) (lf 990896930777956364) (lf 129757137682572) (lf 129757137682572)) (node (lf 7986913395) (lf 9002983966861419020308) (lf 7986913395) (lf 7986913395)) (lf 3178861))) (node (node (node (lf 13745036271621) (lf 1008906383028650038) (lf 13745036271621) (lf 13745036271621)) (node (lf 96218744414351) (lf 9150666016837537234984) (lf 96218744414351) (lf 96218744414351)) (node (lf 5973401685) (lf 891820484734795844) (lf 5973401685) (lf 5973401685)) (node (lf 139105067245757) (lf 129754318340146) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14161207443) (lf 100061195714576) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 8855365002464456196160) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135030266232520860) (lf 9002749773083725561864) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3162371) (lf 990907372917112888) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663780156267462668) (lf 864791188308672536) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13222035588) (lf 8855446081551400173658) (lf 13222035588) (lf 13222035588)) (node (lf 16644882600) (lf 7231889365801174908940) (lf 16644882600) (lf 16644882600)) (lf 3375425)) (node (node (lf 1400995) (lf 864776895999770652) (lf 1400995) (lf 1400995)) (node (lf 7583965263) (lf 990896931314827284) (lf 7583965263) (lf 7583965263)) (node (lf 13724936103172250681444) (lf 118758262374436) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3506553)))) (node (node (node (node (lf 1335431) (lf 123156241842192) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 8265105201110486532124) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605361344659) (lf 12819152934) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781943) (lf 1062939679261327396) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624270987) (lf 1117005968225271886) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 8855446057362144362542) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15034163414) (lf 972892974609006674) (lf 15034163414) (lf 15034163414)) (node (lf 1056891) (lf 108864805060676) (lf 1056891) (lf 1056891))) (node (node (lf 12282159251) (lf 1080977167783411728) (lf 12282159251) (lf 12282159251)) (node (lf 4362575901) (lf 9298239982621621616704) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564942040) (lf 120955406614536) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3424537)) (node (node (lf 8117414157133615890572) (lf 963883575726948376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1477229060987322376) (lf 105012487716872) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 16980484331) (lf 846753701128798220) (lf 16980484331) (lf 16980484331)) (lf 3440975))) (node (node (node (lf 4630814725) (lf 864780749122306076) (lf 4630814725) (lf 4630814725)) (node (lf 3959808043) (lf 9297978760649094119464) (lf 3959808043) (lf 3959808043)) (node (lf 64327672078421) (lf 13288333382) (lf 64327672078421) (lf 64327672078421)) (node (lf 17249018073) (lf 990883183661088806) (lf 17249018073) (lf 17249018073))) (node (node (lf 3154255887) (lf 100059182202896) (lf 3154255887) (lf 3154255887)) (node (lf 134153036398740) (lf 8043744286519220420662) (lf 134153036398740) (lf 134153036398740)) (node (lf 9224371956933029675210) (lf 5460866824533992112136) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056383) (lf 15838576720) (lf 2056383) (lf 2056383))) (node (node (lf 84628054252200188107210760) (lf 1080987063388209168) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516155) (lf 9150593980134220103758) (lf 516155) (lf 516155)) (node (lf 1925283) (lf 9002857859474782650376) (lf 1925283) (lf 1925283)) (lf 3195173)) (node (node (lf 1269903) (lf 1008926169741606936) (lf 1269903) (lf 1269903)) (node (lf 15906463941) (lf 860280996711710732) (lf 15906463941) (lf 15906463941)) (node (lf 8855513644349823500462) (lf 120956211920916) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490139))) (node (node (node (lf 10134560903) (lf 819750800632234030) (lf 10134560903) (lf 10134560903)) (node (lf 7315218469) (lf 1008898681950863400) (lf 7315218469) (lf 7315218469)) (node (lf 119311441748119) (lf 12818448440) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 93463857528874) (lf 2072701) (lf 2072701))) (node (node (lf 10035389081661512712200) (lf 819747494782369808) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 66524816023607) (lf 1008908577555513402) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839366271999406669852) (lf 8707529810309797806088) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8657838145) (lf 8117540267814424346674) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698373275) (lf 864783491727163416) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231151776) (lf 1135030259721961556) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040911047) (lf 81373255860236) (lf 16040911047) (lf 16040911047)) (lf 3309875)) (node (node (lf 6510092321) (lf 9297915703657241051164) (lf 6510092321) (lf 6510092321)) (node (lf 100949364644900102929465358) (lf 860280997248581652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 93469494558756) (lf 16577896691) (lf 16577896691)) (lf 3482023))) (node (node (node (lf 2751602697) (lf 927843788759089210) (lf 2751602697) (lf 2751602697)) (node (lf 1071961176664260774) (lf 837765193840148526) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332287348761) (lf 990899676537126980) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224719085) (lf 13288128568) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7748434236364146507923) (lf 1135007169977434128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 981890277923520576) (lf 103916399648939) (lf 103916399648939)) (node (lf 778327) (lf 8707610875103090622472) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 7969885260326791331908) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230805) (lf 981884780365135896) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023109831) (lf 9298239996915272777818) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 103363488743436) (lf 7181262891) (lf 7181262891)) (lf 3506497)) (node (node (lf 6778331173) (lf 9150449837458353291292) (lf 6778331173) (lf 6778331173)) (node (lf 62127843434513) (lf 1098959680724262932) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936103172250566740) (lf 846766893926121508) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3375485))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 8265069172313467502620) (lf 30239724216359) (lf 30239724216359)) (node (lf 12396716473473078771728) (lf 882810541331480612) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 138555110105330) (lf 1062939679261130788) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 92368171745412) (lf 1135009371618508858) (lf 92368171745412) (lf 92368171745412)) (node (lf 32439284424723) (lf 8855301942174068244526) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526963769429) (lf 108864469598278) (lf 66526963769429) (lf 66526963769429)) (node (lf 141304224522429) (lf 14764703800) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10182981046451145187346) (lf 927847081589604368) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 9224227824150620029098) (lf 8043744292016778559552) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 8117333079141820743688) (lf 1827023) (lf 1827023)) (node (lf 3440913) (lf 7969939303522319876164) (lf 3440913) (lf 3440913))) (node (node (lf 121506840682645) (lf 102260219002904) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035945575395639430) (lf 105015306608690) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 118756651761676) (lf 16040943819) (lf 16040943819)) (lf 3260741))) (node (node (node (lf 7158066364012550996100) (lf 102265520603160) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 9298167905236374257692) (lf 1384489) (lf 1384489)) (node (lf 8929206034056095482002) (lf 945860936517435434) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515448) (lf 6936741474914936373286) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1155085) (lf 1008923977362178134) (lf 1155085) (lf 1155085)) (node (lf 16443138213) (lf 8043645207327418089526) (lf 16443138213) (lf 16443138213)) (node (lf 51133398278219) (lf 1098993770618060882) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007727) (lf 129755526299716) (lf 1007727) (lf 1007727))) (node (node (lf 963870385950048390) (lf 131948912214032) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115557187741) (lf 1117005965339295822) (lf 106115557187741) (lf 106115557187741)) (node (lf 876645) (lf 9002812823478508863496) (lf 876645) (lf 876645)) (lf 3391773)) (node (node (lf 221207) (lf 1135020364117164056) (lf 221207) (lf 221207)) (node (lf 12175256455500754599946) (lf 105012487913480) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584210991) (lf 7748371182666264117268) (lf 7584210991) (lf 7584210991)) (lf 3227987))) (node (node (node (lf 10000375941) (lf 1008895937198424092) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 7600923341861002149928) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 64327672045637) (lf 14094426194) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255135803) (lf 107763548586026) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745222791) (lf 123151744958480) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 9150593966940080570422) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 6936606350433440595976) (lf 1810525) (lf 1810525)) (node (lf 9445859000902036996286) (lf 134154512400466) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3959644179) (lf 819740897712504856) (lf 3959644179) (lf 3959644179)) (node (lf 1564855) (lf 981902372551442516) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 9002902895471056437256) (lf 7315693637) (lf 7315693637)) (lf 3162407)) (node (node (lf 1564815) (lf 1117015860944044056) (lf 1564815) (lf 1564815)) (node (lf 15906611397) (lf 891817738975625228) (lf 15906611397) (lf 15906611397)) (node (lf 13577380161132323242064) (lf 990873288056438804) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3408225))) (node (node (node (lf 11208417415) (lf 981880387217866798) (lf 11208417415) (lf 11208417415)) (node (lf 7315365925) (lf 8855401018067335692328) (lf 7315365925) (lf 7315365925)) (node (lf 9076798002144061571270) (lf 134153237332024) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658419772) (lf 8707746001783609655338) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5570207763) (lf 1080956277062172688) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023593) (lf 8265123232001670463546) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353243) (lf 6936714436824497684488) (lf 16980353243) (lf 16980353243)) (node (lf 17249018097) (lf 891820483057057848) (lf 17249018097) (lf 17249018097))) (node (node (lf 51129237020685) (lf 1080956277062172696) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 8855419057754612645974) (lf 680003) (lf 680003)) (node (lf 16712081639) (lf 738667310071709708) (lf 16712081639) (lf 16712081639)) (lf 3178809)) (node (node (lf 1335331) (lf 9150404801462079504412) (lf 1335331) (lf 1335331)) (node (lf 131405532684431) (lf 846758100181942292) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880243) (lf 11006312484) (lf 16577880243) (lf 16577880243)) (lf 3309941)))) (node (node (node (node (lf 1106053) (lf 89620666875920) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 963856087936303132) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102157552558725185994768402) (lf 945860936114782244) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130803) (lf 882795692287361060) (lf 16712130803) (lf 16712130803))) (node (node (lf 5033271307) (lf 1135012670153392192) (lf 5033271307) (lf 5033271307)) (node (lf 11289920815357025861650) (lf 981880382318870574) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 66526426865689) (lf 1004421477447696454) (lf 66526426865689) (lf 66526426865689)) (node (lf 139104127525053) (lf 108864268189756) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10537312403) (lf 1080969471201902608) (lf 10537312403) (lf 10537312403)) (node (lf 1548349) (lf 8855419045659984740416) (lf 1548349) (lf 1548349)) (node (lf 106389051217826615441096736) (lf 9127264264) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3178773) (lf 9003074065242245660740) (lf 3178773) (lf 3178773))) (node (node (lf 121506572181645) (lf 963875879145439256) (lf 121506572181645) (lf 121506572181645)) (node (lf 5973352519) (lf 118760074371160) (lf 5973352519) (lf 5973352519)) (node (lf 15772246187) (lf 6936777489418304241676) (lf 15772246187) (lf 15772246187)) (lf 3457353))) (node (node (node (lf 2483101701) (lf 119857706909720) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 9297942731852075089960) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132995625029) (lf 12819251250) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710125068344) (lf 107763280150566) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 9887580933094851559428) (lf 1080983768276009050) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16443220117) (lf 9298023804341949300790) (lf 16443220117) (lf 16443220117)) (node (lf 104576584825608357357895706) (lf 1062968266563772504) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138689183988937637950) (lf 118760544075846) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 31337759285257) (lf 1008923970718318608) (lf 31337759285257) (lf 31337759285257)) (node (lf 139100906021021) (lf 8855401038958056620110) (lf 139100906021021) (lf 139100906021021)) (node (lf 942187) (lf 1062924286098341896) (lf 942187) (lf 942187)) (lf 3522845)) (node (node (lf 778263) (lf 131948912214040) (lf 778263) (lf 778263)) (node (lf 15772278987) (lf 1004421473286946824) (lf 15772278987) (lf 15772278987)) (node (lf 16175194319) (lf 9932570644) (lf 16175194319) (lf 16175194319)) (lf 3490133))) (node (node (node (lf 13221666949) (lf 837761900606865448) (lf 13221666949) (lf 13221666949)) (node (lf 837765199679471754) (lf 8855301938875533361192) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102762974726248130400632900) (lf 14764728412) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980598971) (lf 118758665027626) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143082815497) (lf 837755296490422288) (lf 18143082815497) (lf 18143082815497)) (node (lf 855784546461073558) (lf 7600923351756606799930) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725718605909) (lf 6272559592575707807752) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067553) (lf 129757136912476) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361547) (lf 85767544340504) (lf 10537361547) (lf 10537361547)) (node (lf 11806208975238779568160) (lf 1135024762163740756) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6778560549) (lf 1098953083654373384) (lf 6778560549) (lf 6778560549)) (lf 3391789)) (node (node (lf 4362346525) (lf 1135043453861691416) (lf 4362346525) (lf 4362346525)) (node (lf 129757137682628) (lf 945832893937762316) (lf 129757137682628) (lf 129757137682628)) (node (lf 17248952557) (lf 7969939277134040809492) (lf 17248952557) (lf 17248952557)) (lf 3514795))) (node (node (node (lf 13745036271623) (lf 1135002774548742190) (lf 13745036271623) (lf 13745036271623)) (node (lf 1433647) (lf 8855446054063609479208) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 945859282216828988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792886373586534460) (lf 107764085456946) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12013707411) (lf 981880382318559248) (lf 12013707411) (lf 12013707411)) (node (lf 11511308769138242289688) (lf 7896134310629814681664) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 15101304989) (lf 7969732104954111623176) (lf 15101304989) (lf 15101304989)) (node (lf 17248952513) (lf 108857020432440) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127537679366701088780) (lf 837765192095219736) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1728707) (lf 9150593984532266614870) (lf 1728707) (lf 1728707)) (node (lf 16644964582) (lf 93467883945996) (lf 16644964582) (lf 16644964582)) (lf 3391803)) (node (node (lf 417827) (lf 8855274910680699322396) (lf 417827) (lf 417827)) (node (lf 1071978770998018190) (lf 945837291984273428) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9224480056519836713138) (lf 111061680865316) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3408249)))) (node (node (node (node (lf 1597573) (lf 105564055535632) (lf 1597573) (lf 1597573)) (node (lf 100616656707719) (lf 1116978477548601372) (lf 100616656707719) (lf 100616656707719)) (node (lf 133605361377491) (lf 990896932388569124) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 8117459195324550135844) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476770955) (lf 1008919577168183374) (lf 11476770955) (lf 11476770955)) (node (lf 12550824083) (lf 1135002771931168814) (lf 12550824083) (lf 12550824083)) (node (lf 8120901657) (lf 1098989367538212938) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513899808129212) (lf 120958896275516) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3691192343) (lf 963883575726948368) (lf 3691192343) (lf 3691192343)) (node (lf 4094124061) (lf 9150593972437638709312) (lf 4094124061) (lf 4094124061)) (node (lf 141302345474265) (lf 9127460872) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326229) (lf 1062968266563715152) (lf 3326229) (lf 3326229))) (node (node (lf 8117414157133615939732) (lf 1116998268757737496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5436383241) (lf 738665112055087112) (lf 5436383241) (lf 5436383241)) (node (lf 13429788193594314408036) (lf 891789696731381772) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293515))) (node (node (node (lf 4630618117) (lf 756694358065217564) (lf 4630618117) (lf 4630618117)) (node (lf 11342749833) (lf 8264961092519480180776) (lf 11342749833) (lf 11342749833)) (node (lf 46734814781461) (lf 13154115652) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018101) (lf 129753513033766) (lf 17249018101) (lf 17249018101))) (node (node (lf 1171471) (lf 1135043456478969976) (lf 1171471) (lf 1171471)) (node (lf 134153036513428) (lf 1080963973643927606) (lf 134153036513428) (lf 134153036513428)) (node (lf 138003542139083) (lf 1098999268176199772) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105535) (lf 14093533264) (lf 2105535) (lf 2105535))) (node (node (lf 84628054144109948558278664) (lf 1080983764853276688) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16980091037) (lf 9150566958536455831630) (lf 16980091037) (lf 16980091037)) (node (lf 1892547) (lf 846751502105542664) (lf 1892547) (lf 1892547)) (lf 3490079)) (node (node (lf 1319055) (lf 1008923970718318616) (lf 1319055) (lf 1319055)) (node (lf 129207314800843) (lf 860268902083624972) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 9932767252) (lf 16040911055) (lf 16040911055)) (lf 3424599))) (node (node (node (lf 4764803079) (lf 1008898686447255592) (lf 4764803079) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 9150512894450206359592) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 103367511432038939215052822) (lf 105015306289202) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250171) (lf 6936777505910978658346) (lf 16846250171) (lf 16846250171))) (node (node (lf 10035389073414974177288) (lf 1008892084880637968) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653868811560468630) (lf 9298023806540972556346) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555767837) (lf 7305577260705321746440) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034753) (lf 8117459203021131530290) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111123) (lf 1134992876326060056) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705568800) (lf 1135026961187029076) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 2023655) (lf 8707836055084459556872) (lf 2023655) (lf 2023655)) (lf 3506479)) (node (node (lf 6509830169) (lf 8264898035527627112476) (lf 6509830169) (lf 6509830169)) (node (lf 1062970471896088716) (lf 1098983321835044876) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7852679251) (lf 91270471270436) (lf 7852679251) (lf 7852679251)) (lf 3244397))) (node (node (node (lf 1677795333) (lf 1080963977066709046) (lf 1677795333) (lf 1677795333)) (node (lf 131403384971431) (lf 9298239969427482083368) (lf 131403384971431) (lf 131403384971431)) (node (lf 66526426882133) (lf 909834883244310596) (lf 66526426882133) (lf 66526426882133)) (node (lf 139105067180253) (lf 134152364916786) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12013756563) (lf 1008906378532012048) (lf 12013756563) (lf 12013756563)) (node (lf 67623924949035) (lf 9150512907644345892928) (lf 67623924949035) (lf 67623924949035)) (node (lf 1826911) (lf 91268592222216) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 7305793462074738245692) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736230924) (lf 927841584031383576) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 9150593986731289870426) (lf 1630279) (lf 1630279)) (node (lf 16644964520) (lf 765688907835981836) (lf 16644964520) (lf 16644964520)) (lf 3408193)) (node (node (lf 1466531) (lf 8043645193033766928412) (lf 1466531) (lf 1466531)) (node (lf 5436465169) (lf 990873288258060308) (lf 5436465169) (lf 5436465169)) (node (lf 13724936103172250681428) (lf 120957285662756) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3539321)))) (node (node (node (node (lf 1597575) (lf 131952334995472) (lf 1597575) (lf 1597575)) (node (lf 8486322024707362447522) (lf 8265123215508996046876) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1089990970954113218) (lf 12819185706) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577650871) (lf 8117513238520078680100) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476885643) (lf 1135020366734786638) (lf 11476885643) (lf 11476885643)) (node (lf 12685041829) (lf 837769591886659638) (lf 12685041829) (lf 12685041829)) (node (lf 136354476007638) (lf 990907379560972370) (lf 136354476007638) (lf 136354476007638)) (node (lf 1056887) (lf 13153992772) (lf 1056887) (lf 1056887))) (node (node (lf 14429642899) (lf 1117005965339246608) (lf 14429642899) (lf 14429642899)) (node (lf 8389140541) (lf 963883575726997582) (lf 8389140541) (lf 8389140541)) (node (lf 1013431976714764448) (lf 129751499767816) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3473689)) (node (node (lf 270363) (lf 981897974504865816) (lf 270363) (lf 270363)) (node (lf 1477229061658427400) (lf 882780300131205128) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 16980517101) (lf 8707745985290935238668) (lf 16980517101) (lf 16980517101)) (lf 3490127))) (node (node (node (lf 9463472261) (lf 927831143905607708) (lf 9463472261) (lf 9463472261)) (node (lf 3154468875) (lf 8264979106917989695528) (lf 3154468875) (lf 3154468875)) (node (lf 51133264076821) (lf 13556768842) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153058410315284696) (lf 1062940778772758566) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5301739535) (lf 105557411430416) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 8265105215404137693238) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 6051162634893771505672) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023663) (lf 16375513168) (lf 2023663) (lf 2023663))) (node (node (lf 84628054252200188107194376) (lf 1135030259721961488) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516151) (lf 9298167932724164952142) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 7969876220142187741192) (lf 1990851) (lf 1990851)) (lf 3227941)) (node (node (lf 1564827) (lf 1080983764853276696) (lf 1564827) (lf 1564827)) (node (lf 13624713357) (lf 12818939916) (lf 13624713357) (lf 13624713357)) (node (lf 1974385) (lf 129752305074196) (lf 1974385) (lf 1974385)) (lf 3244381))) (node (node (node (lf 11208302727) (lf 837765199141748782) (lf 11208302727) (lf 11208302727)) (node (lf 4093992973) (lf 1080956277062533160) (lf 4093992973) (lf 4093992973)) (node (lf 135804250415303) (lf 115461539381304) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329366109) (lf 1062942977796014122) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1204243) (lf 864783491727163408) (lf 1204243) (lf 1204243)) (node (lf 31339772715033) (lf 1080966172667183162) (lf 31339772715033) (lf 31339772715033)) (node (lf 12839492372788973043740) (lf 9002677715489687502856) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17249050873) (lf 882808885621522488) (lf 17249050873) (lf 17249050873))) (node (node (lf 8043618171440365453450) (lf 927833887449874456) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 140750441922720) (lf 1117024657037197396) (lf 140750441922720) (lf 140750441922720)) (node (lf 16040911015) (lf 6272631652368769122316) (lf 16040911015) (lf 16040911015)) (lf 3326259)) (node (node (lf 12953329821) (lf 783712102706954268) (lf 12953329821) (lf 12953329821)) (node (lf 100949364644900102929432590) (lf 12819005460) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846332147) (lf 6936741473815424745508) (lf 16846332147) (lf 16846332147)) (lf 3506545))) (node (node (node (lf 2751668233) (lf 102265520816186) (lf 2751668233) (lf 2751668233)) (node (lf 1071961176664260750) (lf 8855274920576303972398) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120901719) (lf 1062957277017636932) (lf 8120901719) (lf 8120901719)) (node (lf 141304224719069) (lf 13556596792) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1220629) (lf 864793387331960848) (lf 1220629) (lf 1220629)) (node (lf 138001394393267) (lf 1008911876090396736) (lf 138001394393267) (lf 138001394393267)) (node (lf 778319) (lf 93467615510536) (lf 778319) (lf 778319)) (node (lf 3244301) (lf 9002902928456405270596) (lf 3244301) (lf 3244301))) (node (node (lf 103914386186381) (lf 1008906378532012056) (lf 103914386186381) (lf 103914386186381)) (node (lf 118211393151111) (lf 9150666047623862812768) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040960235) (lf 107761535320076) (lf 16040960235) (lf 16040960235)) (lf 3522881)) (node (node (lf 10773348921001831055364) (lf 9298023790048298139676) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7584096337) (lf 860280998322323492) (lf 7584096337) (lf 7584096337)) (node (lf 139104933028083) (lf 882795691481956388) (lf 139104933028083) (lf 139104933028083)) (lf 3391869))))) (node (node (node (node (node (lf 155655) (lf 92369916026920) (lf 155655) (lf 155655)) (node (lf 30239321546759) (lf 8855364982673246896156) (lf 30239321546759) (lf 30239321546759)) (node (lf 1728595) (lf 882795693293994020) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 7231970443788607258660) (lf 8121147479) (lf 8121147479))) (node (node (lf 92368171745412) (lf 981890282822516800) (lf 92368171745412) (lf 92368171745412)) (node (lf 63225878470707) (lf 9298023799943902789678) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332287332377) (lf 122608834707526) (lf 53332287332377) (lf 53332287332377)) (node (lf 139104664527069) (lf 15838576696) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10182981044251920580612) (lf 105558753935376) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150620029082) (lf 8265105220901695832128) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 8707628889501600137224) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 9002956971651933814852) (lf 3457297) (lf 3457297))) (node (node (lf 103914654638221) (lf 1135009369000722456) (lf 103914654638221) (lf 103914654638221)) (node (lf 5436399685) (lf 12818571320) (lf 5436399685) (lf 5436399685)) (node (lf 16040943787) (lf 120955675049996) (lf 16040943787) (lf 16040943787)) (lf 3293509))) (node (node (node (lf 1089541) (lf 113260637044760) (lf 1089541) (lf 1089541)) (node (lf 31338833174565) (lf 9298239962830412316700) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933972369477) (lf 972870984376451114) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445950812216) (lf 97867675353126) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15944059559947) (lf 1080981569252753494) (lf 15944059559947) (lf 15944059559947)) (node (lf 16443138197) (lf 8265006136212335362102) (lf 16443138197) (lf 16443138197)) (node (lf 67626206978123) (lf 1098993765584724050) (lf 67626206978123) (lf 67626206978123)) (node (lf 1007711) (lf 134153572876356) (lf 1007711) (lf 1007711))) (node (node (lf 13745439023113) (lf 136347495596048) (lf 13745439023113) (lf 13745439023113)) (node (lf 139101174472891) (lf 1135020364117213262) (lf 139101174472891) (lf 139101174472891)) (node (lf 942181) (lf 846751500763332616) (lf 942181) (lf 942181)) (lf 3440925)) (node (node (lf 221199) (lf 117653516222488) (lf 221199) (lf 221199)) (node (lf 12175328519691862294538) (lf 122604673957896) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449731119) (lf 8117306064141126238228) (lf 7449731119) (lf 7449731119)) (lf 3277139))) (node (node (node (lf 11074117765) (lf 1134996726765027356) (lf 11074117765) (lf 11074117765)) (node (lf 102816082649227) (lf 864783493069537320) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995510293) (lf 14497079384) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599027) (lf 108863060230186) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706439) (lf 131948911722512) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730988573316399126) (lf 9298167919530025418806) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332555817045) (lf 7231754255613330292744) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105473) (lf 120960775323736) (lf 2105473) (lf 2105473))) (node (node (lf 3959644171) (lf 837755296490422296) (lf 3959644171) (lf 3959644171)) (node (lf 1564847) (lf 1008923970718318676) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 9002920909869565952008) (lf 7315693605) (lf 7315693605)) (lf 3211559)) (node (node (lf 8191210140627507527822) (lf 1135030259721961496) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14832672909) (lf 909832137485139980) (lf 14832672909) (lf 14832672909)) (node (lf 1657395039200723024) (lf 7748515297854340235284) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3440993))) (node (node (node (lf 13355901063) (lf 1008901984982138926) (lf 13355901063) (lf 13355901063)) (node (lf 7315169293) (lf 8265123222106065813544) (lf 7315169293) (lf 7315169293)) (node (lf 8191327264458147414166) (lf 882810542942093372) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658288700) (lf 1062942977796210730) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570453523) (lf 1116985074618007568) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023577) (lf 8855446063959214129210) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832853149) (lf 7231862342004387381256) (lf 14832853149) (lf 14832853149)) (node (lf 17249018081) (lf 107757508788280) (lf 17249018081) (lf 17249018081))) (node (node (lf 51131384569877) (lf 1116985074618007576) (lf 51131384569877) (lf 51131384569877)) (node (lf 1614019) (lf 9150566962934502342742) (lf 1614019) (lf 1614019)) (node (lf 16175128745) (lf 91268860657676) (lf 16175128745) (lf 16175128745)) (lf 3211577)) (node (node (lf 303139) (lf 7084387479601361141788) (lf 303139) (lf 303139)) (node (lf 1071978770998051014) (lf 882786897200971796) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315731) (lf 103365099356196) (lf 16846315731) (lf 16846315731)) (lf 3342709)))) (node (node (node (node (lf 1138821) (lf 92369915805712) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 981870486714220572) (lf 100617059377319) (lf 100617059377319)) (node (lf 102158438002440724053245970) (lf 945846088077295652) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130791) (lf 7969876235535350530084) (lf 16712130791) (lf 16712130791))) (node (node (lf 5033517067) (lf 113260637093966) (lf 5033517067) (lf 5033517067)) (node (lf 12550856883) (lf 1008901980485746734) (lf 12550856883) (lf 12550856883)) (node (lf 8120967257) (lf 990900776048754758) (lf 8120967257) (lf 8120967257)) (node (lf 9445872513900345131228) (lf 12617121852) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537312389) (lf 1116998268757737488) (lf 10537312389) (lf 10537312389)) (node (lf 4362575931) (lf 9150566950839874437184) (lf 4362575931) (lf 4362575931)) (node (lf 106390194929471084095537184) (lf 103363220307976) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3227925) (lf 972886377069412422) (lf 3227925) (lf 3227925))) (node (node (lf 121508719730837) (lf 981890277923356696) (lf 121508719730837) (lf 121508719730837)) (node (lf 5436399625) (lf 120959097626716) (lf 5436399625) (lf 5436399625)) (node (lf 9224444023324234301610) (lf 8707664920497642422284) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162443))) (node (node (node (lf 4630585349) (lf 123156241842200) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 7084369471799921393704) (lf 92919941079177) (lf 92919941079177)) (node (lf 64327672045651) (lf 1564728) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130805) (lf 11140726822) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537246859) (lf 1117012565295038554) (lf 10537246859) (lf 10537246859)) (node (lf 16443023509) (lf 7896134305132256542774) (lf 16443023509) (lf 16443023509)) (node (lf 121510733439179) (lf 1098997064119607384) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 129755660517446) (lf 2105595) (lf 2105595))) (node (node (lf 48929945329673) (lf 1080981565829988368) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559197) (lf 9150548944137946316878) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 7231970428395444469768) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007)) (node (node (lf 86441664369572614215221262) (lf 136347495596056) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13893197963) (lf 990866691188293640) (lf 13893197963) (lf 13893197963)) (node (lf 16175194287) (lf 103364025614356) (lf 16175194287) (lf 16175194287)) (lf 3539285))) (node (node (node (lf 13221798021) (lf 864783498371137576) (lf 13221798021) (lf 13221798021)) (node (lf 1053944579064422562) (lf 9150449844055423057960) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102762974726248130400632852) (lf 15839256684) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315739) (lf 120957688315946) (lf 16846315739) (lf 16846315739))) (node (node (lf 44531361882121) (lf 864776894657298448) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974220161190) (lf 864793388674187322) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 51133398294557) (lf 81372987424776) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067521) (lf 134155183489116) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550643867) (lf 1008892084880637976) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705601592) (lf 1008926169741606996) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 8117513223126915891208) (lf 1892455) (lf 1892455)) (lf 3457325)) (node (node (lf 6509830173) (lf 6420223628153316507676) (lf 6509830173) (lf 6509830173)) (node (lf 120959836651660) (lf 972882532268441612) (lf 120959836651660) (lf 120959836651660)) (node (lf 140753663541484) (lf 9002956945263654748180) (lf 140753663541484) (lf 140753663541484)) (lf 3539297))) (node (node (node (lf 22541129293831) (lf 927841589735833654) (lf 22541129293831) (lf 22541129293831)) (node (lf 25841409253391) (lf 9150593959243499175976) (lf 25841409253391) (lf 25841409253391)) (node (lf 1777753) (lf 990895278490615868) (lf 1777753) (lf 1777753)) (node (lf 139105067245805) (lf 11946033202) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14161191059) (lf 1080959575597105168) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 8043708263219759530048) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 8117306057544056471560) (lf 139103322218653) (lf 139103322218653)) (node (lf 17248821441) (lf 115454224498744) (lf 17248821441) (lf 17248821441))) (node (node (lf 85837127663781805736280084) (lf 864786790262095896) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 9298167937122211463254) (lf 1613893) (lf 1613893)) (node (lf 136355549855912) (lf 765688906225369100) (lf 136355549855912) (lf 136355549855912)) (lf 3506491)) (node (node (lf 1351843) (lf 9297996768450533867548) (lf 1351843) (lf 1351843)) (node (lf 8781650092016033906830) (lf 972882532805312532) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 11006509092) (lf 2007157) (lf 2007157)) (lf 3424633)))) (node (node (node (node (lf 1138823) (lf 113260637044752) (lf 1138823) (lf 1138823)) (node (lf 127005875314855) (lf 1134992876326518812) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410953375891) (lf 1062954526426628132) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 9002902910864219226148) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624254603) (lf 1008919579315667022) (lf 13624254603) (lf 13624254603)) (node (lf 16308986035) (lf 8043744282121173909550) (lf 16308986035) (lf 16308986035)) (node (lf 136904298930391) (lf 122610042732624) (lf 136904298930391) (lf 136904298930391)) (node (lf 9335178535360133824700) (lf 129754989428796) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5838675991) (lf 981897974504865808) (lf 5838675991) (lf 5838675991)) (node (lf 8389107771) (lf 9298167925027583557696) (lf 8389107771) (lf 8389107771)) (node (lf 123709890961569) (lf 115457848393736) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375385) (lf 9002984000946279481426) (lf 3375385) (lf 3375385))) (node (node (lf 8117414157133615939724) (lf 1135012667535654936) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5973254153) (lf 860280996443275272) (lf 5973254153) (lf 5973254153)) (node (lf 139104396091627) (lf 76971183112204) (lf 139104396091627) (lf 139104396091627)) (lf 3342667))) (node (node (node (lf 2483200005) (lf 783715955829489692) (lf 2483200005) (lf 2483200005)) (node (lf 92919873962120) (lf 8855256902879259574312) (lf 92919873962120) (lf 92919873962120)) (node (lf 64327135158293) (lf 14966882372) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956283609) (lf 134151559610406) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1140973579) (lf 85763786211344) (lf 1140973579) (lf 1140973579)) (node (lf 134152365310100) (lf 1116992771199762486) (lf 134152365310100) (lf 134152365310100)) (node (lf 138003407855819) (lf 1098999263142862940) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056439) (lf 14496235600) (lf 2056439) (lf 2056439))) (node (node (lf 84628054252200188107210772) (lf 1117012562409111568) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1135012671898730652) (lf 9298140911126400680014) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892515) (lf 8117414143935113560072) (lf 1892515) (lf 1892515)) (lf 3522847)) (node (node (lf 1564833) (lf 1080981565829988376) (lf 1564833) (lf 1564833)) (node (lf 8634058124478159274122) (lf 666609717040283660) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 115458653700116) (lf 16040911023) (lf 16040911023)) (lf 3359067))) (node (node (node (lf 4765048839) (lf 1116985077504344104) (lf 4765048839) (lf 4765048839)) (node (lf 4093992997) (lf 9298086847040151207976) (lf 4093992997) (lf 4093992997)) (node (lf 119311441748167) (lf 945860937054306354) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846119099) (lf 846770192461004842) (lf 16846119099) (lf 16846119099))) (node (node (lf 10035389081661512728588) (lf 1080949679992307728) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 35737953558569) (lf 8265069188806141919290) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057693) (lf 7453151213295266594824) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969249) (lf 7969939293626715226162) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627467) (lf 819747494782369816) (lf 12550627467) (lf 12550627467)) (node (lf 106115624304800) (lf 1080987063388209236) (lf 106115624304800) (lf 106115624304800)) (node (lf 1892551) (lf 9003001974662858768392) (lf 1892551) (lf 1892551)) (lf 3162419)) (node (node (lf 4362346513) (lf 8855193845887406506012) (lf 4362346513) (lf 4362346513)) (node (lf 129757137633420) (lf 1098955282677751820) (lf 129757137633420) (lf 129757137633420)) (node (lf 7852679219) (lf 747687703466000420) (lf 7852679219) (lf 7852679219)) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 1135007172595253302) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403384971407) (lf 9298275998224501112872) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106603545) (lf 945863680263340100) (lf 48934106603545) (lf 48934106603545)) (node (lf 139105067180221) (lf 12616958008) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14161240211) (lf 1080963973643681808) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 9298086860234290741312) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 6936723444023752441864) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 882808886426894396) (lf 3293443) (lf 3293443))) (node (node (lf 86322065875085) (lf 100061195714584) (lf 86322065875085) (lf 86322065875085)) (node (lf 5839118407) (lf 9298167939321234718810) (lf 5839118407) (lf 5839118407)) (node (lf 1925227) (lf 97865930522636) (lf 1925227) (lf 1925227)) (lf 3440961)) (node (node (lf 1351717) (lf 8265006121918684200988) (lf 1351717) (lf 1351717)) (node (lf 62128917192783) (lf 1062954525352886292) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724918087124272316500) (lf 129753378816036) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 138549404860432) (lf 1204363) (lf 1204363)) (node (lf 8486285992611741450374) (lf 9150566931048665137180) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 981902380672499858) (lf 105014769418282) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 9002956954059747770404) (lf 2039929) (lf 2039929))) (node (node (lf 13624369291) (lf 119857706909780) (lf 13624369291) (lf 13624369291)) (node (lf 12685041813) (lf 9297996782744185028662) (lf 12685041813) (lf 12685041813)) (node (lf 16644776150) (lf 990907373118521426) (lf 16644776150) (lf 16644776150)) (node (lf 1056879) (lf 115461874925636) (lf 1056879) (lf 1056879))) (node (node (lf 12282159239) (lf 1135020364117164048) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311901) (lf 981897974504915022) (lf 68723839311901) (lf 68723839311901)) (node (lf 9445746397716005191840) (lf 134149546344456) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3490073)) (node (node (lf 270359) (lf 1008919572671741976) (lf 270359) (lf 270359)) (node (lf 1477229061658411016) (lf 891817738707189768) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 138554573168874) (lf 972854491232206860) (lf 138554573168874) (lf 138554573168874)) (lf 3211601))) (node (node (node (lf 10000343173) (lf 85767544397852) (lf 10000343173) (lf 10000343173)) (node (lf 3959775243) (lf 8855274917277769089064) (lf 3959775243) (lf 3959775243)) (node (lf 64327403610181) (lf 655423) (lf 64327403610181) (lf 64327403610181)) (node (lf 2056315) (lf 97867943788586) (lf 2056315) (lf 2056315))) (node (node (lf 5301985295) (lf 113254932348944) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 8265123229802647207990) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 6272523563778688778248) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023615) (lf 118761349382226) (lf 2023615) (lf 2023615))) (node (node (lf 1269787) (lf 1117024657037197328) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 9150666037728258162766) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 8707745983091911983112) (lf 1990819) (lf 1990819)) (lf 3260709)) (node (node (lf 1826971) (lf 1117012562409111576) (lf 1826971) (lf 1826971)) (node (lf 15906611403) (lf 860285394758287372) (lf 15906611403) (lf 15906611403)) (node (lf 70926084186193) (lf 134150351650836) (lf 70926084186193) (lf 70926084186193)) (lf 3277149))) (node (node (node (lf 13355786375) (lf 864786796906020910) (lf 13355786375) (lf 13355786375)) (node (lf 7315365931) (lf 1116985074618368040) (lf 7315365931) (lf 7315365931)) (node (lf 119311441649815) (lf 115455096930360) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329366077) (lf 846770193803214890) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1543675923) (lf 927833887449874448) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136297) (lf 1135009369000935482) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305051) (lf 6272631650169745866760) (lf 15101305051) (lf 15101305051)) (node (lf 17249050865) (lf 891816085010481208) (lf 17249050865) (lf 17249050865))) (node (node (lf 1286173) (lf 92364614205464) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 1135039055815114836) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 90169349013516) (lf 16577781959) (lf 16577781959)) (lf 3359031)) (node (node (lf 15100813469) (lf 7084369465202851627036) (lf 15100813469) (lf 15100813469)) (node (lf 131405532717255) (lf 860285395295158292) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662547) (lf 7231889378995314442276) (lf 16443662547) (lf 16443662547)) (lf 3539313))) (node (node (node (lf 79790579942186610048679940) (lf 981886984287633466) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1071961176664227982) (lf 7600923345159537033262) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5973401625) (lf 1062957271447494724) (lf 5973401625) (lf 5973401625)) (node (lf 141304224719037) (lf 655416) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 46731190509587) (lf 981886979388424208) (lf 46731190509587) (lf 46731190509587)) (node (lf 138001394393259) (lf 1080969471202066496) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843423) (lf 6936741458422261956616) (lf 1843423) (lf 1843423)) (node (lf 3326221) (lf 972885277557784644) (lf 3326221) (lf 3326221))) (node (node (lf 121506572230797) (lf 1080963973643681816) (lf 121506572230797) (lf 121506572230797)) (node (lf 1035945575865442498) (lf 9298240000213807661152) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846266603) (lf 108861046964236) (lf 16846266603) (lf 16846266603)) (lf 3547567)) (node (node (lf 11342749829) (lf 927827290783072284) (lf 11342749829) (lf 11342749829)) (node (lf 6510223377) (lf 12819136548) (lf 6510223377) (lf 6510223377)) (node (lf 16712114419) (lf 891802890870915108) (lf 16712114419) (lf 16712114419)) (lf 3416479))))) (node (node (node (node (node (lf 155659) (lf 95668450910254) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 9150512887853136592924) (lf 56628540153895) (lf 56628540153895)) (node (lf 50033618231379) (lf 891817740586237988) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147447) (lf 846766895268331556) (lf 8121147447) (lf 8121147447))) (node (node (lf 11275411590) (lf 1008911880586788928) (lf 11275411590) (lf 11275411590)) (node (lf 11289668611578869858322) (lf 927837186387722286) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8120901717) (lf 945864779774967878) (lf 8120901717) (lf 8120901717)) (node (lf 139104664527037) (lf 16375513144) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10182981046450943836164) (lf 981890277923356688) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150619963546) (lf 9298122889031309770816) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555800657) (lf 9002776794681489833992) (lf 53332555800657) (lf 53332555800657)) (node (lf 3490065) (lf 8707836088069808390212) (lf 3490065) (lf 3490065))) (node (node (lf 121506840682637) (lf 927847081589604376) (lf 121506840682637) (lf 121506840682637)) (node (lf 5973270597) (lf 107764958093380) (lf 5973270597) (lf 5973270597)) (node (lf 16846250187) (lf 129751768203276) (lf 16846250187) (lf 16846250187)) (lf 3342661))) (node (node (node (lf 872488965) (lf 10939432984) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 783718699776720936) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327403610195) (lf 990896932791222314) (lf 64327403610195) (lf 64327403610195)) (node (lf 13872496543863466033208) (lf 11140530214) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1140957189) (lf 1008926174237950042) (lf 1140957189) (lf 1140957189)) (node (lf 12684927125) (lf 8855301946572114755638) (lf 12684927125) (lf 12684927125)) (node (lf 51133398212635) (lf 990910678095855704) (lf 51133398212635) (lf 51133398212635)) (node (lf 974959) (lf 13288210502) (lf 974959) (lf 974959))) (node (node (lf 48929945346069) (lf 138546787287056) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685107357) (lf 8043744299713359953998) (lf 12685107357) (lf 12685107357)) (node (lf 827459) (lf 74772159856648) (lf 827459) (lf 827459)) (lf 3473693)) (node (node (lf 778267) (lf 119852807913496) (lf 778267) (lf 778267)) (node (lf 99740291233317385788735498) (lf 945830694914506760) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194347) (lf 91269397528596) (lf 16175194347) (lf 16175194347)) (lf 3293523))) (node (node (node (lf 13221601413) (lf 783718705078321192) (lf 13221601413) (lf 13221601413)) (node (lf 129205167055019) (lf 8043645199630836695080) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045589) (lf 14496292952) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599019) (lf 11409162282) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892968591) (lf 136347495104528) (lf 13892968591) (lf 13892968591)) (node (lf 100617327796375) (lf 9150666024534118629430) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 630578719991365640) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067577) (lf 129756868477016) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107389979) (lf 864776894657298456) (lf 6107389979) (lf 6107389979)) (node (lf 1581121) (lf 1080981565829988436) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 972852292208951304) (lf 7852564549) (lf 7852564549)) (lf 3162411)) (node (node (lf 2214830105) (lf 1117024657037197336) (lf 2214830105) (lf 2214830105)) (node (lf 15906414733) (lf 76972189941772) (lf 15906414733) (lf 15906414733)) (node (lf 1657395039200706640) (lf 7969876226739257507860) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 3473761))) (node (node (node (lf 13356032135) (lf 1080959579020197934) (lf 13356032135) (lf 13356032135)) (node (lf 7315365901) (lf 8855419032465845207080) (lf 7315365901) (lf 7315365901)) (node (lf 9076798002144061571222) (lf 882808887433527356) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672121417788) (lf 11945836594) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10134659219) (lf 1134999473395925008) (lf 10134659219) (lf 10134659219)) (node (lf 66524279021593) (lf 9298239979323086733370) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103053766813) (lf 7453223270889304653832) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249018049) (lf 990899676335603768) (lf 17249018049) (lf 17249018049))) (node (node (lf 51131384569869) (lf 1134999473395925016) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630403) (lf 9298140915524447191126) (lf 1630403) (lf 1630403)) (node (lf 16711999657) (lf 6936723446222775697420) (lf 16711999657) (lf 16711999657)) (lf 3277113)) (node (node (lf 319523) (lf 837755298235498524) (lf 319523) (lf 319523)) (node (lf 999912930287337614) (lf 891794096455729172) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315699) (lf 107763145932836) (lf 16846315699) (lf 16846315699)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 95668450738192) (lf 1204357) (lf 1204357)) (node (lf 96218610196615) (lf 1008892084881096732) (lf 96218610196615) (lf 96218610196615)) (node (lf 102158438020455122562727954) (lf 972882533879054372) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130775) (lf 8707745998485074772004) (lf 16712130775) (lf 16712130775))) (node (node (lf 9597722763) (lf 963883580894396494) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 1080959575597416494) (lf 12282388627) (lf 12282388627)) (node (lf 6510288921) (lf 1098987168514957382) (lf 6510288921) (lf 6510288921)) (node (lf 9445872513900345131196) (lf 115461338054716) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85771907383428) (lf 1135012667535654928) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738222026781) (lf 9298140903429819285568) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095471648) (lf 107761266884616) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3277077) (lf 1098987168514834502) (lf 3277077) (lf 3277077))) (node (node (lf 121508719730829) (lf 1008911876090232856) (lf 121508719730829) (lf 121508719730829)) (node (lf 5973270537) (lf 630578720997998600) (lf 5973270537) (lf 5973270537)) (node (lf 1941613) (lf 846753699786588172) (lf 1941613) (lf 1941613)) (lf 3244363))) (node (node (node (lf 1409392645) (lf 131952334995480) (lf 1409392645) (lf 1409392645)) (node (lf 11342766245) (lf 7600878305864728363048) (lf 11342766245) (lf 11342766245)) (node (lf 51132995624981) (lf 12819333180) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775554777) (lf 115459861659686) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537246853) (lf 1080987066810892384) (lf 10537246853) (lf 10537246853)) (node (lf 103366039732372) (lf 981884780365381686) (lf 103366039732372) (lf 103366039732372)) (node (lf 138003542139091) (lf 1062970471157170268) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105591) (lf 134153707094086) (lf 2105591) (lf 2105591))) (node (node (lf 48932092846101) (lf 1135024762163740688) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980123837) (lf 9298122896727891165262) (lf 16980123837) (lf 16980123837)) (node (lf 1925351) (lf 7305757404690416893960) (lf 1925351) (lf 1925351)) (lf 3408159)) (node (node (lf 1319067) (lf 138546787287064) (lf 1319067) (lf 1319067)) (node (lf 15772377291) (lf 1062924286098661384) (lf 15772377291) (lf 15772377291)) (node (lf 16040943823) (lf 107762072190996) (lf 16040943823) (lf 16040943823)) (lf 3359063))) (node (node (node (lf 1105927) (lf 963862690173468712) (lf 1105927) (lf 1105927)) (node (lf 1053937981793255562) (lf 9298023796645367906344) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1761367) (lf 15838576735) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 129753781469226) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035172900632860393480) (lf 927827290380009488) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1107989974220161174) (lf 8265006138411358617658) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 68725718605853) (lf 6567707497755597504520) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034801) (lf 134156257230956) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698127515) (lf 1080949679992307736) (lf 14698127515) (lf 14698127515)) (node (lf 96718788228421268288241696) (lf 1080983764853276756) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912794663) (lf 9002956938666584981512) (lf 6912794663) (lf 6912794663)) (lf 3359023)) (node (node (lf 2214797329) (lf 6862945485923151052828) (lf 2214797329) (lf 2214797329)) (node (lf 129755929673868) (lf 972854491702034444) (lf 129755929673868) (lf 129755929673868)) (node (lf 1990771) (lf 8707836061681529323540) (lf 1990771) (lf 1990771)) (lf 3309923))) (node (node (node (lf 22541666164743) (lf 981884785264377910) (lf 22541666164743) (lf 22541666164743)) (node (lf 11142328850567594852366) (lf 9298167911833444024360) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53332287348821) (lf 1098983325056270396) (lf 53332287348821) (lf 53332287348821)) (node (lf 139105067245789) (lf 118759201898546) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12013723795) (lf 864791188308672528) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487979) (lf 8265069192104676802624) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353181) (lf 8707601867903835865096) (lf 16980353181) (lf 16980353181)) (node (lf 9482761497348356702400) (lf 134148203872312) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 85837127663781805736280076) (lf 95663149137944) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953940565910645915652) (lf 9298239994716249522262) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16108011688) (lf 6936741460621285212172) (lf 16108011688) (lf 16108011688)) (lf 3350935)) (node (node (lf 1368227) (lf 7600923335263932383260) (lf 1368227) (lf 1368227)) (node (lf 6510223439) (lf 972858889748545556) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867093) (lf 115459727441956) (lf 68727597867093) (lf 68727597867093)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 119857706909712) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 8043744272225569259548) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605092909203) (lf 1098968476817285156) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781975) (lf 972867685371740196) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476787339) (lf 1080977171206242382) (lf 11476787339) (lf 11476787339)) (node (lf 133603213598867) (lf 8265123225404600696878) (lf 133603213598867) (lf 133603213598867)) (node (lf 136354476007638) (lf 972892981051457618) (lf 136354476007638) (lf 136354476007638)) (node (lf 9445872510601273245884) (lf 134153036005436) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 5838921751) (lf 1008919572671741968) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860061) (lf 9150666030031676768320) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345474209) (lf 118756383326216) (lf 141302345474209) (lf 141302345474209)) (lf 3408153)) (node (node (lf 8117414155484147122316) (lf 113255335444504) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5973352457) (lf 12818907144) (lf 5973352457) (lf 5973352457)) (node (lf 16175177963) (lf 1062926485121597452) (lf 16175177963) (lf 16175177963)) (lf 3359055))) (node (node (node (lf 4630683653) (lf 837759151358033948) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 9150404808059149271080) (lf 1400875) (lf 1400875)) (node (lf 51133264076869) (lf 13289119814) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712114393) (lf 91264834273318) (lf 16712114393) (lf 16712114393))) (node (node (lf 1140973575) (lf 92361661284368) (lf 1140973575) (lf 1140973575)) (node (lf 1098981675118133396) (lf 1135007169977679926) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 138003407855771) (lf 1099008059235991647) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056431) (lf 14764703824) (lf 2056431) (lf 2056431))) (node (node (lf 84628054252196339615170568) (lf 1135026961187029008) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 532543) (lf 8855446074954330406990) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 8707709954294892953608) (lf 1990891) (lf 1990891)) (lf 3178789)) (node (node (lf 1269911) (lf 1117010363385823256) (lf 1269911) (lf 1269911)) (node (lf 14832722117) (lf 860277698176778252) (lf 14832722117) (lf 14832722117)) (node (lf 16040714415) (lf 118757188632596) (lf 16040714415) (lf 16040714415)) (lf 3391835))) (node (node (node (lf 9597689991) (lf 1134999476013858856) (lf 9597689991) (lf 9597689991)) (node (lf 2885984269) (lf 963862685006069800) (lf 2885984269) (lf 2885984269)) (node (lf 135804250415315) (lf 972875382422962226) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298289549712696230074) (lf 882798990016839722) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10035389081661512728584) (lf 1134992876326060048) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 35737953558553) (lf 981886979388637242) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718556701) (lf 8117233999950018412552) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657969217) (lf 8117513246216660074546) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111115) (lf 837761893560287256) (lf 14698111115) (lf 14698111115)) (node (lf 140750441922748) (lf 1117015860944044116) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892519) (lf 9003074032256896827400) (lf 1892519) (lf 1892519)) (lf 3195187)) (node (node (lf 6509830161) (lf 9150341751067296202780) (lf 6509830161) (lf 6509830161)) (node (lf 1695823) (lf 860277698713649172) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 8707610890496253411364) (lf 7718199347) (lf 7718199347)) (lf 3457393))) (node (node (node (lf 1677860873) (lf 864793393975787578) (lf 1677860873) (lf 1677860873)) (node (lf 855780147877691534) (lf 819750795330633774) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 66526963769431) (lf 972885278027612228) (lf 66526963769431) (lf 66526963769431)) (node (lf 139105067049149) (lf 13153894456) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14161436819) (lf 1116992771199516688) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 963875879145603136) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 747672310303211528) (lf 778331) (lf 778331)) (node (lf 3318163) (lf 891816085681651772) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186389) (lf 963870381587218456) (lf 103914386186389) (lf 103914386186389)) (node (lf 6912925767) (lf 9150666044325327929434) (lf 6912925767) (lf 6912925767)) (node (lf 7315742795) (lf 9395699724) (lf 7315742795) (lf 7315742795)) (lf 3473729)) (node (node (lf 2751766533) (lf 8855301932278463594524) (lf 2751766533) (lf 2751766533)) (node (lf 53331750412305) (lf 1098983322371915796) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724936101522781798484) (lf 134151425392676) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3219847)))) (node (node (node (node (lf 1335435) (lf 92369915805720) (lf 1335435) (lf 1335435)) (node (lf 8486322021408760414342) (lf 9298140883638609985564) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1089988771729391762) (lf 860290894329774122) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528305946681) (lf 9003074047650059616292) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13624500363) (lf 123156241842260) (lf 13624500363) (lf 13624500363)) (node (lf 16443220147) (lf 7600923349557583544374) (lf 16443220147) (lf 16443220147)) (node (lf 16644833497) (lf 1062964973599031378) (lf 16644833497) (lf 16644833497)) (node (lf 1056863) (lf 118760409858116) (lf 1056863) (lf 1056863))) (node (node (lf 14429642887) (lf 119852807913488) (lf 14429642887) (lf 14429642887)) (node (lf 8389107741) (lf 1008919572671791182) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564941984) (lf 7453286321284087955464) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522841)) (node (node (lf 270351) (lf 1080977167783411736) (lf 270351) (lf 270351)) (node (lf 1663051) (lf 891787499385962504) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1062926485121794060) (lf 1957999) (lf 1957999)) (lf 3162451))) (node (node (node (lf 11074084997) (lf 85767544659996) (lf 11074084997) (lf 11074084997)) (node (lf 7181131819) (lf 9150422822457658785832) (lf 7181131819) (lf 7181131819)) (node (lf 48933972254741) (lf 1564752) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389615707) (lf 11408965674) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745222795) (lf 5637341200) (lf 11745222795) (lf 11745222795)) (node (lf 30239992635415) (lf 9150566945342316298294) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029609626) (lf 76974940848136) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958111) (lf 120960372670546) (lf 1958111) (lf 1958111))) (node (node (lf 3959660571) (lf 1135039055815114768) (lf 3959660571) (lf 3959660571)) (node (lf 1581247) (lf 9298239990318203011150) (lf 1581247) (lf 1581247)) (node (lf 1089999768120737954) (lf 9002893888271801679880) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3309861)) (node (node (lf 1237135) (lf 1135026961187029016) (lf 1237135) (lf 1237135)) (node (lf 14832722061) (lf 105012756152332) (lf 14832722061) (lf 14832722061)) (node (lf 1657395039200723052) (lf 81369229623316) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3318163))) (node (node (node (lf 11208351879) (lf 927837191689322542) (lf 11208351879) (lf 11208351879)) (node (lf 7315218445) (lf 1134999473396285480) (lf 7315218445) (lf 7315218445)) (node (lf 135804116164807) (lf 120952655151160) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329235005) (lf 8117414162626811232298) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1812111379) (lf 92364614205456) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136281) (lf 8043744288718243676218) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218715) (lf 90169080578056) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050849) (lf 103359462211640) (lf 17249050849) (lf 17249050849))) (node (node (lf 15944730714125) (lf 963862685005709336) (lf 15944730714125) (lf 15944730714125)) (node (lf 581699) (lf 1135043453861691476) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 6936714439023520940044) (lf 16577781927) (lf 16577781927)) (lf 3424567)) (node (node (lf 15101075617) (lf 819740899725983772) (lf 15101075617) (lf 15101075617)) (node (lf 113813078204559) (lf 105013293023252) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 765702101975515172) (lf 16443662515) (lf 16443662515)) (lf 3178869))) (node (node (node (lf 92368171745412) (lf 1008908582051905594) (lf 92368171745412) (lf 92368171745412)) (node (lf 8781505959233624260750) (lf 864786791604420654) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526426882073) (lf 1098986074036666436) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224653533) (lf 14093533240) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 46731190542357) (lf 1008908577555300368) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260109995) (lf 1116998268757901376) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 7453250292487068925960) (lf 1827035) (lf 1827035)) (node (lf 3375377) (lf 1062957271447371844) (lf 3375377) (lf 3375377))) (node (node (lf 88521223348365) (lf 1116992771199516696) (lf 88521223348365) (lf 88521223348365)) (node (lf 963883583311200390) (lf 9298276037806919712880) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726091) (lf 9395896332) (lf 15906726091) (lf 15906726091)) (lf 3178821)) (node (node (lf 92370051022980) (lf 7896134290838605381660) (lf 92370051022980) (lf 92370051022980)) (node (lf 7583965201) (lf 105014366765092) (lf 7583965201) (lf 7583965201)) (node (lf 16980549875) (lf 90165322645540) (lf 16980549875) (lf 16980549875)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p26422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20043cb476990021da23aec8010eb91e7e3ea87e08f3b1f543de47678faa1d9a3c7c7e70f751d963f3878e8df71f9c37d47358fee1e72399c7f70ec90ce63fa83388e631fd43cf46ab90061aaa296c7cf0a5906b639981ac8e5b1cc40d646f58e6a06b2378c72d0359002637a800886731bc400442f586720bd217bc33905ed12a627b84a888a313e4228445389f2114a1edc4fb07b50e8e1b083a2874b0d841d243a186c20e82207c363081d143627a850c8a1313d4284450b89ea142a7e8c22f1fa13f3e1a08fce86e30d941b84f4989fe3d221adc1df06b52aa60f88aa89b4b0d046d24fc786d63f1a7cdc1d71f353e0636c8f80884717a42114f6386ba3d8a7bfc3391efd3d2e1a28f4a84f30d1413c427f868a09fa1f6c50307d9092e0f8824a849f07c4127424d83e2093225cc4ff09710ed61b483b487cf140c1f343e58a060f921f5c50307d50b361a182cc85a30d0c16842d386860b4a20dc36b08350c261a0830886070d04181430186820c0210fc1ef043d086e0f7821a844307bc110425183e20942793c0971e4d10761b5841c87070d9c1c1446b8a0211aa234c50108d1119e280846685970d0c16542cf86860b3a14cc1f30531094e0f8825287030d9c1c0437d86ce0df21bfc36706fd10861b5842088c7140423144658a0211921abc33f06ad147627e851c9fd716ac79944c189fe130225ec4ff097912ee27f84ba897f13fc25f451b89fa146a28cc4fd0a31147e27e851e9f7307c47dc433183b60cc27aec5011eb93d9e1a18f669fd337dc2248de69fcf1f1438cc7ef0e313f9611c8dd88e5f1cbc0d6475f8fde1d7a7f1c5f51fc31e143f14fdf83b60d627eec7110fc53f6e02f8dcb04393f662ca853e9e0707cc32586450531372e06180bf0045371e6dc8e9302c236126e2cdc7084e110421e8dc49b8f372c21a84311b8d372e6e584491e053f5e32484e70d21107e1b5841e9fab0c647e9c4d31f913f460f6855703fe002c10f472b8efa1caa7e4c1d91f913f3e32583028a2313d4288437180820dc2784c5570ae1120e245848308e626ca516c5a90b4e14fa3f6c7ef0fd925c64b88a2d12b20b644aa4a2d85ca0b7c516497185ce0b7417189709e0b155c2b64dc99b923c242148f0493271abc35a868c883f17a420f497f932625fa7e6cea51b7a10cc761441f81ee107a7e5ca5d135a01d44924fc989ea1b642868f831e5d2aa61b4858b0a7d0c161a08304946f016c03f499393260b8416b8a369327293416d8aa892ff25fc4b282d513253f1e07684209f8b00f4087801700fd157e2af855b0d850a260f582889f87099c6ae4e1b86d603b420f4da58c960c126d1ce1b1b4610ac6d24e1b888a10cc70d4f7b8dba3dea7e0c36b083d3efe1b3855507013ef60f7855704350c1e1a083069f770d0432583069f73162c04f825084fb0d1413e4355867e076c1aa4fb79ad635e412e8d869f6b09e47d9c5b50b6214fa376ca1d015224d21adc6ed06b504b66d58d0b025a3a027d8c0331f5f150c1b747858f7e1e12388c7bf0e213eb617385f49eef0d740b18f631eee3eae3c387138ede1c4a7d4c04d03fd3e9e7d38447085e353a7d3cd4d086a355279ac5611e693e962ab8f8c9f471bb428f4fa18dda077c1ac4f9f8b460cf405c826e86630cc4370835886a31b2c19b81d906360d427cec6cd069d3e6e27a86d50802143a7ccc5d50882038408282891f2f1d543854f959f1a1b6c36145218dda14823aac7f50ea9148627e81df0a413c2e7ca85490a8a3c2a7cace0f0a823842211c0f708450b0e19d82c29f030cdc7c04f9388de11e44d74f91808a07fa3a7c8010e9d3e3e3e187238ffa1c8a7c6c6470c8a14fa0ffc1ed03fd08760f7821c9e6b07bc79a4f8b867e1b9c1ad4f89867e0d6a255c14109553e1e2d185c487d3140c06383e89f0b13d40ec8f810a1e3e0e3bc87c98f961f227c0c1d906a5039e02180e700453dfe321814705e93df61a086531ef7169c3614f7989fe0d0432a86c28333077c1ad4197832e06bc0cc4f778892038408346f98e721fdc37c4f758b5a17327b9c6dd0d193dc632d84470bed3dbe058817502fe07127b6c7810fa71f9c3e94f6b830a02c27b4c65d0bed1bce37987e10bed3d9e30d8121059d3d9600a800d01013d8e2a3803708920dba7b0c5cb0b921b0a7afc43501c6041a7aec61b0242119a7adc1071eb31cf4387c7d50e1d3d5e31686330d853d5609c8f538c523d4638e87cb0fe13d3e2d585cc9e9b06cc0d8827d0d760b427a5c5ad04f93d2632484bc8113024c05840878112002c0434f4789fa14827a2c6310c721b0a073c0e901ce07121f4c5b707d109ee1a2827a8d2f140c2db83ec8d2b1a5435686969e87140c1f4478d8fea1e323a3c7f50e8d1e9637987a48fa31e343fa87d08f270a846d947458fee1d1213bc34504ed1bde37b87928e871fd43a14f4186ca0dc279fc0d91e7b1f1c382c7d90e093cee08d811f00453ce608e811900450d6619f83589e6f02e406b4f3580ce087a799c4ff07520fa2798c76910021fe2797c33706a13cb605480ce9e5735ac1328e4e9e5335746fa825f1bb13c9e0f7827104953c961328d889e471214241846f136d06560d881b703293c860d981b903293c7e35986ad029a0c1278ec05f00c6071278dc26704ba35aa78cc25d04c6376278bc1d9069d) (q (ReplayFast.packedGroup 6 0x297a147cf3900460a3c16740e7812607c4073510f899e13345ac50eb87f643aa87fc2df21fd44366bb82651bc5442e23d89b2a21311f42498b6aa20f123c2468481135944166f88ec704ca360a881c5910cd54406090846a9fcf074c7f350ff822643fa07ac0f501e207127b7c00d1edd43fe36881d309223f9a87ec6eb1f1143ee68d83891d5943e61978356a1ef0d0c0cc4b3d89c2147a49ec14d060d246e48d83f307fe2cf248dc93d07e2246a87ac6eb1e9d43ce0a783af097d43c632786530a7d420e03b9082a1df13442428fc8a127093c2d79092a1db0fc459c50eb87de2cf2874c5b7018e0faa873c25717f9028606080a0a1cb37946bc82571c81190e18682390c85438e17b8f2f21c31dac3b950df812641ce2c0824ea01b0cac839474d83b240323a4c239061a09a43a4874d0e9e1ddc121869d1e5d43762778692a1b702a46ae50d9876205648188306a1af41ac86acf3d01a9422636a81d721111cb639680d4a1a700ec05850d180a2082a85cc5b72171433e13b81bf05a5433603b8138a197162412850c98c7e199a7d7cfaf02d9431e01e80809f4b13440e98fa4a18b048423450c389a237227d2c4850a1a3e9433250c180ee346a85fc2371fdd40a63659028a17b372c13e50bb86d60da425d50b9818e09f285bc3e91f723fba1d8c3b102ae12fa85ac3a92169415636481c90b2202a47bb4799a0aa1e6285ac6ad0d6242ce25f90b183723d0a857cf890d5e1ac485150ada05a05ba7d7c7290ed937262c884010d963e6c7d787c70d463722855c043011142a68168664a14f010c05850a5837212fa850c20d04f209dc35d90a0a147083413e90a1837e0b4284fc56100ce0e0a7f7c0c71fdd42760ee9064a0ef0d0483b509b807a3e1401150999f4a143284bc3a90799425638c877504dd424e2c58f42a03b192480e500783b2401a818c24f0496162c81850919f720f2a847cf2f02de42363948778a11702ec06a50898b4202ec7bb50879d72098c6f644ed8dbe13b2842c7af0f821442833c13f20cd052e0a4814b0045419e18b9066a107044c09c472d8e0a1cb2839c14d1f753e7e2d180b90f821f1c3a787050f7a3e7c83980d4a1031abc35a8692a0ff1b7c3258692a0fb1e5c1ec507b8472390283cc6130d8541de32783050bc7178c36141db83b641d637583588b4b1694121507384be170a3e4c7790f921442838c05d010141be32484df0d2541b618e86cd1e5d41ae26a86cb0a1d3e1e3e387bd1f0d41a609f90678c820bda832c6e90a3d418e2c0824ca0c31ba47d1505f8d9a417679786670f761dca82dc78b0f8d416636e9008a0af08e417b50558f66114a829c07701ad41460a7901c9ff73fec2e14fe78a223f9c09c4faf8daa3ebc7cd504f873e0f62823c0a9208d40d636b9034a09b09dc13e85b104a1412e03b848f01b2412679e8510a08f02e411c80d51f3e41163a786fea0870d3c7fc8138a0833ce4168503f89aa402a81ec6550981402e0e6840101523e6c80587c7034a1c1406a503b8c12045c22950398802401a81bcf2f201e035214bc64f02a20a5c1845035a02640ce80085c2a063056425f502f876a0f3a816c72b0ffd40ae1328d728c87051c32182f69fb705bc7ed80d4a0533ebc28750278aae0872812d00f1e5d13b60ee84ed0a3d408e274851e9f4707747d150218aaa0f927ffcfff0265407e0a784bea03b0ea425f500b839a402a050c3ad0141406e1d483e8a0330ea480bc1590caa12fa80ac0ff02d9171e35d84688b83171c34e85c0a027072c808c6d71e5d403e3838778a01b1b64797500b9f363e3c0b750098b363d3a803c6d91e5e40167c1850ea0071a6479750018ef61f727ffc7230e2d3ff6740843d1ced3fee7fa85109ff31c743bc4ff78a1e3fd63e487da9fe73dc406b4ff18b5a09ea7f7c5b704f53fb62aa85709fb71c143934fc38f4a1e0a7dac63f09513ebe3338fa58f761f0a1adc33f06b53e8e275851e9f3b01d405480d8997301d40548cb89f33076c7c44f8580ae01640e24f7b801214b279fc4011e7e3e6a355c1ad0d553dde06a85c31ee31c243ee4f6f802a01fa7b5c0bb01ad3d3626a850c9e5b10c46d74f17997e346c12f8cfa9b931ef42e1497f8b5a09e24b8c0431edd200e1a28fb483d707ac7cc480183de3f6a3fecdc51b911fee2a08f708fef0cdc7c247f583923cb23f7c6471ef51f9e1318fc28fc325c44bf47d989fa3e8a3ebc1ef1f491f5619b8f9c8f9f0d747d747cb806e3dda255c4f709551efe0da8f4c83331ba40cc435380763daa143c1eb050d09be19b835284870cf413741e983d2090a1d3c361074d1ee60ea8f368a1f13d4287420b83ce082a104c1e704110b1619d82c483f707940fd428b83d60a2a3bec3371e2d0d3e19b834e869b0cdc1a6434b866e0d2a1b7c35d06dd10361b1840c88130d8c204441186c61042205c36308150f6627d83d88deb1df437a477b8efa1dea38fc77d0e3d1c263be8708835b1f2c0d647ab8f961eaa394c7cb0e511e6e3e5879a8edf1f2c3dc47078f961c1a38ec7cb0e391d063b787408dfb1dbc37e475b8ede1d6a004c7bf00111e9e3df87a68f7b1f643eb478b8fb21e2a3a6c7d90e991ece3f787b28f131fbc3c447bb8ffa1fea3dbc7fd0f6d1dae3fe876a8e971ff43a546f190021bc23dac8010f691ebe40087ae8f2f) (ReplayFast.packedGroup 6 0x1874227847f093a35425dfc5d301c61c4c3ad8bbf1a6a095c3c8cd030b02094417682f90516348237bc4350ba6038c0b184a31ebe153620787310e1513660718ce919ce33b404581630946103c3d487a30dfa1d943c780ab07460fdc26c452d8082346c026804104ca337a1bbc041009a012c6648377078614b21bbc04b0082336c0268cc906ee14b61328cd886ef01040258cd7085a174c0268cc90a920794006800b06c60ee466a808b09462f145e483a50f221bdc3d2852d08121534227838306ee334a5e4c5d30aea15e4665825105da0be466780e50516300c3d3c7a70eb12f161308cd097870be41284bbf82c23d7a5dec49f17661b8c3614bb9829e13025d9c49f0c1e126254dc71302091bc620685f5089e187424e43d78c364402143c03100563312129c73f0f0a082601c854b06dd081e2a58c1e840b0d0419f9154809f013c618418f8a9217540fd82890eaa1cda027cc0117fa01445ce83430072152c0c78bbd176603841048bb9177e0af411281fb0e6e1d0c3aa82890a52173c2eb820b1792013c02a8bc3040a2f3421f812f12e908161a0834508aa0e0c7e0852f003a094a0f3c1e7040a081c7bd420984122efc5ce82bd153509063788770841303842a580390866111421f844917922f445e68bd30bba2efc5ce82bd044a07ec39b87430eaa1e3414482870a5614a4104820b0482013c02a8bc308aa0dfc20d83d7094212b41d38bc4831f2f740c78bdf088a110c215843717ee2fa45f685dd0c6e180c343825917e92f7e5ee818f17b610cc21f844917c232cc64d8ca70bba18dc5ef860297c3454415a4bdf8d0e09646574bd98396423a0c7d14706820cfc5ec84450892309c614818f229d2f765ee914718352f7615a8be117ba2e7454d82bd17bd2f862a58039173a0d0419f8259180e038454d82bd18c21a1c5f04a9b86820d0c1a28a9b047229da603c54b00722e748bd8c52980703942eb840e980301441574bff8ef61fca5fdc6d304dd2f8619a815d17af041c387878306dd2f060218bb781da043a5cac5370c0525a62aa91588a4f14a41444051978201445fe423b86721c2a028c23b053601441508527229630c45ed8c43185e30848b187e284770a8c6284051854631446188c4d0a4e2eec8a1914b1f220a840288bd91846307401b844901c608ec082812b04662e5211dc70f0f063d8a028cc2d1f220d745ed8c43006e11242e980e304662f6c5ce81e706860d145cb8051025604144b6870b1f5a0ce411d89688a4f149c2a38c308a4f2f048a5834106862f8462885df05320a8c15280db18162f5c21980370a8614942938b9d03ce0d041a185df0532005c14f82a318022edc60a8bff22be2fec601870b0e62103422783c11812023419c8055226e301a601c105020e04bc0b28c0f1ed2304a5f0cc03054631fa5e0cbe10a9615242a28bc118fe31ec14f915f22e5307e01c81fb18de2e725f8c08104692f866188039183e452c5ce8c2d044a31a45f48be117ee10c48a94be1a2962fa45ce82250072177c14f81fb17c21cfc3c2836f084a10ac5f68bf10c6e180c342826317e931a65ce8c2d044a30c401c914b03f61cfc3c28f6322e210fc21984451946325c64d85df0c6e180c14f868518d2098c64f5171973a00e48bd516985be0b9455051638f0a3d8a7b4c68518cb18dc3014c21886a174c7b44c1fa2e214dc14e8c1f178231948b182551841307e5ce8039183e1f943a081fb18df08946164c1f80720a948a58b9d183e2f245e98bbf086245ea60fc29d22e214dc2e780eb054a452c021917922c631bc2fb917d183e197c8b48c26a2fb09546174c6f98de0954614516386820d148b1517b844a454a8bcc04322f2010c218844322d2326a8bccca3085645a46595153a2a607ea62dc43118b5454e8a9873ea2bf0d041a2858122c5320e04584a3074930660978104974717747e04b9d98320d0c1a285570442002c7a08c3117462e7460c4ba39832457c1c4839319052e761a183451f7a08c48af8b9d070a2e8a8bbc6370ad545d630e856aa2b70d041a18345049a456c125517398420954632517186820d0c8b7c0eb053145b67a88134a2d70b5455a51698316043a8b3c6850c0545963cf85f49c37177470d51638126094a8b0c58b013e094a45cc8b905b222ea8afc343068a45762b080670441456e29780150441456622a915780ba0e0a8aac68b031e0cd28a9c78506dd45460c78341067e453e34483348be31cf43cf85f0a29b1774301514b86820d0c8a4c0f70bd20a62553cb1705be2a9a4b6c341068a0cfc4c0823912d9451e1a08345227d45160268f40a2870d041a290629f5b0b6416b91408fbf1754070914305121d643aa87110fbe3eb4082514385b60b748a0c1051fba17d289fc093049544f601a81051eb207ea89dc4551c3544e622a91378aaa0e0a89ac5d701ca1032899c79f0e7944c60258f40a25f17542fa512d8bba3f1a889c47f222540de0ea9036a25707c40f78278a253105c23545e38bce178a893c6410ccd4496302847b0c41448e3748f46a24306dc26046f98df207ea88fc1590caa12f288ec6e50c75408e36f9022a01f403c137511b827e190417a47d983be1f6288cc6d9222d422e0eb83f72115445e0eb83fd0a2141a618f823920d1445626a816ea22704543028450a22317b415b4a5f89aa))) (q (q (ReplayFast.packedGroup 6 0x2efc3ea413581fe074418e84d70faa1dd43bc87190e5204d28dfc1b108cd46f616782cd023a0872835d06b060946ee0aa824ea37306bc1ac51b78b361a3286ec6b70d6243728dac57b0b3946ce0a68327051a0c128d8c1ef03e60b328d7c5851825068e0e3850d0f8a1f0c38c8723026b068c09a51ad9f2e0c5c09f8faea35715442b54cc58b6633128d4c2950609469e36385ef0c4946960ef8f8aa347053429651a18086043a08fc46708c6047c1c0519f86d60d9c231519d83e60dac2f4853ea15f42bc8cdc20d0f7d466614882cea1e70b64879462b89ba147a313c62b0d36189a8cbc4e3097d45e6234917908c5465604b824ea32713040db846a8f33045c3cc502da05a05b2397d069027e1dac397519186360b943ea5099a132449a3ccc3750c121e628c7c0ff0275139e273901ea31b45b4312518b85f209328c4c28d1ecd461e09082d2a30b077c8115183865a076a8c0cf8f0a1945fe26e85188f331e641ed517d892612245ad4ac785ca0b5c563517b87ea074c7fd5179823610828b8c493022a45c28b9c4bf0972054c7e050058db240143be517186ea181422951638daa1442284c6d50a111be626f84be80fb1be403e515f88f22d1a8acc03906dd455630382df0c513fee36a8ffa9ea304e47a88624a2a7048416850c9807207ea856c01701010676247911682e73b9469383891dd505c60a090ad219104ee0b8819b02e504de09d819d026d068e0d1816ca10744540339082a2a31304278514f96b62bf416c8ab2a2670be415a504385ce26424d2c96314960b5c51a447b88f6121c4d24fe783a2410a70ac1151c29385e0488fe69c1b01642354e0b89c61a32675cceb1c160e5c1c88ce49c17382c1ca8ce899d733ac70b83931c1944a6535848f12c5446e0ac8308a22b019c10e4f538c0e3d4c681510b817e442a887cbbf069d440e032845d0705332e6658b569bfb1adc358910297bf002c5ef4ce19bf637f46704fe782f602c270ac48f1fcd1f260ec87c899e338546784dfd871237f282dd05b0a21442e0498276a2130dd4229510389d21a323e4c6d90f921df2880c01d016138561c48e14a1e7181c31450d980ba3efa86ac14d060943165258a7105ca258a847c2730b7108ee11d8106a11301741c0508594e60c6c52550838b6e339a836c0e118c141ae04d824ea0bb09cc1264bd3886a2f4a825c1cf20953e760e48f9c978711ec5e150518d92440a824c3f9211140fe0e691149f4b1b2c7d24d03839e420a664c65521b1327e2a88d028907120c6644c5383ae327a23bc47718a540e601a81faa03b00cc1b750138992443a7d8c31f207d3eb60eb9038842704741094fa78632404a143c039050d3e6e30991289f2f0c5c88d4b3d83ba2cf27bdc4e521e53da60e5906c9eb707348354f3f89c64072791c4e520a10d761ae8fb083330cfc0cc477d8db21df269dc03f1a753be61d680c107cd355e30d90c49aab18dc7844d518aa2154c36142c38c0e0b0a6a2c4e121393506049808f04f534ee11981fe9a73053c25e4d3583ba146a698c6bb0d6e17ac51645338a6615aa48cc64d1231348e032837e9a3f347c1c9838d1df1347e6a083851a752cde0db81b1032124660a7841309ca12f248bc919122e0fcc1ff8b36922f246448b83f11271341e2c183b49a0715ec29f491987fa0fec1f7891899ff13942104ce78ab20e0266dc0610389084e10982d095df0fcc5774cd799aa2d6424489c499ab120424789ae99a72e741138b9699a3074409a4ccf839607540e888b499971874884910a96d713d427c8b6a99933c8c4e18f2308ea2daa662c5af0a7d32ce26e83a9195f42d428f81af036612fc653c6b71e85327e05c840121aa3e6a3fbc6d90fed326e2c886c90b85325e2ef860298ff024c1284c7b8d621adc3464c6f85b20b5c4e14c698f9a1dec7c04c618baa0a22629c6d103a642148894c29831242aa613c0351eb607ea3c8c791141d128e5908b5507ee248a207c4a3081e320a611c00b1e8130660c490a6845b016c1168085807e0212214c0e30852306260fc4350be9307689981fa982b00d40824c138126093a607c1d71e7d302e072828a9813175c15e8288980f160412844a787ee02ec0eb904901ad129625384a50d5530062c0859c8df71bec0554bf789de064a5e9c5d317a63d7a5facfe306dd2fb62ea85f697d3003c7a046f38de61e0a5f0c09f0b160ed22d2c0370b4a3d8a5efc01501612f7627e850109312f4e7ee85f697a30b3c16882911537085429f45a595361e1a05ec0bd0b492f3636a84011f362f267fa85c4978b03b420e442386d6108a5e1c6050da60b941378bbf8eea1fb43144791942a131c50646f78caa0564183454d8d9a18fc82e452d8652369223fc0e10baa04147cb828a881f14ac207437780820134202837708fe33c42a68fa7078614b22a6c04d008211fc678800d0a9a175c69182611a72099412b8d571a0e16045e1454d808211fc37b8d45009a33c41bb80e3004a09946ab83c31aaa058c251854d020d1bde026804108fe33c41dc852d84ca355a26cc2f91f7111fe1bb80e300820134012800d0ba610d429683b90786136423f81630dee3d7c385875504c2095c6988cff0b02094417682f90516347a23fc549086a174c0718bbf0f521f9420685f508fe0414385826104ae1d543c88d3488ff) (ReplayFast.packedGroup 6 0x1ab487c47518d6e1ab42e6474f8ac63e320cdc64911d6192c47e86b70d5a18f40cd85cd1265066e18682390dae168c0cd8243033e0694871419b8ea21d3c3b5877105ee066c80850338aca3e321a6c6e51e8d042636b90330699040e2a5843301c644f2001c1090006040a928c5550add3b4607180e11da1493e2a8917682cf058c0b38dac9cb30d9c72c497b85c20b544bd4a25862228924f9c4d3098a27ca610c5411841380e2c28e029783062c5e052138b1e484a183c64b060d47ae0e791ea8df3192437c524d8dc243e282ec58520b9435632790d489cf192427351538c36454a88ac56122293e6e08d8f9a9ef719447bd44a589ee1292911c6b70d62154479592230d1d383602e8e0ca40b48148b15083a21a3a122adc55b21053cae2e491c89e531a2c34282b89ccb0b8417189ac9cb3156429f4dff9b2a396412b8dfe9c3300fc0ff4ddd9d3e3ad46ebc3851d55367e79492411e56095c6c34d719bae39946cf82571c3135be918843d087e36f26afcd5f04ca097c6ee4d5f9ae209646b04d5b9abe099c12e82631ab5357e9018d5f04b235ba901c2652405492e02e8ce69b9b1ff46e2843f084a3732847d08f16a9492657d89f109922be27fcc1391ff20d2a917c05b24711e3e35b86bb08d606dc25e47818f1e1e0272ec2571cb93f3653c8a7f061e276a055c163020e001c0554f2da45e3cb47e65247a48e36f42218daea48f111c2228ea49ccb375c732524585b228c28afc55b0435423e84789ab136b11bc4da508f890a457a815caa505b6263a7fbc6d51fee170a71dc47514c1380e2ad908e9baf375c12c902a9baf358c12f8dde99f333e47018dd719dd33e671d8dd7044a33e271dcd2b044e38ea6ebc22b0452375a921ce031b2e095c72d52419e520964795520384be099c6ed49e993d2480a800d001202148fe03d8138978707445e151f98c02127a800d00123f132f612a8cbc99bb096c66e4cf3845633ca91ec5491d9d48ee1148dd2a473156c10e52379d9e11246dd52359c96096476352339d9211246db52319d4a3a7c2208daea45f3f3421a84491d3948b62e985f6a44718042b85211a4223a6c9118d0ea423484491183851a2148469088d12a457346c914ccdf04b233ea913d20b1d45489671b849f2439488e1c683931d3148066798cdf044a342a71bce37072e0e446874e379a260e5474d4dd58bfe28b2693c30f240133de6938dd519ee33a26eac22904563752693ce371bfe089c6934cf7844a33da910d221091a123c4b2522192c2124c536521f84e6477290eceb51a2e0e4c74f521b9bd209946be521984be35da6a5c5e91a95485e2a281faa42b0abc34482b4a427150c7855203a40627d2908c3891d4d483e73b8e790712342a87dd0fb1d4548366f6920784ca35fa727ce4f240d482e72182591bcd39166f482591c893c6675c8e4704b237b2727cf191c9e09546fa52099c82097c74a4f1b84b63c6c72752079c823a5412c8de4a40b1b545e4520386262b3a900c13f17b125460f681fd00450c1e19483069287250c4a851ef8da647bc13751ff81ea10728fec319061a27aa4a1c2e5128531be35d8559023e476a561cc6f15860b944bd51fb9b0637c412b8e4aa20f115424c49c3a20e2d5c4d48487138547e636b85c29e5b3cb46da45098a123fd42e04ac195820b5c4e051f783b247d636c85111f061d324f4c319061a27a28ddc6010c7516fe36b85bf2333400480850ed976e17aa5e8d1b117a12a6e8d8812122a6466454d502d9f9e46ec6d246678c8204fc33349e38c7e050426784a88ccf40b4333495193c60b5c4a850eb85320ada561cc6f15852dee87590ed16f547ce465890ea3e313a41ea51ef97fe189a80ac4931a053d362498f4c80ab01541054f4d80ee04da466c4d72029124636384911e99232e46588cd062e23ea798cf3120cd03a601e80e9021d47b6270901e91970c4418e88caa3d707440e388cca3d3043c15751d783b21442787c38108d5352e07b8420921b3c0478783891a9523de14691d7060923be30382d9158d231e01d80809173231c45c82e505be23ba463c90d118e0b5c47b51e7835e147a8c9c1dd1e8d443e2e491aa95df2bbc4844b5789262d5a84cc1b105a1302e2ea8c0aa0b71adc35d91929287251c16c89429e1b0fec1f8899c9dfb135484c4b49a0b60e6a1a7c6d3069d2b1e369910e92fb25f416c8990954f2b1c55349b783b207340e9894688f7084c147447188e211f42498489169111c623d89ad08e226da6a3cd1f1a8e3bf41c48f0ca3cb133458451db8ab20df2665cb1913ee0c5c56844838906441c66546bf8d821adc35f86b123b5478e048808f0389478602380b091bb23841f788dca3bf01841c051dd8b0a093a8edc55f04413dfe1408f7ea3b30a3429691d7836e0b3a5abc48f09122d5a8eac01d021d474e0dc8308834703fc26b86cb090a068a7d2c641062a3e928e0c2e52381449e17291d29e633cc489351d3891604d28c0c59b1bf940fe26a9181207d47462c2824ca39f127428c504d802a030c826516da2da18a2044c0450111473613987bea3971adc358868f07921a4286ac327052a4352867c1f103de07cc86751c98aa215ba8e3c1ef03da08d28e2c4130bd5469e0e5831d0faa2ffc8d345b98a6214dc2dc51c3865a3e828e0c60509262efe0e886d3063a)) (q (ReplayFast.packedGroup 6 0x1d3c346471b975a15a4043439988da100c27d84f709e606840d584f909ea2c9c5b08aaf16c6427478e85ab0dd224a450b83730a3e06d44d88b4300ee03fc099871b0f160e642188443193a4a8420d4b8185ca01dc6434aaf89ee13e45e5409989ee13e427a8099077a2abc5b085131702323e5b18bcb87fe24a25c0c4f709f213ec7a78b26955f13ec27c84f509ba0ea459444b385ce321a04cc099076e30ca074d1ab0ad615541f540998966323c5c08099037202741da8bcb092a2abc27b840309662f2c24a8c8f1702026404e839309d60ef41da846d08aa0de407489a716a2321c2b582e521ea2be2074c44908622fac0748ba6979712cc6478b81013202741da81b9179611541f585ab181b13dc27a8408979712cc6478b81013202741da81b9036e0da42018bcb07d6116c1bc84f509ee229c0dd84f3169a3034224843102f22faa5c0c4b306d2100c27d84f709e613d40d881b3036a14544538b3117022f2c1f5845b06f22d34224843117d6060c6064c878d5206840d5869f1ea930362788f95093d2f2e35d83dd08d52e0625984fb09ee13d428a8b31036611543d2c3eb0ac316ac204cb7107c30ffc49840998966323c20184fb09ee13cc27a840908b20f841da8b31163a003404c84eb08922edc5c081c487c3102422a83e103861b041f543e18966102422c845506d2100c27b84f309ea071404c83e1018a15844538b4d089213cc1c2839317ce2e7c076909a8ac311542798513254210840078081070a0e4c5cf4409881212cc6478369080613ec27b84f309ea0efc2b0843117122f2c60688a7166232941d687a508d63cec01e8ba7019a24c2606c369092a13ac6568cb5076a32943d2846b037e2abe1f58a0d8b5646aa3d2c45d07be07122b0c0fb098611b427b81a7034206ac34f84f5169a125427584e9134e2d445068b53072604cc38b871d0e461fc40b68561062e2abc8c48ad68813100c2a383bf181a10c420487a50f063d8c1b78033176930361de83bf0966100c27b84f517d62f2c650844904ca30345a68495070a0e4c6438ba70aaa08cc2b8507189f613dc58e44b3991e100c259907098d732d46528f3b021e11ac075855523a912ce25984ad06d213ec27984f5077a137427183a911262c7c59d8449086217bc6508b8917d62ce4652865d0c7231ac6a8829d23ab17ac29f5071896612b46478369080613ec27984f5076e0ef426e84e307522e1c63a8c7d11262c7c59d84350cba32942f78be518ce2ce414e86390bd632de6a8853e996b0044010810e995b00348ea4ca58aa6184c29f4c8f875e323a649c6dd0b99323e20184fb09ee13d41d58b31092a13a458e8c83966617bc59a4c81808a02c2630c03d20e1305e37285188fa32ea42208b90874f15fc29f408d89f613dc0468579074d15de2bb83a10fa2164a5fcc37d21122ea422a8ba697ab327422a8ca89763005c08743a389f613dc1d147a18316429a39ac0e1057a3182204c4f709f2174c2044523802e3f02205c08f012a3d0a1d0c4fb09ee15dc1d043a381160e8a201d2b517f2100c640803707260e441c28bb1195a323c2aa805d22ae1154652843308161e943c1836f0a96305c042c2330109100e95a8bf906e22ec41c68397191e32b42aa8f410016011c026838317aa305c22a80cd194a100c205842f196a0f0c1328cb688074ad45fc8f41009a305c0238bd509f613d43d487a10f461d0439a8765080616ec2b7822304ca32dc81c83c30772148c65a8c831925102e27b84f901c6102a95ad2b725694ae63748518a56f4ae495b8bb0a57300f41c29071191d4ade1c992b5a26232022ebc5d705114ace3708356a5631b54287500583b240128b0d1d122c23d0a8aac3430c221b0a7a9c4931ea51586249915480cf019c2b052af86661a52956c5630a7d3c7637485ab0a3e06cc1f542219e3a08822b0c56107014aae30b8468a5530bf486552a78b5a3d2c94ed29d04f14a9629785709f5f04fc7d79066a547005405f821f1e954a862f285e10d854a7e30986c30bca11aa94ec0bf04a1477e7df855523be019c7a5529b8aae087a94cc5db0bb21b0a94bc1c9063e02a40b7529583aa4a4e18d8f2ea523042c0868dcaa51f1b8c7ba528d83aa0c34797528b8c1a182c29f528984de06a43ba87192199340e0ea82d7212a340a943c6a30cc54a163738f988b8716841fc85c299a30754668511386163e82807c1bf07d5334680780d68c0b045430286d304de1dd438c87b30fda334488984350c4943360e790cca4ff1b5493f52838db61a32940c6a70b8949fe0eb84010a2111862308065070549f630784688f03111c7b1878109b524f6193893ca4f7351c93cc0471e8149de29785370842005c1c052759d923b3421b8ea4a4e715fc1da52718aba1b0a937cd510ad549b692e8572a4d73d041e65269a13e09f42db91da80b744ac0118dcb00b609f2933c1ef04fd49960ea8f2ea4c71b3c2e24f59806a07ec7ac8100a4c32e542ce50e3a1c60f9292fce9b1d6e11146d9525d846a496e2ab856aa46714c42b55231a42215542b54d6f9ade48cc9185025a04a036292cc53123bd491e9238ea11d9a11246dc5257888a3a7292ac52f0b39494e041805700ba0faa87cc37d21c70e0c0308f42a0233a8475f84331b7123f60e4831f015205c2475c57d0b39066e324819b120e) (ReplayFast.packedGroup 6 0x2b945108cc5120e270247fc6b7034213d440c88d311fe331446189078bd603fc483491381320e6433384f506d6126422a841307ca16ac66288c190320ffc45748ad87ca16ac49583ff16d1225638b91070e370f941f386b721491c5e25c84bb0d6e42c2333c3a10732026420184fb09f213d45948893112a1c5c59d85ef1672183c333871b097212ec32681b70aaa11aa38dc40309f213d427d839916520e8438b8b3b0bde2ce4333899d013211b420284130e360dc45c8844717aa0e345d6471b89f613d480b8ad5112a224c0398a03203e1944956891680e7135c039466789f613d41cc84f916520e8438b8b3b133a2254449809908da13cc2618667082612bc38d84e5140601cc56a8341122e28b45de407381fe01ca38dc667080a13ec27a839909f22ca41d0899d09ca280c07f8b908ccf130c27d84f507320e8438b8b3b133a026423681a10d3e139450180ff02da2b5418b866700e63ebc1e28f410096097c5da416d82b240f2039c1a7034206ac34f83170cce05b40398ffe8e2f0e6404c84e30c9212e425f81bb09f213d427d8b290826115c3248895112613cc24f86390d1a327c36146f989ee18ae27a8b4c87430e6427b84f5169a0e6427d84f5163e02641cc83a109ea18ac1f28367113e23ba315c5ab073213d45aa83ff124114ce2098cc487430e6427c84f516890e6604c84fb09f214cc1cc862b074232cc58d462b8dda13ec27c857799662cba1d0c5770dca0e6459e8533013211b427d84f9074206bc0d881b30a2a077c25f84bb0d6a1adc20f8f43059e26644ff8aeb155a0b5c09a43a1873215dc372862a80e70e4c039807b18e62f9463383a1054e1e546028741242d0e662bb86e50a66026427d84f7034e068434f84f9164e2d0c4d883e9152a0e6427584c30a2a13a450b8b6701fe1be4581831d119a1c8c3b98f2e8df313dc0d084f906b20c841858adf04723eba376c6df0df115de29984030aee137427b84f916ca13a45a185ef16cd15de2998399013232bc3ec853308da13ec27c8b2d15d626641728c8700ee244a299c09908da100c24a871b118215dc3768717148e26f4299856b0a5e22b448d49bd8806125438d846d013223042bb86ed0e2e291c27d909d0dd2147c0d790bb097e12ec328840508aa22b44d08a07168203fc26b8b9118f20e1464647179e860f940d983790a3e1ba42b546ed880611b404c84950e36230427b84c309ba13ac37685ef155e26fc50f80ff18ba0b940cc8b0e8ddb13dc0d381a1035626f450e893501fe01dc09987170e461bb40b545778806026424a85770e352abe20184f70bde2de41ff8936948f13ec27b8c828aef13ec27b91ab221e16ec2d58c3b189e15042bb85ef0cb62ccc26e8c4a918313cc27490230fb206cc4608a47141a3d0a523c4fb09ee2454599899b17022bb237cc4df23ce1be2483c281235923be1f28f4308aa0de40dc864d09811e2e82d83e48e371c6c28a84f70f16137487e888f923e0ffc5a7464d8c9a194429f478b8e36125426e8be68e37125427d87d917ce1c6c6598b228e3711b424a87d917ce13ec65988ee896716ac7a1409989f613e448384b3075202643c5871b165a13d459487d915d611b420186a909e606844608b2f13320b946438ac70726197463c83b919611c6e27c84fb1332244c1ff80770e362caa3c5c4f909ea13ec25983a9120e2ca4447809906d2100c52386e516362cf448989ff07fe135c595878b165d291e27c84fb09ea2ca43ec8aeb08da1aa427981a1165a23044cc8b2f05ca197c56349bb85ca3172483c4b30752026420184fb09e6241c4dd849511822c8c5a08a47088610b422384d70cb62e445038c7d1a8a49542b54a47920e13ec25983a91376125444c8b23075e026420184f3171a291c64e898d0dd2246a4ddc90709660ea41d78099080613ec27984f511262ce431c8b1f13762e344c68aa3993a291e218843518f244c45f9498d86d226324ddc4fb09ea12cc1d4890716722c7c31c8893075e0da420184f3088610b42238b91170e31d44c6c4b5082632da483c9070c3a127a4bcc6dd0d85241e25983a9075e02641b4846d09f61f6445688ef95d2265c1728c8700ee2442456c4f30c3a23043ec840309f617bc4568af505ca321c62e838d17a9230681186df0c9206d48db926e915b13ec27989a3104a408c36f8649194a06d4361918124dd12ce04c836908da100c27d84f703420e645578bcb0fb22f9c259882b133626f44c683ab148e17bc65289bf153623044bc83ff11de26ec185859b0d2912ce3ec836909f613dc25988ad16660eac6528a47120e1f6427b8b0d0d3e340c49a4a478ae615c42aa8f1c920f2a6c55f44b386d213ec27b84b3120e321c16f82e515da291c55183ab0c362a6a483c40309ee0e3403b8bd518ba0b944834c5d8d5206840d5869f22d92f56223843517aa32325f3c46d09ee2d444d38af905ca321c03b891e97972abc24f44b380f612ca557c09907320da420184fb09ee13cc27a84951372229c5988b4d075618e45578b09067e30342d58569255a299495085e31ece2af416d8c5d085a317a557c099073213dc27a8495155e24c25c8c37122622e445f5838d08aa2f9a557c4f501320e6427b8495114e26e41b4846d080606ac34f83ff00ee2dc438d878b16ea197c7f382e10ad229923c5c6e30b36)))) (q (q (q (ReplayFast.packedGroup 6 0x100e1b48f41002202621d3c369074d03d607a8f3287bf4a642ee85d90382119a07ac07307be177435d919f0b5e16cc07a853e87bf1aec232820281eb16ac27a8cb3118101ce03980f507be45fc07a83df09ba15dc03980f507be244c37486ad080613ec28d81af097e22b459083ff122115de03980f507be15dc35789131e821374005851b03623efc23449078a6214d41bc88a88aef0f7c07a84fb09f215dc48386e519662cb2483c07307be45fc07a457787be03d4039840309f613e448389150bde15dc28c8f4709be06cc7998b2e8aef100c48a85ef07be03d427d84f90dbe15da48ac4fb09f22c6c489c3df196603d2483c3df01ea01cc358917e82a7054c01148ad915a10f421c842718f212b463a48ad98ee10c42218c99095a32a21efc07307be225647f8371112a0e2c1cb8b9e912b32241c68ba887bf155427a84fb07be13e4594807308060e040058895023e183c59c84f509f62c7c7a08487193210c463b48958702002c8448073080a3d0444a8bf9072631da454ccc507ca0fac1d981bf255614fa1efc3df01ea22a4209836b00e622b447f8f410752004466283e491ff23fc63b8385191123fe1c5839118e122b607a83a911520de41ef80f508260dac03988ad06e23d040088047009a33143268f43037212fc1e188ff072e2f3c6088265195523fe5c78b9304ca2eba456c8ad072230ca456c073188d22a607a8073075222b4454855522ae2272454c0f5075222a4456c4f909ea22b2454c55518460e0a1efc0f507520f7a44ec89518ee0e4c5d44895872e0e445cd43df89f213d41ef80f500e6100c44a889d098206e47a186bb0d622d142f7863b16d5227607a84f909ea0f7c45088a30d6e408432647a5836e06fc65384c087bf03d4039820307be1aec232c6b707ba448423343df81ea0f7c0df8f3287bf01cc10180f508ce1ad479983a183720f7c260420388ca118c0df86bb07d503d6201807301ea080c1d0471b85be3d4a28bc6b10c750e8627b84f5169a26e42448c99086210d463b913117dd080e03984f7034e06840d584f90a42145c1018b0316ce0e845b2834d03ba26c44948a171686122407f8077063a3ffc46643a189f213dc28b820316ce100c2f78b428407145c07a807308060e8410183670cce291c1bc871b0ad6448c37485ab0362077428c8f4308ce0eac1d683b70d6a329447f801118d5199e1a6860f237d0e86333807301ea119c0d88f470dd20d34231851708061e941d0466780e613ec27b86af0d763d1c0d986671e862c72333c07301ea1abc7a381b108ca0d9c30b860f0c26145c33384028fa30b942498c5c8ccf13dc1d0889d0131145e03983998dbe13a428c42038a4213ec27b8203036206cc0ee846924fa1aec1f58b1d15da2ccc4cd8a0101fe122c4dd4203869a3d1c35786b10dbe11a480783a081eb080c039840309ee03d428c86e50ccd03d6101871b00e613ec27b84f309d603d47a381b50732145c4cd8a01122a2c7424480ff00ee2fbc5d4803d176d145e2d5851687330e64101807309ee13e43e8856116c51f4603984f709f20ffc49485618c1e44721ccc20300e603d47a381b509d21c6c20184f709e60e841cc83ff0a2e16ac2b0451786d64a841f58f43083610841bc83ab004214fa07ac20309d21c6c20184f30d621acc37285170dd20e8407a83eb083a1e961bc856a8e3701cc20184f703660d347a386678dd21b7c1cc83ff0ac32d3c5bb85ef16f10e8627d84f7148e2c721ccc91f126a17bc49b420380e6100c27d84f709f213d45b08b3107320dec1d082030386030449883ff16e2199c38d800f084213dc27984f50ac24a843718b728e3713d427b88a706d6008c0768d6f1699199e7a084f709ea012c0208b4d0fa201dc4dc420389f613dc27a8b3107423d0c27c8b610732117c1bc88a706d601cc20184f3075614fc2f28c0d0ac22dcc37185690d8645545328345173a2af41018a968ac313dc27a8b4d09e617bc2438b7517161b7495043a189ee13d438d439989ea13dc27d8b3106d61e9427a84f7114e13ec59884f916c201cc0df92ab08d21aec30983e501330eac29f407389f613dc27c84f501320e640398b6116620e8422a856107c90e8604c839909f613dc27a80731662229c27c8b6111520e8420184f30a66116c1bc89071e8606e40d981c312620ffc5b889130cce3e344bc491389f613dc27a8b31122623fc7a08047032213bc1e18b750bde2dcc3718f4e91ff23fc63a844917d523fe21888fe922713dc27a8931226226e424f80770ad2021c5d384311735241e27a8073073213dc38dc4fb0ac22cc2333c4f709ea286c5ba84f109ae2a8a299c3e507ce1aec0df846a80e7199c1cc809909f213d4039890706d6244c38d8b6d116214ca38dc66701322664271871a93330e648838906922713e427a8f4307ca06e422a8f3f16d9241e03986670732026427a88950f160d9c4838f4311de06e445886490981241e04c8667073201cc38b84f5120e0ffc271893a920f026433385ab073201cc38b84f509c62df247fc43517c9225638b84f909ea138c5b640738732126404c891302da0e641d08667112a11b427a878b06ce23fc477801110fe3d04416807309ca210a47fc3990742199c04c88950986244c0b6878b06ce116c35b8bb9120e0ffc47f49078b561adc0d084f5115e) (ReplayFast.packedGroup 6 0x80c27a84f7011a046c16189b905ca2c24375840885870dac08d808d09ee13d41618b750dc20de458442c38742046c1d687f30ef61fa43ae836b011a1ab427b81a1035613d41d38b0905860d3a1d3c08d09ee13d4375859116e10e8608d83ad06d6023403985ed0d4a13dc0d5869f09ea0e9c1d08b70874f1b743758b75074e2c221d6c0730bda1aa434f8622874f1ab43f487eb0eba1eec33182c386160c741888a1b15c63c7c8d9828105862af21d0c4f709ea0f821bcc0730bda1aa40d0869f06f10dae04682038dbe046c30e80990c0601ca08dc11b011a1acc35886ad00e613dc27984f51eae2dca08dc099011a01cc37286df0c05026604680990dd21b949194099813201cc2ee853d0a76023435986b10d5e13dc27c84f516c2080c23381b7036206fc08d89b91e860eb41b584f709e613d45a6848919322ea41b8909b18ee10cc5f7436b89ee13d403b8930840702340398635093d026603985dd011a1ac435683a907ca0e847a1408d80e6023404c83a70406176c2ee85d906d614cc37c87a50742119c7a185ab249d0dae04c808d09ee13d41d48b4c84070e9c04c808d09ea10441b58203113e33141d488ee84070e9c208836b0132023427984f5113e080a1b5c36b06d20d9c3c54203998a241c454864d0a7e0ecc7a181c304061b0a208c09909ee023431543df875242ca1d3c09909f213d40468b448133117c04c808d00e613dc27983a7092a32cc274888f08ca0cfc20843a7996602647a381b1011a01cc27b84f3111e16ac27483df074e180a232c49517cd026604684f7013232cc48f409988be146424a846d0fb2023403985ed0d5213dc0d081ab0d3e32cc57c89a716a201dc04c445f811a13dc27c8cb3168502661728f50811b0264046845f0c3a473c23284e908bd119627c8465011a117c27b8cb316cd119622f8cb308c915de16c91a688cb01cc04c861d0c06325c22f808d09ee13cc27c8fa308ca15dc7a3846d0e2e4a642d58c8e8e2f1aa427b84f9067e0d0c5ce8b8316062ae415e91a681eb444c07a457789ee13e40ef8b03224e26c2232c4f709f232cc50b445f81321874046807308be11942bb46218c06176c2ee8d388aef13e427a84f716c20ea48a68716874705640b6841f0745119604c861d00e6117c04684f909ea2db427b8b610bda1a940d381a10d3e180c2ee83a909ca05b450c8ae1062e03d44d9445f89ee13d427c808d16c201cc27184f709ea13e45b08649075245cc2ee871688bb05641d1c655060902661d184f5011a13e44d9808d07462dac03984f909ea026450c88a1114613dc5b085ed0d4a13cc0d381a10d3e18042fe928516da3314582845d08be3de457084650ff21ffc3b4877b05ea1f5414082e105ae298455d9155059a085432644658cca198c261858f07520f2c93c83d088bf1ad4791445d89f213d418d8b6c813313e427a85ed0d4a069c0d0869f0c0202645b643a399660e8a22dc64909be1b0c0da851e88970c7407a43b78aaa455a1d1c08d09ee13e45b289b10912100c8c98a17125203fc1ff807717de2d8c5d485691f89026618f80f4811b01cc27b84f3011a06cc0df81c301320e8c1db8f47092a147c49a83ff09d22ddc208c5ab2532180a1dbc07309ee13cc27a893116e60ffc5b885ab253218dc1d3c60f08ce10840078f410b5622742b492528747026404683a3038613cc03984f709ea24c41ff8b710b564a6430e90090c050e8e30e808d036601cc28f83a3074e0edc274914d0a650e9e1d1808d0366147c2618f4708da187406281c3037e01cc2f686a90d3e18843f887ab08220e9c1c28c38874f17b4279844b17361014040846b0a66004435a85d90c2e0e9c7a7926e88230e4c1c68c70874702340d98f470a3e18740e1807309e60f8c22d92990d8619bc301437984de2ffc31142038d6a117c1d04099813202340dc8f3f038613cc03992990c0602641d483e506f20d9c04681b91e7e070c2798073253203140df86a5034e068434f84f50c1e3de436186510746080c23384af079a231c44e420386f20d9c65983a90bda115438b84e5040614fa04cc08d037e01cc35d83e308d218dc35d808d037e0f8c23580730bba06e479f8602811b023404c849f08060232101c8b1105a210c101887e880718dc03943dd95822c421bdc53d0c050266659809881eb135c07a420389ae0c5c07ad0a91199026604680f501323d0c1f385ab06f6080a1d1cf41002214fa1bdc4952355080e2d784f709ea229c72c419b8b660de41f54099811a03d404c8a0d07d60de404680f501320da427983eb08b611740cd83430d86161c5e88570833702341f5845b040603d404c846d00e613dc279869f06f61b0c2c383690ad62aa4301853f230a3fc4336819b105621bc681888486f706d428f856b22ce3d3a101c08d01ea127c04cc36909ee13d424a88a704060fac1bc80988407229c1b48cc481eb01cc2fe807309e603d4506929881eb17742ef85cf09ee13e45ce8b891706039420887a9170a1d6c604408d80e613dc27c84f501ea100c35d85af0b6e0dec2e785df0bba080c23383dd03623d1c4dc84891922326462b80e508221e8c3b2808d074630946098bce86f71aec8cf85af22f20dec2328f4100223962232c4651989100e03984f31e860fac1ef837906f6100c23283690131119600880811139)) (q (ReplayFast.packedGroup 6 0x2f249ac6d922323e0c94640bda116411405e49318d62147a34bc0c70d2d046e2a3811a9253184416781b11f1505260a4810b0325247e89982b8922b0b9c1718994896b1b0c25a8906922719fc33986c2920f4a8421048ff8b3a367a47ec6d5091b12345a448ef89aa073481448c1813a0ed245ec55d0c1e455a456c5ab249522a62bd857d0d85229e278853291473ecc29f858104f5228625684f0913f332c44f89eb063a2b9a44fc30f144922763729192913312145b448958bba10822fdc5fb0a7d223e307846690571604415488d992e0aba437c1df131120ae603824d012e09f2414c3c90325209e7d58002904b166c2e647ff839a132428747f98b0231fa1cdc3fb22c61f143c483fb07351fc61858f1b1f6d1f9e3f38df504c2361a3f5c61b230d1fa67678d8904be39423eac21f1f7a017c13d47d1807a28da3dbc5dd095a10823d8c1d5063202a48124171899e05c23d5c24b018245822e1c7790f360fe42d080bb209e02ec1fc87790eee1c1c3de80d50b86028c2c783d08f53140483c47a58a6215c23ccc5e305311e2e4e3859113951d961fc90008ebb16447fb419f8ba6038c8a040d9954e271a069c0d3033e0362314c6cf0eea1ddc3f687bd0c434a0431444ff836e0c12192c6cd0282133c5ec41df917e0c944ae86e1129602a40ef89a903920ff403c80d90e0a1f1c7ad8798864b1d944d683250ad226aa1abc6e706ad0c9645f86e1129602a427f896f03be26a47d8840118a626bc310832483bf077c3b28f8b135913fe45f86e112961d944d684ff135e3ec48d289a889ff1d743b289ad0dce1b844a5833f104e20a43c584c30992269c27f86490f4a1a342fd8fb30d86183c94583af22e51e96370894b0f1613244d3864909fe22fc0548765135a1b9c19f88271052163c2cc90492516265c2db86c28f1722fc20086e1129602a43b289ad0dce072480592b106160c4c3e389830e0a1804325908b0d221a3c4cb83bd07d10c964c184c309920c9466489a68ecb22fc3b289ab0dc2252c3c589a91f621e6692689ae8f17077c3b289ab0d9e22fc370894b0fb2408c26184dd135e269c2c888fc8ecb1d9445f86e1129602a430e81c90f4a265c05d878b0f4603444b7806906b6127c4e191df24f636723c5c7650dc2252c45f81c90e021c1439187c70f161e644d4478b917e1b844a581df0fb2408c26184dd0f1626ba3d2c35b0dd61d9445f86e1129602a40e489a90da21e643e387050f4625bc80d8f4f134e163c2cd901311fa26ba3d1c0b901a91e66368861d138614423c5c9a702824a5a3b2c8bf06b60ff44d4475da30a26a23adc6eb06ad1c5e32791a88df349542b646e1865a0d52354c2e31f011a9611282271a151a7e6798e268c57123c28846238b461b5493f8401179118860e490468baf12bc20d45779a960f5a09bc13703a24252072c0e50bad14f61f885a10f3114ee2b3853e8a670f3493983d48a3714d42b544f99a9644b415844f785c6410a279c9c705c22c5a254c52f0ad9119629a856c88b714bc2b5444b83e2499a208c4eb1a69101e1a286e90b5a1b0a201c611059d0eb635b830486f3357c7318e0f04ae366a1b5c6e30b990da631b8570835707440ea88c282cf059c6ac81651af1069e02481fe8343140428183e0823710c480e8fe1245904262a48c1d245903d63668591250e042204cc1b11f11023634d8699080e114425487b70f6101ce27c869f035606840d384f709f61a9435480730bda023404c836b06d22c9c838849513362ccc1bc8a0102360b9457687d901ea3e843448b3486f313ec1b4808d09ee02641bc91c315d90de604c836b09f213dc04684fb06d22c9c24a84ed166a2ccc4cd81a107590da604c84dd0fb20dac04680730bda1aa427d81a103561a7c201849506d2261c5798ae906f227bc08d80ff05be2a7c7b39189053e0a94565831317c50de604c84dd06d6100c24a837900e50da604c836b0806125426e807306d20de6276862086d302641b58403092a13743ec808d00e617b435486a509f6069c0d081ab0d3e0da42088b23140e0de44d044118132137404684fb034210445048949075b0b941d687f30ef64642208c09906d612543ec846d011a01cc35484fb0822265c59282e5177d10462f686a90d4a13ec0d381a103561a7c1bc89a3063a15dc26b897318da102614f8f6686f3112c1bc436989e6026436f836b0806408c0d782c308ae116c3768369011a01cc27d841108ca102441d88cf1baa0ffc5024465811a01cc27d888d1222375422fc3ff16411046046807309f6209445e8dd507fe267a204c40301fe0dac04c9023035e0b0c0da86ed075e1b7c24a808d09f613cc4c687d11131100e1b580730c6e12721f0c55506f90de65928b4115ea0b9408d436b813201cc1bc84dd07c2146c28c81af0dca45341b5437980e6026404686a509f613dc0d381a10d3e0de458e852115da17b427484eb166a2804225899a86f313ec04684f701321484576851913361b9459982e506f10f8636f84df0a310dae25e86ad0a310b0e26f8f4882af138c1d8415382ae054a04cc36b058602621d3c637093d0dae046836b1e820e860058fbe86d72254161c403093d046e07f848b23190266046889d21b223fa046c08d0236026435986b10d5a01cc27990b50cf63d5c301420394420ffc469411b811a) (ReplayFast.packedGroup 6 0x474c44042f3847a07bc0f8897f112d0b0636c81d7047a07cc16090070e9a0bc443c815911221324263883b2346226a178c4c30b850b0611e830b06f221e40f681f10582412412e82631bbd0b060f681f104b609846ef4147828e026411e8893100e22bc2d084fb03e607bc0f8912b04ee206432086bb0d621adc05981b90366433c184887110fe0afc7c48886857f0cec0f981ef03e21b5c0ea8e6d1c8e38b417882f3057e0b04355480783de07c44bf4765813207bc0f8897f0ec91dae36692948ecb14d4111856e8c83051c04c823d0eca190440c4765828e026411e840107f2224a332c3f7200d198e7d690070c830fd440a449180f201ec404444b91160c5443b442791120c34440437983e607c4180830303721adc225423f83aa1d9211ec0c70b6e112a0a3c09903de07c48958277028e13ac0fbc1b3126105c60f681ef0a6a08d42b74147813207bc0f8897f04ee06cc00f8011204602c40f681f11b3e14e42ce409983da07c40088171028e07dc04c859b047a0e447a08378847b051c04c859b02e207b40f88d708133219c04c81f708da051c1fd839910c9026604c885d047a20d443381711f4e1ddc3de81ed03e21ccc6cf41f7847a20d40b8880f015207dc43383ff1afd07de0a381f710ca05c4008859b1e8247c20fbc1f7047e026442e91f507fa203a11ec147066608f21bdcd7f04ae37b20a3c86b047e026442e814710ca21848778820828f21ac0a3886306f61244407414790d6051c2658860828f21ac04c885d0d9a08fc0fb8f2f0ee61eec3bc876f06f608f42a686650b22219c83088651f92051c193885a828f21ac0a38fb5084e21821bdc86b047a026441a833502b2026442e823f0d9a218c0a084cf1396203a0b8c011003e02c411e83330132217440780a3047e21ac0b886cd252a1de4383849110ca422c42f864106f63faa320c09910ba1b3440792950eee1ef4433859108021702248c1f7047e026442e90611966219c42f85910ec907de04c885d03a220820b8c86b003e00440b8859110ce02c4431809910ba08fc830880f10ca131c1fe900682e305c400c8011101e208404090c082e3028c11e823f013221742c781f710d61b342488835066a072c0ac817110c5124604c885d03ee21ac36685390b3a0f04051823f20c2203c43292650ef21c1c845885f0b563d0c1bdc0b307fa40da0fbc23d03ee0ccc41a42859cba366211ec23f03da07c4141823d1c9d0a0e0f681f121c908f611f801f0a72004411e88670b3a3a3405884ed101e1004432423f81322174186831b10b619ac435423d83ee20d48308865101e0ff474641f7803e00440ae80b083cf192434840999042079c43481f7065e0cb44358835038e02643e1849106b6219204cc1e710d207dc197886b0d8e25e442d8641065a20d404c885910420b7c1bd8a6103da1dac3dd90670cc609646f141f78132216441081e710d20b7c1bd81f303da14e40f882af0eb637e472a8abd04b2167477041e7813221641bd81f3003e07bc00886e7101e079c7ef8835016202a46b38d8f057a362a0f3c1e7108e203c0f7856910ce026442c81f3003e14e400881f7065e4a14435859d106a02c42c880a91ad20af46c641f783da079c423856910ce007c29c81f100220cbc942886b0b3a02c44c141e7844620841bd801903da004450481e71572203a0f3ca0906f607c472081f703f2201c4bc885b06f6026442c8a09047e08f455f8ac1050a0a0c0f34ac183e639a255fc37b03de38a2504c09910b2208416d81ed003e07c4008832d141102660f981ef059a0b2c357809886f70c2c4bc885b03e607b415882af157a21ac18b8835250a0dea55ec33119692ae603f807519c529865308835250a21a443085ef066221aa530c15d0bda07cc0f68cb5056925e60f981f1064225e20acc15914c119ae0f981f106523f3a334c66b0d3219a23cbc6b50d5e0c848dc830486eb0dd43cb87af07b61a9c8844aaf802200640404aad88aa427a3efc0370a8e1f7a4cdc305060216246094635892643ca317c62f0c6a1b0a4c6c44508663bc23fecdc50ffa26344cd4aa38082020a54fc0130c9e194c9564a9790ae01e440e4a95899a135c2698b7482cf059c6e34a65839a072c0e4890894c307cc0f886550611291e0e581c9102528de095812f1a2d28963bb834a941b1b645064739846215ba352c1d90d491cce2c785c08d4b0fec8fa469f815208e46b543678d4a1a7a1b2c23919f5006e39987388027006c009808106ca0d9c9084a1d8d6e1a4250cc61105a11436365850c8c4b181c16c8624942f1ad4348471b8d9e1c6a506cc6923ad0c8e19189b2941302c45004a079c7e378c12c8e84940338fc6f182571aed034637f80d092f30c044bc83028ecb16843b249ff849e367a332c63f0d9a19924f7d0e11f2d272e0548bd8938f48d46f849bf9c96095c6c141bd837a1b0a4dec54b219126ee176828a8eaf18441664745857a03943ab874500a926e62a385411e0d26ce0a6830093630a8c73749a78d9640fa4d0c22f043d13fe14682cd05961ad427f499d8d6a1ab431d454f8db646ea02ac54f00a9266e6e884331e29266615482ad032d265e2c792408f4702a43d1498d88da37324c4c1b31f11260e2c8924292f306bc356835892e7330c65e8cba929349342ce4937836e06c40c940bd8472))) (q (q (ReplayFast.packedGroup 6 0x22035c0a921ad0026035800910ad01ae40680990106007c0f880110cd60ccc42580b10d3e20ca004c80d103e073c1418019002201fc04c80b9100a020c185833d03da078c0f8851b10660cb4193884d109601cc3b582390ef21dcc67d8e471bb206b43a580cd00d601c40a2814304d2002439f92168a3720340e78283013202e419e8083003e00440ae80a90162146c42883210e5e212a428c15d0cb2020c4268335064a056442848658c92382a431c60f0c7521860e480a91fb5217e36a85c490bb1b947a183e503663d1c24a838290b71c8c94b406580ca336a42cc09f0b16093a06ac0d50d3a41f437f48538c021272427c0c50045212688a83e900cd001602e8aa2800300040028104908f354c78383931e2505b688f83bf02d91fbe29f87ef0ad5034605d811500ee0dd40684845839e01dc7f992629087155c0f786331eae4a642c4853e8e73155c39c45598ab249c2009c013114517ee00985fa9083004c85e453b802614ea326c0130c9920ee0098ca482a7004c0a9405b8026016a0a5c013029520e600990328e9f004c3a7483580264a2a418c013252120be0099040905b004c95648218026375240dc01317a120660098a9a902b004c4a8447b802611ea407c013198920260098d30900f004c64f428f80260a3a073c01301cd200e0098fb29003004c87847eb8026426a3ebc01310011f260098fd88f37004c516477d8026200a3b2c0130fad1aae0098f948cd3004c7c6466780263ce2331c0131e75008e00980228a7f004c29f464383a23fe21ecc3d9079d06f60dd81bc89eb073427a4641839a269a315c1d30c550c9618e83248baf17942eb460999a62ff22e1c649232d06ae0ec81aa880f13f4203454d892a199a29cc093255101ce0398c408a3701cc5e3426b802609ac04c8dca815700bc05544f58d963bf2263c347128512960e388cc892316848bd444b87fa412a213c2df20290f6e2cd91f087b30f5427283b486f70d9c6e98de30452337a1bcc1ed03e20d661bd8e468677150c2c942f19bb20bc4710428383e607bc089811510921fac427408383e2020c14181ed0b36393a179cd6b04aa3572160c075019d0a0e0f9808303da146c30082b083b71b7c837411790ee04fc41c4083803e004419d81170132020c11c81f106763902041c3d903b6020c29c83790b3a418443f84d110f5020e0f681f107b6020c1ec828310ee0b0419d81db1d2613ac272887f10fa07642a64283867602640f882391cbe0bcc1418e6085e707c40f683da85830f6419d809903e20b0483d883685830f640ed808301320b0443b813f20d21db4394929710250b0617983d90676076c04c81ed03e23da43bc87710ee61ca43b4874b20d2109c160825f1ab6096409d8e0909ba0f1443f887b1c0a10fc7e442c18132076c7b487710ee61d2c3b49069084e1eec3bc872906b20cec0ed81ed1c12095c160428387920a0a213c3d90676109c1918268884f07b400f81f1002202c46ad42f387b20cec0ed8083013207b40f882f30896020c0ed833b07b20bcc04c81f1084e21dc11c8e5f06b30d641e4837885e7026441c8841106e190c3b4877105e5112e442887d0d9a08e47988d2704ca376a213c1410676076c0f681f10d9a072c5ec92030a990f6e2c78e4e87b307cc0f88301029a0cec00f8011022d0de60f681f11c9d0d66141833b83b6020c0f981f106360c7c22589b31071076e04181f303e2222c0ed830d0632220c4d9884483b707cc0f8809903b608e44418301029a00840f6801123d1076e041888b03e607bc0f88e231ca6395415e887503b622cc172883085e71b349328f6910150b060f981ed02760b0433442f1844e01fc67d42c181f6444215fc1cb20bd076e0f981ef0ead020e0f68083003207bc0088bf0828f06c41ac408383da14e40f880830b3a393a041c2c10106076c03c82bf028d076e248880c81073e840ed82c10022006404181f303da007c0f882f105e602c44b98323060206bc83a4323906e02a440842f383e607c419180110032020c17888110132075c1fe8f371e7a1b2c315882285e302640f88315047233f2160c0110032020c04c8fa103b607cc0f8881d152e0ff41608323110608e468042c1903a07b400f81f1002202c442280a912e50afe0f981f1063e0c5442583231065076e45881db03e607c418f831510fe0c8c42141db903200640f78011057e076c03f8cf483b7206415f801903da00440ed807f19c50afe42980751059076e429801900220894113807f1a49051e00f801103b6045e0588282813302640a381170c820bcc1fb88071035045e0a38099022e07cc0f781f1225625fc13b859f0d621adc40d81b903660c247c4881103da07c440981d9061a391c6f682592001045e08b8765013207bc0f8912b12fe09dc35881b3047a21341ac81ed003e14e40f880111f320cbc05888fe847b07bc0f68aaf0469045e0a381d709ea026411e81ef03e21b6416081170676198c3a682f1225609dc35d859f0166433c15f886c86770b040f981f11cda0bbc723411785da0d1c1798807084e02ec0eb81ef03e244ac13b86bb0b3e1adc0dc81bf219e21cc08b82d7105d045e36c83370efa40143e48779098611b43cd83db07b20dcc1cf8469097e22944558609022e1292160c099028e0b040f981ef03e244ac4bf82770d6e) (ReplayFast.packedGroup 6 0xe0a33bc67715352b568ad81b3232a14bc1104acb8c321b0a563c05f043d016e00a805a958301dc4714abf8dce3e2c8e6880a91b31b6c40548b7916e0b5c46c4a3985ae28e22afc55f043d23c648288bf05ae23c255ec57d0c9e14fa02dc00b00b5185e3d486170a7d1cbe397886f15ee11e457d472f8e5e121423a8b04924b241449282d911e1269e55289a716252ae603b898e955f074c45d4aa79f720f4a551c91107ea24824b8c97119b204bc6a94a9f8c9a4712256c4ad17c12a6e34186c2952f3ee41e848a191420f3a530cafd13560b5c5594a578ab20e0230cc6190c2a14fa2c3c5870d850d4e1a9878d118d29462c58fb900fe44ca523c82b04f128b62c0853e944b026c6034a0d98020f341948fb8941319d434086c29227244c5048d2f070a34b2504c38d07263bca4d9c8390d25269e16f898e93430c7c4ca45b18b62200c86a825093171e641594983998236441c48d9292ff27dc1898ad091f723ec18a890e91eb23d416b890a92fb192c4af49798126266c1254971826204ac6e742c984022e742f182c9109614fa4afc6010db61a3a02dc01700b5064e57783ef1205061e0dc81b3032505f60c3817d0389250e4a1831b063228524a8c1b30291250e580831f13e11dfe049877f214d05b6049858b1f7205b41da4931807a0ae23bfc0930efe05fc03180e692273bdc69983891de9241e2b588ff906a1aaa46ec3710469233633c880c8f2f17243cb48b39eca434a458cf43122d1e5e04185650b961e5c29f48af81d6008a330c65b0cc23a5a455c14d032122a6334868c914b1e6c2e648a39bee3c9476746ef86820ca417e86ef1009226e6f58df31bde103c6ae4897a41a3ae2449c66308d5224633a8804911737b46bf82611d1922262b28158910f1abc35d85cc83d704bc0f5412381de048a06ccaa712fa0362442ca1905a2154c2b548839c8a3ab2440cdf31c9a0964765487f8a9240e243ec581231521ee6dd8da104ca356243cc6bd0d6618ea34fc60f023d12de2d3869e86d741cc12791dd0a5e0dac2b741bd896e06f20f5c2bd03d521de32684be8e170d0454f86c2881f038c0b1802f081e1c2c083487582a2008a439c5ab239121c646e83f307fa2942436d28f1e1121ae24783fd14191bde37b8d4a8737074c03d839a891b1b440eb80790919051e1468321028d21a6135827e90cf018c02f81c490af174c00c4851a2a6107a426c17503891d963b288ea834348cc301406583420192421c1a1108515660d085588fdf06843f7462f834218ba425c1a1115112d60d084b4906f068448348338342244a411c1a11e891e660d08798903f06848ff481d83424a7a40bc1a124dd204e0d091e290230684950480d83424a62110c1a10441202e0d09154900b06846a847f583422ef22f1c1a10bc5039e0d080e68fd706843f54797834241da3c6c1a11f091dfe0d089708abf06842af46ab83421aaa3b6c1a11ead1d4e0d08f608e9706847be46c383421b0a0e2c1a103891cbe4c7846f1315140e281872f14b211e452b472f890a38ea281c95d12be11bc4b04501906a18ea27ec3e921250cf60d080650701057e06f815f020d0686397833d034213f4280850321b20e141c8849919151cbe5ee8c95067a0e1c397433d986a0dc40d043238a6215ba0d0c32308da13f4280849903410c8e19e81a183420c8a19ec74b03420cf45d0474b871e0e5c397c1a119091bce30e8bf48d3f165c2e6469d803a0942207c78d0e62103a335c02b0456042231fcf630efe1d5407085d520da151c7b185a50f060b7c8b2451b857a03921bcc55713410c8e1918c8a86cb155c2b7433d871e0cf2191c32317560cf61c58ba486470e3c1c68c9485e315245f6425384a626f215fc2e322d50a0e0058bb0822f045c58f4269817616842c88f768487151c7f1915884830cdc05d876b03aa0902068c1cf01a108f635d86b10b6616bc0f1c07f0c75051e3cb88f7059e1ab40a341598b2e14fa0a2c5991069045e1fb83f916a901fe2fe853e80e315446118380803f04ac0cf401981c610cc20640118a8e110c32d86f30f9d002608b800900e2088c00c81ed0022007c051825706f203340f1401f80fe0514004808303da007c0f781f10022208c19380b11aba35941128a0080ff00240388223003207b40f7801100ea01fc90041458012051404c81ed03e205641138fe482b302640f781f1047238820a2c0090132088c00c81f1002201fc1b24071822e01c440e8083061602640f6801f03e2004411c881102b20c9c1908817101602c4409863f099e265c15f41178012088c00c81ed03de07c400882f080e301c400482230106026400c81ed03de07c4008866b066608f441b40718012020c18581ed003e07bc008815d065e19ac0588a4700e204fc08b88110646051486d8d650e0a089451240718012088c04c801903da07bc0f880110cd601c4408823d84720bc2038c083065e19ac0388707003e057400880b1013207c434f814483c701fc66f4145813202e400f815d002202c400481ed03de0c8c86d87f5044e3592038c01f02ba0044058800901060c2c04c81ed03de1de40a280b921b602a40388d6510ee08941a541458ef21db4041830b0132204c408900320ad050e11c80b90ea61de4121869d251901c604c823901060c2c3a9876d04861a8c82b4009847a)) (q (ReplayFast.packedGroup 6 0x28220ecc96712c625844ad89590b2207642d085be860b203c1f2430386060c141228874898b2a5426884c48d0314dc2ce43d987b22282260cb591f262d2a0a9c1530981061650c8a3082f712a444886810b3903ce0c2817b038903be07780f292ff47f44bf4c5f86861f846164c5d8c96201262cc84b0cda167244cc899211d161e6d7842b1b69160e2c18586982728444688401141d0fbe786899f07de27021ebcc1307ad2f461a186111095171e2e38bd0987320d42a74acb8db61a42524c343159528e651c8a4896272f6c6158977889218fa34bcfef1f721a5a147c611051d13de01c8c3885ab0b5451844f3a18a13dc27947df9c4a38ac6d387df1c6911be297856e810b021402e8ae085ab1cbc281897b05c20b542378976936b0ae458982b4913322644da89c0913311d444c4c579b66111c75d4c539d2e36b42248e88976b2ed43f84c4f9d22099c6c14bef90b2367a256c3cf095a0f52593cb2707a9290e298856c945f256c51782d71485255e4ab831112cd28c65188bef15420b6c4374c4b9b4e38ac2198e2e887349d421c8e9f08863b124a5cffd1d0d10e621e84391d4111e65078a0b08f2252a121c5d50485311e50288d507ee2882620c80f07d530ee401827c987300cc6ae494f83a2072c4a7477f9cfe35dc73d8e83081e36aa385d15b0efd13ee371870a848313ec120401f886a007a068c3f301a1004e004801288e707442394ad584e22b521cdc48f073512361fe848c82bf00bc0af46258da618923efc4490fbd30d63679124908344ac42048198c3620623bec0090ef92fd65fa8c2c971f193c5c74bf197e230b20acc00902b130ce2ca8605801214fa0cfc435033d03d618d80f488e711cc30246358dae18d24e5c319139523f61fd88fc984b38dc90e428fa3620a3a60ecda11b52095c6ac4c139ece08648ce4b8397063a42608cde71d460b761328d7a857f0afc55082dd15fd3036212843f1b81302e16791b10ccd0b2e59a81ef0595291652e8a4505ca257259dc6e303e6172459d4c098b92172c2ab8bac980b08647a5482fa36220ba561c81108cd269e56189a697ff29749228a4497f317ec31d40f381e607125facb9d04522e5a5f9cedb1dbe0e1476e4a31946225720f1c5630dc620d40f14bf1973a08945fe4bef85c20b544ba4acd959a3b941c38eea949329244ca4a399472259a5c7c29506051f263a78b8e8f531b743e486690f512fb63cd86c28c2f0a443cd44f58c2e1b0a18bc31709e92fae1b38de297cf1b7434942d38686172c2cb81590c32178c1694be58b5a457a5dfd23b19bd2dc615a832905312b865df8ae116e1156e2ad9210856f177415b4be38d6e1a4a5f0c10b021a008a566c39107163b8a54dc55915350c4e566831313e12f7612b8cfc881f10bc2074a5f94be2742524ca4f05b62aaa519c96114920b5c5194a31948a0b5c51849d989a613444ec4bd5901a180a5e8c81d255614fa5e7ce571b22095c6fd4bcb8b5a48ba5e4cd891bee095c7284bc7906a1c2a5dfcea71d360e1c75a4bbd9bda38b41128e7c977335ec6f382571c852b861c8838b1d3101f6015807c943f062457044c5898a287a569cad31a092b8614e8ae0976b41ac5cd4bb19ada09746c74baf8a62180a00fc029003d2b4e12a8d3693f73e4491549ed8b1209324f2cad313da279418a89fa975b0d0c29f86190bc646f25d5c5890d852ea673a8de304c63a125d3ce89072a34325d2cbbb189a09945fe4ba186820be43b682b4973f2e7c133825b1cb52e7e770825f1ca92e6e125800d03fd2e6671f8e8504ba39d25c9cd771d0a099c73a47f18fe248247db4883910643ec905838924512e4660d8c4d04b22ff24f6c30d063627b2569c319063e0c4c5694b8f8dba1a3a5c6cc1b04ba31325c5ccdf0726379a5c4c06724212e1e68d8b859d720e347564b839d8e098c6f84b81983609545fe4b779bc6095471f4b759bda095472342f3a1ca0bcc130825b1bb1179e2f382b096cf450c5b34b739cea35dc1308de28fcf1f9c6f28d7904ca3a525b8cdd71d3d2dae73b8e7d070a39e25b4cec91cde35bc31f4b679836439c5dd4b659c8635ec12f8ea296c738fc90c8e8496c300dc6d047a7889e3a7c7528e6b08aa1e9c74e4b518a8a48f25a4cd17071a3aaa5a2c1cf11a52d0e6568c18941b1a2c8a28a0c967b15fc7a14b3b8bc620b259cc11f037e3d0a59ac619059d2cb62e48b2c96632cc462c4b33a2a61272596c5e316592226004888896630e4c5cc4b2d901a0ad2595c07711c92ca660c81891959228645083d4964f13748174b258826341a591c3cf07aa13745f045a5889216921a9cd3b06e20d4a448c6f9112215b258ec5470a96484c70f4b1b8ce2205a0efc7fd03bd08862ab8220962f15ac92a86810cea205a589c28d0669145e35d85168ca7193c329853a961f155495541c18d7a07042344b0d82b22af43d44847908e2c3469e83911a912c361ca83971dfd1e9e60587a722690c263278308961315a424f435381463d941a98c19009d0d4e01d8e171eca0d4a42bcdbf1dda3bbc7728f631f86215a582c6e9093d2b4611c8ad082ab055419a4b0390961672575c58915d52be632a911a82ab0a6c184815502a22052579c5990c312bb67b3909e95d70bf41264ae390223f02570c30906692b7e373880a892316442484a9b80ca) (ReplayFast.packedGroup 6 0x77e00982430dca30947d481df0fce367c5d2855f223a145c30685cd0add077e1e28c16825b04b44b881de8487090c009835b0ae615c478486e91fda154c7a392b903620b443f083c316d5090e203801306b6317c1218573254a1ba46128fa91b3e3c242b8880505fa4a9c575440780260d6c62f80130ae61ba42038f4f17be4ae43a88a57078a484227fc5890cad12465bb8e7485ab019c16a4243802610441214407a0c215ca121c0130732090a123d09f09fd090e12180131f42317c04186f90b9617247a3851903660f2412381a705e62dcc2cb87e1195a2f5412782b10f7e3014164424780263e8412382430df2172c00985c91f42317c5ea42438486069c1b5ce4f21561f9a121c0131f42090c123c2471ade3ea415c424792863a446868e751d2e187c7e54243992e180c1578537148617642ed8f91080e2ed20f6c1f11295078e2cb81e283bf3a0451b8db683b337b4689822b1cf903d693c91048027004c1218247188a03d44e2851703b2392c0ef81ed0951077e6228df104aa21d474841d983e212a207ac0131d02090c1238ec701ea3ea43dd8df11706271c882826303e2024c023846f07760dac2b78c7f106a30e41f48557064220bc24881d881eb004c74080f5220a069c0ef40f58026090c1238f911706271c0f880931a8e11bc2aa8c7f00fe03d2248c9a5146628e42488a2e8abf07c4377455d900a14fa281c3c723f50b568a9837d1a4615741684247802600246128fa91be2090c37181e30b4e17341e38581137d090e0098d171fda3aac1c68eb483bf36dc6c18e9f1d8e099c74882a905362da2009c0131f5230920bdc5570fa9004e0bd801324423c24397417b9a160e5c73e40f59832247a009c01302f60aa47c885fd01ea1b8c004862d03c61d2c0ef87f10c120d145cd41df8ac605620bdc0f50012004c0f1817b24f230920bdc62d0dc605ec6cf8ba50c1105ee5b3884a802705ec07a86e3133a145c31d880b0c16183c28180131f5207fc7c881a7001e0b547e092850ffa077c23c848f025e11f465c892a802703d4371863b0c1e140c3058517133a202c2b1887902f61cbc2af821b00be004c947417b81ea30b40bd824705523e4437180090c5a078c42586090485091e7d486e30c76158c0ff860f00160e0c907417b81ea00240bd8c2d0dc618b40f1884b0c12281a0bdc0f50dc6002443c899d0a2e18ec2b181e31016182c307850302f60ae415880eb05322fac10d8899048e24f20bdc0f50dc618ec30785030c16145c4ce880b0012078c2b1887911b2211c15a8beb0dc6202c2b1855f0016005c0bd87d6908f140c2b186e317d6157c005884702ee060443348d998660ccc46c8b71001e0074058908291b32d0c84147d7802e2364193829882f71b8c405856302f6086c3eb80132105236619a8beb1133157c10d8bdf048e28023efc31b061a26120adc01502b6219a1c3c619059905ee373928510160e1a07ac96101ea05ec7c88898870f2f7c94d417b82f61f7c3f38fa911b20e541c3856f0aaa344246ccea31d12099c6bd47df81ea258446c8fa9054e0aa414d8d6f06ca1f7c1148aa59a1e3474666863f1a1125c6098812f1999252e304807e91b3258407a889986ca1cbe1b38bbe8ddf18cc2fc876d100a161403f45f9a552141e0068f4088bb46f47de42279a3607e666f8265197d05ee283896117ea05ec4e2897081eb07e4113872f0bf225845fa894b0dde2a947d481ff1f220a8c006800f048623642b986090bfa180431685ed010601fc1288cd50aaa11742109179181a226407a886e954b1bbc0fc8ba8938b18b431986011605252e0fc822705723e443778b9291b3364476d82671dd11bbe0fc8507810612a62b9846f187216720fcc1f91f52342c1ca8e7683f3089c397896117ea252c2838539012612a430e8beb1a1636ac6f1921f005207e44218ba1056a3a1c89f8f27033e39fc8a488d9157e0b1c07989b4895312a463f83210dde15b2283c507140d252e28390828c1316142c4876c8a0f25845fa817b0a0e0aa44b84243973e2ec46cb42278ae6069c3048ba9034e1874155829d044e39dc4a58e871bc6090c7334227938a069c2fc8961078a0d9411349c5834e420c304c9c50c12020c2cc8c38938b25845fa82ab12e3145c43a48a1837209fa397c48f0bf1141e39788a0844f33dc28382271c0117e62fc8572914322844b04847995a043c00b828f043d17e655d85f9138a27042c889610e5e211c7d4836519f11cbe55d860988de16722fccabb12c22fd42378cd70b3a2ac42c885f912e20b8409882db0e5e182455245f99576335c237859d0bf22582304c2ad0c1117e655885910bf12ac62448b54954b183c4ce85170c762b143738b11154a16447b3828d12e20a7456783151a6d1cbe16d813105c22b7c3978971250a32b455882ad055633bc67c8ad3243e210a558c99d0a2e1cbc373880b15612b7e44c859116b211d45b64abb8a9e18342b74ab1956211d455d45f980f634aa2f9c5f90a4a17ca562cb1515be2b1251dcf91057125864b0848f090225724b0c96109122962518c7770f7a2242450c8a10ad9256e11c8a3a8f77345c1158df081eb3e043b987bb063603d42839050844f34a41138e389143155c5f546098c1218cc31691c90ade1b0c2ab8c5919f122462c885c090eb11bc2ce856f0aa6))))) (q (q (q (ReplayFast.packedGroup 6 0x10ae221842b1d8509e67f88ac704f128de1818a46928f333c4a3493d887e36ca207cd7f1d6236cc2078eb68eb724f43ad8a6e945f452410a919c9303260475b497b9d7e10c4766488d911a0ae247ac97b20551b2647a88c487f307c41fc42698d9209a2516c0091875034623e80d088e70b942394a2b8d9a4a4a514cb671749288e0dc8ad484eb161413a48af83e622ba422c1f114591e460f88a508b6319f458d43f98b624772164c1f3059109a61fc826889970ffc42244c58f2213142654a1d852a0c0a50dca69099229b250bc0a901a5128e25181171545284e3cf85f2940702a46bf4a019d1a35fc12d8e4691330c344f343f5988e22642008c4707ea22624fcc27d148e06e46d241178802045a4eeccdd19c5269e4d388b9080203624ecc57f0b39274e0b28e8c8237046c75949cd8b0240b483144df96ea3a32254ceed1dde3b9408d8d94850b074c2544255939a095414241e78dbe137c0f3427584ea46524e7c20d22a5095613082551ae527366b18ddf04b6381a30ac5310c2a46f24e2cfdd0be5267e782837a9203277c50982d913e1235e30c881a91970ffc1f98077133d227e44f83ff23e6232c480830f11ad07de1f281f707cd012e007804b21d526fe7a183e70b660e0a4d9c5e901ee26524d0cc571d6d103e2078eb2932b03044078f429223248c1f8891093173abc1c68d1c930b3aec32f8eb6930334640668d848f1b3afc6dc84351d990c263be827703720c220c0c18102ee1e324b8c00f2159181e06083ea8227181c0898f50919f233c8ae49618886094a0adc15b0439256e3728fa286ff49a406180c706fd0a5e3be829704d5254e0d9851e929719b433c88169287112474d493d93b22282495c77d1f3609ae1358276923329d453684d513ad23ee275819691cf3a74752842d1d41236e808842f24ad05e60bc8282919f3fbc033877d24b209da43cc26b04f5213e1fe83fb11c50306060884e8fbf1ac450e45d78d5e285a1fac3f5119d119e43c84668963175c3ef8a9b0962207a0c1c40116b105e60c1817903892366402856c916f19a4348423f942227c4468823f13f922d635691e6914b12541bf48a194be29622dcc6af0b71132e51184cb14350c060418b8f0602200c45045b98d6a1aec27a441b9f0e49fa17ec41b0b720bf244ccc4711a60fe450148798d6a1aec35e84f48def1bdc8a442b79a960adc2104875941e02a4490469d8b120bfc34e8798908f44dc90848358a56164a15fc2bf17fd1f7e0dc81c315351e9e00a8c068e970ab43a5475b89ae274a035c1d700d51d2e15386948ddf3dec48c853e8c1b19a434744ff9af23a340668d0c86771b7427f42eb866a0a7457c42d3801e4402114c2d30452251a169c319134108e6549823915b90556221865b0675004e3a5815505d608d42b2856900260d6c30690610b920024612921122060b4c45c84c7015232fc6bd83931afd183683085c9106a4842175c01302aa18342b1835b0b921ba400490610b36165c0ef8bc70c6e0cd45238bad13ca30bc175882282ab004c3748f4f02aa15a40ef84950b9a476c90844ff801226ca0aac6ef0c1a13fc00986e920c20f6c3ad8f4f096e1d445918b27002a05543f8475b846a1832377c0130dd241845ef8f4f1f7e484231fcab505ae2bfa306c74b09fe077c59987e08bb720e47b944b588ae12d227fc35b00250c5e18d90ee84530c6c4a9418585fe13fa009d22500261b8c0048757052220b45e888a4802748940098c3117ea0cfc2b48b31146602f41fe8c3e817b22dc46d40a19d2e3a5432d8e928027489405e8229062e17242b185690dc6002400986310c6e208c27d86ab10960bac19a882b105a2cec408874b2422440c05081a71e5a0612050c00906f60d6415a8871021605dc0c0810d0142176a18bc5691f2217242b186e30012004c3188637104613ec355884b05d60cd459d8189056908a691285690dc617347a7928f04520f3c9088bef19ce002c0ff4229a44a1b8c2e68569251e3d3c8d78846817b48943718f8903663d2c2b480130c6e18c43ad8321249a4a142b18e3700121f7c2c785c920c6212c4168b3b102202f437781ff034e002c3a58f2d154a484431f83831c8608a43d383170c191bbe7a5906306b22ee41c98cdf19f6095c65f40bd8eb60c847a5906301463e441e483c106f63d0c43880bd1d6e1bbc72347df801217347a785a723a2211c6cf81ff053600343ef48479f220dec4388f188bcf0e146a142eb85d607fc0d3800f13150bae2f382ea906b32045ef840b070118fe1c98db31cda18fc75d433b86761f3a404c49f00251ff66dd8da904be35623efc3d910111f5e6bb8e3f04b639d23eac7830f3e30823dfc009164a1e6a3ddd147175631fa3a5ce771a160e4c73e44c7898e27744a382df13f11cbe45c83fd134d0c5e11c8a29062e28aa37cc5e3101a0aca377c60d09aa256c514460d939a08e44e740bd865e0c8405e460991f60c6c487830d1201176e03280228abf072446144a983ae073445a4315863e0c544e7433b9eda0cea05eca2b1482239c52a80bd14dd101e3ef8995062a26021bbcb0f0a7e20ec56142e7948a399443782e715fd0bf6408841a85d70ac48b782b88453343c1148e2a82b7005c0ad42439cee0e5474041e3997e0ddc68a41df8486077c00481e30951006e175801b03f5) (q (ReplayFast.packedGroup 6 0x31442188c42840b233415382ef040a451c5c848cd85de2f040c588a70d721acc0dd83bf07922332473d1310146239a466c68f22a10bbe8988c31114e23341778bfd18a2258462448e7914e014415842ef9892028c8988051114e1ae435982a70d2230b48a38b9d06820d0c6288c2b183630bc15e82ef0cbe2a72466c223010e2fd2453c2ad228e0aac52141a18c6e068241ccdf31b0a0994765481182ca1114406c03717ad2006107894a8f9325c4463849f2342016402b81dd10991df692a86510ad51b068d585dd0f350a5e36086b10d7617245814097812e0a5a022c04505710f9e1f2827507cd194631c8631160519365498b5916ba188c493412382460ad2281c2910c2906162c491030d5619340c282ca86ef174c60f4271810618043e4400595a600142e585c904e24ae47a381b106ee22241e1881d0a050dde13885cb1e8e06c495c8ad30aca00142e480090b2e0ef41bb90f88b730f0c385427195a609c4241d1450e1509c63288ad3000a172c2e480091112165c40882710b721df423142718b922b4c32885650ad243e413883c309063772281cacf1bb909c63288ad30aca172487c856904e2120c2818ae084e32b4c32880090aca165c1388abd04a231fc3e5c00d24d509c63288271001a024c93547a7871a345a138c65115a617242e58005111220342f1800920e61e9c15a82711832010c51b47a795a617242e58005111220342f183cd0f2f44c415a465195a6159400285cb0b9200242bf853f10221e5c7dc8859013e200427a837f21d20ef432883b48f2f2b4c2b483c1138647ea1c8d29b0f4e05ea1c5c38b072e3442002c7cb187e311441c8797072200146184839987e0e2c61b47cb8d7206ec19f914318361f2c3858bfd14522e0412b8c2f009e166c50f47cb878e45145144797972e0e5c61f477d8aaa43e459c83768d1b3d8c50987828ccf08bc1b2460d8aaa45da2cac43b02ca000a2aec5731e12004a29ec549005608ac0fd452d8462021a20cc6370832180a28ec9310101126e04186db0ace1832215c67b0cde180446c44198cf619bc406855c819f075406744179e120fe6043801286131914346430391ce10ac4bd430184a2092c2978585068a1aaa14bd2a904ea1b0a149c5490be207ea13bc0370a8e2f4a122c68517a9083e36e866d0b2a1724466855c83571b0c41c8bd482a31a549549282823742e48ef4117815a199a05fc3ff15d500fe01f8a470b5a2c4c00488030bfe1adc35880bf0d2213bc1e185b513ba1aec85c8149022e012415090ec822f19642ff82b30bd23cb425180f99d363aec08d8d7e817f00fc5238b130012200c2ff86b70d621aec826814905361a2c2f5815104ee06cc05f8d3b022e3ea440a851f082e126407c4117854e09dc0d980090af60a6c1c3868b06660cbc18588030bfe16b4358859f2172163c9238159041e145c096851d11e2453c08b81ab047f4004437420f801215ec1c385ad2172163c2368fbf239209dc05985ad0b3e42e40fe892b047e23c453081c90b7e14f20acce831b5635dc73b8e670f963a1a0a8c03f148e2c4c2d68149141903e628b910e807f03e401f804d02a20a6c194801318020c220a8c0f9009a012401f80090026054418082b3180217fc40189f882a303e40fe804d007e004c02481df02a20a8c14a877d18020bfc565857282a300241a28151052a200c3be8581180220cc27481450b72126a0a8c30105661a1460040f980120d1414b80f90d621adc4018b1304ea17fc14a83290d2214b418181b702f20aca07cc297048a07fc85c8149068a210413e8151052606fc2968c01041e0a9c19380f907f2056420c88110dd2451445343f990820a5c149815103fe14b42b28c00841f0a5c2c0884102a214b43cb8c00829300247c88045162a05243fc85810126192c194820f19020f241fc8950841f083c1088a1d0a7d2c560228f911626350464083c9045e2546523884104fa0c9c4a84b138b5a46d20a4c3c91f2200240a488030bfe1f7c1998c81045e442a0a4c0451a8209ec43c8c8103660ccc0a44aff9c32077a322c6450c8e14ea57cc11508fa4332265c0b90b46132a57bc11508fa48fa575c1cf00ee124c36982e5251233421bac0bb1ed60dd437f4ae9867e0d0c3f049ef93de3da256fc6db028a16645fc4ad58892094a449c60f11252a8615e818e8a7b2ba457b853d154122863588be28eb71d6c4504ad3810e077a567c56908e12b160408e0d08e21274622470b845e08cc009427184e21c2a428c53f18ba31fa37bc8510ded2b0e2778196931f06e44c749dd8dbe13a445b497392e627741308bdc957f48dc75149e987f627a252ac589049d27ce4f98a54852700741498c068cc3197c3308ece95773b2c32e8ecc830b178c0c286c2956b009c0178ccc95631ac435b868e955f1b7c3474a258fce28941794a1b9436275a552cc2d16263142551c41f056915de2bb8f6695372c747854a6f8782472c7a14a5f98b6318a4c6cee7131a370a52cc6370ae5295e0418669159529568f289f488d720ec235425d84ba346a528cba71d21290635a86ad18b1194688f8fb904a2194425c498f837e03e4060455f838e157a0d5c1ab1482263a522c1a9019d097667d825d1a1924f674d893d1d69290e5c08c2e841b083485c4a4183ae2aba51bc27d018628da51cc4ef1595) (ReplayFast.packedGroup 6 0x13940a783cd2262064223fc04f0dba1924402419383260ff4577445f969e2d7457e8325142109ce02782731085103e3d2860282a713c41df815287cf13148098a9516a613545a643a5839e414a1b0c84f11c20ffc535434fa53a28b21a4c04f09c10d16172834e868717fc29f4341809e18cc3168567109617ec581433f9d1a3a2c1c28e88867343a442c83e6843308bc782413b8dd2166c09d91810b99058e03b871d0e0e2914866413b8dd2041e0048821104902ae1f9845e8117072409d87250e4e1c643828a45026501b66bf8db31d6e058c2a481f501561e1c80e8e9b04ca3ae41dc8eb1081e0d84045806d01b6038473685e911160d6442282f910fa0a642da8219148d01b601a81e5184e041c11d870d00da1bea037d1451bda36cc2f683c71e820f0c1b88d7f077200340078eb71342344c758840f02c6022c055879500de14ac2e783a509421082037c7e506c215242f6803503ca17dc2fa89850c3a3a3419c85750af2391c12882ed05f239b4070847f184e01bc11d4339809e1e541d284a1084217942f08753246502ae0b187130dfa1d04055800300ea21fa16cc5d3086a038c378420781522752102c72b0f59071e1178f90837706ec8b4897505b221ba0ddc63f135906d61c9922682631cf43cf8376814b029419c4051838e47ac4a3404f985a0144027914502623144027913117b618745ce8bfd17e2152443f87370e7a1d543cf83771886452c39a8c2a8263013c5ce834106860cfc0288637188a06d45f881bb06e22e5c098895512b2180415e895718560a7c61741bb836a013c5ce820111b906d68a2804e80a3013c8a2804f173a080446e8ae8809f01440278341068a30bc60d9063228e31341338bba80a3013c0288205040e30bc5ed8c2d1a762e5c095896d06320d244668b9d04da31346178341036a06ec12d8749177620a44a248cd86820d14186896a840f08dc0278a42840b013c1028c2f04b62eea028c04f046e163c103404f92962f6c02780a300a230c41a0833f22960a7c62188cd18a2038c2a38f630f061e7c406922d02ba196419a405194522544618404f98620144027895185522a924a5cc31187e0e4c1c28b9718c230da498c03d125725c408748e781c2040222ec55708b922ee0f7879b0b5a18545f248a788aa2e8a444c3c7032d217e6c380cd1d710d8e1b180e3047520462a1881090a73aec0668d88909b072c5fd48418a8217dc7f0835c83470c7c0d1483b8a7e19a44258692838708ac89e40978386025a286c6ad0a190cee122833a903b295481841d389a2074a3fac6e91e9d157e0e6855e8f9700241008b9d0dba2fb2058c043016205fc102884c87b32c9c1ec47bf83de30222e3c223133d012e026804a896b12d457141c18382171a3d4c24f1fd907ce0f989b28f0b16ac3df469d8aaa43e2286c6b70d390f5e1eb9152890b17ec94142d585aa355a127c2450b99074e0e984850a1907c63d48785228616040f8883b0dbe19b436184e90bfe200c12747a98f0a214c35c453385a614ca0e3c1c70392072c45d47858dbe13a43d487850d21093e2c090df049e21643e547a989d2192c35e478586521af63fc8fb90f96301a35cc39918011ace40b880515bd198617283ee8caf4aa415844f58cd213d2309cbef079d095e6638d0104ae33a2304c0d71ee2217a2dcc2b5123e452229bc223010d138641181de8703125493e42ef8b561fd2122c24507920e02122c3810b7200142b48609048a2e741008235093e1af401e8971021e2b140c684e109f109162e485cb05de222429b85c90b9615a41c082450b720ac229bc009000a172c2e485650ad20e043048537048a06343458657092e184c278465787021a2c3048005031a15a42e485cb0aca002432b8abd09ea1272309c613153d195e0cc83348c130e042dc8b67070216e42e58b2d1111146e1c28de8880f3a6c1298dec87030e042b4849f00090eb675082531be50e860dc81b303210e062b485650b92172c00280090a3e06d424e87a917aa101c1c0857f0a7e178c1dc870b05610e0684e85cb0a3e06c40d981b50ad2001424e85650b923d0c1d08bdf11120e0440e43a18b92172c28f81b31e8600240d7856510ee06c40da8569000a12743d483ad0afa2af432b881d074249aa203c5cb0a3e06d42b485650fb242742e485cb0012001424e87a9161a0cd21d6c59709e90bbe2f1888884d706fc1678ac684bb462484f82cc847315a431c8567116e1df2073c0e7041332b485340e782ea0a8415382ef133625e4073818b055a0824957914506aa10e40508add16020c3411c4209878e039c69d8c2481cf05d40c582a1054e0ab40048205034e08bc898870b01ce08243be84ed093e159c52b4209a55e0972073c10b02fe05d4102804310620824073826a84bb0d5469d8979133609741d680a18142198455d43ad8472101c03b8608847339047448e971d26110c11c42ef801205fc102817502160a841538043041202b4011420990ce41341d68840840f2e34617420585de0f24104820717fa0a9c10288a70d722abc28d8341067e279228dc20717fa0a9c6174209836a0814359818b0a3d081e10381f511cd081e0fa8bf1014644c40288c31040e1cfc3c287370eaa0624453804304122e745db810f14be036c4958e730a36328a495c039173a10c45508c54919b))) (q (q (ReplayFast.packedGroup 6 0xac413e8309069e0c0a184ca2f0ded09f62518407078e0d62108c045001209142ed41958db60c220a4c4ef06664abc3ef819502923c840cb827b0542468c35e4195808a13bc19987df0bae428c00482b9056220c40858f0304fa2b2c34882110dba15aa0a6c181218d052e2cc859b0aaa1f9208bc175029a2892057c71d043d01160228333010e02bc56186dd03be0ccc27681a722620ac40098557022e17242da8c32822f09c424f40af808a0ccc004808703be0c8c237925109de2b0c19984ed2262157424c86db1fae0652047c59b122d0116022833309da023c073818b02160ac4781808715962022047c333147501161998009008a06e40d980af17ee023c199818b17c2175c02f882e808b0ccc08b80430089045e00485c50296045c199819102fe28ea2e2c333002a04747c880b181620ae22c3c8db0b0e40422b0c3d31f72367a20ecf2d1ade116420e455989323ad2288c4ed093d141e2d6861522be004a270c63700090e76403856b073a14fa246c6790b32156429f4477820e127a1cec57d09890c961128252862312542b04195832e06547e3846a861b13942bb849885ab18dc2b6413b99e2384209cc0870ab90266474896f039e0b5404c813902760c3453f82d705c229dc5138611064a2a3c36b8567073a2a4c8ec854f09c211b42cf92050b8a2a343ee83110ef649921cec325151e23a41868a7f02760d46518876a864b0c3453f82d512de04e41708569144d0c3692682d50dce2a4c1868f9913b62a4c54782d5064a469454643259f6223a2186d18313b6066454686cb12de23a4171c0a9089504ee47483fd07e60ffc5468a87151e04ec5498199064904e647482e3151a0ff416a82e3151a23a44b78077091e04e493f8a8f0ad2021c685413980ee073c3e287c70e321c1409c81a907490b8e32388e912de073c16a8347061a0d2c3ba87790e321c1c3b782e300ee2be4544849506a23dac54382d5092a22741cc8cb313b615345498a8b080a278a1a8c8e907fe0fcc54383990d550b8e47482e312dd0c3618582d506360c641868a9313b629e4300864b14710b8e4358a8c85ab2a44474896f05aa0b8c54780bf0c8d0b8e16a8a9112de23a41718a8701760fcc1a883a50e061c6421390f714ed0d4654888e905c62a1c1f9896f15d629fa16aca9112de124c4748077039e0b8c54383f3151a127c368851121fe1f1453b87b322e20b5454442e39522141c1718351151e2a4454688e90da2445c3e387bd0f8a1fb43c481d707fa25bc24f807711fa0e741b984770e362a246ab8a7688ef23a41fe86d108ee30d42e98891089621042e043518b560b8c54688e915220d44375824f144e12341b9898907d50d464748a910da2445c3e6877b14fe1aa451385ab06a21b74127435186a22a4a188ca7f14f23f3418884ed15250b8e2fb8a9111d20d6c53f81d50da60b8c1858325152613b44ed80a924ca1de44b782e502c50b8e2fb8a8f06b616ac17186ab95260c9653f8a8f11d2418465989db151602a419242e3951e1ba427686ab1522093c53f8a2705c639d2355c9db063229fa2fbc5f70c8f0d6c53f45f791d22a4405f896e8a0f124c4b7445383a2045457b847d0e2a1c643d7877508a61a6c137442d9d020e3c73c42e78632226211fc2e7139e06ea0f8c68701061faa083c6df03e2041c02541f183e2012c36f86710c0217da0f8c4e90dbe08fc0f886930c8e192c2838250847f451427486df047e1a4c1a7c3c705e508fe8a2804b0ea6393a025d13109d208fc02583018f1a20046da842d1b7908fe11f83b90dda352c12bd1450f2d08fe27486df10ca31ec5f486fa83ef08441a7404b900a1b7c274804b102613b48c28051001214648988631092a49e48a283711e820ad415c800b001a003c1858329226e0c04355859f1bfa163c1dc81f7015637fc12b8a6111e201dc11f404b89d2002436f856b2466155440b804a903f06c4811481792a63102025d27906e21b7c2fb864b102613b48c2804b07723ee478b8b631172131c4658a0280971b7c2fb864b2466204c40b872700963d0240bc4e907a1204e36f84e90a3e06c44098009102e166446b857306ca286240bc9931152155c1684813801213a436f859b132622a428f85572131201636f9181104902ae055891090031e3421784471d850f7e2d583de89eb344c75d8db31bda3acc2a4801e809f013c27a46b3809e1aca3f7c04f1075061602781848ca3013c32842ef809e0bba3e4c04f0f911df6027877c8fd7013c4004239809e08e20c0c04f030110660278418841f013c107442b809e10aa0d5c04f03551f9602789068f5b013c42842fd809e0bf23ccc04f11b1056e027815a8963013c2584179809e05e225ac04f09691e560278bd482fb013c0be450d809e143237cc04f0df11db60278ae283db013c0f640ef809e03ba3a9c04f148103ce02780f28b07013c2c14735809e2cea395c04f141119de02786768b63013c2d84221809e0882393c04f162d1c9602788fe8e3b013c433433d809e0cf2032c04f00c9156602785588e1b013c3f7462f809e18ba37ec04f10951bee02788368de3013c41946c3809e208a355c04f0f3118fe027881e8bef013c40b45e3809e204a2f0c04f100916d602785e28af3013c3f544e1809e1aaa262c04f0ed9071602786c28323013c0e2414f8752) (ReplayFast.packedGroup 6 0x48aa08dcecf04b23942033c019048a06ac1e58565155221642e7801902aa00ac3858097044648441bf811b089e1154176806707090bb675d8443080d0556122802b00321c2c04b85bb19be37d46fb802d02aa14ac008428b8712384a015c02b048a006475141bd8032025c03380128057088c12280190e1606ac7508de7012e343c01582ef064e15142b48565244e098c74481fb185236bc6f385451d4200242dd87370e761d5439887d30516164c32c914d053e161c74e8e6b1da2300c26781bc851736bc29585750a7e31fc2ef85dd05da39ac768828a864f379c2a285bb1d4a196c91382631d1230a46d7887f0e7a1cec3cf87d3106a1fea177c019035609141ea425d9e023bec1c68d3e837b309c4068de68357006404b82450aca2c2437487f50a2a093c2d384dd20c206ac0de8bdf1f7d06f604b8019242106ae1e788c1067a484208fc2531821006612e9279048a00640de91451071006600c83c5228a3d040058fbf012e0914113921b071a4832084c569001206ac36e914c803344c404b8569048a0bbc00c8dbb023e042424e8455170d047e42f8d1a803344c41b68569048a120c24f81071d9e00646fa41098ad2047c04b82450446346c7609145005210d445f8905021237d2177c1bd048a0f1476541bd8ad22c1426181bd24f23d04005800d049e15a412285ab19ce0f44683878f093906f62618569048a1594004832724f23d042ed800d001e0bbc1bb81bd07a21e1424e4377898615a4122856500121ba41e8849707ce0ebc209853e837b12d43b686fb10ee115c0de43279e82003c2b4856500122e8c360914d0bba115c36e827d0fdd0bbe830849e821321fc39e879f0e7e1c4439b87310a92038c2e98109081a3d7c8e0837684bb09143fa875105dd025e1188569166603341198f65012e0974463805900ae02c212ec097046609143f3409786a609741a98245110e08c411985692106367c19381b3012e43f4374872e864f3d2c1b8861284bb08cc1228896833339dc6f18e8715aa36aa08fc199093d040e413835c80cf09142b48103093e1fd4033913104624842081c23122623092066c3710c6e105c31b83a70dd2033408f8794819b09144438565001218dc2ff870c803315a48a686030b9e1764004811f03561ba400c8245020603347608e9d24f209946c041038ad236bc1b88ccd072e127c6db40cd8ad2453430185cf0bb2002408f81ab0dd200643758b95192e09142418223006a040c39b92171d460dc493c8f411a36361c6cf87e7001600341c680cd04a23ab4193825d1d0a08d47df8a23124a3ccc21784f11d95040e01a85690012180c2ec811f03561ba4122822302063a8c90b873f0e2239dc214849f1d3d040e1b88569229a180c2e785d90012047c0d586e90032091424181031a360e5c24f8ec682073d0400692790eaa038c30185cf172a325c6cf826504a226ec6ba40198ad2091424182231d6636cc75c8035242e1cdc39880191d3649e444b4019820600645ab844f0ab10e164de83930e6e3454666873100310d3e5c58dec823f047c1c28483046a0dc41a7411f870a16ac2b486030bb2453464b85650446047c6378acf1d563af47188e6f0e8a3a021c2c5ab0ad2180c2ec914d0462019c1c28463159e3aac3d38eb4870b15a42d68b9506b20d3c61186be86b3206424e434f8b5618dc8a68c970906088c1ac82ab069e08c44568b6b070a39ac74e8e2b0e8a3a621c2c3850a3637b21c2c253137a312c39b874307820e1402a82bd1cd90f0675484331b610d662d685ab0c6e2e541228483111a0d3c3e48f6513fd0d3e5c48012867718dc927845b24661062199c09321a50cc61d58304854b3cf493f420f80121e6a0fbd0b70f55061e3368679041e1e620a5cda11b76098c6d640458296021c02284ed23f2077a0a5c045066213b40a586850d0e061c1568197126e17fc300833b0d0a19b42cd83c7001212345b589a724be06ea0c3c04502961a1c3428187032e0bcc152814b008a1a1c33686790012468c4e681f7038a17fc40141f78b021aec2ec81f71089061e022814b066213b419981870d0e00242cd84df09220d044d34187830e052c021800915e602b423d433b80121664579881a830f0cec022814b0d0e1a140c3833309da0f0426f88b1001209dc48b433b8b36052a199c045029619e400487f90b02468c2ef87ac80e701cc39641ad80e606b2195c0730de909f633e86710389052e277814b06660cea0c4cd9f0312393a0a5c32b04fa13bc1999081008a1804198834f09de0ccc84080450c02052c19884ed06b20a8c7278ba9134e428c8ec913e86b313bc840814b008a0cc427691a306b2269c85182cf227e24dc1568e4e86b342445cc434f9d1a421c15682a3126e497c73e82cf03750cae93c827d89de0ccc02289990fcd09de2ff880e82970ccc86e414982922d846f34149807200d46d7404589de4abc0a5804506662222022c33302960114923814904fa13b432c815d032e061c15991490b3629bc2518db31d763a6c13b8eb284fb403419590df032d0116957814b008a0ccc2eb89370b32206a0a5c14b255d08464578c0a82970ccc3ef82110012052c1f583e507823c82108c149042213b413e91a3201a0cac15090df0613245c445427d8292084402284ed20c61664199891704fa039c500427d8446)) (q (ReplayFast.packedGroup 6 0x29240b98af3042603e44df81bf11ad03e648b82fd01f105ce10689cf2142466c48b82750c7e03e204dc9e912fd00fe34592b30b3619fc33985e10ade166c34580830cfe19cc35985990d16020c33f86730bc214fc277805109d2166c09186850986163c236849f0d86071c0b983dd0a161f1c382803f12fe3f240f2890a807f16643458685171e1c5c14a809b205a0ac490f803e83cb26444fb8077142d05ce12285090fb61f74383877b02e6079455c8a1713e9079636b8fa7129a340c4f041c789d2166c0dbc1b707ba0ff436441b787fe0fec0b9c8f312120b5c46141238cfe19cc05281231e5605cc119804512623ca20b9c1230b923cac342868b0106201c28b83c30ce613a41de83c909de06dc24c8173122e0fa4159829523a21f5a0b9c44f02e6115442b41b78cb2145c24c8cad050606dc7cd8bf3130620541308ce0836f1aec7df83e308aa13f42f584a905422f3c1c9897282470f0c33f86730bc21a2c04186f10d861c943078e810afe1a7456640ef812e0d92031c23100c606fc2ab80ef0032409c10f82c7024606dc00c81ff001a16b47f88155009a0acc95486c2836f048c2ab806301de006410f82c70462090a091c18901df08c403180ef038e07940db82e7024506de07781c724b608c40df8517036e06c4090822104f607942ab82b90b721e441f4869e83cb08bc57f41c781de14b40ef81e5085a342a0acc557009903be2ab815501de08c4031829906f208bc0e38fa904320b1c15986510d16056214cc0ef0eca08c46d5855703de15bc2b5877d044618743618659100e378c74385cf0a9217c443f40ef8cce155c8818a070672380c1768231037e06c415a891f058e03bc28682990d8648ca176c55702a90b9e16382b48487055415a4231846244c42ab87d10486440c907424384621f440ef42318462155c68582e72262090a173d1032262483a0f2c01900c6155c2b5913708c23d7413941c3892a227206ac1d50176035481b415f8a5e013205ec0bd121903f636c844a8197107c8a9914881931b0c052c5e1009901f636986cd16fd014e09581e500a601a41af8373044640e41c6807d0e6e03240af80a501963d62052c02f01fa02920afc12b0386032e0708e6c819304ac30e822320721cf43b382e90e7e1c44017801b066e01f406480cb046a080414082e70386057c00180dd035a05843b08779058a1a6c79742e7a422214c22389810786225a139d15d04e6233a164c4410b2a197c4e24291897622d425c428f8d5a147a13cc2e70625097604382490497021c2b785551f524842124cfa9002501362b880190ad5012e93c8249221e092c2b583b91e82155492a83e5009a012c184424ba21e49e400c85cb0ae23ea478491310bc20bcc15982ff1055092693c824900323ea43f342498ae600642b5855706e23d04026823481b322e41ff80d8843b268c57a8b4117862cba10dc6530d8507b643983e4832f1d0c3aa852721a1062600c8ad2830b075c304417b8aaa05568bb801906d10476194897c821b34ec7d4855c82170fec8b14033806600b401c8cba81eb088c0098fa906f502f612e83930bcd017e00c805f05d902c648a896705ca293a02fc019010e02f4009855700122b4c318810b0032021c05e80130012017c3cd8071852222ea02fc01915a618c431b86e3010e02f400985570012202c27d8071043a11744f6800b002a047402f82c903fe02c46cf40718032021c05e80130aae1b8c405810d00322b4c318800909f61b8c4058071010e02f40098557080609ac13d858918fe03d2086c2c90ea1042e10d8be502f64a8c1a484fb219501c600c8087017a004c7848019010e02f4009855700e2086c5f2817b254607b40d383490a1a195a038c10d0032021c05e80130aae042c37180090c222b4c0c485ad00e221e40e28249030a0f5c0aa41898032021c05e80130c22069c2ab86e30012087422e8503002a0a343cd824b059206220aad061093102f689882ef0dc6065c00c80871f520dec05e83c3078a3d3c2758871112d02f693c909d032e00640438fa906f60bbc3718f99166e286405e828f02aa0ff444b419785de158c371801924f20bdc10d8be51eea09e49518005078644c436192a9032d0bde89882ef0c221b8c00c800905ee0bbc37180191f52055217bd28f0b9a185c22e42ef80320bb604382ed03be00647848b3285db1b843f0428f91ea28ca122c7330935085610a82cc837b04540e780770379085e7a180c510b907063a786c2837b0fcc1ba41ab8da6124c09b405991aa24fc48588c5238224b202bc05700b205e20aac00509c218c415a86fd0e6904263e087c70ed21c1417b81a501ad03d659b910309d60c32079c26b1fe102c607980b0812f00640434071842e0a3a033c05707d900ae84f8234803315a40158067138611c400c86e91e8e06c41cc824500121fd425b824f08ce07046738071002a0f62033c569048a00642b2802b24f2221c4e184710fea1ba47a381b108d2422471b402b805645140158019048a03d2015c019048a1c2c88280190e1609145c18353184900660de82450032221c03381ab0056088c2c38253012d019e033856900121b04084409780321c2c04b834e80cf06ac00c870b048a088c0338839110237cc76582631d2630a492383ac80cf0064122802b0e16025c0338f190726) (ReplayFast.packedGroup 6 0x24c8f0407f803a024c434406f87fa2c42019c917000100be5768756804f00340af8250804b00bc01380251e81009e019828719ca009c6b040678db605140e24035879a0f3c01f84f08063030401180671e8500be0178025001202044b8892b00ba015c30381810d6e16bc2d9807f15960a5c3f3402f806236840178d5c806300d40188d5880db352c2a64067813a064202ac639043618c43dd405387ea03fc1f7401b826221fa00bc0cd14b1001e02e80668003014c00083711a250006000801900d2006c93680171b66000473e806900aa001c75d80530bbe471c00d82350aae14fc6f6862d0c661bf493c806c8037005c6d980011cfa01a400d80548003014c1b8800103bd014e00b8db300023ad4029812f1cf9014e0378ded000e3aec02980171b663a6c01b8001127a3ad473e80850e1e0414214800301b603847598e6d053e3a342ca81611d6e35fc3db803b03e6436457040858e7a26f411180ef177901be02980010109006e0d08007800201bc6128537002e36cc0728ded006a000475a8e7d025e152430f819f1d6617b415a8281088230f443f801b227a1cdc39f873d000e037c06e87470e221e7c3b380030be617d417489ef03963da429585d105761dd43bc85b90ebe06b472382c504da07a2072c00101ca309400b8db301ca000473e80f11d1a0a6c02a81de81e3005c6d980011d6a39f4097861f05923adc1e181e51d7103960fd80171b66039468980f1006e0dc474d40f180023ad400b8db31cfa04bc30f81eb1cda0a6c74682c91d6e0394689844101e2000c0b08d7f078a0212078c0011d6a005c6d98e7d025e187c1648eb701ca344c22087110fc617cc32e8eb907860212072c0171b66000475a8e7d025e187c2208069005207ac736829b1d1a0b2475b80e50fc617cc32e8eb907863092072c0171b6601a40008eb51cfa04bc388800302c20884612406da40e3ae2030c0390f9d014e0008c24802f44c40008c2518c22b82000c00101ca005c89892108003043c00b8001003f44ec2989103227201840bc4017803e45140878db3002e039473e805501ee107a00fc0e5021e36cc00b8e7d00aa107c22a921101ca005c11a8557003237b408780011b6639f402a841f08aa3a9c6899279078605546bf926d16a2014a000c001228a01b2000c06d01e236cc00b8019045e38b473e801f000101b600b80e500da3aec00c821880db076475b80f11b66111c6f680e51a2649e403640f1802e039400c80f104263aec10cc63724d9084e078913103b33a6c75b8443043103de22a921081e3039400b801902e2344c8988e9b005a043c75b82ad1d7648442aa913b009a173c0088eb9054e08e200bc10f002e008475d821300df44c493c914500de225a010c63702aa103c44a847f0ae5005e08780f108b2087c118800f01b6008400b80ed01ee3e6c6d981d902be3d0474d925f08923aec360841881e3043c20f824301b6005c07880ed093a07660728d131b6600a4736863708063aec1168e7d253637b40ec8aa11c59090e087841f01ca2e8c7e085e50f4a0c8c36182570a0d08c62aa845522720df400b8fc10bca1e9443986c2845b36cc10f8ebb228a250a10fc21f1b6644c4109421f81ca344c10f812b1cf9087e072821f03b22572110c3c51afd087e8a28213821e03949088aad00264942087ceb3021e3aec1098ded0a92087c6d982210e6e1cf4398879f05b108861098ded021e3aec0728d130a7a39f210fceb3021e3aec8988e9b0862084c10cc0e503b2101a109c10f1d7603948a28eb31d3610c468985d32422151c01685550de60132087c0e5021e082e31b815508ee2eba087c17b242103961b8810f01ca36ca0fdc22d1c5906861518eba821f00f40409131010e08cc6f6803d002e043c02280571d6e088c74d8253088600640d08eba803f082c90881fb003d082e0728792803f15540aa8201003e1e4a100c455084646748a4837d05360ecc1d141fb984a484444281ef8aaa440a0f2c3c504ce35fa00fce9b1d6603946898ebb0a8e007c0cbd211031f1554026401f8c3a007c73e40e581ca021c74d8eb30866088c119840681cb39f400480fb01ca055431b80cd0a5e15442a9914d067615cc022924d04fa3adc92f835913a62402072cd3b0a6e37b474d8ad51d7501560008e2d1cda038407d82231a2604ac02a8ded0032155c0728e9b0a9644f449e844922ee3aea072c0011c5a01542ab80191bda344c07d80e524da055430e8ebb09ea49e42a48aad1afe014c75340e580aa00047168557003237b4689812b03de39b407082231d6a039415d818f227a110475d838f1d4e09cc936418f800238b40f780550aae00646f685450a923ae475d83410ad5039600c8ded025600a40708223031e3aec07281fb242e149475c828903ca1d6475b871108763052072c01904461cf43b3917505d10156000822f1c59000673680e10446080415e80011a2608d400c812b032e1d8c174861d228a48c2000ce6d044608cc6f68371057a038407d8e9b137a1cdc39f87430eaa1c4402a80e505123a9c759852912d2082c75a893d025e00020f2c685068249820e3d2471f8e0c0a07cc22b1a1900fe2cc86730d16020c33f803f149203e479541738aee21248a940f98b3200fc40c86590d0a1a2c2cd84e309d20ef41e483c3007e020c2cc86730cfe)))) (q (q (q (ReplayFast.packedGroup 6 0x21ac5aa410192b610447d191ed166e0e8424e86af08423d0c787407b8abe0a145a24079820201ec03c88be8203237c03b895c81ff3c247de86e30a06083c40540db896621c205ed25103d900de919818f060900869268021000a4952010cad3009a3e2c0d980090dce00dc29080210afe15ec2cb86fd117a0fb40194037800a00dc0af8948806f471c2908f8b004206cc2bf857b0b2e00da010c08d004100de7a1803280431b9c280400382521c4c0018449006e239c05e8e730226040406d8433087e03fc09a80211daa35540b04021806e1c4c4738003087e040406d8113017a112473980211cdd04d676c8d211dae229c1c48ed2817b00dc389810101b602f409b80fb0e82000c07f8433025204d408982a300420db46a68da3131a08ac4de4135817a0a8c09b80bd0bbe044c01b87130202036c09d8ba3112a115c257816b026a1f2c632416b822602f40948161026d04ee0948713000610cc3a0813a82c30db40098134827737bc4de8d15045639fa09bc1290226077a05ec11315a61c4c0018129017a10cc2248d4f089210cc1c98f10817b04a4389800308920db420f8455017904a604381138e2603fc001843f0e82088c4de8113046637c40048019089237dc19d8df2822700dc38988e701fe000c22484330e82088c4de80190252044c1178137071205c422480fb06da04ec73980bd03de155444282011e5904ee0bd833b05463b4a09bc1711a3a0cec1518d20825304a41b680fb087e26c46b7412986da33aa089c36d022639cc70e85e902d604ea089c17b02aa493c29785310a6a10640b040ff888a000a046c019011a002406ed255009a17f41ce402b876e00aa046c01903e21a1c041834080e702344b18a5b022603fc03985ef01ba29ac18b8fa51496051c51e40dd8252023432c80dc81ff04a4046865901fe29ac06ecfa101b903fe089808d12c6296c47181d3062e1f0c5258723250a051c4ea831501fd044e094808d12c6296c471811300e604dc4d28fa1250a29ac4ea81d3063e3e3c07f4137822601cc094808d0cb204dc06ed085010e03746864137825202344b18a5b250a3e844ea81a314d5044e51a808d11c6258c0e78a5b0d8e17bc24580dd022504a6185808d11c604a4196832113aa081c51e835b027e29ac894864082530c2c04688e312c6296c52590ef0ed6021c53587750ef21fb439480ff13aa256c03985ef091611cc3128a63146a102406e8d1c81ff135c054918e811b238c4b181cf14b629cc02289d501fe0604525808d06160ca451e8207027e05a4391877302520d2c0bc8072811b06045258a73008a275452d808d14d644a47ea408d94e604dc3008181149601144ea896314b6238c0f38a67099a05041888a6308ea045404689ca826f0604539896314b6292c02289d509e601cc24586d301fe037409b4181a49a29ca035c4d500d505e61978329134a081c30880870a9e037423780cd197e31fc4fd416f8c1617aa02bc057218d05ae22a8523227104d6215813482c30a2c676414d829a0ff41ff89c0829b23141fd88c2828b2e8c551400790b24774003413d810622da09ac637175e0b52089c2df0225048e34781230d2100e67ba9026805b00b401c8cde8237046c6fb413188fa06f203fc00d00fd01f636b807c825307441a24127820e0f6a087c7bf1f79013e2cc804e820b112434640f781062772078c14d126103be05d8b2081bf24c4863808700ba00540228009007a037c24f8499112615a492a86810dde3f1a06fc04520c21df206ac33505f60ad2066c7271e561df4318872a81173d0c35b901e80e715cc039808b14d901ce066850500e6246453a89d711ca0354035c06b1eb6069442d87c2813b0fec04e4073819a275c03984d314b901ce0398a71019a275c47280a901e2303a039c8e5019a275c05481cd0a0a416452980bb07ee422c38087050e461f1c06f8a6914361ffc0a0850b0d4201cc0b5812712c9037e47280cd13ae02a482c8a5321161c143bb859b0dba1924271869306161d341978a4c819b03bc53880df149a01140668a7481df037c52688e5008a29d418d90c314b9037e06f918314e1037e07788e501be134452e40df9b920c2c1aa40cd8a0a297426880cd01bd03be0228a7481bf037c045d0610115037e52e8a6d09a2037a066c0cd063629d2066ca6d0db20cdc47281d7019a29a406a850f0fee1f1c3e6870520b2294c05d8f6b008a275c0a0832b0252259206ac3fd11c90336472859b09c619245f383df06161994529408b93ae2974472808b0986135c26690650fb229d453481af149a166c0ed81070b8632cc1ea830b073e294c05183f301a9022e52e89d712ca1ba442a808b027a04fc0a08a3f14d2195426e84bf20ca14643ec83af036211b452680cd14ea04d43f0828d166903362cd832903b5022e52e89d712ca03fc37488e50392022c53484dd20ca14643ec81af08da29340668a750b36076c083886505860f5418585ed080a028c0b782050899022e52e89d712ca03fc47281c9011629d42cd9185020e13a452683db0796028c1cf816b0e421ed425586991395022e52e89d712ca03fc47280ef149a148423680a9063e2cac04540f196562592077c141019a2972072c3ff0001037e9108fc881bb2b044b140cd9ed20c7484684a4813b0c7c0e684d50b221d7435188ee810b) (ReplayFast.packedGroup 6 0xee41828f4321661a740c781bf1a961df444740d7a262034615a80d1002e0012069d0610742036a068c009055e1a1c06e40cf84ba0dea063c04f07f601da00dc549003502ee35784570ed902de262856c816b46642e040b38cb60bc203dc07b059901ce36d8072814f386c20f82b0813f19240ab409d813a495204ac009047a085a03fc0170311016604a8c80802f027c10580170032183404680090c6e05540af91ab0676155c1d3805921d20f541e5807f076a029c0b6827e814f06e40d9828f0979016631b80170032002419d820b0c1a023402c80e9016e0f5202cc637002e006402c891b000101661d380170032002431b815f02aa027c306805908d6207c5d740598c6e05540538017011a0064004833b04160f541e58095074e18dc0af80bb076a01642d881da80b3005c00c80090676027c046820b00020f541e580950c6e057c05d83b5223e02cc0aa85570c1a11b42f6889f00a201648f780d9070e0a7c19f4059816a0fc41f980588177005c046801900120cec10583d50c6e183407480b7818a231c90840b5920629f457884cb130d02ce1ad83a6813f18dc8a68017011a006404f80b3112a16c40ed849e81670114169409f813e18dc8a68017011a006400480b3112a003c7a0833b07a902ce00b808d003218dc27183d107aa0ea48a281070b62245c12a409f8c6e453400b80190c1a023419c80b30b16027c1da8fb909c60ca483f849e816718dc8a68017011a02cc44a84e309ce19241d883cb23c20f42059c0170032183419c8637229a02340078f41095a0f2c27782d2802f005c31b820b0ab9029e2888bae813b11940c34099803202647848019013200243a78097069216b491c8c2300322f2c2ad406380be018a04cc0090032026404e80a703821b742e687a9010e0f1c90840a7813a026400c85c90b52055463d83c507f1027600c809d0f4a083c0028c92813b00243a78563000a026400c80871926169c24283c5002502662cd80090dba17342d385a90686049c36e85cd1e9e0064432809906e2451436e8f4f06f621c4000409980260f3c7b78d0680f7018c1674077809e24841ff807b15f61b5c4d480770f62283c022835116b101ee1ad80a700f62b64190835680f70d1c437809d06b6029c059809900ee4a1443a804f07fe034c37f8769141e01ec05a924d16b102d61349067217e2c7a059c35b250a029c507809d009e49345ac80b90b460ffc82a40a78166029c2368ad2814f02cc0279285013a01e420086d524fe1f1c38284a701a602a44fe804f013a49fc3e38705068e21bc1ad92850166029c05a80990802034c05489d107360dcc87440b58c1e100403d85a3017202d4236854f179a061403a875a816b02e4200927f0f8e1c1403c80d6814f02741ad9285009e029c04c80bb08021b5423c841a814f02cc04e804f08021b541ad834710de4a1403d86e7017620f441f89d1141611e403a811524fe385425387c50f821f1c16d89fd0e321ecc3b4870513be16dc09980d701a6051c40581a5016a02dc05389e70c7a0d8c11d845101c21a9c17a82671ff502ee04e804f0176402c1858356817702cc04e928506b60d1c437804f249a3ec4200875b09820a947ce40b3813a013c36a835b068e21bc942807b05c61b9c20086d5068e21bc059860f00ee067424784a71f3e27f404c80c70b6e0d5c13d81c506160c8411b863d0212279a059c401141611e493f86230f8a1f1c04c87b30f7a0d5c857832f0642277c50a903b19360dcc2d0869713f9027694288d106b624849268927013a013a039c5170c762674033899280d7050405c8860809f013c0598afc809f01ac039804f135501ae0688adb01662bf44d580bb00d61b940678a11124602a403b80fd16ba1dac3bc870701dd03f6300864b065204d44af40d1819e28440598afd06320cdc4d580bb00d6248c05481c9027e048c5ae860106222d1c08a807701a211f4590864314c2083404c80b9035a050a059c06b234a02ea035c06b15fa2d540678a11124602a407e89aa80d7044c5aa80cf1422248c059806a8177033c508892301522d6c05d86c7135604942258b54824b26ac05d892306b601dc4918afd0ed61de43838659019e284405480ee8247248c57e876b0ef21c1c39480cf142202a432c845f063e072409f816901de32cc0928241164102ee5ae924d01762bf2089d24d16b9033e4d5804516ba1b8457e86cd12460754067811316aa18ac3e6877b1455044e3708afd009e01cc4918077008a2d740678113168e048c3b581310ef22c84383820d0f720262091c47d0dc22bf4491804516ba1b346818ab28227070c3708afd019e248c5758b5a819f248c094895b019d02ee5ad80bb1355033e5ad892307fa2d544d5835b15fa02ee172892303aa2d6c5fd87750e3226ac8be8077084e2f0c8668ab3168e044430d8d0b0a5a0b42059c3fd1245013e49182e1022602cc508813b009d02ce111895b0ae5013e170892303aa013c38287771ed20d2c426826f16ba0c2c1878b5b0d8a2b6c300864b0245013e491816100ea0b840ae81d5068e002409b80cf013202cc0d480bb164243a41f485b706e6114c5a380ef0756066c36f84e907320d0c027846d0d2a0c2c321416185c2044a09dc0a9124503be57e845f019e32cc077413781720b0209ac03f0d2104a61fe8b548227)) (q (ReplayFast.packedGroup 6 0x2405a804d0dca218c1f08ae08063045402e8030806f1b3c24980370fba1fcc31040378e121c7c1d281a9219900d601a80990c021b6c01b899d021e178431d886315a6438c30583ab021500de1cc8032806b01dc08384e9092a02640228601018a0f5400083f307fe013c01a803701522812062c107092a01144598bdf108d01de03b8079065201140048601018a04cc2b480c70196034c6cf905d00be4742069c0450012180436d8209078a219490a8d4b1e59032e0049145054e08bc0198f2d217247440658bdf190244e477c40cb96ca1ff422487e8818f01dc062813f0d85031604c807900660ca485b86db0012180403c832f10ca01140f08329018a155c0ad40c586461b6c004860100f221945d98329018e071c0629131228a032c15a40c7a39219da062c1c722620c0203bc099008a01e4197846d00120c2c30086db10ca013c03b86a513e22414069900a80f301e430086db093604fc09a40798c02031c03c869524460d9492884e9000200cc1b0824b07d60ae41bd80c5218d01e691186db01ee18c40e286490c96031c1918357008a180400480870de2041c0e3807904f2343207bc6010db6031c237813a816701040594007802a001a06dc177022d026e002809a819b00143be40c7800a09c2060c0f7001102f6002872680c7023403140bb8d7602ea05cc00513b102de0028680816b001492a40b3808e078a057c1cf02c5027617281aa81371ae4004407b800a04e2038cd7501663612035c06b127e0fcc59f406b87fe0fc448e40678cc22dea031c0050ea6042405b84c5013900de01b8d851af6110c0178d88806f0114104802f248d00d61819247178a082484b4021920a100457d4009800a002492a86810efa013409c806f0002008421c80c68043001400492550efa2764340803300c6000401b81bf009a0a5c87c888f029a0f24010807b19fe3f1c4b8812c8043001400492550efa276434081390b3a16040198063000200dc0df804d052e43e4447806f004200d420a80c1018e35bc02482eb05e5018e00480050b3a00cc340813c806f00142ce91b5167900260048071000a1c9c0c7910f011a00cc1f580c5006e34ec28e4037800a0024393910f031e00cc1f581b9009a155c02f8599232a3eec95980450002009404d8912801302bc0388005025204fc03380330b6e00fc00481250616167c23680450b1e018c03583fb006d01ae002858f00d60ffc101890914ca16fa035c0050b1e170405a87db14ca40d438389090f462a02031c0af00e20014094813f00ce00cc2db803f00120494185846d0b3201142c780631622288454c8939129e02a405c874906522b92031c0050066163c066901900c602f41fe88d480c7018c8fb8fc907fa132449940639506018c585890b099201aa066c005049a033406d804f09a63f4c5688e4c81b72a0c53d893511d903364fb88d5126a27aa057c071000a04a401f8009065e0492038c045000a00fc03886db005e00240668f2b010e03241ab864b000a0004012809b01b501c6002857280df0094000406380de242a01cc019010e44c400981410c6218e403880390086155c00c817f02ea018c05785e30e3a084201cc019050600e2038c1410c7218c400c80872262004c1e78583015617340388be482830064043913100e705640094009801201ca09fc0090c89019e0048066827b00241984031801200c202ac00900a904ee0048500827300241ce4137801209da099c009032904a60048340824f00240a94125801208e2091c0090ca50466004898e822b0024303411380122652060c0090181043e004823c8217002429d41098012201a080c0090af103f6004866881eb002433140238012008a079cc7f0b0a1eea077ce771bce08ac68740dd910e21b422e40dba4a2244a06cc14115ad035e05681e10bc503560028f4e81a727cc92440d1836a48aa001c0030f0d02f64db91f713ee17047fa810a816b27d44698a2103aa02d2012c0050049023e7388d7504be38f2045c2ab10f5009e2fc8f410d86009a041c0050b9901ee27283a9029e06cc045405fa17200ca017c599005d007600e8532806f26dc7fd402f8d0e020c3368679011a17842fd8186800b00142cb859b000200bc00c85c90b96005c0648087006e0f1c1dc83c322623ea406b81ed0e6a3c2407a887101a60d6c06a804a806f1ad400c85cb0b92165c00480130aba043c2ab8735105a13ec1358037072209ec03d89290596301c02f808f023200348f4402f8032021c2e480050b9603240c7857d0e6a00bc79a80130492035a047c5970b36023c19a864f0156006409c40ab801220b2047c6b70d5a1ad42cb8009049e04e41fc873509f6018c1658390806f16d400c800903fe069c7e8800d0df2186452492a901e500960558107011e0f0c1dc85992262002405e80370a76173c2b3808d0db604f430e822307d20f1c32c914501a200942f4918b179230741808293113502ae055914501b102ae898914501a20f0c06d83b90fb246d447580dd01560a4480b89b5229102ae1e191b511d6037492a87d9226245140688371078e0ee46a580ab042e438c92e83010efe05cc15f40aba36a23ac06e830101550376930862f182d036e1e192550d0223ac8da83c7077244c47a083a10016003c7a18101122d036600480d7122e0f0c34088eb236a) (ReplayFast.packedGroup 6 0x1c643bc81dd0106124c5e184271e9a02bc866806b00c203ec2758cb30146044430d88fb115601c418580571efe0b3a00fc04512b601f4007804b003e2bac041401f80960744172826f092618a2007c04500fe0394464400b8002007c6128027004a03541a68c1703623d0426e800b001e00ac89b838b169100ae1888895111d00a604183fb1275009e00f8c25000244c403b4025803e4514612401f8032005c0129211004e063c31c801f1e5a491c22a80550a2a12c200fc01f00520002013c025003e005c00c8001004e491c014c04f07fe22fa013c0252422017c0138017153600641a780010a261454014839301de36bc752887f0e6e1cf4398879f05b23a7422a84b08053342c68e8ccd1a1e1124129897704460d9c68484dd007a01b484f40258002009400a914524f207e400f8033228a035424a8f41001644dc00c8001071a00a46d8401f80320004024802b003d012600b80190002342c68e8ccd014a00ac687844900920d6c0568cdf004e00544bb82531a12098c915822306ce03e426c8848815b07bc06780ad11e20ffc02740499a1e3474004805f002a01540c780490c3a0412052d211005700ac8a2805e8057451400080170032035424a8f410016003c89b802b028a02ca015c38d1b6204ac73c402980020e3400b80190066451406a8029092a262c01580d28053009400a85410052035430e8495033e3d04005800f226e051475440338066000200fc393003e36ba02fc05f000244c403b802d0012005400b82b924f20ad44cb82f903ed01de096803280bf00040168009184a034400c8017123e07da02ac0010012033c02f9145184a484400c805510b20efc78b839316c901560698001005a45140fe81ef019e063c50c80770aaa00241e780a521c63d0c02a8455036604647c5829b01ba2e62052c1ef0d6e0f8c0be8bdf2272049a033c66f0cf618040524005800a019a029c00500a5017e002805e809f001402740e3800a4972070c0050f1501f6002807c81bb00140db40d5800a49b2069c00524a1033e0028666819b001432640cb800a03a2063c0050b8d03160028c128173001425140ad800a2212055c005122d026600288c4812f00144e04083800a24fa03fc005139101ce0028b1880e300145bc406b800a2dba032c00516f901860028ac880af0014573404d800a2dfa025c00500d5012668e865b1a3100f60028572807303f42c68604806700140a6402d800a00ca00fc12b1ced006e7418e751b56399c73b80e11021006600f80192262006c1a74019805a44c400f8019069d007e01680e722620f3c898802d01ce012415382a103fe065c31886390b06042c00b921107aa007c0b781231f721fc2016c02d054e44c40668079032d00b68989211004f00140049251005649b422a854c8037010c0fa8209015a05fc0ba801b1652005c158401b81d622bc0808065242100660fa80172262228c00a80190036096472183d51852098c744401b802a006401382dc8033006400d80278316082200dc019002a006c21882651b0232fc1c4801f1af9006e00a81f504a6089c115910c803307d401680150a82006c00c836f07a61e0c13289970fce1e7c7dc82f900e1006e00d80198886006468c401b800a07d40168015009e006c0138263110230a4749402780c2004432d87830b9e1e747e382090942057426d401b83ea00b400a801b002209642e98e4904c630a4747401b802a3afc68c85910cd63a0a00ac0151d9e005c01c40158036346c00a80870446009c6fa837100ae3a8c12984431d9500e600d8d1b1d8e00e41b88ea28073006c68d801500723b3c0258425086e3b0476585dd01da00f467f8bb68097001474280271bea006c68d804b044a1ce4719404b804e094c6fa40399d0a00e4719843d004e0c946fa4039803614b468d4027803634ec68d401b802a00648988ea280330e4c0004015802a346c00c8ec7072e000200cc019228a001400a8d1b1d0a37d411580191b76005c767926d0c3a006c7608f41001644e45c240199d0a005468d8ea3002e2afc00c8df50456094a00cc0051b763a1400a80171d9e43ec0f785551d46346c09586670b4a25dc44280e31ce2080476040159b76021c00a8ec7044608cc1b88df500323a8a00ac3710029006621f8252802b00543c387411b7634ec6fa80171d9e14dc43f40159d4636ec7b180171d9d004e00b8ad2800b001401c80190219001600c80150072025c0418013009a0dec91085a900fe012c03980051b3e4414898891f004d020e0ac8039807202e400c8015000221c42d686b7012e03fc06740398dc6035200ac6e901aa005437480830b52013200ac039002a002c06286e900e600143188f41079e160c5934039818a418404c86e9000a229400b803906b6031c06582b5096e02ac14a8334819700640438005228a0a6c06e8012818f001401c80170032021c15c91452421031600080c70016032c1c680c51f7e3aaa063c019010e031400080c707c23d0468f40cb8032021c68b80c5818a0064000846d010e031c1f0838a818f1ba47a381b1257213740398005070215347df9277001600547a08b26818b1ba42368f47036211c4587804c80e70064043807281731b8c041407380e61b8c04180190d6e16b407f9279002501ce93c8072812b033402ec06f016a002405c804d012a))) (q (q (ReplayFast.packedGroup 5 0xb4c1dd8085008e041c0008113000a281a00dc329003a002454b8d9e801b004c00e800924f2367c1b88f41001a054406a4013803a0024009801b004e1f9a00dc01d00121d2c004801d0026006c5538009249a007402283290c96420408e8167172623dc263401b8fe20aa414d8020802700740048015008a0b4c10480290c0217fc0098f9105460aa40448c8100b2493400d90811142027c01c84210b0e08540dd4013808a2f7c46380290c02038c00980298012007434a83290056264c07986df227e00a4022802b01120824199801d00121a541948c7f0a5e14e4941913f248e0cbc5ef8383047e031c0cc402b803a0024022820905a600bc01880150292482c440811b0022173c2e98fc1005500be00e804504120b4c0048015005e00cc0a4920b1102046c00885cf0ba600ac4418421013e434a019c01d00120114018402f803a0024022802f006301641e5402f803a011410482d3001200540a4920b1102046c00885cf0ba600ac2108455013e271c8698395245500ae6f782591c9100a634b802c804f0ca42b040218ffa023c5b28b6312ee1fa200ec01d078a011410482d30146138c27480010986002400a802701123204048924d060e035c055840b026e2ac4185841d018a013c01085bd0055009e00e83c5008a082416984e90002002400a80270172014c6d0814b04b21a2434183291b523cb46b780bb01e5009e00e80a309c613a400084c3001200540228027018a013c2de802906160cbc19480210057349c06c8bd88053011472783330015009e00e83c5008a082416984e30012009c15b80671e59009e01380150d120ca40fb920b0892046a013c0151b42052c12c832903ee36a200ec4e9003a00243f88079000249345c9872f004e00160028192804f07dc19c9189048d007601384e900120a9c0148001065200745b187fd025634ec78b402989d200ca013c4e90012367c3f38001065200760fb80aa801300bc00486df003a00fc28c401d807e009c037804500120d6c02886df0a3e491c0d881b3005203042eb80790566079c348855705a2032c00e8f028053002436f858f061619d405e80c90b3e013c2df80351209009e06f800a804b393c04287e6803f003c022800100520ff41ff8064801f01144ad800f12820394026400f801e256c8e18045003e01cc48784cb0e360ffc5428aab006e02c44e7820d043a04c4583401f804a007c022895b00fa003c0e882e504de1dd43f681dd004e124c5e18635001613ac7d18627125e23e403489710d6217b4090809d0062249c07d8041248d009e01280bf001d009600f804512b601f400781d105ca09bc3b887690eea) (ReplayFast.packedGroup 4 0x379400c8df28003249c02784dd0306000200cc1650f01004e00480290296005462982631fd1002600583530007000c005808700520024010801521060014006804f0b222d7c16f82e5156e2c04857835b0199000e01480031146002c3f3801301e200ba001c01700050046014836a8013000c00b802911461f9c008829d0026005443d861d182200bc00481048023228c3f380150006006c15a85d50026304427b80111072063449880188007007400182ad0056360c0138db68007000c153802b0061000e69d812d0056360c0188ec91b6e2ad4019801313723a7c6b7802500060dba019c2a9000a0172018cd83189e3a4400a825b0136392a017c87b08923042015c021005334ec005402188da007600280210039009e57f80fb000a023469d8015025a099c01382a909fd007600e87e6804b00140548027002a008605b80b500f6017200ec013002a00146089105210600746ae8021004a21ec09781030152009e46485910131009600e8d5d0026304400a910500420d743c1879f2106150c15588a30c3e44bc14e8de08043004c0108c10803b44140098c11003a008621e843f0116228a00ecad30446047a00dcde104ca35d2009c371001500364d780098b22013a002c013228a004c0048045004a004c0048045065e003430085ff0036)) (q (ReplayFast.packedGroup 3 0x1c2c880290012393c0018005170612242408487012e03847d0889d04520ccc5284007800600a40048e4f001600ec199800f010200b400385b700b5000600180290012393c049800100221e84050801e8003000400d8009002a0014014814b00263cb40a4800d009e1644493801d1bca379c6f787d50f9d004e93c80028003000c00992790001004e00180290012393c049801100861e8407680a701b605fc01180f509f2207406181908003006c0048015000a00a40a58013001a013c2c889270566352c2508001003a00646f3401d801200541318e8904a6088c03a80871a19006e004801500523a5c1318df68033) (ReplayFast.packedGroup 1 0x2001404a8005000202dc0314001800649e400a80070b22013c0008017002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26422 : (runProg 6 (evenMask 217) (s26422,get4 s26422 0) p26422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h72 h76 h86 h88 h90 h92 h100 h102 h104 h106 h114 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26422 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,Z5167,Z917,Z917⟩,⟨Z2050,Z6190,Z2050,Z2050⟩,⟨(R u90 Z3004 90),(R Z7234 u92 92),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z4502,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1235,Z5460,Z1235,Z1235⟩,⟨(R u36 Z2253 36),Z6567,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3218,(R (R (R Z7507 u24 24) u88 88) u92 92),Z3218,Z3218⟩⟩,⟨⟨(R Z480 u26 26),(R Z4848 u72 72),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1494,(R Z5737 u106 106),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6786 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3393,(R Z7753 u104 104),Z3393,Z3393⟩⟩,⟨⟨Z709,(R Z4991 u76 76),Z709,Z709⟩,⟨(R Z1814 u100 100),Z5883,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2733 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4062 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,Z5187,Z969,Z969⟩,⟨(R Z2134 u106 106),Z6310,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3092 u52 52),(R (R Z7293 u24 24) u88 88),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z244,Z4678,Z244,Z244⟩,⟨(R u90 Z1322 90),(R Z5601 u106 106),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2295,Z6667,Z2295,Z2295⟩,⟨(R u63 Z3236 63),(R (R Z7527 u24 24) u88 88),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4885 u72 72) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1527 90),(R Z5820 u106 106),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2505 u104 104),Z6814,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3451⟩,⟨⟨(R u15 Z730 15),(R Z5034 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1892 u38 38),Z5996,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2814 63),(R (R Z7039 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4170,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1037,Z5257,Z1037,Z1037⟩,⟨Z2152,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2152,Z2152⟩,⟨(R u63 Z3128 63),(R (R Z7400 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4746 u72 72) u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1356,Z5647,Z1356,Z1356⟩,⟨Z2347,(R Z6719 u92 92),Z2347,Z2347⟩,⟨(R u127 Z3261 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4903 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5837,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),Z6851,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3496⟩,⟨⟨(R u79 Z752 79),(R Z5051 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1960 102),Z6062,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z7112 u92 92),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4342 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1093 22),Z5299,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2230,(R Z6486 u92 92),Z2230,Z2230⟩,⟨Z3197,Z7442,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z414 1),(R Z4780 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1411,Z5694,Z1411,Z1411⟩,⟨Z2378,(R Z6752 u92 92),Z2378,Z2378⟩,⟨(R u127 Z3294 127),(R Z7641 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z688,(R Z4933 u76 76),Z688,Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5853,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),Z6907,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3578⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5123,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z2019,Z6126,Z2019,Z2019⟩,⟨(R u113 Z2952 113),(R (R Z7202 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3974 u72 72) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z939,Z5171,Z939,Z939⟩,⟨Z2104,Z6202,Z2104,Z2104⟩,⟨(R u63 Z3037 63),Z7244,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z4542,(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R Z1259 u26 26),(R Z5488 u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u36 Z2257 36),Z6583,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3222,(R (R Z7512 u24 24) u88 88),Z3222,Z3222⟩⟩,⟨⟨(R Z485 u26 26),(R Z4855 u72 72),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1499,Z5743,Z1499,Z1499⟩,⟨Z2475,(R (R Z6793 u24 24) u88 88),Z2475,Z2475⟩,⟨Z3399,Z7762,Z3399,Z3399⟩⟩,⟨⟨Z714,(R (R Z5005 u76 76) u106 106),Z714,Z714⟩,⟨(R u36 Z1822 36),Z5931,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2744 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4096 u76 76) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z978,Z5218,Z978,Z978⟩,⟨Z2140,Z6346,Z2140,Z2140⟩,⟨(R Z3096 u52 52),(R (R Z7309 u24 24) u88 88),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u22 Z261 22),Z4696,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u90 Z1332 90),Z5606,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2318,Z6675,Z2318,Z2318⟩,⟨(R u63 Z3242 63),(R (R Z7533 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z573,(R Z4889 u72 72),Z573,Z573⟩,⟨(R u90 Z1533 90),Z5824,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2515 49),(R Z6825 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3456⟩,⟨⟨(R u15 Z735 15),(R (R Z5038 u76 76) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1899 102),Z6011,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2837 127),(R (R Z7068 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4202,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1065,Z5264,Z1065,Z1065⟩,⟨Z2156,(R (R Z6386 u24 24) u88 88),Z2156,Z2156⟩,⟨(R u127 Z3153 127),(R (R Z7405 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z354,(R (R Z4750 u72 72) u76 76),Z354,Z354⟩,⟨Z1382,Z5651,Z1382,Z1382⟩,⟨Z2352,Z6731,Z2352,Z2352⟩,⟨(R u63 Z3266 63),(R (R Z7560 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4913 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1618,(R Z5841 u106 106),Z1618,Z1618⟩,⟨(R u49 Z2550 49),(R Z6867 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3527⟩,⟨⟨(R u15 Z760 15),(R Z5055 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1970 102),Z6078,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u116 Z2886 116),Z7136,(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3762⟩⟩,⟨⟨⟨Z141,Z4362,Z141,Z141⟩,⟨(R (R u22 Z1100 22) u24 24),Z5305,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2240,Z6510,Z2240,Z2240⟩,⟨Z3202,(R (R Z7490 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4806 u72 72) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1418 u26 26),(R Z5725 u106 106),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u102 Z2388 102),(R Z6757 u104 104),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3298 127),(R Z7650 u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z692,(R Z4953 u76 76),Z692,Z692⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5857,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 Z2691 116),Z6930,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5134,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2027 u104 104),Z6146,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2958 113),(R (R Z7206 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4002 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,(R Z5175 u106 106),Z950,Z950⟩,⟨Z2109,Z6215,Z2109,Z2109⟩,⟨(R u127 Z3051 127),Z7256,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4630,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1265 90),(R Z5492 u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2261,Z6611,Z2261,Z2261⟩,⟨Z3226,(R (R Z7517 u24 24) u88 88),Z3226,Z3226⟩⟩,⟨⟨Z512,(R (R Z4876 u72 72) u106 106),Z512,Z512⟩,⟨Z1504,Z5747,Z1504,Z1504⟩,⟨Z2479,(R (R Z6797 u24 24) u88 88),Z2479,Z2479⟩,⟨Z3418,(R Z7822 u104 104),Z3418,Z3418⟩⟩,⟨⟨Z719,(R Z5009 u76 76),Z719,Z719⟩,⟨(R u36 Z1829 36),Z5959,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u22 Z2768 22),(R Z6972 u92 92),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4118 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 Z1006 116),(R Z5240 u106 106),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2144,(R (R Z6362 u24 24) u88 88),Z2144,Z2144⟩,⟨(R u116 Z3105 116),(R (R Z7315 u24 24) u88 88),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4718,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R (R u90 Z1336 90) u92 92),(R Z5634 u106 106),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2328,Z6695,Z2328,Z2328⟩,⟨(R u127 Z3250 127),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z585,(R Z4894 u72 72),Z585,Z585⟩,⟨Z1542,Z5828,Z1542,Z1542⟩,⟨(R u113 Z2531 113),Z6831,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3464⟩,⟨⟨(R u79 Z743 79),(R Z5042 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1906 102),Z6027,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2847 127),(R (R Z7086 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4234,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1074 u86 86),Z5288,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2212,(R (R Z6398 u24 24) u88 88),Z2212,Z2212⟩,⟨(R u127 Z3164 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z375,(R (R Z4761 u72 72) u106 106),Z375,Z375⟩,⟨(R Z1392 u92 92),Z5660,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2360,Z6737,Z2360,Z2360⟩,⟨(R u63 Z3270 63),Z7591,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4919 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1630 u24 24),(R Z5845 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6874,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3538⟩,⟨⟨(R u15 Z764 15),(R Z5066 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6086,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u49 Z2914 49),Z7166,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3810⟩⟩,⟨⟨⟨Z152,Z4454,Z152,Z152⟩,⟨Z1167,Z5310,Z1167,Z1167⟩,⟨(R u36 Z2244 36),Z6535,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3210,(R (R Z7499 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4831 u72 72) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1464,Z5729,Z1464,Z1464⟩,⟨(R Z2397 u106 106),Z6763,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3317,(R Z7674 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z696,(R Z4980 u76 76),Z696,Z696⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z5863,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R u116 (R (R Z2697 u100 100) u114 114) 116),Z6936,(R u116 (R (R Z2697 u100 100) u114 114) 116),(R u116 (R (R Z2697 u100 100) u114 114) 116)⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5141 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z2036 36),Z6154,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2987 u26 26),(R (R Z7210 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4034 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z961,Z5179,Z961,Z961⟩,⟨Z2128,(R (R Z6238 u24 24) u88 88),Z2128,Z2128⟩,⟨(R u127 Z3062 127),(R Z7276 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4642,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1287,Z5503,Z1287,Z1287⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z6655,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R u63 Z3232 63),(R (R Z7522 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4880 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u22 Z1514 22),Z5751,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R Z2501 u104 104),(R (R Z6802 u24 24) u88 88),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3434⟩,⟨⟨Z723,(R Z5030 u76 76),Z723,Z723⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z5982 u92 92),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u102 Z2787 102),(R Z6985 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4146,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1025 22),Z5246,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2148,(R (R Z6367 u24 24) u88 88),Z2148,Z2148⟩,⟨(R u116 Z3114 116),(R Z7339 u92 92),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4738 u72 72) u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R u90 Z1340 90) u92 92),Z5638,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2342,Z6713,Z2342,Z2342⟩,⟨(R u127 Z3256 127),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z590,(R Z4898 u72 72),Z590,Z590⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5833,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2536 113),Z6838,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3489⟩,⟨⟨(R u79 Z748 79),(R Z5047 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1956 102),Z6042,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2855,(R (R Z7091 u24 24) u88 88),Z2855,Z2855⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4318,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1083 22),(R Z5294 u106 106),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2219,(R (R Z6466 u92 92) u104 104),Z2219,Z2219⟩,⟨Z3177,(R (R Z7427 u92 92) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R Z379 u24 24),(R Z4771 u72 72),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1401,(R Z5689 u106 106),Z1401,Z1401⟩,⟨(R Z2370 u38 38),Z6746,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3274 63),Z7623,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4926 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1656 u88 88),(R Z5849 u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2632 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3560⟩,⟨⟨(R u15 Z768 15),Z5072,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2001,Z6110,Z2001,Z2001⟩,⟨(R u113 Z2940 113),(R (R Z7188 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4482,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1177 u88 88),(R Z5447 u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2249,Z6555,Z2249,Z2249⟩,⟨Z3214,(R (R (R Z7503 u24 24) u88 88) u92 92),Z3214,Z3214⟩⟩,⟨⟨Z455,(R Z4837 u72 72),Z455,Z455⟩,⟨Z1478,(R Z5733 u106 106),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6777,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3352,Z7736,Z3352,Z3352⟩⟩,⟨⟨Z704,(R Z4986 u76 76),Z704,Z704⟩,⟨Z1808,Z5867,Z1808,Z1808⟩,⟨(R u49 Z2719 49),(R (R Z6948 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3618⟩,⟨⟨(R u22 Z877 22),Z5146,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z2040,Z6167,Z2040,Z2040⟩,⟨(R Z2991 u26 26),(R Z7227 u92 92),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,Z5168,Z922,Z922⟩,⟨(R Z2054 u38 38),Z6194,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z3012 u106 106) u114 114),(R Z7236 u92 92),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z4510,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1247,Z5461,Z1247,Z1247⟩,⟨Z2254,(R Z6574 u104 104),Z2254,Z2254⟩,⟨Z3219,(R (R (R Z7508 u24 24) u88 88) u92 92),Z3219,Z3219⟩⟩,⟨⟨(R Z482 u26 26),(R Z4851 u72 72),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1495,Z5738,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6789,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3394,Z7754,Z3394,Z3394⟩⟩,⟨⟨Z710,(R (R Z4995 u76 76) u106 106),Z710,Z710⟩,⟨(R Z1815 u100 100),Z5903,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2738 113),(R (R Z6954 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4074 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,Z5189,Z970,Z970⟩,⟨Z2135,Z6326,Z2135,Z2135⟩,⟨(R Z3093 u52 52),Z7296,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z247,Z4680,Z247,Z247⟩,⟨(R u90 Z1323 90),Z5603,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2300,Z6670,Z2300,Z2300⟩,⟨(R u63 Z3238 63),(R (R Z7529 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4886 u72 72) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1529,(R Z5821 u106 106),Z1529,Z1529⟩,⟨(R u49 Z2510 49),Z6817,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3452⟩,⟨⟨(R u15 Z731 15),(R Z5035 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1893 u38 38),(R Z6002 u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2815 63),Z7047,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4174,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1049,Z5260,Z1049,Z1049⟩,⟨Z2153,(R (R Z6378 u24 24) u88 88),Z2153,Z2153⟩,⟨(R u63 Z3140 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4747 u72 72) u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1364,Z5648,Z1364,Z1364⟩,⟨Z2348,Z6720,Z2348,Z2348⟩,⟨(R u127 Z3263 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4908 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5838 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),Z6855,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3498⟩,⟨⟨(R u79 Z754 79),(R Z5052 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1967 102),Z6066,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2883 u24 24),(R Z7114 u92 92),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4350,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1094 22),Z5300,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2236,(R Z6490 u92 92),Z2236,Z2236⟩,⟨Z3199,Z7451,Z3199,Z3199⟩⟩,⟨⟨(R u1 Z415 1),(R Z4781 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1412,Z5698,Z1412,Z1412⟩,⟨(R u102 Z2382 102),Z6753,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3295 127),(R Z7643 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z689,(R Z4934 u76 76),Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5854,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 Z2678 116),(R Z6910 u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3581⟩,⟨⟨Z811,Z5125,Z811,Z811⟩,⟨Z2022,Z6127,Z2022,Z2022⟩,⟨(R u113 Z2953 113),(R (R (R Z7203 u24 24) u88 88) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3978 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,(R Z5172 u106 106),Z941,Z941⟩,⟨Z2105,Z6210,Z2105,Z2105⟩,⟨(R u127 Z3045 127),(R Z7250 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4550,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1260 u26 26),(R Z5489 u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2258,Z6584,Z2258,Z2258⟩,⟨Z3223,(R (R Z7513 u24 24) u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u90 Z491 90),(R Z4856 u72 72),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1500,Z5744,Z1500,Z1500⟩,⟨Z2476,(R (R (R Z6794 u24 24) u88 88) u92 92),Z2476,Z2476⟩,⟨Z3412,Z7768,Z3412,Z3412⟩⟩,⟨⟨Z715,(R Z5006 u76 76),Z715,Z715⟩,⟨(R u36 Z1823 36),Z5935,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2745 113),Z6960,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4102 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z984,Z5221,Z984,Z984⟩,⟨Z2141,(R (R Z6350 u24 24) u88 88),Z2141,Z2141⟩,⟨(R Z3097 u52 52),(R (R Z7310 u24 24) u88 88),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R Z269 u38 38),Z4698,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u90 Z1333 90),Z5607,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2319,Z6683,Z2319,Z2319⟩,⟨(R u63 Z3247 63),(R (R Z7534 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z579,(R Z4890 u72 72),Z579,Z579⟩,⟨Z1536,Z5825,Z1536,Z1536⟩,⟨(R u49 Z2518 49),(R Z6827 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3458⟩,⟨⟨(R u15 Z737 15),(R (R Z5039 u76 76) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1900 102),Z6012,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2840 127),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4206,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1070 u86 86),Z5265,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2157,(R (R Z6387 u24 24) u88 88),Z2157,Z2157⟩,⟨(R u127 Z3154 127),(R (R Z7406 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z364,(R Z4756 u72 72),Z364,Z364⟩,⟨(R Z1388 u92 92),Z5655,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2354,Z6733,Z2354,Z2354⟩,⟨(R u63 Z3267 63),(R (R Z7562 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4914 u76 76) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1627 u24 24),(R Z5842 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2551 49),(R Z6868 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3528⟩,⟨⟨(R u15 Z761 15),(R Z5056 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6079,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u116 Z2896 116),Z7158,(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z3763⟩⟩,⟨⟨⟨Z146,Z4366,Z146,Z146⟩,⟨Z1129,Z5307,Z1129,Z1129⟩,⟨Z2241,Z6511,Z2241,Z2241⟩,⟨Z3203,(R (R Z7491 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z440 65),(R Z4808 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1420 u26 26),Z5726,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u102 Z2389 102),Z6759,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3299 127),(R (R Z7653 u92 92) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z693,(R Z4954 u76 76),Z693,Z693⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5858,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R (R Z2694 u100 100) u114 114) 116),(R (R Z6932 u24 24) u88 88),(R u116 (R (R Z2694 u100 100) u114 114) 116),(R u116 (R (R Z2694 u100 100) u114 114) 116)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5135,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2028 u104 104),Z6147,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2961,(R (R Z7207 u24 24) u88 88),Z2961,Z2961⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4006 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z951,(R Z5176 u106 106),Z951,Z951⟩,⟨Z2121,Z6218,Z2121,Z2121⟩,⟨(R u127 Z3056 127),Z7261,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4634,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1267 90),(R Z5493 u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u36 Z2262 36),Z6627,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3227,(R (R Z7518 u24 24) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z518 15),(R Z4877 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u22 Z1508 22),Z5748,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2492,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2492,Z2492⟩,⟨Z3420,(R Z7825 u104 104),Z3420,Z3420⟩⟩,⟨⟨Z720,(R Z5010 u76 76),Z720,Z720⟩,⟨(R u36 Z1831 36),Z5963,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2774 u38 38),(R Z6973 u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4122,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 Z1012 116),Z5243,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2145,(R (R Z6363 u24 24) u88 88),Z2145,Z2145⟩,⟨(R u116 Z3108 116),(R (R Z7318 u24 24) u88 88),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z300,Z4730,Z300,Z300⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5635 u106 106),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2329,Z6698,Z2329,Z2329⟩,⟨(R u127 Z3252 127),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z587,(R Z4895 u72 72),Z587,Z587⟩,⟨(R u90 Z1545 90),Z5830,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2532 113),(R Z6832 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3465⟩,⟨⟨(R u79 Z744 79),(R Z5043 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1911,Z6030,Z1911,Z1911⟩,⟨(R u127 Z2849 127),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4238,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1075,Z5290,Z1075,Z1075⟩,⟨Z2214,(R Z6402 u92 92),Z2214,Z2214⟩,⟨(R u127 Z3165 127),Z7412,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4764 u72 72),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1393,Z5662,Z1393,Z1393⟩,⟨Z2361,Z6739,Z2361,Z2361⟩,⟨(R u63 Z3271 63),Z7601,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4920 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1631 u24 24),(R Z5846 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6876,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3542⟩,⟨⟨(R u15 Z765 15),Z5069,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1975 102),Z6098,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2920 49),(R (R Z7174 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4458,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1168,Z5311,Z1168,Z1168⟩,⟨Z2245,Z6539,Z2245,Z2245⟩,⟨Z3211,(R (R Z7500 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z449 65),(R Z4834 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1465,Z5730,Z1465,Z1465⟩,⟨Z2401,(R (R Z6765 u24 24) u88 88),Z2401,Z2401⟩,⟨Z3324,Z7688,Z3324,Z3324⟩⟩,⟨⟨Z697,(R Z4983 u76 76),Z697,Z697⟩,⟨Z1765,Z5864,Z1765,Z1765⟩,⟨(R u116 (R (R Z2699 u100 100) u114 114) 116),(R Z6939 u104 104),(R u116 (R (R Z2699 u100 100) u114 114) 116),(R u116 (R (R Z2699 u100 100) u114 114) 116)⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5143,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z2037 36),Z6155,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2988 u26 26),(R (R Z7211 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4038 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z965,Z5183,Z965,Z965⟩,⟨(R Z2130 u106 106),(R (R Z6294 u24 24) u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3063 127),Z7279,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4646,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1319 90),(R Z5591 u106 106),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6658,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u63 Z3233 63),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4881 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1515 22),(R Z5817 u106 106),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R Z2502 u104 104),(R (R Z6804 u24 24) u88 88),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3436⟩,⟨⟨(R u15 Z726 15),(R Z5031 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u36 Z1843 36) u52 52),Z5991,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R u102 Z2793 102),Z6999,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4158,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1026 22),Z5254,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2149,(R (R Z6371 u24 24) u88 88),Z2149,Z2149⟩,⟨(R Z3120 u92 92),(R Z7341 u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4740 u72 72) u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,Z5639,Z1341,Z1341⟩,⟨Z2343,Z6714,Z2343,Z2343⟩,⟨(R u127 Z3257 127),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z591,(R Z4900 u72 72),Z591,Z591⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5834,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),Z6843,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3491⟩,⟨⟨(R u79 Z749 79),(R Z5048 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1957 102),(R (R Z6046 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2859,(R (R Z7093 u24 24) u88 88),Z2859,Z2859⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4322,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1084 22),(R Z5295 u106 106),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2223,(R Z6470 u92 92),Z2223,Z2223⟩,⟨Z3194,(R Z7432 u92 92),Z3194,Z3194⟩⟩,⟨⟨Z406,(R Z4773 u72 72),Z406,Z406⟩,⟨Z1402,(R Z5690 u106 106),Z1402,Z1402⟩,⟨(R Z2373 u38 38),Z6747,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3291 127),(R Z7633 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z669,(R Z4929 u76 76),Z669,Z669⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5850 u106 106),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2633 113),Z6902,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3561⟩,⟨⟨(R u79 Z787 79),(R Z5095 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2002,(R (R Z6114 u24 24) u88 88),Z2002,Z2002⟩,⟨(R u113 Z2943 113),Z7191,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4486 u106 106),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1179 u88 88),Z5451,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2250 36),Z6562,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3215,(R (R (R Z7504 u24 24) u88 88) u92 92),Z3215,Z3215⟩⟩,⟨⟨Z459,(R Z4838 u72 72),Z459,Z459⟩,⟨Z1480,(R Z5734 u106 106),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6779 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3375,Z7740,Z3375,Z3375⟩⟩,⟨⟨Z705,(R Z4987 u76 76),Z705,Z705⟩,⟨Z1809,Z5869,Z1809,Z1809⟩,⟨(R u113 Z2727 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3619⟩,⟨⟨(R Z888 u26 26),Z5147,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z2047 36),Z6174,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2992,(R Z7228 u92 92),Z2992,Z2992⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3907,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z925,Z5169,Z925,Z925⟩,⟨Z2083,Z6195,Z2083,Z2083⟩,⟨(R u63 Z3024 63),Z7238,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4534,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1248,Z5463,Z1248,Z1248⟩,⟨Z2255,(R Z6576 u104 104),Z2255,Z2255⟩,⟨Z3220,(R (R (R Z7510 u24 24) u88 88) u92 92),Z3220,Z3220⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4852 u72 72) u106 106),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1496,Z5739,Z1496,Z1496⟩,⟨Z2454,Z6791,Z2454,Z2454⟩,⟨Z3395,Z7758,Z3395,Z3395⟩⟩,⟨⟨Z711,(R Z5001 u76 76),Z711,Z711⟩,⟨(R u36 Z1819 36),(R Z5907 u92 92),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2739 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3639⟩⟩,⟨⟨⟨Z35,(R Z4090 u76 76),Z35,Z35⟩,⟨Z972,Z5191,Z972,Z972⟩,⟨Z2138,Z6331,Z2138,Z2138⟩,⟨Z3094,(R (R Z7307 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨Z249,Z4682,Z249,Z249⟩,⟨(R u90 Z1324 90),Z5604,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2303,Z6671,Z2303,Z2303⟩,⟨(R u63 Z3239 63),(R (R Z7530 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z567,(R (R Z4887 u72 72) u106 106),Z567,Z567⟩,⟨Z1530,(R Z5822 u106 106),Z1530,Z1530⟩,⟨(R u49 Z2511 49),(R Z6818 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3454⟩,⟨⟨(R u15 Z732 15),(R (R Z5036 u76 76) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1896 u38 38),(R Z6004 u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2826 63),Z7049,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4186,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1063,(R Z5261 u106 106),Z1063,Z1063⟩,⟨Z2154,(R (R Z6382 u24 24) u88 88),Z2154,Z2154⟩,⟨(R u127 Z3151 127),(R (R Z7402 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4748 u72 72) u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1367,Z5649,Z1367,Z1367⟩,⟨Z2349,Z6721,Z2349,Z2349⟩,⟨Z3264,(R (R Z7557 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z632 15),(R Z4909 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5839 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),Z6862,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3500⟩,⟨⟨(R u79 Z757 79),(R Z5053 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1968 102),Z6070,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2884 u24 24) u52 52),Z7131,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4354,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1095 22),Z5303,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2237,Z6494,Z2237,Z2237⟩,⟨Z3200,(R Z7472 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z426 1),(R Z4782 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1413,Z5702,Z1413,Z1413⟩,⟨(R u102 Z2383 102),Z6754,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3296 127),(R (R Z7645 u92 92) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z690,(R Z4935 u76 76),Z690,Z690⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5855,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 Z2680 116),(R (R Z6918 u24 24) u88 88),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3582⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5127,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2024 u104 104),Z6131,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2955 113),(R (R Z7204 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3982 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z948,(R Z5173 u106 106),Z948,Z948⟩,⟨Z2107,Z6211,Z2107,Z2107⟩,⟨(R u127 Z3049 127),Z7252,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4622 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1262 90),(R Z5490 u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u36 Z2259 36),Z6587,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3224,(R (R (R Z7515 u24 24) u88 88) u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u90 Z502 90),(R Z4857 u72 72),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u22 Z1502 22),Z5745,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2477,(R (R Z6795 u24 24) u88 88),Z2477,Z2477⟩,⟨Z3415,(R Z7777 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z716,(R Z5007 u76 76),Z716,Z716⟩,⟨(R u36 Z1825 36),Z5939,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2750,Z6969,Z2750,Z2750⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4106 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z999,Z5236,Z999,Z999⟩,⟨Z2142,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2142,Z2142⟩,⟨(R u116 Z3099 116),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u102 Z282 102),Z4702,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u90 Z1334 90),Z5626,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2326,Z6687,Z2326,Z2326⟩,⟨(R u127 Z3248 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z580,(R Z4891 u72 72),Z580,Z580⟩,⟨(R u90 Z1538 90),Z5826,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2524 49),Z6829,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3460⟩,⟨⟨(R u15 Z741 15),(R (R Z5040 u76 76) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1901 102),Z6015,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2841 127),(R (R Z7084 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4210,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1071 u86 86),Z5266,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2159,(R (R Z6394 u24 24) u88 88),Z2159,Z2159⟩,⟨(R u127 Z3162 127),(R (R Z7407 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z366,(R Z4757 u72 72),Z366,Z366⟩,⟨(R Z1389 u92 92),(R Z5656 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2355,(R (R Z6734 u24 24) u88 88),Z2355,Z2355⟩,⟨(R u63 Z3268 63),(R (R Z7563 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4917 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1628 u24 24),(R Z5843 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2594,Z6870,Z2594,Z2594⟩,Z3531⟩,⟨⟨(R u15 Z762 15),Z5058,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6082,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7162,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3764⟩⟩,⟨⟨⟨Z147,Z4438,Z147,Z147⟩,⟨Z1141,Z5308,Z1141,Z1141⟩,⟨Z2242,Z6519,Z2242,Z2242⟩,⟨Z3208,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z441 65),(R Z4810 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1447,Z5727,Z1447,Z1447⟩,⟨Z2390,Z6760,Z2390,Z2390⟩,⟨(R u127 Z3300 127),(R (R Z7667 u92 92) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z694,(R Z4955 u76 76),Z694,Z694⟩,⟨Z1712,Z5859,Z1712,Z1712⟩,⟨(R u116 (R Z2695 u114 114) 116),(R Z6934 u92 92),(R u116 (R Z2695 u114 114) 116),(R u116 (R Z2695 u114 114) 116)⟩,Z3595⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5137,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2029,Z6150,Z2029,Z2029⟩,⟨Z2965,(R (R (R Z7208 u24 24) u88 88) u104 104),Z2965,Z2965⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4018 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z952,(R Z5177 u106 106),Z952,Z952⟩,⟨Z2122,Z6226,Z2122,Z2122⟩,⟨(R u127 Z3057 127),Z7264,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4636,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1268 90),Z5494,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2274,(R Z6636 u104 104),Z2274,Z2274⟩,⟨Z3228,(R (R Z7520 u24 24) u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z519 15),(R Z4878 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u22 Z1509 22),Z5749,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2493,(R (R Z6800 u24 24) u88 88),Z2493,Z2493⟩,⟨Z3432,Z7836,Z3432,Z3432⟩⟩,⟨⟨Z721,(R Z5011 u76 76),Z721,Z721⟩,⟨(R u36 Z1833 36),Z5970,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2781,(R (R Z6975 u92 92) u104 104),Z2781,Z2781⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4130,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1017 u88 88) u92 92),Z5244,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2146,(R (R Z6364 u24 24) u88 88),Z2146,Z2146⟩,⟨Z3109,(R (R Z7319 u24 24) u88 88),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4733 u72 72) u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z5636 u106 106),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2338,Z6699,Z2338,Z2338⟩,⟨(R u127 Z3253 127),(R (R (R Z7547 u24 24) u88 88) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z588,(R Z4896 u72 72),Z588,Z588⟩,⟨(R Z1550 u86 86),Z5831,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2533 113),Z6835,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3467⟩,⟨⟨(R u79 Z745 79),(R Z5044 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1923,Z6031,Z1923,Z1923⟩,⟨(R u127 Z2850 127),(R (R Z7089 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4246,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1081 22),Z5291,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2217,Z6426,Z2217,Z2217⟩,⟨(R u127 Z3166 127),(R Z7423 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4765 u72 72),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1399,Z5683,Z1399,Z1399⟩,⟨Z2364,Z6740,Z2364,Z2364⟩,⟨(R u63 Z3272 63),Z7618,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4924 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5847 u106 106),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6880,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3553⟩,⟨⟨(R u15 Z766 15),Z5070,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6099,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u49 Z2921 49),(R Z7181 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3823⟩⟩,⟨⟨⟨Z158,Z4466,Z158,Z158⟩,⟨Z1171,Z5312,Z1171,Z1171⟩,⟨Z2246,Z6547,Z2246,Z2246⟩,⟨Z3212,(R (R (R Z7501 u24 24) u88 88) u92 92),Z3212,Z3212⟩⟩,⟨⟨(R u65 Z450 65),(R Z4835 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1470,Z5731,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6768,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3325,(R Z7690 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z702,(R (R Z4984 u76 76) u106 106),Z702,Z702⟩,⟨(R u36 Z1770 36),Z5865,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2700,(R (R Z6946 u24 24) u88 88),Z2700,Z2700⟩,Z3616⟩,⟨⟨Z864,Z5144,Z864,Z864⟩,⟨Z2038,Z6162,Z2038,Z2038⟩,⟨(R Z2989 u26 26),(R (R Z7213 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4046 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z966,Z5185,Z966,Z966⟩,⟨(R Z2131 u106 106),(R Z6302 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,Z7282,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z238 65),(R Z4654 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1320 90),Z5597,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z6659,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨(R u63 Z3234 63),(R (R Z7525 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4882 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1516,(R Z5818 u106 106),Z1516,Z1516⟩,⟨Z2503,(R (R Z6805 u24 24) u88 88),Z2503,Z2503⟩,Z3437⟩,⟨⟨(R u15 Z727 15),(R Z5032 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R u36 Z1844 36) u52 52),Z5994,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R (R Z2801 u86 86) u114 114),(R Z7017 u104 104),(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4161 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1031 22),Z5255,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2150,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2150,Z2150⟩,⟨Z3124,(R (R Z7398 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4743 u72 72) u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,Z5643,Z1343,Z1343⟩,⟨Z2344,Z6716,Z2344,Z2344⟩,⟨(R u127 Z3259 127),(R (R Z7552 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z618,(R Z4901 u72 72),Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5835,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),Z6846,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3493⟩,⟨⟨(R u79 Z750 79),(R Z5049 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1958 102),Z6050,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2873,(R (R Z7094 u24 24) u88 88),Z2873,Z2873⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4326,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1085 22),(R Z5296 u106 106),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2224,(R Z6471 u92 92),Z2224,Z2224⟩,⟨Z3195,(R Z7437 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z408 1),(R Z4776 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1403,(R Z5692 u106 106),Z1403,Z1403⟩,⟨(R u102 Z2376 102),Z6749,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3292 127),(R Z7634 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z671,(R (R Z4930 u76 76) u106 106),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5851 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),(R (R Z6903 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3572⟩,⟨⟨(R u79 Z788 79),Z5116,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2015,Z6118,Z2015,Z2015⟩,⟨(R u113 Z2946 113),Z7192,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3832⟩⟩,⟨⟨⟨Z162,Z4494,Z162,Z162⟩,⟨(R Z1180 u88 88),Z5456,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u36 Z2251 36),Z6563,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3216,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),Z3216,Z3216⟩⟩,⟨⟨Z466,(R Z4844 u72 72),Z466,Z466⟩,⟨Z1482,(R Z5735 u106 106),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6782,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3380,(R Z7749 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z706,(R Z4988 u76 76),Z706,Z706⟩,⟨(R Z1812 u100 100),Z5870,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2731 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3620⟩,⟨⟨(R u90 Z904 90),(R Z5165 u106 106),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u36 Z2048 36),(R (R Z6178 u24 24) u88 88),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u90 Z2995 90),(R Z7229 u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3915,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,Z5170,Z926,Z926⟩,⟨Z2084,Z6198,Z2084,Z2084⟩,⟨(R u63 Z3025 63),(R Z7241 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z4538,(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R Z1256 u26 26),(R Z5481 u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u36 Z2256 36),Z6579,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3221,(R (R (R Z7511 u24 24) u88 88) u92 92),Z3221,Z3221⟩⟩,⟨⟨(R Z484 u26 26),(R Z4854 u72 72),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1497,Z5742,Z1497,Z1497⟩,⟨Z2465,Z6792,Z2465,Z2465⟩,⟨Z3397,Z7761,Z3397,Z3397⟩⟩,⟨⟨Z712,(R Z5004 u76 76),Z712,Z712⟩,⟨(R u36 Z1820 36),Z5915,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2743 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4094 u76 76) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,(R Z5215 u106 106),Z973,Z973⟩,⟨Z2139,Z6334,Z2139,Z2139⟩,⟨(R Z3095 u52 52),(R (R (R Z7308 u24 24) u88 88) u92 92),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u22 Z259 22),Z4694,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R u90 Z1331 90),Z5605,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2304,Z6674,Z2304,Z2304⟩,⟨(R u63 Z3241 63),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z569,(R (R Z4888 u72 72) u106 106),Z569,Z569⟩,⟨(R u90 Z1532 90),Z5823,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2512 49),(R (R Z6822 u92 92) u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3455⟩,⟨⟨(R u15 Z734 15),(R (R Z5037 u76 76) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1897,Z6007,Z1897,Z1897⟩,⟨(R u127 Z2834 127),(R (R Z7054 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4194,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1064,Z5263,Z1064,Z1064⟩,⟨Z2155,(R (R Z6383 u24 24) u88 88),Z2155,Z2155⟩,⟨(R u127 Z3152 127),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4749 u72 72) u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1381,Z5650,Z1381,Z1381⟩,⟨Z2351,(R Z6724 u104 104),Z2351,Z2351⟩,⟨(R u63 Z3265 63),(R (R Z7559 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4910 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1606,(R Z5840 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2549 49),(R Z6864 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3517⟩,⟨⟨(R u15 Z759 15),(R Z5054 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1969 102),(R Z6075 u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2885 u24 24) u52 52),Z7132,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4358,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1096 22),Z5304,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2238,Z6495,Z2238,Z2238⟩,⟨Z3201,(R (R (R Z7489 u24 24) u88 88) u92 92),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z434 65),(R Z4783 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,Z5706,Z1414,Z1414⟩,⟨Z2384,Z6756,Z2384,Z2384⟩,⟨(R u127 Z3297 127),(R Z7648 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z691,(R Z4936 u76 76),Z691,Z691⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5856,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 Z2682 116),Z6921,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3585⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5131 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2025 u104 104),Z6135,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2956 113),(R (R Z7205 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3990 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z949,(R Z5174 u106 106),Z949,Z949⟩,⟨Z2108,Z6214,Z2108,Z2108⟩,⟨(R u127 Z3050 127),Z7255,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4626,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1264 90),(R Z5491 u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u36 Z2260 36),Z6599,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3225,(R (R Z7516 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4858 u72 72),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1503,Z5746,Z1503,Z1503⟩,⟨Z2478,(R (R Z6796 u24 24) u88 88),Z2478,Z2478⟩,⟨Z3417,(R Z7781 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z717,(R Z5008 u76 76),Z717,Z717⟩,⟨(R u36 Z1827 36),Z5955,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2753,(R Z6971 u92 92),Z2753,Z2753⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4110 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 Z1000 116),Z5239,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2143,(R (R Z6358 u24 24) u88 88),Z2143,Z2143⟩,⟨Z3100,(R (R Z7314 u24 24) u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u102 Z291 102),Z4710,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R u90 Z1335 90) u92 92),(R Z5633 u106 106),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2327,Z6694,Z2327,Z2327⟩,⟨(R u127 Z3249 127),(R (R Z7538 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z581,(R Z4893 u72 72),Z581,Z581⟩,⟨(R u90 Z1539 90),Z5827,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2530 113),Z6830,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3462⟩,⟨⟨(R u79 Z742 79),(R (R Z5041 u76 76) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1905 102),Z6023,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2846 127),(R (R Z7085 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3716⟩⟩,⟨⟨⟨Z88,Z4230,Z88,Z88⟩,⟨(R Z1072 u86 86),Z5267,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2189,(R (R Z6395 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4760 u72 72),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1390 u92 92),Z5659,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2358,Z6735,Z2358,Z2358⟩,⟨(R u63 Z3269 63),(R (R Z7566 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4918 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1629,(R Z5844 u106 106),Z1629,Z1629⟩,⟨(R u49 Z2610 49),Z6873,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3536⟩,⟨⟨(R u15 Z763 15),Z5061,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6083,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2912,Z7165,Z2912,Z2912⟩,Z3773⟩⟩,⟨⟨⟨Z149,Z4450,Z149,Z149⟩,⟨(R Z1153 u24 24),Z5309,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2243,Z6530,Z2243,Z2243⟩,⟨Z3209,(R (R Z7496 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z446 65),(R Z4827 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1452,Z5728,Z1452,Z1452⟩,⟨(R u102 Z2394 102),Z6762,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3316,(R (R Z7672 u92 92) u104 104),Z3316,Z3316⟩⟩,⟨⟨Z695,(R (R Z4959 u76 76) u106 106),Z695,Z695⟩,⟨(R Z1737 u38 38),Z5861,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 (R (R Z2696 u100 100) u114 114) 116),Z6935,(R u116 (R (R Z2696 u100 100) u114 114) 116),(R u116 (R (R Z2696 u100 100) u114 114) 116)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5140,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z2035 36),Z6151,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2977,(R (R Z7209 u24 24) u88 88),Z2977,Z2977⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4030 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,Z5178,Z960,Z960⟩,⟨Z2125,Z6231,Z2125,Z2125⟩,⟨(R u127 Z3061 127),(R Z7273 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4638,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1280,Z5499,Z1280,Z1280⟩,⟨(R (R Z2289 u100 100) u106 106),Z6654,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3229,(R (R Z7521 u24 24) u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z531 15),(R Z4879 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1510,Z5750,Z1510,Z1510⟩,⟨Z2496,(R (R Z6801 u24 24) u88 88),Z2496,Z2496⟩,Z3433⟩,⟨⟨Z722,(R (R Z5029 u76 76) u106 106),Z722,Z722⟩,⟨(R u36 Z1836 36),(R (R Z5974 u24 24) u88 88),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u102 Z2782 102),(R Z6980 u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4142,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z5245,Z1023,Z1023⟩,⟨Z2147,(R (R Z6366 u24 24) u88 88),Z2147,Z2147⟩,⟨(R u116 Z3111 116),(R (R Z7336 u92 92) u104 104),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4734 u72 72) u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1339 90),(R Z5637 u106 106),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2340,Z6711,Z2340,Z2340⟩,⟨(R u127 Z3254 127),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z589,(R Z4897 u72 72),Z589,Z589⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5832,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2534 113),Z6837,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3488⟩,⟨⟨(R u79 Z747 79),(R Z5045 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1955 102),Z6034,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2852 127),(R (R Z7090 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4250,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1082 22),(R Z5292 u106 106),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2218,Z6431,Z2218,Z2218⟩,⟨Z3175,(R Z7424 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R Z378 u24 24),(R Z4767 u72 72),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1400,(R Z5688 u106 106),Z1400,Z1400⟩,⟨Z2367,Z6744,Z2367,Z2367⟩,⟨(R u63 Z3273 63),Z7619,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4925 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5848 u106 106),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6883,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3555⟩,⟨⟨(R u15 Z767 15),Z5071,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1977,Z6102,Z1977,Z1977⟩,⟨(R u49 Z2932 49),Z7186,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4470,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1176 u88 88),(R Z5436 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2248,Z6551,Z2248,Z2248⟩,⟨Z3213,(R (R (R Z7502 u24 24) u88 88) u92 92),Z3213,Z3213⟩⟩,⟨⟨(R u65 Z452 65),(R Z4836 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1471,(R Z5732 u106 106),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6772 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3326,(R Z7698 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z703,(R Z4985 u76 76),Z703,Z703⟩,⟨(R u36 Z1773 36),Z5866,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2706 49),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3617⟩,⟨⟨(R u22 Z876 22),Z5145,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z2039,Z6166,Z2039,Z2039⟩,⟨(R Z2990 u26 26),(R (R Z7214 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4054 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z967,Z5186,Z967,Z967⟩,⟨(R Z2133 u106 106),Z6306,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3087,Z7292,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z239 65),(R Z4658 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1321 90),Z5600,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z6666,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨(R u63 Z3235 63),(R (R Z7526 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4884 u72 72) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u22 Z1520 22),(R Z5819 u106 106),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R Z2504 u104 104),Z6810,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3439⟩,⟨⟨(R u15 Z728 15),(R Z5033 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1871,Z5995,Z1871,Z1871⟩,⟨Z2806,(R Z7020 u104 104),Z2806,Z2806⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4163 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1032 22),Z5256,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2151,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2151,Z2151⟩,⟨(R u63 Z3127 63),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4744 u72 72) u76 76) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1355,Z5645,Z1355,Z1355⟩,⟨Z2345,(R (R Z6717 u24 24) u88 88),Z2345,Z2345⟩,⟨(R u127 Z3260 127),(R (R Z7553 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4902 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5836,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R u113 Z2540 113) u114 114),Z6847,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,Z3495⟩,⟨⟨(R u79 Z751 79),(R Z5050 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1959 102),(R Z6054 u92 92),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2881 u24 24) u52 52),(R (R Z7111 u92 92) u104 104),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4338,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1086 22),(R Z5297 u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2229,(R Z6479 u92 92),Z2229,Z2229⟩,⟨Z3196,Z7440,Z3196,Z3196⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4777 u72 72) u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1404,Z5693,Z1404,Z1404⟩,⟨Z2377,(R (R Z6750 u24 24) u88 88),Z2377,Z2377⟩,⟨(R u127 Z3293 127),(R (R Z7636 u92 92) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z676,(R Z4931 u76 76),Z676,Z676⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5852 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),Z6906,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3575⟩,⟨⟨(R u79 Z794 79),(R Z5120 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2016,(R Z6122 u92 92),Z2016,Z2016⟩,⟨(R u113 Z2947 113),(R Z7195 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3842⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4498,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1181,(R Z5457 u106 106),Z1181,Z1181⟩,⟨Z2252,Z6566,Z2252,Z2252⟩,⟨Z3217,(R (R (R Z7506 u24 24) u88 88) u92 92),Z3217,Z3217⟩⟩,⟨⟨Z472,(R Z4845 u72 72),Z472,Z472⟩,⟨Z1491,(R Z5736 u106 106),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6785,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3392,(R Z7752 u104 104),Z3392,Z3392⟩⟩,⟨⟨Z708,(R Z4989 u76 76),Z708,Z708⟩,⟨(R Z1813 u100 100),Z5872,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2732 113),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3632⟩,⟨⟨(R (R Z913 u86 86) u114 114),Z5166,(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨(R u36 Z2049 36),(R Z6186 u92 92),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u90 Z2998 90),(R (R Z7231 u92 92) u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26422 ok26422)
